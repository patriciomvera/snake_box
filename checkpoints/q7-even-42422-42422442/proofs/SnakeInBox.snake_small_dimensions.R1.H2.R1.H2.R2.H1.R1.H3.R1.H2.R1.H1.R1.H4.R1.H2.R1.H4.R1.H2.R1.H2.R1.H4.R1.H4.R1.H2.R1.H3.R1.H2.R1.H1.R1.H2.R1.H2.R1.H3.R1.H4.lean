import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s19399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918817891967942680) (lf 90117) (lf 90117)) (node (lf 10994736874783114616866) (lf 1004393985764278284) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 104576584825608356753915930) (lf 1062939679261065252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 110512261177481) (lf 136347495350300) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466515) (lf 1071979318001647654) (lf 1466515) (lf 1466515)) (node (lf 7315693605) (lf 129749620326456) (lf 7315693605) (lf 7315693605)) (lf 107212048416784)) (node (node (lf 44531361898509) (lf 8264916056523206393896) (lf 44531361898509) (lf 44531361898509)) (node (lf 128106595131529) (lf 738665108900970504) (lf 128106595131529) (lf 128106595131529)) (lf 69826438324271) (lf 954875284275494988)) (node (node (lf 1843353) (lf 1117009263874179118) (lf 1843353) (lf 1843353)) (node (lf 1745107) (lf 76969572433932) (lf 1745107) (lf 1745107)) (lf 3252619) (lf 1008885487811018768))) (node (node (node (lf 1335443) (lf 8265060162915189489688) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 1004393985898496014) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510321749) (lf 1062940778772693030) (lf 6510321749) (lf 6510321749)) (lf 3211601)) (node (node (lf 11476770955) (lf 116556688949276) (lf 11476770955) (lf 11476770955)) (node (lf 66524279136281) (lf 1062972119015325738) (lf 66524279136281) (lf 66524279136281)) (lf 7047274535) (lf 13086605340)) (node (node (lf 9731940489) (lf 8265042157312772997160) (lf 9731940489) (lf 9731940489)) (node (lf 1679437) (lf 74772159791112) (lf 1679437) (lf 1679437)) (lf 16577880243) (lf 684626310076760080)) (node (node (lf 11611218085) (lf 123153758814262) (lf 11611218085) (lf 11611218085)) (node (lf 9003002017000365523092) (lf 1098955282677465100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408153) (lf 8265069165716397735952))) (node (node (node (lf 11074084997) (lf 116553869934620) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 1004396185324437524) (lf 130303739076749) (lf 130303739076749)) (node (lf 778319) (lf 882798990016774186) (lf 778319) (lf 778319)) (lf 3211625)) (node (node (lf 81000834017453136398098436) (lf 918828887084204062) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1630403) (lf 134155384815664) (lf 1630403) (lf 1630403)) (lf 16712016103) (lf 116561319460894)) (node (node (lf 10268893331) (lf 954857684640055340) (lf 10268893331) (lf 10268893331)) (node (lf 1062970472097464516) (lf 1098953083654373384) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16712130791) (lf 900799095143366672)) (node (node (lf 1384489) (lf 9150593979034708475980) (lf 1384489) (lf 1384489)) (node (lf 2023647) (lf 78069352562702) (lf 2023647) (lf 2023647)) (lf 3309861) (lf 1116976278524887064))) (node (node (node (lf 10134610055) (lf 927836086473162780) (lf 10134610055) (lf 10134610055)) (node (lf 11142328842871013425166) (lf 1004410480049553444) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1990885) (lf 4026990640) (lf 1990885) (lf 1990885)) (lf 3416479)) (node (node (lf 43432789811215) (lf 109959619084318) (lf 43432789811215) (lf 43432789811215)) (node (lf 15503794375) (lf 130856849883216) (lf 15503794375) (lf 15503794375)) (lf 15906726059) (lf 112163272884270)) (node (node (lf 1946378251) (lf 1008900882987483180) (lf 1946378251) (lf 1946378251)) (node (lf 1071978770998050958) (lf 9002749775282748817420) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2056435) (lf 756683905322778640)) (node (node (lf 57727112224777) (lf 1004380791356112904) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564368585) (lf 9002893894868871446548) (lf 14564368585) (lf 14564368585)) (lf 3309873) (lf 7527028270378879615000)))) (node (node (node (node (lf 1106053) (lf 83571339804696) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 122604942131212) (lf 11611234443) (lf 11611234443)) (node (lf 2056413) (lf 882795691481989156) (lf 2056413) (lf 2056413)) (lf 3293509)) (node (node (lf 7379454313395251101828) (lf 1008916274136809500) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443138197) (lf 950357389318963242) (lf 16443138197) (lf 16443138197)) (node (lf 15906709733) (lf 107757508788284) (lf 15906709733) (lf 15906709733)) (lf 900827138058944536)) (node (node (lf 26939175837705) (lf 927833887449923624) (lf 26939175837705) (lf 26939175837705)) (node (lf 1044945627757707400) (lf 747672308155727880) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 131407344877774) (lf 1008919579315667022)) (node (node (lf 319523) (lf 136347898544174) (lf 319523) (lf 319523)) (node (lf 1744981) (lf 1044912086343614476) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 918813493921497104))) (node (node (node (lf 872488965) (lf 927825094578389016) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 1004400582968360974) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241820749) (lf 1098969576328593446) (lf 6241820749) (lf 6241820749)) (lf 3424597)) (node (node (lf 13624270987) (lf 774711497837576222) (lf 13624270987) (lf 13624270987)) (node (lf 1405189058262794264) (lf 1099000916034355242) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 15638257863) (lf 113262784528412)) (node (node (lf 7748434236364146507923) (lf 9150503887250951602216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535388872717) (lf 74772159856648) (lf 44535388872717) (lf 44535388872717)) (lf 13724918087124272316500) (lf 684626311821590544)) (node (node (lf 8412490009117514285188) (lf 9150503904843137646664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680007) (lf 738668408241160206) (lf 680007) (lf 680007)) (lf 3440925) (lf 954842294296150032))) (node (node (node (lf 13221601413) (lf 774711497837576220) (lf 13221601413) (lf 13221601413)) (node (lf 129753983254668) (lf 116008409333780) (lf 129753983254668) (lf 129753983254668)) (node (lf 1827023) (lf 1098971775351783466) (lf 1827023) (lf 1827023)) (lf 3342697)) (node (node (lf 95117487743109) (lf 94566456066078) (lf 95117487743109) (lf 95117487743109)) (node (lf 97926681079912863791333380) (lf 129757338239032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16712016101) (lf 13087260702)) (node (node (lf 31337759285257) (lf 94566456148012) (lf 31337759285257) (lf 31337759285257)) (node (lf 1062970472097415308) (lf 639588118269378572) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8121131113) (lf 1116971880478375952)) (node (node (lf 57727112241189) (lf 9150539936938691559502) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076798002143725928598) (lf 1062927584633257998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3227943) (lf 83565970964504))) (node (node (node (lf 13356032135) (lf 94566456066076) (lf 13356032135) (lf 13356032135)) (node (lf 26941055115281) (lf 1071979317867429924) (lf 26941055115281) (lf 26941055115281)) (node (lf 1892547) (lf 5369200688) (lf 1892547) (lf 1892547)) (lf 3539327)) (node (node (lf 43433863667727) (lf 1008919572671741982) (lf 43433863667727) (lf 43433863667727)) (node (lf 8486430125394151096454) (lf 5239505895649074839560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15772246187) (lf 123156241842230)) (node (node (lf 33537050976269) (lf 8456159278) (lf 33537050976269) (lf 33537050976269)) (node (lf 53331750412365) (lf 747674507984289804) (lf 53331750412365) (lf 53331750412365)) (lf 8255283261) (lf 7822176171160722800656)) (node (node (lf 57728185999369) (lf 1004396184519131144) (lf 57728185999369) (lf 57728185999369)) (node (lf 16711950553) (lf 747687702123823140) (lf 16711950553) (lf 16711950553)) (lf 3359031) (lf 756688308737998872)))) (node (node (node (node (lf 1597573) (lf 1008889885857595416) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1004410478438940684) (lf 1417261) (lf 1417261)) (node (lf 1826971) (lf 1071946878650122276) (lf 1826971) (lf 1826971)) (lf 3293515)) (node (node (lf 1138699) (lf 1008918473160097820) (lf 1138699) (lf 1138699)) (node (lf 16376021140) (lf 122606955495466) (lf 16376021140) (lf 16376021140)) (node (lf 16443613413) (lf 127550328799292) (lf 16443613413) (lf 16443613413)) (lf 954870333587488792)) (node (node (lf 10035244958226898321416) (lf 92367432826920) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 5302231115) (lf 747672310303211528) (lf 5302231115) (lf 5302231115)) (lf 1949932) (lf 1008922877850550356)) (node (node (lf 1368227) (lf 954875276826345526) (lf 1368227) (lf 1368227)) (node (lf 102762974726248130400632852) (lf 801717703512834060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260685) (lf 79173293359120))) (node (node (node (lf 1409392645) (lf 9150593950447406153752) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 122605076611086) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241755165) (lf 1062940778772791334) (lf 6241755165) (lf 6241755165)) (lf 3424599)) (node (node (lf 24740957921293) (lf 918826688060915742) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400987) (lf 116011630624816) (lf 1400987) (lf 1400987)) (lf 16040911015) (lf 123158389325852)) (node (node (lf 46731190509573) (lf 927833890671411240) (lf 46731190509573) (lf 46731190509573)) (node (lf 100344237589254090412032012) (lf 1044909887320457224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 136905641205973) (lf 8264825971336519286800)) (node (node (lf 88859811120685952419553314) (lf 9150539933640156676168) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1777875) (lf 765690006005432334) (lf 1777875) (lf 1777875)) (lf 3440927) (lf 756688302966538264))) (node (node (node (lf 1105927) (lf 918826688060915740) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 1004393987374891044) (lf 26941189316623) (lf 26941189316623)) (node (lf 843877) (lf 1044928579018129450) (lf 843877) (lf 843877)) (lf 3309933)) (node (node (lf 918813498284261508) (lf 8456093726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8412670172896167502018) (lf 14160625724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712016041) (lf 1008913530189774888)) (node (node (lf 10268893333) (lf 7822338316140471222316) (lf 10268893333) (lf 10268893333)) (node (lf 100948774286038799349235726) (lf 666609714691473420) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905775554793) (lf 79168461324304)) (node (node (lf 31338833174537) (lf 1117005965742243918) (lf 31338833174537) (lf 31338833174537)) (node (lf 8120901717) (lf 765693303735009300) (lf 8120901717) (lf 8120901717)) (lf 3195179) (lf 954846689523646488))) (node (node (node (lf 40134926016521) (lf 113254932529180) (lf 40134926016521) (lf 40134926016521)) (node (lf 1369121227842879504) (lf 122606686961702) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1990851) (lf 134148203708464) (lf 1990851) (lf 1990851)) (lf 756683904920084496)) (node (node (lf 927820697673220230) (lf 1117009263874179102) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 44535120437257) (lf 630578718649188360) (lf 44535120437257) (lf 44535120437257)) (lf 13429720636300764741676) (lf 918844288233209928)) (node (node (lf 10478164998020038606860) (lf 1008918473160097838) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 53331750412305) (lf 765688906493804556) (lf 53331750412305) (lf 53331750412305)) (lf 7852630077) (lf 774698303832293392)) (node (node (lf 128104447385737) (lf 122604673794056) (lf 128104447385737) (lf 128104447385737)) (node (lf 16711884953) (lf 765702100633337892) (lf 16711884953) (lf 16711884953)) (lf 3227961) (lf 7527046284777389129752)))) (node (node (node (node (lf 1597575) (lf 8265042148516679974936) (lf 1597575) (lf 1597575)) (node (lf 59926672416811) (lf 1071979316256817164) (lf 59926672416811) (lf 59926672416811)) (node (lf 2056395) (lf 8707628905994274553894) (lf 2056395) (lf 2056395)) (lf 3359055)) (node (node (lf 2885804043) (lf 1117005965339246620) (lf 2885804043) (lf 2885804043)) (node (lf 11437512781245968597014) (lf 122606955659306) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16443547813) (lf 1099008059235991612) (lf 16443547813) (lf 16443547813)) (lf 89620399243288)) (node (node (lf 10035389090457605734408) (lf 92367432892456) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 13758980235) (lf 765686708812726280) (lf 13758980235) (lf 13758980235)) (lf 16577896691) (lf 1117015865977405536)) (node (node (lf 10773096719422698307588) (lf 954876376337989686) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9003002018649834406084) (lf 76971183144972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3375377) (lf 900799098767605776))) (node (node (node (lf 4630683653) (lf 94560953024540) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723149) (lf 1099000914155307022) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804045) (lf 9003074048749571244070) (lf 14832804045) (lf 14832804045)) (lf 3375457)) (node (node (lf 80999653353768227677749252) (lf 1116985074618007582) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 173726931189788) (lf 129756532932656) (lf 173726931189788) (lf 173726931189788)) (lf 13282196222757368004648) (lf 13086605342)) (node (node (lf 954846693886673028) (lf 9150593959243499175976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 130305886871693) (lf 882780299124572168) (lf 130305886871693) (lf 130305886871693)) (lf 2023543) (lf 756683904920027152)) (node (node (lf 126455112851618) (lf 7822347340931912024140) (lf 126455112851618) (lf 126455112851618)) (node (lf 1777815) (lf 78069352497166) (lf 1777815) (lf 1777815)) (lf 3178789) (lf 900803493189877784))) (node (node (node (lf 9597689991) (lf 1116985074618007580) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 122606552743972) (lf 61026049810471) (lf 61026049810471)) (node (lf 942183) (lf 8707908131370195288106) (lf 942183) (lf 942183)) (lf 3252619)) (node (node (lf 1171471) (lf 136347495350302) (lf 1171471) (lf 1171471)) (node (lf 8412670172895966150788) (lf 130856849883196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315742763) (lf 94568939765804)) (node (node (lf 14563877013) (lf 8265096202707324796972) (lf 14563877013) (lf 14563877013)) (node (lf 131405532717199) (lf 738667308729532428) (lf 131405532717199) (lf 131405532717199)) (lf 1121531563521933528) (lf 1008885487810887696)) (node (node (lf 26940786647049) (lf 1117015861346893920) (lf 26940786647049) (lf 26940786647049)) (node (lf 8120901705) (lf 1062930883168043028) (lf 8120901705) (lf 8120901705)) (lf 3178801) (lf 6346436649659320827928))) (node (node (node (lf 79791760605869319544422404) (lf 8456093724) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1378131176212152338) (lf 91265840939046) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 7852597349) (lf 1044932977064640562) (lf 7852597349) (lf 7852597349)) (lf 918841536031588368)) (node (node (lf 113259295359110) (lf 136347898544158) (lf 113259295359110) (lf 113259295359110)) (node (lf 99135754527527676485861384) (lf 639585919246123016) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906676909) (lf 1117002671837872200)) (node (node (lf 1288081172555055118) (lf 1008919572671741998) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 53331750363153) (lf 8707628891700623392780) (lf 53331750363153) (lf 53331750363153)) (lf 8523817057) (lf 9150359758868735950864)) (node (node (lf 127554691580040) (lf 1004380791624548364) (lf 127554691580040) (lf 127554691580040)) (node (lf 680011) (lf 90163711967268) (lf 680011) (lf 680011)) (lf 3244349) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 90119) (lf 927825091356901400) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 950352989259120652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827037) (lf 1098968476816900132) (lf 1827037) (lf 1827037)) (lf 3178821)) (node (node (lf 110512261243017) (lf 8456159260) (lf 110512261243017) (lf 110512261243017)) (node (lf 1990835) (lf 1099000915765919782) (lf 1990835) (lf 1990835)) (node (lf 7852564549) (lf 130849266171960) (lf 7852564549) (lf 7852564549)) (lf 107212584484888)) (node (node (lf 26939175854089) (lf 9150359772062875484200) (lf 26939175854089) (lf 26939175854089)) (node (lf 128107668906121) (lf 738665109437841416) (lf 128107668906121) (lf 128107668906121)) (lf 69826438094895) (lf 1117004870861127756)) (node (node (lf 1843345) (lf 116556688949294) (lf 1843345) (lf 1843345)) (node (lf 1728707) (lf 76969840869388) (lf 1728707) (lf 1728707)) (lf 3293443) (lf 1116971880478523408))) (node (node (node (lf 1597587) (lf 9150503878454858579992) (lf 1597587) (lf 1597587)) (node (lf 59927477723179) (lf 950352989393338382) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510321741) (lf 1098969576328527910) (lf 6510321741) (lf 6510321741)) (lf 3293521)) (node (node (lf 13624254603) (lf 1117015860944044060) (lf 13624254603) (lf 13624254603)) (node (lf 66524279021593) (lf 1071972721200316458) (lf 66524279021593) (lf 66524279021593)) (lf 7449927719) (lf 13086670876)) (node (node (lf 79724123619464) (lf 900812292907139112) (lf 79724123619464) (lf 79724123619464)) (node (lf 44535388921925) (lf 1044909887320358920) (lf 44535388921925) (lf 44535388921925)) (lf 9224480056519836713138) (lf 684626310210977808)) (node (node (lf 11342749829) (lf 136347898544182) (lf 11342749829) (lf 11342749829)) (node (lf 729159) (lf 8707745985290935238668) (lf 729159) (lf 729159)) (lf 3424537) (lf 927820696531877904))) (node (node (node (lf 13221568645) (lf 123151745007644) (lf 13221568645) (lf 13221568645)) (node (lf 95119165653132) (lf 116008409235476) (lf 95119165653132) (lf 95119165653132)) (node (lf 1040479) (lf 93463857463338) (lf 1040479) (lf 1040479)) (lf 3228009)) (node (node (lf 95117487743115) (lf 954857684640038942) (lf 95117487743115) (lf 95117487743115)) (node (lf 1663171) (lf 14160461880) (lf 1663171) (lf 1663171)) (lf 15638257865) (lf 123158389325854)) (node (node (lf 10268893319) (lf 1008900880973807660) (lf 10268893319) (lf 10268893319)) (node (lf 990904631520952460) (lf 9003074032256896827400) (lf 990904631520952460) (lf 990904631520952460)) (lf 136356019716326) (lf 918813493921284112)) (node (node (lf 26940786663461) (lf 1008918475173527628) (lf 26940786663461) (lf 26940786663461)) (node (lf 1826967) (lf 882783596854083598) (lf 1826967) (lf 1826967)) (lf 3326245) (lf 83571339657240))) (node (node (node (lf 11208351879) (lf 954857684640038940) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365801) (lf 122606553006116) (lf 26941189365801) (lf 26941189365801)) (node (lf 1876163) (lf 127550328602672) (lf 1876163) (lf 1876163)) (lf 3383707)) (node (node (lf 43433863553039) (lf 954875276826345502) (lf 43433863553039) (lf 43433863553039)) (node (lf 13490512007) (lf 1062977070374420584) (lf 13490512007) (lf 13490512007)) (lf 16846282987) (lf 123158389325870)) (node (node (lf 1269907) (lf 1116987274044571692) (lf 1269907) (lf 1269907)) (node (lf 1071978770998018190) (lf 6272640659568023879692) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2056427) (lf 7379454313390888255504)) (node (node (lf 31339370061833) (lf 1004392885984198664) (lf 31339370061833) (lf 31339370061833)) (node (lf 16711885013) (lf 6272640672762163413028) (lf 16711885013) (lf 16711885013)) (lf 3162419) (lf 7822176175558769311768)))) (node (node (node (node (lf 1138821) (lf 900803493190090776) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 122604942196748) (lf 15772000427) (lf 15772000427)) (node (lf 1810587) (lf 90165322678308) (lf 1810587) (lf 1810587)) (lf 3342661)) (node (node (lf 7379454317793297612932) (lf 1117002666804314140) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16443023509) (lf 116009885696042) (lf 16443023509) (lf 16443023509)) (node (lf 16443580645) (lf 1044942872669356092) (lf 16443580645) (lf 16443580645)) (lf 918841536568459288)) (node (node (lf 44531361882121) (lf 954855485616799784) (lf 44531361882121) (lf 44531361882121)) (node (lf 1044953874296258696) (lf 747672308692598792) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040960233) (lf 1117005970372755534)) (node (node (lf 352291) (lf 954873077803057206) (lf 352291) (lf 352291)) (node (lf 64327135043605) (lf 1062926485121531916) (lf 64327135043605) (lf 64327135043605)) (lf 3293449) (lf 954842291477331984))) (node (node (node (lf 1409359877) (lf 8265096191712208519192) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 122605076414478) (lf 59926672416805) (lf 59926672416805)) (node (lf 761941) (lf 882796790993616934) (lf 761941) (lf 761941)) (lf 3473749)) (node (node (lf 11476885643) (lf 92362064068638) (lf 11476885643) (lf 11476885643)) (node (lf 1466539) (lf 14965735472) (lf 1466539) (lf 1466539)) (lf 15638257831) (lf 116559171977244)) (node (node (lf 1220629) (lf 918826691416653864) (lf 1220629) (lf 1220629)) (node (lf 59929625501773) (lf 1044909887320424456) (lf 59929625501773) (lf 59929625501773)) (lf 136905641320661) (lf 7379382255796850196496)) (node (node (lf 1368103) (lf 918844283602698312) (lf 1368103) (lf 1368103)) (node (lf 581655) (lf 747675606690611214) (lf 581655) (lf 581655)) (lf 3522845) (lf 9150593946049359642640))) (node (node (node (lf 11074183301) (lf 92362064068636) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 122605479100436) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843297) (lf 93462515351594) (lf 1843297) (lf 1843297)) (lf 3178861)) (node (node (lf 112711552868493) (lf 116553870065694) (lf 112711552868493) (lf 112711552868493)) (node (lf 97926681115941660810297348) (lf 130856849883192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241481) (lf 900827139132686376)) (node (node (lf 10330573011789929414664) (lf 7822320301741961707564) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (lf 8121131065) (lf 79173293146128)) (node (node (lf 31339370061863) (lf 954876379156611150) (lf 31339370061863) (lf 31339370061863)) (node (lf 1777753) (lf 1071934784022216718) (lf 1777753) (lf 1777753)) (lf 3260711) (lf 900803493189894168))) (node (node (node (lf 1122313) (lf 3624255516) (lf 1122313) (lf 1122313)) (node (lf 11215841098488869093392) (lf 950352991003951142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1990891) (lf 127550328635440) (lf 1990891) (lf 1990891)) (lf 878285499884830736)) (node (node (lf 81605370723237347941498886) (lf 1117005965339246622) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1646665) (lf 6272523563778688778248) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610) (lf 123158389325878)) (node (node (lf 10478020865789331144716) (lf 954873077803057198) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 44535523155985) (lf 765688905688498188) (lf 44535523155985) (lf 44535523155985)) (lf 958573) (lf 8264898028930557345808)) (node (node (lf 92919941079177) (lf 122604673695752) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101272217) (lf 8560036937906308562980) (lf 15101272217) (lf 15101272217)) (lf 3424567) (lf 774702701878804504)))) (node (node (node (node (lf 1138823) (lf 1116976278525100056) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 76971384635404) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728715) (lf 1098968476816998436) (lf 1728715) (lf 1728715)) (lf 3375437)) (node (node (lf 1006739467) (lf 1117004865827602460) (lf 1006739467) (lf 1006739467)) (node (lf 16375906452) (lf 950367284923760682) (lf 16375906452) (lf 16375906452)) (node (lf 15906676933) (lf 129749620490300) (lf 15906676933) (lf 15906676933)) (lf 1008895936929988632)) (node (node (lf 10035389073414974177288) (lf 954855485616865320) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99740291179273090748661770) (lf 8560036922513145774088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1949928) (lf 116559172321364)) (node (node (lf 1400995) (lf 1008918473160097846) (lf 1400995) (lf 1400995)) (node (lf 134704738771093) (lf 76969840934924) (lf 134704738771093) (lf 134704738771093)) (lf 3293453) (lf 7527172381168909221904))) (node (node (node (lf 2483134469) (lf 1008889887871205400) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 1044957718626762766) (lf 33538124849165) (lf 33538124849165)) (node (lf 761885) (lf 1071947978161750054) (lf 761885) (lf 761885)) (lf 3391835)) (node (node (lf 42333143965709) (lf 927833887449874462) (lf 42333143965709) (lf 42333143965709)) (node (lf 2056363) (lf 122608700391472) (lf 2056363) (lf 2056363)) (lf 16577781927) (lf 136352529055772)) (node (node (lf 10182728842672787832836) (lf 8265096200508301541416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100344827939109294114947084) (lf 1062924286098374664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16712114405) (lf 9150269686876188377104)) (node (node (lf 88859811084653856798556166) (lf 954873080621727816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1827033) (lf 765690007347609614) (lf 1827033) (lf 1827033)) (lf 3473695) (lf 774702701744455704))) (node (node (node (lf 1006706695) (lf 927833887449874460) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 950352990869733412) (lf 61026184060967) (lf 61026184060967)) (node (lf 876645) (lf 1062942977796046890) (lf 876645) (lf 876645)) (lf 3285391)) (node (node (lf 918828891648401546) (lf 109955995058206) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7822338331541218279556) (lf 127558314950716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638012073) (lf 107213659029544)) (node (node (lf 84122774184073) (lf 918828890439909420) (lf 84122774184073) (lf 84122774184073)) (node (lf 100949364644900102929465358) (lf 8707529812508821061644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1121531563521933528) (lf 900799095143383056)) (node (node (lf 57728185999399) (lf 9150593983432754987092) (lf 57728185999399) (lf 57728185999399)) (node (lf 5973385241) (lf 765693304540315668) (lf 5973385241) (lf 5973385241)) (lf 3244331) (lf 1008889885857398808))) (node (node (node (lf 40134926082057) (lf 116553870065692) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369121227842846736) (lf 122606687027238) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8929278100447367282850) (lf 1062957271447273520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 756683906732064784)) (node (node (lf 927820697673220230) (lf 116556688949278) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 57729259970569) (lf 630578719991365640) (lf 57729259970569) (lf 57729259970569)) (lf 15906726093) (lf 927851487487967304)) (node (node (lf 10478164998020038557708) (lf 1117004865827602478) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 53331750395977) (lf 7231889365801174908940) (lf 53331750395977) (lf 53331750395977)) (lf 14093884496544902529118) (lf 774698304369164304)) (node (node (lf 92919873962120) (lf 1044957718224109576) (lf 92919873962120) (lf 92919873962120)) (node (lf 9150593986187708924056) (lf 765702101975515172) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3277113) (lf 7600833261072361553944)))) (node (node (node (node (lf 1204363) (lf 9150485864056349065240) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 1099000914021089292) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663131) (lf 91263223595046) (lf 1663131) (lf 1663131)) (lf 3408207)) (node (node (lf 5033517067) (lf 113258154016796) (lf 5033517067) (lf 5033517067)) (node (lf 11437512780695877238806) (lf 1044951123436044330) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15369543845) (lf 107212585287704)) (node (node (lf 79724190736521) (lf 7527172394363048755240) (lf 79724190736521) (lf 79724190736521)) (node (lf 15772278987) (lf 74770549178376) (lf 15772278987) (lf 15772278987)) (lf 16846332147) (lf 123158389571680)) (node (node (lf 10773348923201055662114) (lf 1008922871206674486) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8117540287063797563540) (lf 1044912086343712780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3457297) (lf 8265060158517142978576))) (node (node (node (lf 4630814725) (lf 3087253532) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1004392886789505044) (lf 95119232770189) (lf 95119232770189)) (node (lf 123160135106764) (lf 801734195516145706) (lf 123160135106764) (lf 123160135106764)) (lf 3440993)) (node (node (lf 81000833945388945089052676) (lf 92367432777758) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 565315) (lf 129757338239024) (lf 565315) (lf 565315)) (lf 13282128667113555558440) (lf 109964249595934)) (node (node (lf 2080579607) (lf 1008898683964227624) (lf 2080579607) (lf 2080579607)) (node (lf 130306960629957) (lf 1044909887320621064) (lf 130306960629957) (lf 130306960629957)) (lf 8121147447) (lf 774698303697944592)) (node (node (lf 1035920284480454790) (lf 8265096220299510841420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728711) (lf 78070694674446) (lf 1728711) (lf 1728711)) (lf 3195173) (lf 918817891967795224))) (node (node (node (lf 10134560903) (lf 92367432777756) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810447) (lf 122606552809508) (lf 61026049810447) (lf 61026049810447)) (node (lf 942187) (lf 9003074050948594499626) (lf 942187) (lf 942187)) (lf 3449251)) (node (node (lf 17043571204107) (lf 8456159262) (lf 17043571204107) (lf 17043571204107)) (node (lf 1630279) (lf 134154579509308) (lf 1630279) (lf 1630279)) (lf 7449960491) (lf 107213927465004)) (node (node (lf 14563877001) (lf 9150539918246993887276) (lf 14563877001) (lf 14563877001)) (node (lf 131405532684431) (lf 7231862344203410636812) (lf 131405532684431) (lf 131405532684431)) (lf 136905708339416) (lf 1116971880478392336)) (node (node (lf 57727649128485) (lf 122605076635662) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973286937) (lf 81367887446036) (lf 5973286937) (lf 5973286937)) (lf 3211569) (lf 756688303369289752))) (node (node (node (lf 92919001325703) (lf 109955995058204) (lf 92919001325703) (lf 92919001325703)) (node (lf 1378164161762451490) (lf 122606687060006) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 7047258181) (lf 107756703416376) (lf 7047258181) (lf 7047258181)) (lf 1008913528579162128)) (node (node (lf 1187857) (lf 774711498508697640) (lf 1187857) (lf 1187857)) (node (lf 128106595147973) (lf 666607515399782408) (lf 128106595147973) (lf 128106595147973)) (lf 15906480301) (lf 109964250038344)) (node (node (lf 1288081172555022350) (lf 1117005965339246638) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12396576851988690042896) (lf 8781415867995595816972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 991329) (lf 774698309201002512)) (node (node (lf 127554691563656) (lf 1004384090159480844) (lf 127554691563656) (lf 127554691563656)) (node (lf 679963) (lf 90163980402724) (lf 679963) (lf 679963)) (lf 3277117) (lf 774702707247513624))))) (node (node (node (node (node (lf 155655) (lf 954846689523777560) (lf 155655) (lf 155655)) (node (lf 10994736873683535806474) (lf 1004396184787566604) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1810643) (lf 90163980468260) (lf 1810643) (lf 1810643)) (lf 3195205)) (node (node (lf 6198790635083801870468) (lf 918844280247222300) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12013838485) (lf 116009885630506) (lf 12013838485) (lf 12013838485)) (node (lf 7852564517) (lf 134148203708472) (lf 7852564517) (lf 7852564517)) (lf 107212584501272)) (node (node (lf 44531361898505) (lf 774711503340535848) (lf 44531361898505) (lf 44531361898505)) (node (lf 1044953874296258756) (lf 738665109706276872) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040943823) (lf 112163273293900)) (node (node (lf 15033630864) (lf 1117015860944044078) (lf 15033630864) (lf 15033630864)) (node (lf 1990867) (lf 882782497342357516) (lf 1990867) (lf 1990867)) (lf 3178761) (lf 79173293293584))) (node (node (node (lf 7158066364012550996100) (lf 918817895323631640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 1004396184921784334) (lf 59926403964941) (lf 59926403964941)) (node (lf 794717) (lf 91263492096038) (lf 794717) (lf 794717)) (lf 3375445)) (node (node (lf 10403045515) (lf 123153758814236) (lf 10403045515) (lf 10403045515)) (node (lf 1405154423445192728) (lf 1071979318270083114) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 16040927463) (lf 109964249595932)) (node (node (lf 3422724115) (lf 7822338313941447966760) (lf 3422724115) (lf 3422724115)) (node (lf 59928820162635) (lf 801715505831755784) (lf 59928820162635) (lf 59928820162635)) (lf 2007157) (lf 6198790635077291409424)) (node (node (lf 15369314469) (lf 7822338331533634011208) (lf 15369314469) (lf 15369314469)) (node (lf 974937) (lf 9003074034455920082956) (lf 974937) (lf 974937)) (lf 3375389) (lf 8265096187314162008080))) (node (node (node (lf 10000375941) (lf 136347495153692) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303844) (lf 122605479002132) (lf 129753983303844) (lf 129753983303844)) (node (lf 778271) (lf 1044928579018031146) (lf 778271) (lf 778271)) (lf 3260777)) (node (node (lf 112709673787531) (lf 1008900880973791262) (lf 112709673787531) (lf 112709673787531)) (node (lf 1613893) (lf 14965768248) (lf 1613893) (lf 1613893)) (lf 15638257833) (lf 136352529055774)) (node (node (lf 83573018345606) (lf 954857684640120876) (lf 83573018345606) (lf 83573018345606)) (node (lf 1062962225558880396) (lf 639588116121894924) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2039929) (lf 954842291477118992)) (node (node (lf 31338833174565) (lf 1117004866230616140) (lf 31338833174565) (lf 31338833174565)) (node (lf 2023623) (lf 78070694772750) (lf 2023623) (lf 2023623)) (lf 3162407) (lf 756688302966554648))) (node (node (node (lf 13355835527) (lf 1008900880973791260) (lf 13355835527) (lf 13355835527)) (node (lf 26941189365777) (lf 1044957720103157796) (lf 26941189365777) (lf 26941189365777)) (node (lf 1925351) (lf 129749620293680) (lf 1925351) (lf 1925351)) (lf 3473791)) (node (node (lf 43432789794827) (lf 112158642372638) (lf 43432789794827) (lf 43432789794827)) (node (lf 15503843527) (lf 1071984269629177960) (lf 15503843527) (lf 15503843527)) (lf 16040943819) (lf 13087260718)) (node (node (lf 1269899) (lf 116553870131246) (lf 1269899) (lf 1269899)) (node (lf 8781650092016033906830) (lf 747674507178983436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1007725) (lf 7527028265980833103888)) (node (node (lf 57728186064937) (lf 1004393985495842824) (lf 57728186064937) (lf 57728186064937)) (node (lf 14564368537) (lf 747687701318516772) (lf 14564368537) (lf 14564368537)) (lf 3195187) (lf 8264898033328603856920)))) (node (node (node (node (lf 1204357) (lf 918817891968008216) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 116007872462860) (lf 15771984011) (lf 15771984011)) (node (lf 1827019) (lf 1044925280483246116) (lf 1827019) (lf 1827019)) (lf 3408201)) (node (node (lf 7379454317793767399558) (lf 109959619084316) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11946721428) (lf 122606955462698) (lf 11946721428) (lf 11946721428)) (node (lf 15638241477) (lf 1062957271447273532) (lf 15638241477) (lf 15638241477)) (lf 927848735823216664)) (node (node (lf 44533509398541) (lf 1008898681950552104) (lf 44533509398541) (lf 44533509398541)) (node (lf 1044953874296242312) (lf 747672308961034248) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15973843176) (lf 113262784921678)) (node (node (lf 417827) (lf 1117002666804314166) (lf 417827) (lf 417827)) (node (lf 102762974726248130400632900) (lf 1071933684510490636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195149) (lf 1008885487811084304))) (node (node (node (lf 2483101701) (lf 9150539907251877609496) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350157) (lf 116008006680590) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241820701) (lf 91264834306086) (lf 6241820701) (lf 6241820701)) (lf 3539285)) (node (node (lf 13624500363) (lf 92362600939550) (lf 13624500363) (lf 13624500363)) (node (lf 1466523) (lf 14160461872) (lf 1466523) (lf 1466523)) (lf 16577847527) (lf 116561319460892)) (node (node (lf 46731190509587) (lf 7822347321140702724136) (lf 46731190509587) (lf 46731190509587)) (node (lf 59928820162573) (lf 882780298319200264) (lf 59928820162573) (lf 59928820162573)) (lf 16712114419) (lf 7526956208386795044880)) (node (node (lf 30239724216359) (lf 7822347338732888768584) (lf 30239724216359) (lf 30239724216359)) (node (lf 974871) (lf 747675607495917582) (lf 974871) (lf 974871)) (lf 3359007) (lf 1008885489824694288))) (node (node (node (lf 13221666949) (lf 92362600939548) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 1062972117538930708) (lf 26941189349391) (lf 26941189349391)) (node (lf 12986944728738600517712) (lf 882798990016872490) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195245)) (node (node (lf 112711552835717) (lf 123151745138718) (lf 112711552835717) (lf 112711552835717)) (node (lf 117111747322053) (lf 134155384815672) (lf 117111747322053) (lf 117111747322053)) (lf 15638241449) (lf 927848736896958504)) (node (node (lf 10330573028832560988180) (lf 8265042159511796252716) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 61028331806735) (lf 6272559594774731063308) (lf 61028331806735) (lf 61028331806735)) (lf 66528306077753) (lf 756683904920043536)) (node (node (lf 26940786663433) (lf 9150593980134220103758) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510288981) (lf 747678905225494548) (lf 6510288981) (lf 6510288981)) (lf 3309863) (lf 918817891967811608))) (node (node (node (lf 22541666230281) (lf 109955994992668) (lf 22541666230281) (lf 22541666230281)) (node (lf 1369121227842879528) (lf 1004396186532397094) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1925315) (lf 129749620326448) (lf 1925315) (lf 1925315)) (lf 107212047613968)) (node (node (lf 113809185431687) (lf 113258154016798) (lf 113809185431687) (lf 113809185431687)) (node (lf 44535120453641) (lf 630578717843881992) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 10939777078)) (node (node (lf 10478164980977407000588) (lf 109959619084334) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 53331750412361) (lf 6567806579146423091212) (lf 53331750412361) (lf 53331750412361)) (lf 958525) (lf 9150341744470226436112)) (node (node (lf 128104447402149) (lf 122604673761288) (lf 128104447402149) (lf 128104447402149)) (node (lf 16711885001) (lf 765702099828031524) (lf 16711885001) (lf 16711885001)) (lf 3506487) (lf 774702702415675416)))) (node (node (node (node (lf 1204359) (lf 83571339870232) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 122604942393356) (lf 33538393350187) (lf 33538393350187)) (node (lf 2056403) (lf 765703199339659302) (lf 2056403) (lf 2056403)) (lf 3391821)) (node (node (lf 2885787659) (lf 112158642372636) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 1004410480452206634) (lf 31339772796967) (lf 31339772796967)) (node (lf 15906676901) (lf 130849266335804) (lf 15906676901) (lf 15906676901)) (lf 1008913529116033048)) (node (node (lf 10035389090457605750796) (lf 1008898681950617640) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 13893214411) (lf 765686706665242632) (lf 13893214411) (lf 13893214411)) (lf 1933544) (lf 116561319805012)) (node (node (lf 1466531) (lf 1117004865827602486) (lf 1466531) (lf 1466531)) (node (lf 134705007206549) (lf 1062926485121597452) (lf 134705007206549) (lf 134705007206549)) (lf 3162383) (lf 7822320286348798918672))) (node (node (node (lf 4630618117) (lf 1116976278928293912) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723173) (lf 1062972117136277518) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101305045) (lf 1098969576328626214) (lf 15101305045) (lf 15101305045)) (lf 3539291)) (node (node (lf 42334217707533) (lf 954855485616750622) (lf 42334217707533) (lf 42334217707533)) (node (lf 137450900242586) (lf 14965932080) (lf 137450900242586) (lf 137450900242586)) (lf 15503777959) (lf 10939777052)) (node (node (lf 10268876947) (lf 9150539916047970631720) (lf 10268876947) (lf 10268876947)) (node (lf 100344827939109294114897932) (lf 1071931485487333384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16712114389) (lf 684626316653428752)) (node (node (lf 88859811120682653817520134) (lf 9150593976835685220424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777863) (lf 8707628892800135020558) (lf 1777863) (lf 1777863)) (lf 3490079) (lf 83565970948120))) (node (node (node (lf 2617319431) (lf 954855485616750620) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 1004396186398179364) (lf 61026184060943) (lf 61026184060943)) (node (lf 942181) (lf 1071950177185005610) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 918828891447050372) (lf 112155286749214) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8412634141899923931268) (lf 129756532932668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835670185) (lf 1008900885470511148)) (node (node (lf 10268893321) (lf 7822347323339725979692) (lf 10268893321) (lf 10268893321)) (node (lf 100949364644900102929432590) (lf 6272631652368769122316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905708437736) (lf 918813493921300496)) (node (node (lf 57727112241161) (lf 1008922873220038740) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510288969) (lf 81367887380500) (lf 6510288969) (lf 6510288969)) (lf 3309867) (lf 1116976278524903448))) (node (node (node (lf 79790579942186610048679940) (lf 123151745138716) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1369121227708629008) (lf 91265035632678) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1876069) (lf 1062977062656868400) (lf 1876069) (lf 1876069)) (lf 878294295977984016)) (node (node (lf 113259362508938) (lf 1117015860944044062) (lf 113259362508938) (lf 113259362508938)) (node (lf 57729796874249) (lf 639585917098639368) (lf 57729796874249) (lf 57729796874249)) (lf 15906726061) (lf 954873083104755784)) (node (node (lf 10551960965571011592206) (lf 112158642372654) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535388905489) (lf 765688907835981836) (lf 44535388905489) (lf 44535388905489)) (lf 1040505) (lf 7822194185559232315408)) (node (node (lf 127554691580068) (lf 1062972116733624328) (lf 127554691580068) (lf 127554691580068)) (node (lf 761931) (lf 8560054952304818077732) (lf 761931) (lf 761931)) (lf 3178813) (lf 7822194189957278826520)))) (node (node (node (node (lf 1335435) (lf 900803496814116888) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 1004384090293698574) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956932425629850) (lf 91263492030502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440975)) (node (node (lf 9597722763) (lf 1008922871206674460) (lf 9597722763) (lf 9597722763)) (node (lf 31339772715033) (lf 1044957720505810986) (lf 31339772715033) (lf 31339772715033)) (lf 1892455) (lf 13086474268)) (node (node (lf 9731956877) (lf 7600959370658021179432) (lf 9731956877) (lf 9731956877)) (node (lf 13893197963) (lf 74770817613832) (lf 13893197963) (lf 13893197963)) (lf 16443662515) (lf 136350381621368)) (node (node (lf 88255274378863047984037892) (lf 116556688949302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9003002018649834406036) (lf 1062926485121630220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227925) (lf 9150503874056812068880))) (node (node (node (lf 9463472261) (lf 3624124444) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 1004393986301149204) (lf 130303739125925) (lf 130303739125925)) (node (lf 1826911) (lf 93462246850602) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 81000834017446539126980612) (lf 94561624227870) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 614467) (lf 130856849883184) (lf 614467) (lf 614467)) (lf 13282196222757367775272) (lf 112163272884254)) (node (node (lf 3691192343) (lf 1116985075021316136) (lf 3691192343) (lf 3691192343)) (node (lf 130305886822541) (lf 1062924286098538504) (lf 130305886822541) (lf 130305886822541)) (lf 8523800631) (lf 79167924437008)) (node (node (lf 1035920284480454790) (lf 9150539935839179931724) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 2023635) (lf 1062927584633159694) (lf 2023635) (lf 2023635)) (lf 3227941) (lf 954846689523630104))) (node (node (node (lf 11208302727) (lf 94561087356956) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 116009483075620) (lf 61026049777679) (lf 61026049777679)) (node (lf 1892581) (lf 97860561813552) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 43431850270731) (lf 954873077803057182) (lf 43431850270731) (lf 43431850270731)) (node (lf 5302198343) (lf 134155384815676) (lf 5302198343) (lf 5302198343)) (lf 16040960235) (lf 13086670894)) (node (node (lf 972861642219094152) (lf 954857687458938924) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1071978770998051014) (lf 8560027917512914272268) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 136905574121688) (lf 79173293162512)) (node (node (lf 31338833158153) (lf 1004379691844468744) (lf 31338833158153) (lf 31338833158153)) (node (lf 8120901657) (lf 1044916484390223892) (lf 8120901657) (lf 8120901657)) (lf 3244337) (lf 756688303906160664))) (node (node (node (lf 110511187370119) (lf 112155286749212) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920813158002606098) (lf 1044957720237375526) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047258149) (lf 5369200696) (lf 7047258149) (lf 7047258149)) (lf 1116999919636250640)) (node (node (lf 9346855575561) (lf 7527046293573482151976) (lf 9346855575561) (lf 9346855575561)) (node (lf 128106595147913) (lf 666607517010395144) (lf 128106595147913) (lf 128106595147913)) (lf 1067481769849749676) (lf 927853686511222860)) (node (node (lf 1253521) (lf 113258154016814) (lf 1253521) (lf 1253521)) (node (lf 1728595) (lf 9002776796880513089548) (lf 1728595) (lf 1728595)) (lf 3187075) (lf 900799095143514128)) (node (node (lf 1400875) (lf 950349690724188172) (lf 1400875) (lf 1400875)) (node (lf 614427) (lf 90165322580004) (lf 614427) (lf 614427)) (lf 3309885) (lf 83566507966488))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278525034520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 116007872364556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1810635) (lf 1044925280483213348) (lf 1810635) (lf 1810635)) (lf 3227973)) (node (node (lf 7379382255801213173892) (lf 954873077803057180) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16443138213) (lf 122606955397162) (lf 16443138213) (lf 16443138213)) (node (lf 6778560549) (lf 1099008059235991608) (lf 6778560549) (lf 6778560549)) (lf 878294296514854936)) (node (node (lf 44533509398543) (lf 900812289283047464) (lf 44533509398543) (lf 44533509398543)) (node (lf 972888033719779464) (lf 738665111048454152) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040911055) (lf 954876383787122766)) (node (node (lf 303139) (lf 123153758814254) (lf 303139) (lf 303139)) (node (lf 1728659) (lf 76971183046668) (lf 1728659) (lf 1728659)) (lf 3211529) (lf 900799095143579664))) (node (node (node (lf 1089541) (lf 9150512885654113337368) (lf 1089541) (lf 1089541)) (node (lf 33538393350181) (lf 122605076348942) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510321693) (lf 1044926379994841126) (lf 6510321693) (lf 6510321693)) (lf 3391829)) (node (node (lf 11476787339) (lf 136347898544156) (lf 11476787339) (lf 11476787339)) (node (lf 1405189058262908968) (lf 1098994318964588586) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 16577798375) (lf 112163272884252)) (node (node (lf 10403094675) (lf 8265060171711282511912) (lf 10403094675) (lf 10403094675)) (node (lf 59928820162629) (lf 74770817679368) (lf 59928820162629) (lf 59928820162629)) (lf 8121131093) (lf 684626311284719632)) (node (node (lf 11611185285) (lf 8265060189303468556360) (lf 11611185285) (lf 11611185285)) (node (lf 729111) (lf 666610814203101198) (lf 729111) (lf 729111)) (lf 3391773) (lf 9150539902853831098384))) (node (node (node (lf 11074117765) (lf 8455962652) (lf 11074117765) (lf 11074117765)) (node (lf 129753983303820) (lf 122605479067668) (lf 129753983303820) (lf 129753983303820)) (node (lf 1843423) (lf 1062942977795948586) (lf 1843423) (lf 1843423)) (lf 3309929)) (node (node (lf 112711552835723) (lf 1116987273641295902) (lf 112711552835723) (lf 112711552835723)) (node (lf 46734412161093) (lf 127558314950712) (lf 46734412161093) (lf 46734412161093)) (lf 136904835915945) (lf 10939777054)) (node (node (lf 1253401) (lf 1008900880973873196) (lf 1253401) (lf 1253401)) (node (lf 1062970472097464460) (lf 639588116927201292) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 66528440295481) (lf 1008885487810871312)) (node (node (lf 22542605918217) (lf 8265096221399022469198) (lf 22542605918217) (lf 22542605918217)) (node (lf 2023575) (lf 1044913185855340558) (lf 2023575) (lf 2023575)) (lf 3211559) (lf 774702701744472088))) (node (node (node (lf 11208417415) (lf 1116987273641295900) (lf 11208417415) (lf 11208417415)) (node (lf 26941189333009) (lf 1062972118612672548) (lf 26941189333009) (lf 26941189333009)) (node (lf 1990887) (lf 107756703416368) (lf 1990887) (lf 1990887)) (lf 3506559)) (node (node (lf 43432789794823) (lf 954876376337989662) (lf 43432789794823) (lf 43432789794823)) (node (lf 13893165191) (lf 1099008066416705644) (lf 13893165191) (lf 13893165191)) (lf 16040943787) (lf 113262784528438)) (node (node (lf 15944730714125) (lf 123151745204270) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535523156041) (lf 747674507715854348) (lf 44535523156041) (lf 44535523156041)) (lf 1007677) (lf 7600815242275805528080)) (node (node (lf 57727649128457) (lf 950352988990685192) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101272265) (lf 747687701855387684) (lf 15101272265) (lf 15101272265)) (lf 3227955) (lf 9150341748868272947224)))) (node (node (node (node (lf 1335429) (lf 954846689523843096) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 122604942229516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 2056415) (lf 1062939679261163556) (lf 2056415) (lf 2056415)) (lf 3424585)) (node (node (lf 7379454317793767399556) (lf 954875276826345500) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16376021156) (lf 116009885728810) (lf 16376021156) (lf 16376021156)) (node (lf 15638241445) (lf 1071964470836232252) (lf 15638241445) (lf 15638241445)) (lf 954852741401444376)) (node (node (lf 44533509398537) (lf 1116985074618056744) (lf 44533509398537) (lf 44533509398537)) (node (lf 1663051) (lf 7231871349203642138632) (lf 1663051) (lf 1663051)) (lf 15973843176) (lf 1008922875703066708)) (node (node (lf 1351843) (lf 109959619084342) (lf 1351843) (lf 1351843)) (node (lf 102762089264516544363790356) (lf 1098955282677366796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3244301) (lf 1116971880478588944))) (node (node (node (lf 4630585349) (lf 954846692342661144) (lf 4630585349) (lf 4630585349)) (node (lf 59927477755949) (lf 122605076447246) (lf 59927477755949) (lf 59927477755949)) (node (lf 761933) (lf 1044926379994873894) (lf 761933) (lf 761933)) (lf 3359063)) (node (node (lf 1155085) (lf 900812289282998302) (lf 1155085) (lf 1155085)) (node (lf 2056371) (lf 14965768240) (lf 2056371) (lf 2056371)) (lf 16040911047) (lf 123156241842204)) (node (node (lf 46731190542357) (lf 8265069178910537269288) (lf 46731190542357) (lf 46731190542357)) (node (lf 59928551661581) (lf 74772159889416) (lf 59928551661581) (lf 59928551661581)) (lf 16443662549) (lf 7822104113566684741648)) (node (node (lf 88858040197222780681601030) (lf 8265096218100487585864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103367511432038938879508502) (lf 765690005200125966) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3408159) (lf 1116971880881782800))) (node (node (node (lf 13221798021) (lf 900812289282998300) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060971) (lf 1099000914557960212) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709958095064) (lf 93463857561642) (lf 123709958095064) (lf 123709958095064)) (lf 3244397)) (node (node (lf 774698310208405636) (lf 136347495284766) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 125908377247941) (lf 116011630624828) (lf 125908377247941) (lf 125908377247941)) (lf 16712016073) (lf 1008898686447255592)) (node (node (lf 10330573028832560988168) (lf 900814491930394668) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 100949364644900102929465414) (lf 666609713886167052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121032761) (lf 774698303697960976)) (node (node (lf 57727649128487) (lf 1008919574685155406) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973385289) (lf 747678906030800916) (lf 5973385289) (lf 5973385289)) (lf 3162411) (lf 927825091356770328))) (node (node (node (lf 40133852274697) (lf 112155286683676) (lf 40133852274697) (lf 40133852274697)) (node (lf 11215841098488869093392) (lf 91265035534374) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1925283) (lf 130849266171952) (lf 1925283) (lf 1925283)) (lf 107212047630352)) (node (node (lf 79174434898054) (lf 1008922871206674462) (lf 79174434898054) (lf 79174434898054)) (node (lf 57729796874309) (lf 630578718380752904) (lf 57729796874309) (lf 57729796874309)) (lf 7315497005) (lf 13087260726)) (node (node (lf 10478164998020038606868) (lf 954875276826345518) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 44535523123217) (lf 765688906225369100) (lf 44535523123217) (lf 44535523123217)) (lf 892989) (lf 756683910691487760)) (node (node (lf 128104447402121) (lf 116007604027400) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564270233) (lf 765702100364902436) (lf 14564270233) (lf 14564270233)) (lf 3178809) (lf 7379472332187444281368)))) (node (node (node (node (lf 1335431) (lf 7822320290746845429784) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 1044957718492545036) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728667) (lf 765703200144965670) (lf 1728667) (lf 1728667)) (lf 3457357)) (node (node (lf 5033271307) (lf 1008919572671741980) (lf 5033271307) (lf 5033271307)) (node (lf 11437512781245968695318) (lf 116009885892650) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16443547845) (lf 134148203872316) (lf 16443547845) (lf 16443547845)) (lf 1116999920173121560)) (node (node (lf 10035389090457605750792) (lf 1116985074618122280) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 15772262603) (lf 765686707470549000) (lf 15772262603) (lf 15772262603)) (lf 1990771) (lf 1117015863829921888)) (node (node (lf 1351717) (lf 112158642372662) (lf 1351717) (lf 1351717)) (node (lf 134704470204565) (lf 882782497342455820) (lf 134704470204565) (lf 134704470204565)) (lf 3293455) (lf 9150485859658302554128))) (node (node (node (lf 2483200005) (lf 92361661333532) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 1071979316391034894) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101305037) (lf 882796791798988838) (lf 15101305037) (lf 15101305037)) (lf 3318163)) (node (node (lf 42334217805837) (lf 1008898681950502942) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009373) (lf 127558314950704) (lf 4094009373) (lf 4094009373)) (lf 1908841) (lf 13087260700)) (node (node (lf 14295441557) (lf 954855488435683368) (lf 14295441557) (lf 14295441557)) (node (lf 130305886871749) (lf 1098953083654209544) (lf 130305886871749) (lf 130305886871749)) (lf 1117027414004498644) (lf 79166850695184)) (node (node (lf 92370185240710) (lf 1117002667207360584) (lf 92370185240710) (lf 92370185240710)) (node (lf 2023641) (lf 78069084061710) (lf 2023641) (lf 2023641)) (lf 3522847) (lf 83566507819032))) (node (node (node (lf 2617368583) (lf 1008898681950502940) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 116009482977316) (lf 25841409253391) (lf 25841409253391)) (node (lf 876647) (lf 1098971775351881770) (lf 876647) (lf 876647)) (lf 3228021)) (node (node (lf 918828891648401540) (lf 123151745204254) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8412670170696942895236) (lf 129757338239036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150634525732254580904) (lf 1008913530458210348)) (node (node (lf 10268876937) (lf 927836089694666796) (lf 10268876937) (lf 10268876937)) (node (lf 100949364644899552838074382) (lf 738667307924226060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905708437720) (lf 954842291477135376)) (node (node (lf 31339370061861) (lf 1117009264277127252) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510288921) (lf 1044916484390125588) (lf 6510288921) (lf 6510288921)) (lf 3457327) (lf 83571339673624))) (node (node (node (lf 79791760605864921497911300) (lf 136347495284764) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 116009617293350) (lf 1466419) (lf 1466419)) (node (lf 7315726437) (lf 1099008059235991600) (lf 7315726437) (lf 7315726437)) (lf 900827137522073616)) (node (node (lf 113259362508934) (lf 123153758814238) (lf 113259362508934) (lf 113259362508934)) (node (lf 99135754527527676485877768) (lf 639585917903945736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906676941) (lf 954873085252239432)) (node (node (lf 1288081172555055126) (lf 954876376337989678) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 53331750395921) (lf 8560054939110678544396) (lf 53331750395921) (lf 53331750395921)) (lf 1040481) (lf 8264916043329066860560)) (node (node (lf 1044928033423917192) (lf 1071979315988381704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 761883) (lf 8707628904894762926116) (lf 761883) (lf 761883)) (lf 3195197) (lf 8264916047727113371672)))) (node (node (node (node (lf 1597579) (lf 7822338305145354944536) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 1004392886386851854) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810525) (lf 1044926379994775590) (lf 1810525) (lf 1810525)) (lf 3457359)) (node (node (lf 10403029131) (lf 1117009263874179100) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136297) (lf 1062965521945559082) (lf 66524279136297) (lf 66524279136297)) (lf 7449944167) (lf 92369915805724)) (node (node (lf 9731956873) (lf 7822320299542938452008) (lf 9731956873) (lf 9731956873)) (node (lf 8634004080183119200394) (lf 882780298319101960) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846348531) (lf 136352529105016)) (node (node (lf 10773348921001831055364) (lf 1117015860944044086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9002984002601856041108) (lf 1071933684510588940) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375385) (lf 918813497277120528))) (node (node (node (lf 10000343173) (lf 113254932398108) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 950352989795991572) (lf 130303739125901) (lf 130303739125901)) (node (lf 794719) (lf 93462515286058) (lf 794719) (lf 794719)) (lf 3178857)) (node (node (lf 81000834017453136398098442) (lf 900814488306286622) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1614019) (lf 134154579509296) (lf 1614019) (lf 1614019)) (lf 13282196222757233557544) (lf 113262784528414)) (node (node (lf 3691241495) (lf 94561624244268) (lf 3691241495) (lf 3691241495)) (node (lf 130306960629901) (lf 1071931485487497224) (lf 130306960629901) (lf 130306960629901)) (lf 16712130803) (lf 79168461307920)) (node (node (lf 126455045701766) (lf 954875279644983372) (lf 126455045701766) (lf 126455045701766)) (node (lf 1827015) (lf 801718803024461838) (lf 1827015) (lf 1827015)) (lf 3260709) (lf 1008889885857382424))) (node (node (node (lf 13355786375) (lf 94561624227868) (lf 13355786375) (lf 13355786375)) (node (lf 11142049619144025096206) (lf 122606552842276) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1925349) (lf 1062947375842476080) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 25840603766799) (lf 1117002666804314142) (lf 25840603766799) (lf 25840603766799)) (node (lf 13893181639) (lf 1062972120760156228) (lf 13893181639) (lf 13893181639)) (lf 16846266603) (lf 109964249595950)) (node (node (lf 2080612379) (lf 9150593961442522431532) (lf 2080612379) (lf 2080612379)) (node (lf 999912930287337614) (lf 8707601870102859120652) (lf 999912930287337614) (lf 999912930287337614)) (lf 1040507) (lf 6346436645261274316816)) (node (node (lf 57728185999397) (lf 639585919447449608) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101272277) (lf 1062930883168141332) (lf 15101272277) (lf 15101272277)) (lf 3260721) (lf 7379454317788934766616))) (node (node (node (lf 92919001391241) (lf 123151745204252) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378164161560985618) (lf 1062972118746890278) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 7315693637) (lf 127550328635448) (lf 7315693637) (lf 7315693637)) (lf 89619862372368)) (node (node (lf 26939175854093) (lf 7822194198753371848744) (lf 26939175854093) (lf 26939175854093)) (node (lf 128107668906181) (lf 6272631650169745866760) (lf 128107668906181) (lf 128107668906181)) (lf 1957999) (lf 954875282128011340)) (node (node (lf 15100747921) (lf 1008922871206674478) (lf 15100747921) (lf 15100747921)) (node (lf 696403) (lf 801717702841729036) (lf 696403) (lf 696403)) (lf 3219847) (lf 954842291477266448)) (node (node (lf 10994466657705893576714) (lf 1004392886252634124) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1007643) (lf 1044925280483147812) (lf 1007643) (lf 1007643)) (lf 3350935) (lf 900803493190025240))))))
set_option maxRecDepth 524288 in
private def p19399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33e6223844e99ef15dc4804cf585be0c2a674c12f03021f62670c2f90c1b189c330860c99b315dc4824cd187220534663c6270cc2168231ec6290cb616a40b745b58c7a16d22d3c6610b4d32b60b78b418b5a198c2d24b3f8a6a2cf61f1855696770f5c226419d8076067258cc439059a0e6a25ac0a1198d12ce25a84b3079106f60c884b50379179624484fc8ba7028406745d18ba2197c2ed827085f7123417d84d684ff09fc2dd45cf8956174a16cc49109f908065948133160e2c840eb818705562c6410982d90b7219742e785e5167e093c26d82008bcb2ca40998b0716422c6410981d705b216ec32f86410b7219742e785e508a6115c26c8b3d165204cc5838b2103ae142c06b8b3a8bcb2c840998b071632084c0ca8187040a080404c85e51959035e2a784b881a7034c00580d68f9f0fc40ae43498962139c1a481be8b8f136c12d809904050b660998b07030e0b622e2c05704ae061c2e281b308a2115c0cd87cf15f917160c385c50b8e197432f85b90ba2066c2298afc85b3066c2f3819909022d0416c8b3c967303bc03083c88bf7194c2fd4afd8132095c1014af9886a0e723e7ccd30b71182631b86088ee333ac2dc464386720cfc20e42e385c60092165c2bb07160b2a2c0c24d013216022f7c5bb04fe09b216cc49102662c1c013803b006e00cc59c8afd15e60afc1cb82d88bcf061c242819a8b03061c10981fe8afb13d423941bd80d206f22aec04d0f9d04ce2f3857d0bde115c229813303da2cec5948cf503822c8413685dd0b02153c32184b88aab15541db855c8bf3196432145ef8bce04cc59087711632062c67a81c119c608022f3c57d0ee22c64590818f049e093459f85e595f212c42e9c063037d05960b28163004915fe0c58cd88afb1dc46568b111632062c67a813303822ca42be85d3164a0a540d885c70afe17442f2827b08b608022e9cb2f050e2d042fc813303f2142c59f8b210ee232b40998cf503822c64588857d09b633840c585c50b9e06cc00182028b1b197c2c6457d8bce04cc58884570ee232b458c818b19ea0704590857d0406000c67481ae8afb2ca42f3813316221dc46568b19031607042e785d10afa15fc2f785c7054e06bc00185d3164a0a1c2a58b408bcf2ca4588829519f9174e3b88cad16222c640c58cf50266070422b8459040617442e9857f0b022ca42e385e7052a33440d7493f8ba61724662477199ee33d4590818f127e2c4467c80130142029c579812315f203fc3b88255167e12c40df4cf9927e2c4409981ed19ee063c67c493f965224fc14a82ab164924fe67b8cf5164224fc05080a715e6048c57c80ff04a21dc249fccf719ea2c840c7820f09ce2cfc129893e99fb2c941438cdc99f703fc1354cf9841e1384287c4e70a1d33de597823d0ade2cf213dc189052a09ea67ac2111642063c597822d042a08bc5798b19167a0284679c4e1041d33c632c864e99df339c1394ce5857e0b6619e82d8866f0cec19b841c82672c840c78133042233940d4804715e608b45974ce582662c8424a8b3d045e2cba2f1c65d0bc5337666e8b2e82672cbc0998cdd8ada2d0266dc2bf05b117e62b88b3c8beb09fc326459d89c213f2099c133165d115603181ba84ff197c2ed413399ca337411d8af3031e0a2c1438afd16522c940b48031031a049415c85f50bee17e42be857f0b02178c320859d19b609fc099829508aa116414e82a1162212e40dc84ab167533766728499031e06a41458287008e2bf45948b2515e605a40c682b90bea15f466e85e316220a5466d4ce58932063c58c818b19de33940d4828b008e2bf45978cd915e533966778b1903162c840c78cf1167a1364123804719ca173c2e9828b050e15f42c08afd16522c942ec864b0bce04941388cdb04fe09b407d829508aa079458884f116760c8425580d1002606f2678c24115e62cbc6778b1903160a2c66c8afc99df2c645908cad049a33bc0318af899df2c64590818f195a093c0dd84b1167d33b60f6851499d719742e245c98b021722257c2c100ca0d6c25782e899cb08446728b2099d309b4673c5c50cba1762672cce504022bcc26c82411679339604a821703fd338e2e78ce18afa17641364cdf8cbe174266ec009001606ec232820e99b7049413c4cd982d2025411082b903fe334c2fa4cd7857e013c24d82d499ab0afc027849b05ad334e32e85ce8c7f17142be863f09713346002827c8693004c10743458692101c1a245938c6e164a667c58f199b19643034ccb831e013c24d81a89993193c2dec6590b79331e273820e998b062c02b82570365330e2cc8cc18cc616b207bc3af0b62196c31840f581ea004c07b4cbf896232f626e8508995b2c44590824b16310bfe2238cac85f70bfc17d83c899772acc55883c88a3f0f2420e851f0a8532e615a8cb78ac61584239430d85c20b8c0df4309861a0ed418447cf857e0e5c24b82d889cb037c3e744e389ca138c20e4cb587de05723e7c7c901c61f3a25fc6610c4d12f625f8451097932ce0b68cb18c52196c2d44caf86220cc21b2c31d06c932ae1f384471956101c2274cad862a0d7a655c2df088e0d7a654c447194f10dc2274ca5862a0d02651cb091636074c5914ca18b5a198c2cf4c9f8b6a18f433346218c0a197c3104c9d827e05da051c09f0146107264dc1870339) (ReplayFast.packedGroup 6 0x57c097842d07221894660860e90c73274430c6350b5e15b46a1485f8016021a316c13b02be0f4c097842d16760e44312862d198216ac67f817490bb038469148398276057c65988fd194203f469247b3808e033a3bcc77305421de239dcd8303061ecc43188390e762174433857510d1217642f83d306fe0fa409d88690abe217429e84451aea16c42da83af0cce0b6c2b984ff0a0621841ae8d89880e33e26c3c4d30a29328e1518ca28bd317a42cf4d858086336a6c1c8650aee21a26c0cd7f12c215d44af4d7f8af615dc4b14d7d8aee1fea6bdc421089935e66608639069135de252848b08e535d606f817a9ae712446b8c4dd08e535be26a855a9adb03840894d6b81c205d26b4c13d027622f26b3cd670fea0f5c4ac4d6787a60f343fb460b8c16170a6b2c3eb1951358e0af8c9c8c2f057c0bb4335871a185c19a4caf885232bc30b838c8b4b169466086191a9335240ba4d61892e0b426afc4d30615357604e80ce9ab70b7c1ae4d5982be05ba6abc07b02861f3a6aac41b068d354e24b82d6869f0b741a74d5187e213442ad4d4f85ae124c1a34d4d80c606fa6a5ccf70899126e24d8cda9a930eac1a8416d8b4e05b2670c2c7085233841c74d4780920b526a2c5a306b1350e25f83909a8313442aa42f785ba038417b835896772cec1c842f78c020bda69fc0070bc134f602c80869a7714d42ab4d398c3e16ca69bc34100920b5a69ac045019d34ce2398637863614141ae461d807e021a306c4670a6d0be617c860d07190d662d8861d0c6d0c7e2718359063d34c618c83428ab312442ac4d2f862e1072692cd250c4934b61f48cf89a570ed467c4cb3886604bc65988fc9a5304ec0af81749a4f18e4692ccc102e9348e5a081748c2f185c3154d2180d6052a68fc31506b909fe13f82749a3b0ff41a84d098b7a326a32dc431025e0534163865a99430f7409788fd1677331c0a54b258142035257ec43507be33e21a7c311069d19862138b248cbf0f142ad465d8a6a155232dccc7071d19661f48ca88cab1234168465385be0c1231dc29d0c75193602f83c88c930b3c1cc463788822cea31ac445194118ce29e8900869310fc684419d890e067213ec18915f909e60c9834882f311140bc41af831206ba0c6c18d04f9080e0c68278836706240d941b1831206c20c5c18b040507fe0c581fe840b062c10242078316081a164c2bb0591066e0c3819a86a311041a8439186fe0e421c6c37f071905d6222817482f711140bd4573888615ca1abc44106ad0d562208354869f11041a7435388820d4a0cfc187033d06660c381988b1319642c445f18cb217c2302c65f0c0917de32f85f68b77197c2dd46318cbe193230bc6550c2d166e32a859a875f196c1d746118cc2184230ac6610c2917fe2ff86488c1717fc30543138c6e0c4a311c6370c45165e31b85968b1718dc2c545f38ca617ca2cac65d0b29100631a84008c2318cc20043af8c620eba189c611062506d60c481b482ef11140bb4b2587ae113621f844c8b9f06442e745c78316171a22ac19108a912d60c984b4861b0644186436588920d92168c2bf05a10b5e15f82d68a470e142914129870e04a20d4c18f035106fe0c881be837706440dd41b9832206e20dbc191036d0e861c083a087370e041cd439f87020e7a18fc2c3063d0b4e15f82d285ab0afc16a435f88920d7a174c2c105d1083e0c9820e86c311241b0435d88920d721b1c44906c52c1e0998b06840308045924d1b87ce32a259dc17507fa0d4231dc13d07ae10fc0a7863b1675346618a83469a2f2bc45b481d51735345614e813d19a12afe1c58abe99e313c4303ccf10c0d23f61ee843311f9344e18a84370681183e222813b02ed180632d860e8b5718042d54d11858e0be21c7c37f071d343e05981709a1710b40978cd097af2f5c5c4816918d533ce16e82f699b318642cc458387e2155a14cc5b10bd60a62003c0070c6e160a653c48908e5328e036814e993b111464e466381662d9230cc6630c312c660c98cf2874b0e9c1d2829895f302cc1b58114878f0e0458c43b987720f1c2ab45538a8213042a9414d87a60532482cc31065a2da2481cc1f03d2328a480c1ad0531175e32a85d691fb0dfc09788fc91ff0dfc47ec527072123ee1bf82c7071917a633185e88c5f198c31783ae889f111c1f3844e8ccb199430fc6550c3d16b62d689030aea2412454c06f029d0536097814c90930a843ecc42d025e1d7e2938cd08c4f0e1420e45ad920a110c31388491a161f6466c8901088e0fa40c185570ebe22a41de815f11f632742d686630b4a23fc219816d0166329c47e48ff825604bc57c88fe9a1b01bc0a54d0b920a15dc0c089009a130f541bc844c9a0f0e0457c45b78c0216da2f5c65b0bd518ee31d85a38cb6168a682c5410a7e11ca32bc6590cad33de67b85ac9a07096c637439d870210e41ce4d0187020e721ccc381073116862d385a09943057c09d8cad02ed023e650814c811b0234004808e99fb14b429984728c4f189c4824cf78cc618e2668c3d306fe3342313c627109133a61f684cf0ab5189e4548cfd11fe14943134629899e1452313c44319ee057c216837f030633a40c0875f0fb20f4c09d83910c4e18a4330865b0b5e16842d48175029633fe07e816c99fb33f421a8cf699fb33dc22383e3089d)) (q (ReplayFast.packedGroup 6 0xd1c1b4892a864b24f42bb893883ff13ec6d740db81b607fc50d856d141d07fe208840f01cf0a1c15a40db8482036c0738411081e0ad2073cabb155e0a1c2b88ac081cb18e40ff40db81b6039407381a10aee1124498876f0196047449583691461039e07280db0482068421e8447127622dc3b580cb023a249c42b8a3513b628c4192832b02be245464e85af0abe1842072c0db01ce03921e3c55b0aae130467e41ff879a35ea073c1a108921044207844708060ecc0ff893b12620dc415a8285050e2464680813f01ce24da0ffc1a10822103c1e08447076615dc15a82870aea155c49c40e7879a35ec67b817a81cb06840ff40db81b60684073812101ca069e0d381ff888e04c20d3c449088e0384096893082bb112445580e1121104c645d8577116d04b62bb892e81cf036c04c824d0422039c07d826b0bb2334c0ff40e781b60264126824103420844072810313ea1364671818a81cb09343b040dd8ede15dc3b540db8482369c6d580db15222a841e183b31b52057206dcdab028e06840d384490242055c5468dad018e036c6d88a2481b7112407380db0e9a03943b340db8892036c06e88b281cf0844073808900ba29b41288a990422111c3b7876b04d617742f885790551039e520844907660f1c54c874d0ce61d9c39c86710ed203a4073812d026234fc1354a99820e2a626d6c1211426289454c81071b5d36ae6d58dad148136c602c80f09b5f1124223876b0ece0da43b24dad8422111c0c280fb0242032c08e89e915322894029802b04ea17742c4807705d60bc466b8a949b572a441208aa11b530a2c2b88aa89b4f2a1c11d8a089b4b12c422a4da3806606626d0c449014e018c07c4d9d9b3a2b1c55581db14b5367e1f8855a9b3b367455b81df14b136760eb81e514c902ee01a82c9199e02ea6ccc02d193501a6034806306bd332666484f0812b02546cc4d9b8066326a6ccc4db049e365e13785a90315365602b84a119cf09441378ce70365364e228845709e1364616e836d06a1284e01e811b1425054e02d81531abd363e28382e506b90b3e21c831509ee0b3c1a04d8d8602123402182d69adb0dac6b64335879e0cd22acc4890ab1362e5c18bfb046e31b26c2c043091a0c0416a4d838476011c06a4d7f82420d0a6b4c00f003a033a6b3cc0304662e3a5facbf518a230341098c6a97eb359c10a822717e9359e5ff821b18892d765ae8c0d173608a46354b5d9ace2e241138b5c9acf08cc1168bfe9abf00fc0454d598016006c09c4d4d8012005409c4d438392073c5fd4d25803e004406a4d2382ae0212684c495035133fe2a78b9299bf153c6254863879a218a08cc0b3023133460518d3482e712c46a6416b82d60fdc0b94cb386a60fd61fa844c96ab134c67a43f987f20eba577c049142702740684963814203424afc2b702e1256e1f08cf492ab16cc30f85b1088a038416e83af07f20d420b6c5af016610c40b64953896606fa4a8c0b306ea044a18ec31d0049252e1f083c6928b083c27384e10a21250602280490735231e04e80f2918712ec460c5ff0b8522fe269851281db0b9c076835e917b15dc41a460b8c160b22430c5751149191e2c58646909309d42408d090bb91fee01e80d08ff30f9c6af408f825e0f4c0af808e8feb0f441ec88168fe715d43e147ef827a04ec41e45ed82be183a2dac5b50bd90cd621482c70669023e09f808f1939163e2de858e843b1fbc3f9821d187e08cc5b547f3842608a41138b70843b086c10e8b828fdf1fbc5fd8b5704422fb23f7c7ef16aa08b45f847f1842608ac1138c52843f086c10f8c6c8fdf085c10a8b588fdb31c45c7822118911f1e09d808f0c1d1de60268cda895312a425383c88eeb0f341e983cf10311cee163838e8ccf08fc58c465b8aea20ba2d4ccdf0bb50f2e39d85a90cb625143fa866707960f6c1ee8ca91296256c3b9c4cf19d21d7e2aa83c50a660c2c3a7cd850609199e461813b0306199c4ad857512b9199e3ba83e90cce32a4069466787d232a44a880b3088a25742af853d1ac616c42da86670ae613fc4a0850312aa33e4203835d05b60b7c1d7894b06ea284a32dc9590aee25722d4c73b0b52196c3e387ed0e9e1fe42ba87fa8e9f04fc0af8445085a0dfc1f48ca90fe21fec2af8d630a7a16bc2d885b50c22199c18783110ae61fcc27f835d05b60b7c1d783cf0fdd196e2d481830e76196c22183d3025e10b41bf875f07d2212429283910c4a1dcc45e874f027a14f468a8b3b0c5e16b4035806f05b6357c45f4773825e10b41e983910c4a33043168d630ee51d7e097842d0ef21d7c4634779825e10b409d88610c5a1de46684861825e10b44af484987d232a40698839117a1d3c46080b30aaa134426785ad011a0a740368aee9073057c1e9812f085a2184307465b9072258c32d8525119218b43bd4839825e10b441c875f8ebe22f241cc84910721dca424c13b1091196e1e983e90aaa32a426884cf12a623244a485ad129e04ec14e865a92bf15b431a486399ee35ea2d4c73b0b52218c2bb87f691fb0fb4267830490c7359c2bb894710c623122d4c7fb0e7616a4097842d1afe251c4af875f827a0a843af4863825e10b40af88628b531cec6b385a890cf12ac0df45a99ad223244a4812f085a219c292856d0aaa356426885a90b5a168c14e814c90cf) (ReplayFast.packedGroup 6 0x91a06bc1c1155e2b140e581e314f6036c4f840c38422111c06180d7025a069c101815d093e11d413f8aaf158a09d42ef85dd051617c452585c50a8a14d42bb82a9025e24ca23ac44908e9177e1e083b30bbd11d641b884b01d2214a101c0c301ae04b40d38203023e09fc06180d7025a069c1088aaf13e209d42ee85ef0be211d22f7c0d70b8911d656283c1076615142ab82a905160524525427f81ae11d409680d707820ecc13f828b0bbf155c2e2c4470b8a15dc2cac575127109fe061816904fe15b4527427f818605a409682870822103c2b78a4d047a0ad2101c44701b9069e22480fb034e03d40aeca2f02ba0a2c2ef8a1c82bb28bc2b68a38825b030c05782110892090c09680f5014e03e445580fb0556057413a805101f617742ed85bd0b1217dc6d18a5f13c60ae4014807500ee05a40a38a3b1a9a0a3c531839705e229820aec05101f6296455789eb0066368c2df85c10bf6162c15c807500ee05a40a38a451a9a0a3c55a839705e22aca096c0c3015e090c12484e101ae08442248203093e04b413f832b087a14240ae849d1b46170c2dd85ff0bb61d9c55b847d0aea12e213fca69157a368c07f827e825b0844101849f088e04b42bb890c825b112422385030259127e22488bb126203a44884203943e289c6d185bb0bb6127c13a40d7818602bc10881a10492090c10185ef0b2a368c2e185bb0bfe176c3388a371456289c06b8a33093e09ac12988b303de288224fc10d1461035e23e849f01ad22ce51389e1021209d2338c5951b4616ec2ed86710ecf03fc13a46718b2a368c2e0858b0b7233ac01980af088e2af412e8a710bce27ac07e805300ea051c09181848b2b29645348a1f04aa16522f7cda1014e22ac0f9459594d229640498cfb01fe17742ec85db0b9216242ca858d04ba29442f389e30052014c03b80bd01d60d9c53145e783de144a2efc16908e91716223893b0af624f22b8cc9f0ae511d6223845390b615dc42b43c38ada2b021dfc56f1575080e28583c283ff015433840db80ba12c40dd40c38186036c1088449077e114c0ff802d0332170c2dd85ff0bb6080c23a8249143213842858a1708fa142424e8571142911d606d80c3077e114c0ff8211005a06642dd85db0406112411f847501f6040c07a88c2836b01540da457185ea12ea23ac211077e07fc061802d04fe0662101c245048615c4224891b08e907fe22983bf0186036c2248203048a090c0ff8475013a177c07c89e900c6092c4f24475889211d465f8581144a092c5104581849a09445364475954a093451b41ff842211d455289f7024208442ef8a370b8a2a040ff8ae508fa066c2c085b883ff07bc570810703fd177e224876688eb11242858475153a27cc2ef87671465177e13685d90b03334c2c0447588fa17bc0cd420388a60efc0618211040608fc50c89dd0a16285c23e819b0b7233ac23a85df087a28022efc449094206cc028805713f2029c07c4475889232fc500825113f2029c2ef420388a60efc06180db0422092405084750b7216ec67585e30bb615c42f3820313ee22ac51b82511502112413a80df01c622cc0f7850c84070284224843d0406279412889e11237047407a420389ce1124284849d087a22ac10189098ade29fa101c251055628a448481b5000a080a484c295145522ae22485de8bcf112456c89f1087a29ec1288a2f0bbf016407c4571842209b223ac187033a06640cd85e7006e11f424085de88a7030c1df857108ea08fc2298211089222ac12a88c301ea03ec13a48c3946a15bc51748ab8422114c136447581860efc2b8821108a611d4136477988fa127c461819a88eb1124127825304aa29b45128063013a03e2229c187042217742ec85bd19a606740cc819b000200b401b847508a611f424284810bbe08fc3bc824f03151de654a8a4115520cf41cb87788bbf177c5714571877e030c10889090ae206642dd85db115515c62428a1b08fa285c2438a11005a00dc4ee857113f522ae22488aa921311240cd85bb0bb622ae136827504aa03ec07a89f884bb015c12e86708abb29b42e38a20877f030c06d8211089228242ae8245150e0efc2dc85c319d6334c2ff88ab157a171c513809d01f2018c0288a7104b219c2455c4490a16137465f8509156e29c424e847d09762ad42e282f5144e27ac3b3c11b01e91576504823f157615bc55743c3887a07d21dfc187077e0f041e183b3033a06642f38cbb006e2b0419e855d1489177e4fa8a4d15ce2b7c2b8c3971b19030e06d89ff0ae2177c52a821108922964122850b14d2136c12780c301ea287c04c8d97020e298a061c24f09b6084422480fb0186365c13580030132177450f85c901f2018c5288671894606ca2efc0db14ca15c452a89ff04221124338814714b605f407a8a1f14b209342ef4671888e19c40c28673824207ea2efc54f0bbe0aa2338ca6508920efc22383b3030a032c0908a630616278c17a8921123a0da448d45df84da17cc2ef457181b627fc11f8a670ade297a21ec449080505765288a6514b209446ca81f502b9100e27384b10a110cae22484e7094a142206dc0db0476068422483bf088e0ecc195893b125e22dc105890d0a0603a450c89f90a1203d4252811f142e27741858a1505ea2482195c0db047608f40d08449081a100c2bb8931142a))) (q (q (ReplayFast.packedGroup 6 0x1cc31d4a71853a053a536c019003e0b04077835e94d313242aa4a418c323304070817b02f20eac68e44cb89962902533c1a1051929062618472810706840418a4094cb055c0fc4a639932315c10c8c709433065450c442183e214521c6c4210719190627f85128893134c18242cf8702112418a8d8f059d181625d82c90c0a19021fac3151ab50d462d98cc10c3e18e41fa8350883b11246c78626859f0b3c20e462788e632dc31343f787ee1132530c31101c2352252fc5b31982187c31c8cb285b70b6c68f4175993e05d252dc12f072122ce05180d48927124c66d4163809a22ca09ac13502c52966113877883ff07340ff4a5589f60922480c13f12010a6609f8c9d035a0a62528c04502710c2e269830a949f0b341a1428180b200920b1c163050129366a78342948f330c08b4115822a05e2315c2c70c560d3a4a0c94101a10d3e1b3834e91ff10ac47f45a581c20c442d281708c5718ac5234a4b858e291e1e884290719290626981fa825304a40124a3d81062d52401c0df01c2200a20eccb7083928ee644832f173128561ef8d0685c70b04171474f85be0f9c3a78a14822b330c08a4a11825634821d4c445062203841b58a1102ea0ea430885ae94730a4c248851c800f001c2e6430b81020c2a315c61f0c5528de0f985cf03f528d604e8a3380b203ba24dc7e300e21cba027c04f093528c60d082929457027407741b788ba150a033c1b70372019c2594a29831e064c121480f901e0a8c1508912944f068412448ff87a223fa407c7e3053e203a512c0590109288641782c71039287e22f846b0a6d0ece1d9841c943b0b745084a1b808234f250cc18f0519285e004800b01dd28561f38cf494230c4407081751a720d42505cc01043e311a500c2c107060f22140c281025105065c7838b169d04a60a0812893ff319c638838b17a927ee6338c69064e31b24fcc30b060e123466d49f780b200f404449f586fe10a430849f38d561ab4012473b88521cea3bcc1db0ef127c62188d0e93db0f74651431f880e0c7a4f5c3cf19c127a601f8d22843f084c10f4313827e35d215ec2bd062522ce24b88b28feb02846c1419d87ba1fd20c3c1870339230e1ef88c2863b0d8c1b082e706390c7e054831e8a3b0a4c146851d0a6d27961888d9093c732045c9832f18f527861ef84350731277615f89db87ca04dc1cd497989a207e2498c0df16892476158841c91fb319c5e1824d18991bf637e836906e61bca37ec6fd06da1bc2431c2bf058223f20bbc86302ed246e0d081fa92130fb46b748c3886a0e6a459c39705ad22ae053858189ce083a0aec8b301f6111c0c280b902ba160445585ac916702e42c088b30172160422388c302fa1dda461c0b90b0205f42bb877a91570f046a888aa91670f041d983cb1a7622aa2c0c43d0b02199c2e3c8b30b8e2a441138a548b8f08542e348b3955e296410d8a869157111c6c045818b0222ac1138235157522ae52c822f14cd214e024849319c919c607089788ccf028433345f7832a064c15a45ef8a4611ca2efc05719cd171e1098a5e8b23003c06a458195ae2abc1158a5e8aff011c684455d891e127e02381a888eb07cc2d64455895606e221ec43d1412283c11389fe887b10f452c822d14bd10f61148233155d104624781f1078701040d443bf8b82162c03a4095842e025213fc8a30aee229a047c29d011d039e092818c81b713640c540c3896206e205cc0b901b6030a06bc063036d02e605c80c304fe0f0c06b8a21039628aa06bc44901ea047c1e180c3017209fc1df80c3017209fc208840f01ae15b40738acd03962a0a1e1c0c3017209fc53883c313d6074455543c3889202e4513811f01e909fe0e0844904fe289c07a845509562adc55581e9023e27aa13fc1c104fe0f0c51984ab0376017451581e313c10f0e0f28a2a84ff070422480f508aa12ac08f83c304fe27ca1e1c1e703c62b1a1dfc3bf038607344f143bf93ca0764528427f83ca079c4f6420394be2abc0e18a7a82bb367410183bf02ba2aaa101cd9d0382080c52c40b98186070405c827f1b3a0efc101ca5b0396078c528820313c50efe0e081c303ae0764539820313d909fe05c8aab14b2030c0aec1c503ba07046ce8a71040627aa096c05d037502e606180b901b72b14557827f039629ea05cc0d70172036c120812d07862a1c55e8a090516096c2bf8a44825b035c0968acb1416057454682550afd04b606b80d90186070410881cb03c604b40d38a81140215742c080ff0ba1069e02e81b6825b27744fb89e901fe09542e885c681b7035c208840f01ce036a06bc0c3047a069c06b827f077e04b40e081e303ca10f402e81bb095615bc571443d8ade27d213fc1c1155e2b140f181e513e22b4c101c05d095606ea06dc0db15ba15ac56b41a7834e2abc0e58ac4834f0efc0e5812d8ade2b2206dc56f0ada2b9a06bc90914f502e606180d70ade04b42858d9d0186035c2b7812d0482036c5048ab5020202e206dc0c301ae15bc096824101b603fc05c412d83822aec56481e303ca072c4fa8ae314fe017425281ba81b7036c50581cb140102e606180d7042202bc04980db025a00c40b480b90b2217ec15c412d82ba04b4522856d05162b020aeca470ada0a2c566412d83ca072c53e8a3d0ade15b4285828b15cd036e224843d197e) (ReplayFast.packedGroup 6 0xb1c43941b78a3206dc29b4949901215d4403490792921f6c0378906929301b403887fe928f134448d48c5918a21da464c869130e15d44c248c58aea21e2434c5770af62622433c9810aea260a432c4fb0a211dde58281cd17d11da60f9886703f51d7e26885148db707146314613826e0e7a1cec1370739167e29a8a148b330dac2cc43338c260cca1ecc06f07b204ec17b854f0b3d0fee4aa83af07f635aa36bc3e9089e133c67484350ebd18be1ed8d0c8b4b18bc3128a4a8b3f03841b782dd02763514171442f885e0c441b58a6101661694309859e8c57149c31546d587b601bc17b4663878a14fc699459f8ade0cca0bbc17715fa06041e5417782ee251c2cf8177155223140af817d0eee10cc36d85ad10ca36041f889610ef6157c22186d70daa14f46b185af0b6616dc2eb86690ae61da40d6850104ce037c12f850314de3074308856f0ada026c6108c23040a33f42ea84f3057a034c331476982ee1da21c8c42b0721219643286db82ee1b5c36a86da90cb36042cf83f10ef606e21d3c0e1152a29041d3477b8a8213042ad46db9b023504268859f1aa21b662a0853f076f14546b9851282ef15dc4a486d910d215dc464815f027e360464e8cc10c720edc0bb853512b90ede2bb84251b02167c36d895702fa1dec5f88349076e33a236dc59f06e205f43bd46d98aee167c6c08583078a14fc2aa84c90db21b6c1f8855308e6133c4a7886507aa25244648b8f10d1167e2cf8d810aee35f4212894c8b4316840a5494d9292253414e85ad180e35024a6c869129204f44a685ad1a82149429a8d0b12b925364a483cb0db21b6c1f185350aaa2cf42a984c9099e0f1429f894f08e618ec432c36d0c6e255a319c13d0c651fde58d8b0b03862c0a2cfc7f71b0232242aa84cf129a0f6c6a085ad00e62194462815f1936167c6608c9d128d326e09d814f053a251a644cd81180f14d41e54bf18ef60de44a743ad88460eb25c7c42702be352c64e4a018032008c0a28a0086ab01bc16e80e306de045c66c835496bf309c0ed8c1a87230f3c1c84b57983a2ee412b8c3e9677113c21a83ca8c93057c1e9864894e304f453842cf88720b3a2dac13d0c6616d46ba4467891614dc23384d69553060443242f988520be21fbc42d07ed297e21885a48f8f057c3e3444d884611321a9c50306a5191e02982f300ee191c25e45978b2e1732052c0a5091b297c07a425b891a351a103c09904b60d345548206859700e416543ff824a0ffa57cc013019d2bbe250863e95cf0ca408587928f771eec05a80b70e411eee39680b10f752b9657280b1016a224a572c79d016e1d2252dc211092a13f2235c46b09f9257e10880d292870f9c6c48d5a8f531ea439d47eb85ba0dbc1aa438f825e0e3a3d4c6250c320d3a3d3c42d14b516660598a610b3235b21cec53507391e9601e80870f17004c06845a582be02cc1b585a48eff02c44af418b8946136c12c818a8ee333ac6698cc508ae09f231fc63f0365187e3d785770f550fe62bb874a86af16cc30f85b1088a0b7407483f906ad098613382608287050c326476992861da40c087ea8ed3250c0a38afd0795087e3b487f1043e30fa3b4cbfb181e08645f842f986ea0b1c17c47578a0a356a3a2c35b01e91cbe01681b50ee2326a2a3c3d906de18042d18cf30a8e0b8a307c7a90c1e15d43d3460f8c1e1e942bb87a88c1f1ea42af87450efe06043ab872f02be04ec30785b10b6e17ac334878b0a7a18cc2b9876909fe2b8e268851295c30adc56fc4ef17392b7629d829895b313dc2394a818912155249fc26d0bba172412e4795927e09f224dc49b150201cc03687948937126c40b42d7891a0b5a56bc32705e20b22569c4fb06892b3618088a8921f243c2bd890c9597004c0058088959308f42084ac791ea15d447b4abd906615d44184abb8af622f255bc57b0aea1eb255ac01300160212555cc671812070c6154aa981d6165c2ea43ff852a0ffa552c1c5033d062e0d980030315284e5778a13060d2a86074817b827e05ea454c48d09ad0b8e1ed88a880fb0fbc171802500fa0c1a463c059118d298630c8cc102be298247cc57711f12a760c7819103e52a360fd81f500ba06fa1ffcceb0bc606d422c818c846f08dc1ff449780e20dd409943b7876e0f1429f8541151a133c3298555057e18dc24b84730aee1b62130c1ad04c12a362bb894e94bf0d741b082e701dd28860ed8d9a9203024c05e482580ae09440d9466597f2301c0e78be6846f08dc332822704522e72332c237171608cc6c54237846a08dc1158b8287ff0ffc3328b570472362a332c22f15190ffe6008b5f045a303a1a9c31106d6038c1a98cd915f10ff65108824875b0ddc6a58312853f14ec14f8900875705ec0bc83ab075a0ff41ff83570cca15ca1d3c639074d13a6274820e8c9304bc3e343f7825e18d21d3c17b02f20e9c1fb43a38b66297c30f83a306a914c629883e30c910c7e20d831e871b0f341c6473b879e1cea4fbc11b13ed1dce1f6877292ab0dbc4aa42f9879e0be254cc3d316752a561ea837901c22a5232fc3b50cbd25ee07080df12f503961b88a4101c92a5616e835094830dc45204a8d84622d62541c5410ab52a063b4806f123d29fe26881fa94fb2d240848bba94e70b941af4633853a18ca538c06d14e10e761f1839c8c77)) (q (ReplayFast.packedGroup 6 0x288a01fc331032e0a241c38293007e0e043324289806e16fc5478233077e2a242fd8289147e05a415c43bf882e105413b82b4866307140d580af032e2a3c119824308e901e60848a84809b01e45018033038a2a5c1988043009a279c51f805502160efa198ca971406170c2ff85c10b16104c1c0840506622a6c25084bb05d6293416943318702363416b89e705d601542bf40798b8617fc2e0858b038a0e04024854d1536363416b89e705d600b402a80790662051c3308a3e8a9b0e0402484a1097612e4175854d1aa62a9a01bc037038a0e04243848115262a7c4298a031b4608a45424037954a009c016803713ce19ac51f4281807a0e0c1c3809d050119ae1c083870ccb055c09c466187020e1c52843b387620eca1dfc1c7005a05241df8aa48c430b24310837a8c5b0bc4194876509a61e4a315c21517390896315822516d6088c5c142258472089461f462b9716311c1108c6c8c37006400f80ee8c330f3c47d461585e22b9a309c0a701dd005600a801b01dd182e159891c8b4b00a42bfc10b00ed05060a08b848ae31b944be8537830611020e4c03b03910e3e1e9838e8a6311fc56b44e9845228820cec2190339135608d8a3489070f4c3d3447186361d5a165c483059511061618440863f104c18f4469848215fa226c0ad09d1112621c8530888f032c52a444194da008a1e8c439149d0ebe5a089f08757109c38343a382be1dfa1b3c03d1ab90d3e11b824902ed0cc60a480788393121c3058186833b093404c80da82cf059c0ce890303ca078c589419d82ce2c2c60d81e7184d059e0b3819d039a073c595419d82ce2c6c0ea8c6282cf072c0e981d1164503e60b380f90cca072c0e98bfe82cf059c5af81d703be307a0b3cbe717ca07945f540f98386072436d40f189023662011c0f912ba11c423180f90a8a008c57e85368047059c19880f101f21a340c082bf13c2008c34483ab0dee18b40c1867680470afc4f08023033a0d3c223419d833a0d3c345862d0cf1067615f89e1069e1c02011c2bf13c206741d783a306ce004415f89e1004604e41638caf17c202cc0c1812f0cd50ebe29383a38d22060c55440f187461ac40c184490d4e1a3422686a506ce0b7419880f907461ac41e8868302760f742208011003e0064078866d010e038403783590a8e277c1d7444d8746059c35843d18d4e0044011801f00321afc22689f30d4614ec09f83d102ce1a921e8c3d106fe110416e85a4889b0afc29285270c261ab2224c0f9069e15ec358439b96a22d3c1138b4a87330e64145839a87430a1414383a0888f149c38043ab8a4e1bda1d1c57b01f10cc607c83310af61b0a198c3310d8210d41ef869d0d1a004400f80190d7e1a14654844f03061af435d866f01e20344043806f01661a5c574433186620d3e0c189dc866303e434686bd066218ac35d816787ce0afc00882c10032059a198c3310d91059e22483070306060404240f98d1a198407c83ab0d921a7432c886307461af435d855f0dce1b040b383318a061ae20b3c34f0c361854218831108820b1c3d489f502ce0cc21d5c661075619f42268011003203e40c08087003e10dc06880f10d1a0e8c1f4844708da11a45008509037e144c4bc855119ba13542b8866b01c229f22b8c6cb00e619da26ac6870ce911360c180f887470fa415f8011058200640c18181089a0c141d18306889b113433c836f0de111361b583670ced0eae3308d2d01f10e9e0af817881f303e438d80f90d1a0e9c28186e2874f03e436186b10abe1bac1b8c53d0ae2358a07cc7090d1a198407c88630dfa218c1d383d506e2113431c8cc10c32279407486a11ac61b721b8c70506e21b821d3c6fb06e21b7a1d1c4d501090dc6074850307460eaa07cc66106e203e438643718d1a1984384857706e2218c1d386fa8d2f0384525467d90c61982131c0e902f103e634682bf08da007c234801901f2142452081770a2613442bb89810dca1b2436980e904c62eea330c6611606060c38c466197e21a34330867d0d2e1acc008801f0032277450a870301a21be404380b306d62bea330c6c50cfa2fc434b87190d1a0dc4070813b0d66057c693866097e3060438c8b038aee1c7a57dc06f15e52b4e15f82c308720d0a554c6ad0c1e1bdc037859892bb15d44ae4a95989e310c1138bf29497038c35c4a15857e0044160801907ce112450a46878d961a1a520c0cb15a5285604283069187230c14589e088930afc16083e70891277615f80110586007c21b8ca91a360f7c526834109f6033a365c06f00da1b2a366c2bf025604bc366871493030db443186fa86a30db41a8497d8aee1b8a386c5770d011c2e35b86b08e1315dc36447079a96185a377c5770ddd1ade2bb86b6875304ec1d44679830619e2379c2bf07c610e429a8398889b0da422646e7857e14d44f046cd87c614d41cf46a98a6a184a346c68d0d521c2a35fc43513b9184e1f286128d5315d4386468d8d1a1c342bb81810e111a36354897d0e0e0044011868d027204bc37386cd0a4a0f4c3d3862519821b9c6b186be8d9b1a3400880190aaa134426786cd01161bcc14e807315f525f615f853513c21c242bb870c82db057c0b6861692c303844be46d582761b524aec57b0e35255e05b80b10f3d15f627c857c929f047c519494b826e252a4a6c86d10de) (q (ReplayFast.packedGroup 6 0x27521d1c6a70cb21a5c35381830c1e0e8c351882c874704ec35381830c1e10dc17586a30d42227c4e4817702be10cc42e83a28d4f0c8405789c7064202bc4778321015e22744ea855f12fe140c1b8899a890b32a41da8d1b086e0c5417fc2ff142e29346ae84fb09091a964d9857513611a8e2ba882f07b2272a350c4fb0d3b170c2888485062a0c5c28444858a2a0d0424283468d2f23cc346c57511e11a2e2bb89b28d1315dc47946878aee2672057c0af0d0b15dc450462989e62b62057c111015e051c2138577133a23cc6b185af1982169c31c817d0c1e0e8c1a481771366151e27d8628883f133c67486d90aa9051e2bb814682e315dc41740af822215dc2258185028e20bc4ce87130e2a2284479842507ae04f40af85ed075616bc2d3841f02ee0adc0b880af0a8e13cc27b8d0519d226cc1b689cb062a363c65b8cfd077611ca2a3c75f0c1a0a7449b441f948213ec223862919a90fee68283c885ef341467441478af6275a088c9bf022215dc4dd411191c604440c0881e822304440c1860e822304ec0a387010dfe26fc17b89a500de15d44de83e9111e25bc06f8d750b6216cc2d1859b0c5e04441acc4d10705044607d8925011a099c088816916390bde17b89b9137e157c4a1888f09fe0dc44c842f78276051c07082f7134a113c20f888f1a5216bc2d885a70b460e8c59d8773137a0f744f6892509a6068428a891b142228e217bc0e1027611141ed806f06de0b741ac82f7137a151c1fd42f782760f6c1b7806f05ee12dc07083e90ab6223c29c89551a510f661b783d88733335c1cc41bd818606f41b140ed81da0c5433c468388160ad2315c62b0d06089c1148ba08d07359c638462b9826300c1168b608c332a54315821b0c3118ae3158c0a8a8714642a1467d839e010e1288cef008519e6004801301a919de58e821b162907fe23c854903fd19d658e8bd502923182337cc5504aa2ec2336cb4f15da05245c04647805e191a2dfc2c30b7d19ae6338b8504423102332cb1718aa198601b8c168c7f2bc45cf803716d118ae54a821517f91866627821318d10d7616082c306ba008a11ac177043f087c11a8619042a08bc5fb46199802088c5f64235843e1fc411a8a0a844b08940bb460d8c1a18645c0822f1729186611c822d18c918366308b93046232022ffc2c10586008c2fdc35d115611341af45ef8276120c3128cc10c2d10a621486188b9f173c6028c4b042631822e7c5cf187a089c5f745cf843608545fc45c38a22129428a45c197c62f9410a8be889b7136c60b82131839136e113821b1829081e26d82068b7f0b041af80228043003c01081391431164600e85908b770dcc49145ad8fda16a45d0821718ad16a6116821516f915fe2bf8aaf14120884543457f8afe2a441168a048aff085c10a8a0e844b08942bf85a9042e18aa2d4c57f18a608b45bc457f845e08c410c8b70801b006c00680d48a9b094460b4523891e125428a44bb807a174a249c4a909ad121602482d688eb043c0818a7c882f1174306441382760f5c1d5440580de22ba1dfc57712210eee1418522875f0ebc6b143b1916a244c307891f124a24b409f8a1c82eb0d741af84ff01b205d42b94387877a138c68243839a821b642ad433188fe00d416440f3814e03ca183c193055617ba165c4391a31018603080ee85130864081824d033a16a41374281966e15ac599426b86da18ea0ffc0570942094431f41d5848606c610e8176835f091410f817683572c740ea8c6a83370c5469b8d18832f064c1c28383032d066652e81d71585065e2708ca6831b0e141c18d7682c712c40df412d83d604b2026c295122500160028a53009a0a1c553856d151d01e615b8176809b105420b82b480871284412403b8086124a01bc25303fd00165458197000a29ac0c88a8f150a089c0eb8037095600ec2dd85db00f209ac2e78a2304aa2a8c0268385070612246b84079950a01e42e78a2280f3041c54b403b950a075c54782270332066c01d8481153d00de5428a8f044e065c01b804d848a05da01bc03700770e0401d80331526214c5014037800a29ac02689e700ba2a140eb8a8f044e2a6c23e819b0b82164c0c8838307020e1c01b80430926214c0128a970642280c048810d017900de02689e7150a2a3c1138a9b032e2a4c01b824302ed00de0028a6b00ba2a140eb8a8f044e11f40cd85bf0be600f4090866b147e01e41758087028e00da03cca8503ae2a3c113847d03361704304800514d606441c2838314b20b2c5518aa7096235ca026ca9b150a075c5478227032e0e0403581fb0b5a013412182f310a62a4a026c02d03ae06642e0858b000a29ac3bc803f15463694511403f80a6040c03b40378a9e0aa2002c1c5070200dc2e0858b000a121c240848508fa2a4c54f8aa71536214c6c68a0313ce00cc02a807900ee01d4175814902c628fa002c1c5006e17042c5804d152600ec01f8a03000a0a54544819503620a044f38055031a06ac0cb81ae8363071401b8a23151e16ec2ed8a85044e09441364005807e280c01b804d152600ec2e0858b0b72178c67581c50356065c00289e700aa279c549818d035f2a140f989e715260eec1d88a97060e0bc40878762831b03ec03b82f1152d00165428289036206bc22c800500ae06345118a89032a0a02144c25109aa) (ReplayFast.packedGroup 6 0x38439e43f99a3e0ed465440c187f21d1a05fc8750af621da000c0bf00020302371c7830af61e02042c02900ed016e02d815501090d4e5b4835318611b86448857711291b7e3df85770f851b7612a8c3304a22f2a13fc27f0af6218236dc0a700c115e63cd879d0af21e7a36cc76d0ede15e43b546d7986a30ac1c58bce8dab2bf402746d395e20434099424782062bc407f8af6844b091c112461f956e187a081c10302122d1a0a1c089011a0fc40a141e783ce073461746cb83962c9a362c1e318491b062bb89228d7f1f942bb87e88d7b148414846bb95b62b3c1c58a4883172c5c59a8b0d049609b42ee85d90b92334c0c546b9917a20c2359cb171666067457b46ad964e2f046408289189519be337824f049a2f2a355c1cb180907663bb81d903862c32354c25d17850956129825517591a9e2408cc901e11a966498c0f021e00b403b82eb05e2096c64646a3864e319a303c10f02062f12115cbe9183a08ac61845f58ad631c22efc607059109be08382510bbe09bc2fa8d9283930c9c0e440bb85de0ca423d80ba8d431d04163860e8d2f1ce43d8806f109d101e2038d2a880b10143e580710f891a463be80730ec1101603684048d1f1fcc3e040e181be0384438468d858e1d4a345c74b016a2252344c7cd0fa20b1c3e546878f3a0b1c3cb4317862e083a342c0b7173911ae2ba875a88c311842354663995a34a232dc0df12c1194e0d081f68c83142c1ae463d963a31a41788c66837b035c0de463b87ca019a2fbcb1d01fa2ee22ccccff17350d9e1b3809d0f6607ca1a8c0b106a1150600585408ac3202c163880c863704bc18d43fd94820ff22a0c319149908262be81a104120912298c1c70e5d0c761ae831c895b12b42a14331865e0cc21ddc56107750d9e08d836689d300bc298440d88fa13a218fc40d063d13ae053894e89371504331449784a224fa1ffc1d107fd029620d80a487730dbc36a4249886a0f7c1248245014225021cec97b119e038c475420b841613aa089c503022502be282820b015d03ce29a83b901e50d6e67e8d4081e714d41ce81370d521f3c6c2855480cb01941ad80f2888715046828cb71a5d10c61b9863a885f25c44c981ad124d0c6e216831a87ab13ec0bb43cb86ea0f3c68843b187de28f21d4cd05078d0e3e2a0853f0af90dae6b08a6905a10d4e1978c2a86a302dc3cd411986ea01c408c43338cb21b5a0cdc43703350c6e31e873a81ef14f42218d63027e03da188c0e906a10536216814d198e0e3a182c20f001606a211acbb91a0630fa0b8c36b0621051e1228234822b13e426685148227038c3f541118386302a057c31b09d500ee057803b114215dc0c0889c815f02bc3448170815f05c401d80af028e0fc40be860f022215dc1bb80b30d0e057c3208983085e16cc06f83ad1396166c08a811307aa099c035868b16aa24da0a3c14702e300ec0c0803b015e04440b8860f11de057c387871113361a844e983f10ef60ebc4bf82b70ade15b44ac8569126606e4171c1ad04ce308c100cc2109ea33f20b8c17d007501360d08a2712c6091201dc03b0f7a210409d82010c1e21cc4508d750b62168c2ba889f009a05c405786d6809b00ec3de813b009908060c18170809b05c41f4860f00761ef435586ad015e0444443806f06ea0b8c1ac8855011a0134590403b815e00ec3e882010ee600ec32d882c840302bc08881710076060c30780b302be1a44347881706ea196c41683e9100a0d6406f811504ce1f8a026c1d7160d00ee0b880af030600ec02683e7089e250c16f840706be285c0b989f9144a134c329804f03e901360b881830882183c0578111060a0ccc1f48d2d0ef6102420585f706b202340dc8353009a0dd446e89b30d4e247a026cb2116520804588826700990d4e485896512d6125c14e87f68667044430780b306a60ccc352886706ea2c845948267101e24d21a9c60f02221e941a986a506ea2d2443380df0d2d0d4e50b8d3c8667044430780b30d661a941ba8133090a1da2182c60f00de126c37a86a507d20d6201dc1710306183c057811106a60f2c19983e7076222fc26983a90a2a00ec27a82e1860a0b8428443b1916a10bc49643a989a61fe418681f8866702bc08881710306183c19983cb06a60ea4037843107d21dec1d8856989a2068454643b18222183c35188b502be0ec2218c5690b321a321d4c431135a23742af815f07510f2e0b881830c1e02bc08880d307961a140598265056e2e0a353c5b513150d4e03683330d4e099c1a988e70b6a2662359caf306ea1a92353c8cb0b3225da351c36b06ea26b2342c8cb085e25da2b4c57513911216004878a866710c447989cb02be0dac1d48a5f0ad20c460598431062229841994413856e2e720b8c1710d0a22720b8c41302e220aa209c6a3015e051c344848508251a8e35188ee8c8323cc6b1899c890b04441b987730d150e8e004803d0ed102be19080af0746359444e8d6511de057c4ea899b0abe10cc0be8c9d06e2183c2d784ff0b4e1dfc432817687470e8c24286591a361a92242c3a3064202bc44e89af0d42274c4ea84cf1336157c477864106e10e8e1d184850cb21a5a242c321015e23bc1d1c3a30d4e060c24246a7864202bc44e882b0d471a844e989d50abe25fc2f685b10bd6266c1b8863309fe2b8c49946a18aea))))) (q (q (q (ReplayFast.packedGroup 6 0xd1415f83ed0ead024e5b48c31185a0cb42e18225082208442478acd09ae13ac61582eb175a00d4198809301cd09f6090834e833b046c0a1cc1d0d8a2c3208dc6ab00721d943de8143039e072c63f8c051902123c208811b044a067426084eb0b7e14440ebc4e703a7075c239419d9726089464084eb1782170c63e8251159a0cb41a289710af625ca08dc21101f608ec08d8c4b0a9a2f042e8819c82871ef407d876518da2fec63081d318d6123c2088211023e04842df8bb9044a2e0c2e1851118d2024c273832d08e6050c0ebcd050e0d050e56684d718ce0bac01a833101cf333c05e403983ae00e40738b0d008229ec53b8c1d186230940f28c2f064e133c0a1855104f90c9e01c8c3104fa075c01c80e7161a309460e81e5185e29dc53d848f0082016c193851106060bf425683c8864f02340ad849284fb15ac61a40e780721b1460e403983ae00e435580e7039e072c0208ac3158a31fc267808d028603cc0ab8551007636345ed8c85071631ea073caad155e1aac0208c6103a631ac267808d028603cc0ab8551007636344ff403983ae1aac01c80e7039e072c63f82250082016c2478411042202e45c98c81158613ac5e0825101fe09c40c285dd02b6333424982eb06020cc463d40e797061e14636848f082208442e18c69159a135c1968c6705d611fc19886030c12178c32884f108b615ac638828b050e2f546308c5d052a039a01cc6ab03ae09f40e781cb18fe010402d855d091e084411d80b919022b0c62584d9030a056c0ab84a909262f6c56682eb18f631f423f83270072177c278427d8f0a31b42ae823b187e1364108848f0082170c6348acd09ae319c175847f064e13c4325864f19a6333413e82c9177200e4512815717a91aae35581cd0d951aae58e81d118c1075e3558c1d17d2075c61246ab8f7a1aac5fd47bd838a070c63041c783b2071c5fd47a980aa02123d3cb691726074457847a58dc210be3cb842f0aee24ac0d6899687db0f8c1f68cd48817102c6aa479b96660cb4578468589de1a1238acb0d021630b21dfc3bf12191b066168c7d03a63242034c31500d10bd6360892083d307a417a43fb89920fc41fd4691920e1a4439342f585ea2cb22cacc8b1856074c63d41e985de0bc459841e18e2a0ddc2ca893a83bf2d1c5d68bc708fa2ea20eec1dd181a2c140f48c0483bb07840ee81df1661078663f81e1164d1e5e4ba857712e11c56495857512511bfe5cf8b6904b22dc2370c6e119261bfc5ce447d894211f425c88c11b351bfe1948c8c8dc328ec1968327172d0e8e30f877906f2270c2ba89c0873330b45868c2b0e2a0bc44d38577135502fe05f851485a30f7c1cc40bf8dc22bf405f8c6918da0e8c32c84c909a2133c1688c67064e22141788b1d0306060404643a38a2202fc3708c6d07462bf463486ff0dee346c36a8c67064e224c2ba88948dff134c0f88cd5163a319c178888d0aea222a1d1c511017e1b8457e84a5035e0d3c1d184e70a121bfc68d83e7030632ac3c5c2df14251bfe63684670be91b8605f85110f161e5c22986e118d61bfc6304705910615dc43f46ff83a607a460e86ff16391b863cb878b04fe02fc6368511094a133c3828c6918da2e0c112832d09ce1b84284879385960d12382c4a50e16011c2ae87050a0a1e4c06582d50dc11e5e3af827e8f2703043bb80f51772038c44b857711351e2e13f80bf0a222fec3c5845318c207140618c1c8f17134437847058e0a17d2351cbb9183a2d5c02b8aee85ab13242678c6905aa1a8a0e3c1c7163917de2fb8b828f0b31ac3c1c1d318c11e066308c1d052a31723bfc10517711de64d3857b13511db60ad815507911d960c78193035d1d5e0c783a886a7004c005808a817f14543ab81830eee1db422980bf044a048408e86fd03c6312c1268bc0817f02fc2678511094a1d5c0c1876d08a61d942738701018614241a982cb99ae0b2c66a4353868a1b844f181cb06a51d963ab81830eda14441a78453018604840ec452b8a562cf23abc0bf0ef21db43ab85110a2a0ccc0c0808d031e0fa426484410752141427380f501861d923abc0bf0ef219643b681af069e0284068803d07d21dec3ab8a170dea1ce23bcc76d01821ddc13384528eef21e43b7c57710e91db63af80bf8ec602fc3a9876b04ce231205fc0bf0ec7060c13f40bf817e1d8c28a81f103361dae3a586d38aea1d220cdc6f90da502fe3b185110e02066c3b58183017d1dae08e851503da15320cdc27f0a221d8c38080470a2a2bf426984cd03e207b43b2809d01ea066c06847658a9a1bd439e476384fe060c288834f035e09fc1d187530142139c28a85c30a121d5c0688d1b086e22a46524757801200f40dd81d88ea721642ba885a874706bc1a781830142139c28a84a509a613342848afd03360e8c0684731946607e20edc1db0386073c60641db97d2076c617472f8aba06a429985548e2b30b41938c2a8e27041c388cbad03862ea2387c7850aee1e02386c79b0aee1e7a384c7350aee1cc2383ccfd07751c160c78cfc8e070dd44f54701847612d237fc4b1025915362a68bb104962eb22a6c24d0a991bf657b824d162d1be6087810917311bde252848f09ad1bd63038b2f020e2bda378c1f509622a32322c6450be6070414382a9054e31740a48295163a07ac60e46e59076) (ReplayFast.packedGroup 6 0x23d203bc077000501a6034800303da01de061851080d3000c288834f035e12c420181bf00d21212030cb1d177231846338c6b0a9e191a01ccd051b3d00a637e8b1c802b1bd40308b1c801b002457c40038a2a000c2688014800700346188c1d002a070401c8225069e2da41188003185e11dc0148c2509d6153c5d687670bba176c2fc8631097a12e417580771b2500a60068015007207e4001cc31183a2da4118834f14ea29e405f81c103e22c34612810904ea17742ed85890b1a000c4828c2c800700a405e800302c2025c219856500ea10040a485ab02dd00e60638515007a00540f881af0142048401c40c7801a2c346188c1d002a07040f980c7023a14445d682890e02305a063c00d183a0334616407786420cbc66b8c2a801b00341a780150842003400a8077044a048c0538a27128901de00a800d069e108400a897900ee1452062c2470bed01de006834f002a134c03b80f50f2600341a7801509a607c466b80c503361b842bc40c589a60d3c66b81f1163a2e0c633861518d101de00a800d069e07c403b82470c3d01de1a781f1163a2e0c5dc80fd0c3d003600a807708420054006807b89a207d203bc01512f200360068121001a145401e801503e206bc0508039835e1d9415582b10882061403d81570251003600a81f9001a00e406580c5023a14442c0804c807300e403b808b814208ec3d94077802a00e4023800d099a131426983210382032410880c700ee034c15f82d70a22022c1c08765155e31b461f80db177212bc07a81850a0a0f942398b390a3217d206dc4d90ee21e543258d9281a70844069808b8c3e2324087808a81a731b46348c67187e11fc27484d919e1032600a8367009b0194464400d8a2a02fc00a81c1098a1334269825b00721fd402680fb02fa047406485bf00ca1ab413985dd0bb217242f8865719a61acc02a81b308a211640d087f5008e1d940e08177001a035404f80d314c60a1c65c40d38a9614a415483890ad604bc5288bde809b005401c8047009a034a064c9fb0c7a1de2045c24b189d021635280f1181613a4604401980322c1203ecc6d17f62c746348c6705e2072203bcb1d16662c5c125826d0bba17642ed85c919a618c435980db013a000c06881b30642364a030c77f18d100e60f980148033061c59640158a2a005403080390a22132426084cf0eca01dc0be83bf04fa0104045801900b2075c0324077802a018401c85110992133c3b2808d15960fc422083bf14660ea427380658a9a2d5a00ac0150a29018601c802b864a15ec0db4015807201842888015185a2c346188c1d021e00ac26780dd091e129403b822509ce142416580e70731018601c8015161a30c460e8c2d021e00ac36c8c2502fa1afc2b58149186a0a2c5e7402b983a30c4115807d17d1005601c80150a2200ac03280610982133c03b822509ce142416583450f4901de2ae811d047615341df40658056132426081af09ce0d3c3b2811d060d01860158c6d163a01840be8c610d7e05241378bd480c306bc273834f014231b410780c9088e0b54217402b8eca00ac03b806103360372030c765005601dc2ae823b0172133c06e83bf0dea092c04e84af01ea0184002806480ef2c7406e8c69155a2abc267810b020a2e0c5dc809d095e03d403080658c6e061422083fa805700ac0d784e7069e028426484c10eca0cac28481850882126c1f8858301ba063437a8065167100ae0d7834f18da2c745fd848118c2067c0f2401583c203ec0e78015007202fc13d82250a22129437b84e702460bac455821104ea17742f085890c4605f415586bf0a1210cc1a5828100aa021403b8b93172200ac14a863511590a06099879b06f509ee0f081cf002a00e42ae823b023a153448741e1839e005401c827b03c2073c00a80390aba08ec487824b0db2043c62741e1839e005401c81e104f7066c36c41e18aba08ec58b824b121d073e0f08b1d00aa31b400a803918c2144437b8c6905d609ec1128b8302460cb42d288ab0b0a161c1088ceb0c62364c0e781b484f700e42ae823b023a2d5c48741e1963a31b400a80390a2231a40f08b8302161b620f0cc690dee2c742ae823b03c202740308185196a09be14585f483c32ee45ab81050ec106de2ba893a802b0d3c01c827b002a06dc08e8bc904a2243a0dbc015166600e413d8c93019b043c30f4015807209ec1a781af0142005407d811d0a22139c107890f0422094457b8ba900fb00b4424401584f60d3c0d780a1002a1444273820f121e0334128861f03c2285c5e240158b8a09ec1a781af01421d94068826f0ad6144425284e70562187c28481850882043c30382cf192e2b4400a86db036e119c17d807c84df0d3c0d780a1019e084406883210b8a09ec4f78281091614442528b2f09ae09bc57b8543030a1d141f78b3884f706bc1a7876518da2c7463085f518da2fec240802d00aa122c0cf81e501f604742df85c30a22135c27382ab05d6132c62e80770a2e16142f1827a83cb120405080d1019e0c8410886a708ae14c40e7c295039d067e016804517aa067c2dc83ff039f0aac62e41cd985e079461241ab839e072c63f419d8f7a2fea08dc211019d024e0d581cf039a2cc201cc515033a00e408d827d091e03ec3b28121044a170c28884e7012613ac183c5bf0566341467e830681cf)) (q (ReplayFast.packedGroup 6 0x83c00980771a0a022203bc61f1192099404b4051807a05dc032870f018e02fc084403d8006005c0198495002201040d4850b024200f404e8730807b000c00b84dd006612540088121031e142c2df803d1a0a014201ec0030cce0132019c003002e142c0fa8003002e05dc01e821d115616fc0c9850b00fa004426e802b006605f4229807709ee34141078ce906a501de03e817709fa058424880b700ed00ce00b80030a1601f40158177007a087445581930022137406e80cf09ee00cc58c40cf80fa05dc27e8161092202d403b403d807a000c00b850b03e900f6001801709ba142c008807d01ce13dc0158121007a35a401980ce81cf13f40fa84910aaa00aa008c003002e142c0fc801081b7314410b8b9a8023000c00b84dd0252125428580e700f6063c04981a9005603740be80111a0a036a094c003002e142c049817703ee051410e81291156048c06e4145802e000c28581f7012605dc0a2833d0612055c00180170a1607dc0498187877e199c032415791562fd430c81e905e90516001801709ba13f428581f70126016c015414398ce0944615407780fa01dc5ae412d84263132063c0c7168d04265dc810118d103c607f8084818f2e0c0838b9880ef01dc31540878026217a042c07d183a2fec23e8c6a80ef2e0c5b481ff168d005e00b85128073010c5a34033803e00e455a4017802e00cc0018ac9047a13841ae8667025201a40a1861e80d3122427081930982074a019c077002e000c0438211047e13ec6c280690382134426984eb028a021407d80330dba09c42ee85bd0b92031c0c38be9182209745d440c798561aa4647403397f603c45dc8c670066061c2c78900810b187c042810d01fe2f12042c0f1074631a2034c15702fa005c0c9800309c20d742448077010e084411f84fb1b0a055c04284c108e6341407d801709d614ac0a2803b00d21afc0848452810b03ec00b802b025a01a60428aab065200d42758069018e095413885db0b1a2404388415780ee000c04384fb1b0a005c11f821109d605140ab80dd08a602cc0b0c92b0aee249a0abc08515560ca4063810d0e1905165c18b9f16d204b424b8b46810f000c1ae80770912005c270819302ee058426884c509a613ac0cb84730cce083c21e80130016006c05680ab063a0ba4043807f09fa05140ab83c90a321484147415782ee10f40c983f30872189a043c00309c2083c05580ad0016004c0bb8667087a064c2448473032e021c0ad815702aa1db428f85190bca10e419d861f04fe00ec05880bc82c3062c0be8003002e199c03b8b19015a006c005801303260d740b08177012a10f42708353099e0bf4181830109960f440158aab007604e40a283c90a3218ac4ff86d70716072c5ed418b800605dc03b801709c212ec0c584cf1596083a0c5c02b0c3e09fc058812c82c3000c244859d002d04b65c18b6903862d6204aca5d155a08a4506407780ee04b40018489002e13840c984d106ba341404a823f025203740be80da812b005c09680770006138404a86670287048c053820e812b005c00184d1012a0372096c1f3025904a6094814318d21be459741438216043458e412d80ee00aa094cb830df22bc204ac4e10cce083c05380c48113367c4848086802f005c289405f838231ac6308bd50c8a12f200bc0170006017c04a808882232e0c5b481cb17250256208818f098213d41ae857d19fa0e3c1dd405f802e0224001809502fa0d740c780fb00be0e3c06dc97901b62cfc35f8453007604261fb813080bf25e4234849502ee06a402580db0d7e017c33a40958006005c044897908d201ec06d80dc8127024c04a8c1c81e3319c1948c6881cf07e423440958126079c58640898a2602240268003002e047408f8094817b2d445cb838b1741025607d80db0056134c05e805f02ee062c13a84fb0bba335c2e485890c7e02546198c8f0f520bc464a4095812a198202fc05f04e617742e4863f042e199205ec0bd1191036e35581428113022428940cd816209fa05fc0ff042e2ec2044c089019a005c0f8807b0c3d0226066804d011200ac30f80bf01a7016413f89e901a606ac0e640d3983a1e0c5eb40bf81261c5468b40898006005c02680cd031e0d74015861f017e13d403d8041144a016405c808905fa132c4f483850eda146435e407b833601ea066c003002e09040238d5d009902fe234849502ee06a4134804100f72c745c1810b18d1017e05e86ff042e305c1298c54802f005c03d801703aa232403284d503e5005e02f801703aa02fc1df405f83aa005c02f800309f60efc03280c9890a28aa02fc017077e05dc05e826501b9016e2488a80802f075403b8121000601f41ae807703aa00f4101805b0192133c0638acb011a02241f8801700be033c0cc838f079103260ea8077007a032404e89f7118e0fd406840c9810a01943718713018f067460e40bf823a019205ecc1d187e0964637408598d20444616407d83b630746a18c6a80ef071c0ec8c1c80d330cc60881c51905006608e801880c719bc11a40519b3e061200cc0631455000e0018511096201a400c834f025a33b46d28122803301a4288800300ee33b46c381af096a032c10881c101f612c4378812104b606fc03e805104ea17742de8ccd0b12021400c406980d2145204bcbb918d6318406f854f11f2) (q (ReplayFast.packedGroup 6 0x1ac29784cb12b5018605c83d707020f8c29a877b1a822cfc05d806701b21554267810900e6052c072812b00c101ce03980f10df615f46434109889616ec0b040f183a2078c61140e582962d0c366838e81230d043338342810b032c05c8a29088e13ec5208ad30122068428a85c3059a22a202fc085004200ec1e6844b0212057c00185770af601e42b780e500be035c43489d1193a037c5c783ad0b660de44e285d7136e0fd41d884ff04c200aa02fc03b0042057c1e6842707e21dec2b481b9021604fc1d5837706f203c44d5892312da13ec133805e82171bb4377896901be107c0bc8d79131d042604280210896000c2bb807901da15b42b786c70d9223441f8877b11b615a40dc82e3117503c62a38772810b008422580fb0309008622580210c3e008401d817d1576112c00180ef01d9008601d802101e215dc0af867f08961a043c88c9d0b5e12fc1e68b8f0b6e000c1bf8427087e01e42b3856d08020e3420f818506461e641f8879f06da1dec27d87a3015e33f404240f18aee1d72010c17d004203c42bb815f0896000c0be803b00f215b42f788150d3632742d784bf083e0e3416283fc81e3112c01d817d0006109c2bb87d711b604bc09e80790ada345454c88bb00d6251a077c56d0bdd03b62bd88f881cf1dec2b440db84ce046206cc195031e0a3a06bc57b01a715dc4d140a98ada000a048c3e3070202444328449087202a427183c6819f0e6c113838b16b5033605882b702d50326225807980f2000a063c61d0ed1031618c83168187011c3974007820a001a05fc43505a102be2b180ae817714fc29540ad877a110a055c10b0c5902a61e08386813b136c2e04097856e000a049c50306a9024627d80cb0815022629c8b3e810b160c040c5550992126a03fc4b10a2501f62888513098218a203bcbd918e60e2c63b406587c2020418584d3061a194a031c37f08561842030cd85073d017e0d68c2080b3057c18d405395fa00ea028c15f0cc5013614e80730c6617a40a7404382be0eba020c1131a72098a01fc575105100f62ba881c80670ee4423403187a604bc2d0816a805f33046b14029820e0434574401782162d12003c053040d000e0038003002e035a00cc4230861005e0038003002e006451b80028033001c00181ed0031005e0f58016803305cc289401789d600640ea4003800e000c0d38003000e07bc2898007000607bc0f586f0802b117401740038062001c00180170052005406e870f00c600b422a81dc8063001c0618029800600a4333803100c6005c00a870e8063005c01980070962000c26e81910b7e0d6a014c017018a187c57180c5002e187c0038003018a070400b81910a8a016c28581fb0cbe16fc1c183ed00c2137465f835f062a13f4108823d04ea17742fc870f006200a447e82f3097900c60188c6a8073125412084fc806b016c17b4033802a187a00bc0330a26005c22a80068067005c0618006805f119427e402d89c208f424a8304802f005c00385e7002e144c001800703da00d40198177002e070407d866700c618640218321067a00e40178c6f17f62ee458e863d005a121c1a68620805f09cc01e85dd005e0bc46668589059200fc0204043800e12ac33c81be8083121c5d4403d962e084c5824039981204b46334035802e001c2f381228067005c00385e70006005c0918241047e07ec2688063119100c65e3824d18a1005e001850b000e005c13c823d0de1005e0038003197e142c258801703d6048c0d080ed037d005e33981d48027002c00d8535027100461da83c50ab1001e00b80030a16001c00881a103e9004600180170a160044019801302fa00c406c86bf08a610cc0988d2902be16bc2d3816f025e197401d4031823e024a009c0330006005c0038031145213ec008831f09f2142c26e80128067004400180170a1600ac049811f0006005c018850b0056024c06980108063004408e8003000e13ec06480108027155407a852d1b1e110423940118006001c008818f002e16fc009838f047a019412084fb0a16156c1f683bf0f2e1b0408883290b29004e0018007002208f402640118006001c10880170a1601f401585450022077c0098039010a09d41df85dd04a216f45f4840d185d004e03e81df01e2031a008c0170006142c03e8186800f000c00b850b09ba05dc0088033031e125402081a9038200f427e8321002603ec03f8081023e16fc01c8051041e006c04880ad01560aac02c85451a820d6c1d48535051612741f6803b00be001c5e38bad178a2efc5e08ba717860a5417780bb025e202a003c007008630b45e78c2b006211ec1778604800f30bc6458c7917ba062402b8825057600d4092800680bf31ac634805f05de319a02cc2ab0566232403b808904a22f1c5178a2d178a2efc5e08337052a153c02c8bc2811309fc53b8a7b185e3094305854f08721ae401d8139025e2f3a03bcaaf155a2ee46358c6918c21e0419b81430a9e0166177898c80a300e40288c1d177231ac61f8c61094233142a785cb0d4617cc23c82a718e20a1c3c0405181b6085c60b8043176100e65c18b6900722e6a009c003002e13740198495007a004402081a9031e05dc009805901de03d422080a91b1e0d6c30f88c904ca03345c140138006005c0198495002201040d4818f02ee142c26e85bf00a2) (ReplayFast.packedGroup 6 0x21436486c71a82107c04d40018aee109400f80830006003c0be821105721ad435b86df0bfa164c20f888d000200660d084d100b9000644180fb0422114c08e829d04d6006444d8895000206f40658b668137236c3eb88e511760064470401f8106007c13f408f82fa003a046c27f0107060c007407190662684047893a80db1b9407080e3107d01ae3a687390bde1c92031c0df0ce1010e630854f18d500be3a5805f0f59003e0078043005e0fa40734059898e2a0a017c00f008600bc0d0811500b22bf428e8d4d018d0166269805880bb1bc42894059889e0f9c68d8435117e14543a786f109ba013c170402f8302003e00780430342134448d8a8d030a056c3bd400f830a010c0d08059003e003c3d5899f13b223d44c2853d010604542af8d63027e037c4da8371000616bc2d8856d097e17ac0178137051a09dc155829b04860554129825914562eba017c03b02461472007c04300b2007c0d0800f022a00bc09b8a31051a14bc1558245048613b427d8575090a1eb438d805d0ed228ac2be85070ff60b941b2402f826200ba02ec8f7138605c44e7402f807601ac2ba88ff024a00bc31240598086068413f84d1123607d402e816315c5010e02c8063030201b402189190fba22b42ba8839122e023401d404380b2018c0c0806d00e219641998043027a023401d812f10721d3445888af0e76331c317408d866619640078119023d010e3e287250fc21f7c09f80b3008605b41ba856f0ada04ac19a859f007501c6089810b1072014a036c0630302016439c884d0f6220dc09e885b0ea6157c32c833307d221440468697109e1dec1ba884d0a7a212c0dc8d7501be16cc2db859b0cd2045c2b982531621018e02c8453030a000c007802b01ba0efc2b3856d01e600ec02f837f0da222dc48a893b027e35d41b885af09fe140c25f892f083e24841e7842901ee0b6c493405980c6060405f8afd0076043404d83e906661dec04681b902ce12dc038812f085a01640368839015e235438188d2815f0a7468a856d164d01660a287890f0e1d44077805880e3043404d83e90ef606e4199836b011a003c057807101a21f24344840504ce2c7a068c15f01a101c63fe880b0ac2099c0388b1e81a31dec0dc808d02ce12dc64e85b10c0203443ff88010d220f2a068c77b0372099c0d68c1d0ade15b40ab40af86fe1ca439387230e6a1cb439581ad079e0b1c07b8b0f05da30da04dc09b015e034406d812911b1036e0978433027a0a7468a87d90ada03c463040d180da04bc09d808f194205b44ca40af82861924088409b81a20194084815f193a25242d885b301be17ac2cd85d7053e098441a84ff0a06209c1fc89431046036c40d4063830a003c00180bf0ade15b404d83f10ef606e409680630eb2233446b86c304ce06b4100814c80c702fc001800f01360fc43bd81b9025a15b42b3856f029e03cc01d806312ce1bac13380df029a14b467e857d015e03d45de406382be11141f8877b193a16bc031830f02ae15c44c3814d06e214cc2968cfd09fe32dc2be820a82af099c06f81ad18422eac61184f50c3633f20a7c3f10ef619ec3d6870f0f1a05341b88cfd0a0613d405787a0825b03cc02f409b817e000c2b382110c3e232400f80b901ca2b1c06f83a70b66175c2cd85b10bd616dc2d7815f088a099c21981ad053e098412f89d909fe1404281809b00c6100401d837d0c7629ba04dc9cd061e026c6ad8205136a175403889510579007e00f80ec817f053c0c0812d0666055c1f4877b0cb202fa08cc3e90ef61b9c05d857c817f02340dc80bf107a046443587b710fa21ec09d80df1aea01b41ba8a46817f059c25b816100da0a745858b270fee06b42b680bf10da21bc17c803a82c31ed43dc8267035a01c458441578e421d2c39f87410fde0f6c026873c829f053c0c2415583aa091427d8484829f04b41f8877b001e000c06081b90ade1ddc1338705029e055402d8c2082ab1c2c61084f50751053e08e81ad0edd05362c1838f0297321c63b81cb187104b613f81810d1e1dac0968575110221dc2da8844825b04b44414145827a0a74047814d0d1a1d520a1c2a3053a1e3a078c0f1119d04c6095851c825b1f0c43c8847023a0a7418985b10b4617ac1d28a70825315d446d412591ee017c423412382560e4208fc0bf0491034640a85751025003e00e800f031e064c51480d109f6091208ec879035a220a08cc73f04ce21aa089c8b90aea22ea088c46b0eb9043668d84fb086e1a72085c7e70aea1fa2084c7d70aea1f52078c2670eb50396035899e81a715dc42340c982be26844c38add13b101ce43088a280d715d44d040658e6a15d43994061889601e400fc06100be04dc50c83e5070202e40be806514620684533852f0556090c12284fb090a1da43fd801f041213140fa815512a5019602f8061026e03cc0be80b90af60e041f2806702be109c0698577193a26243d7893d1982099c06f81ad0c7230745e68bab069205a407a89b716ca252c3c540618192018402f8381089602e42bb8abb000615b42b7869910121a6c40a83e30a6a350459f80670fd20e3c0d68c3880c3112c03c844b030a112c09d83d700be15ec2bb80030ada15bc04283ab0c2e16c42d1806101a6232438e871f138a0dcc1b489b713a201940de847100560a740d6814f1852)))) (q (q (ReplayFast.packedGroup 6 0x152c0f182f1049e01ac269877c800f060c014800112be075402181130176142c57e804f092a014c0c080d9017a001c10a8b6f16e62dd42a581e3021e16a4035828b09a6038401f400783aa044c06c802316d62e045c68b870a9616b41438007168a029450b80f3098a022205ec22d04421eec6208c43187a02b615180aa8087010c056822d044203742a78c3c8087010c2cc821719be3142056c0ad170208545b740ad815a153c10a8b888177060c014800112be089400885110b86139c28440ad8a9e2dda049c4e100a10246053812c810f00a44af407f818a000203bc0c3000101b60c980ca80cb04f4000405181de0002020c3c1015900fe307872d058e1caa01ec4090d0500a601e80290cb2060c01f87490002014c15b83f70eb500fe2ba80290cb200fc0c187ae807f00f401481830e96014c29385ef0eb900f601486590306060403240338cee2c02018c005006208541118ab880632ab410c8ad48053346c01480fb062a10dc57e8cf9076a0bfa014c0fb086e196457e8cf91a360fac000802900660e7401d842b007a00c444588df025e0adc0284031873a03ec07a806f007e226447580b1056e04ec018403f86de2f145d982b7042a229c0498876807b20d4413881b0f821f54403815f008100ce07d8001086e33e41f58d1b01ea00cc03b806d007e0dbc01e406d978a15d415b87c28067346c57e803b0a4e03340198265107621b41ec8870806703ec03680f5176e15d42a7889b0066223203bc4e510061f22024c4ab00fd00a621b8115012200a40508049023500a608a8437068e04b465483e707be1502008c011062a000465483b5023d00460148001022a2bf408f803b05ce0b7c309818106c2139c0aa800b1ab20b4c4af851501e21254008849116ba18ac2a48ae50282033c05e40298326000408a895f15fa047c01d83b505ce0b7c3098655030203f41b084ff09ce05546ac8087005201dc00b848f0256149405d876b056e04044ab8adf0f3d04062af846b0bde0dc439440fd8a16041a014c15302ad005e00b81330052040457a401781fa005a0abc237001e257c0248d1282a7138424480f0820f0d8c20383608137026c15a4029805211d4099402988ea00a2065c4a5019504166af81530c990406083810115d903f608280fc802f29f40878016819b04bc2418cb1019903f623a8a7d01fa2e1a0aac4e701dd053e24a80f307a9053600a8cbc82970844230400f8422003a000c00102ed00561088014828b08446b4400d842200320a1c211078504fe108849e827b084413c40c584220312061c211018504c61088d34825b084458c412b84220c12094c2111165049610885908247084433c411f842217ea08ec21119a1046610887b2822f084416c411584221132089c21108210446108855c821b0844455410b84223572084c211128903de1088cca81e708440d440f1842213f206ac21101a903be108820e804b08340124019850e0a1400c4077800205dc1cf807681cf0014073821504262972073caad0436295a072c0e516fe08545b640e5845a088461d40e181c2036606c822d042a2baa070c0e5045a088407040e58cda08545b781491699038661e814917a103765c482211889036657682211629035e06b80d918e9035e10a822f18b101de01d801f81ae007c116822f17462e941c58b52803316b400c89ff017a085c5e9838b1899007e03b82390281006600c801f0281036e0c1802a81b3088c62240d793fe02f41188bdf191a0e2c64c40d195762af2065c4e70109032603e8183108501f60c180788043008403e4069804201a201ac0210069031e01083a8817f00841ad40ad804202b205dc02106b102e601083b68167008431340af8042107204dc02102c9023e0108cfc811b008465b4089804232e2042c02108e50096010802480f3000403c4083842a2bfa040c0d701c901c65588abf1485019e1ca843a8047064c0c78a290361008629b8023004215ec58140238042257438c40218882060c22080fb004600040bb85ff00e21bcc01d80210d861ac415b83f680471104011817d0d35008e1608023058615dc36186eb00ce1ac409f855f02be05d2010c0210e1501c6000846d08c6349427e822480cf1bac29e871a80bb08fc592404d8556171a00fc215169a0e2c5b94019845a08845e8838b1881003e11b85d3043d0006026801f000202e40418019000615bc2b3856d00ba003c03886eb0dd2235c48a883900760e0429a8b3f07c60e3c033814a80e3020c001856d0ace15bc00f8001027a01c414e83bf116e1b44367883906e200ec2818535167e020449740719a1600ec29a83e3017603642a98555190e19042be400f8032003c0be8001010623dc4d0898700e224ec0af829d0076022414c405d801e05f4000808310221a5434987d31066107c6b18371103216bc27f84bf10ca2084214851100760e3c59f404d803e0004041804d00ba157c2ba88f50e321c5c4c2899f0bda0dc42d884ff107217ac01d8633127204542888513034213d42628473050614bc147405d91ee26844ec813f0bda14ec15083dd0b621f1c06485eb025624ec14b827714cd01360008083011e2af200fc0010106210c04680830002003c0be87bf0d5e1ac420f888907b621fc09f88750032215c02688a4800315dc007801f02fa000402f80610a6a) (ReplayFast.packedGroup 6 0x8bc60c8bb5004619f2019c00300020074011856f0e1e00e402b80e90eb900962b184190812063c07a8523015d008e0318577008500160038009067e199c19e8495002e063c00081850232276c04f803b000a010402c83f10aae0a1c04440058232027c19f833d13b60ce424a84f3000a103c15a861f11920a1c142826500e9001608c809f031e00140598415055e131401184170521005e03e8007800e00a40038001002e06140128033012e034a019c1a5031e0184279806b04fd00960c28019034606940c78001010600cc148813500b2355c046808f004a026a019c0010516000c15b8d4100e5009e013861e800f00240038017802e1d7c30f4017800e00043068019044a005c013897909a201942864027800608940fe88c9012a020413280df02f616cc2eb825f052a2dfc11c8c5e802f00040898514800f00041128515000e026408980168047056453281510965006600c82ab04490066004800105560ab415780370afe0cdc00c401d977a088c5d7401580260a32006c31514e5001e029802900020adc0048007000213bc01c879e800f00040018183000e00a44af8b9d15ca0ccc57e836b001a3234345894d00720994636400d800201ec01c8956800b0514006808b0232011c04d80a3050a0a1c013800480270a2c00a81d509c21244078801d0052008c02880a71ab2004c0be827f0c3e00ae46480950162031200ec28b002a0754270849101e203bc1cb839500dd004e0358012802b0054145846f003a124407880290262064c2e78003032202740908a9d0066074404b869e802b124414580150056011433385c70092137c279812912be0354033839502fe3562024c28b0b8e124400a802b010a146c024852f01e2190c093817d14a1012608e833f01e100ae1c280e70326138404240158516199c00a85c701ce00a40018049013a02ac20b81370726173c02e84c3094e1314082803303a200aa02ec04900b902ae00a84c10516012401481f501f202aa04cc115014e0434246406d8aaa134404c8111028e1324036828e81331324268834f01e60264025829081331324112806d850601b4288409581da2b1a043c50f044901f6043800080f702c4209403180520024112402f806200ba02bcc47177a308404c825700ae12840758597198901c603d8a6300e231da03dca63045e085462d407184463122002c0050d7608540384075948a2b041c58ab28033000403a8019007501d621c83a080df0284698405987e20162035c3f1018d015600580f28023004404a822d0466295a029c74b0073000402a80530da6187c00380290012257c572803880ab00c400087210e120adc014800912be1eec56f872c80a7015400080290012257c199805315fa183c1b588390e8613bc3508c8d174608b463940558002025c060405392be1cdc03586850ea9013e004851080732b843ce40318062000415b8181000500c62bb81810e8d009e1c080050062214c0134037800a009e0138a0d042a281a013c221042e2ab2008c0c30129002600480bd007200040ea8011002a052c013817d030600dc02980030dbe144c2688113009e0382029c037007202f40048011000200540a58763004d00de01c80bd001200440008015029601f4013c1d5000200dc572802703020ccc3dd8cd7118600ec02980b1016e20e43aa405383aa335c02988c30f76008c02a88850e8601bc03a856d01b216b408980b880eb22143dd874300de01d458e81130a2501d610b80ff162e286c5d84055816a1a82029c66b042e08b46264027804e025c2bb8895016a030201bc001000e15ec013c351112202d43a3401980320752008c039017a075424a80110001002600080cd0012004626e80f08013009c01c80bd000200dc065800900220704289811303da014c251805501ca0a1c2b685ac80ab000406c8295036a172c2f982a5054e03842a5828b0b59014e02a8b62806f00dc5bd40278072002406580030306001c0008513117e014c26881130daa01ec3438b96801300e405e80cb0002013c06680f3028600540008011001206ec0688037004e01565b2821516d1009e0008011004e1e9c0e880d8806f033c5c64027804e000412c884b056e2e0c5a88af1006e052402a85cd0fb6162c0be8a17020601d2068cb7b16e22dac5758b6303a2094c15b884a819f08545cf40cd892a032e05e803903a902f6270800114b602f2062c265126102f600084e1022e02f2061ca07044e27f205ec2ab051d01760fa80f9005500e600080390242257a01cc00112be017423481830072137428984d1015902ee04b8896815b0004041c09704fd0176000895f024a048c0c18015029601742e7808314fe000c01981bb013a0744055c09708a5020e0008125002a052c041805d89c20174042804509220a4a041c00112be048c00085cf030605f406880810ed20a7406d40338066089c0418b00814b0abc156864280c7018c46680e311d101ae15b8736809f125402580f28087196c47680e311a100fe08a860a80232dbc5c082151725001e05d818300520004003801109c203c40a684890a25001e0298afd0176060c014800112be06040ea804f0086142c0898007007e1eec0358c6918c2319c0568b1c80d7085c6258c4d189e2c5c0f180aa807f07540008043022601ec5c98b83172e2e7c5b88b9915e2)) (q (ReplayFast.packedGroup 4 0x11a419f8339067a35fc005800f0a5a00242798021017e25e42838cbe801f00146a08468801702b4003c18300050016002800700020574004866701ce029400a828e800f0574001817d00020754008834f0556024c01f80090016006c21c8139051900160008147069e0284084400380060004002804d05560ab415780e7028e07543218008800b0a341478013069e0114007400380060004003848f01e6005c005805109ce013c0028001000e000c088801701ee01a41a24007802e0014001801d003e001c0a7800b0125007e0018005003a0024003c001010e1554003849900a9007600180770009005e001800500ee00c4002800300ee063c0c2822500b60024279806a800b0014001801708d20064004814f000203dc016803d030a285c4ed802f005609fa00bc0030002005c24c8005027e0a1c00e4017800a000400b808b00320076013860c802f02a403840058002000c014895f000a00a4004800101ee230c24c8a1f01e6002c003c05104490016000802912be002400180f7118600ec0c0801f044a012c6ac80f308be0142001c0070002000c04f81188007001c0458005002e001c023800100460ad41438d410006187c464809504ca037c085801c8047005c0c78005034a023401280010006070426280d70a1a12c42838033042a) (q (ReplayFast.packedGroup 3 0x1400780190002106420d81150569000e002800f0032000c20c841b00fe0ad2001c007000a002c00884f3031e000c01a80ac80170044002800f0032000407b802d007a0d0a001c007000a003c001801109e6125400c818f02fa00040058343007a10e4048803b015a1dd426880bf0a26003427f80130176032404b8007000605f43bb86df10fe22944448aa10fde14f41ab4013800605f4003803b0eea017c3bb857711062234423889b05ba0c44550400b800a063c00583ed018d004600780050002089400880f7021214446c385c3041a0b2c2844011868a003e00380ad001e00143af8076801f00140c780030012) (ReplayFast.packedGroup 1 0x1c00682b30562002c0018009000a063c000801104fe01b4007849908760ecc06384e70a2100460038078801f14d4036400d8006002400782248017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19399 : (runProg 6 (evenMask 217) (s19399,get4 s19399 0) p19399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h88 h90 h92 h93 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u96 (R u93 (R u90 Z1546 90) 93) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u95 := (R (R u96 (R (R (R Z1673 u88 88) u92 92) u94 94) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1677 u88 88) u92 92) u94 94) 96) u128 128)
  have u31 := (R u95 Z1572 95)
  have u91 := (R u96 (R u95 (R u93 Z1599 93) 95) 96)
  have u87 := (R u96 (R u95 (R u93 Z1600 93) 95) 96)
  have u79 := (R u96 (R u95 (R u93 Z1601 93) 95) 96)
  have u127 := (R u96 (R u95 (R u93 Z1602 93) 95) 96)
  have good : Claims4 f s19399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4971 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1064 u29 29),Z6048,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u45 Z2312 45),(R Z7430 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3620⟩,⟨⟨Z186,(R (R Z5135 u78 78) u91 91),Z186,Z186⟩,⟨(R u93 (R u90 Z1286 90) 93),Z6392,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u49 Z2529 49),(R (R Z7737 u92 92) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z4048 u127 127)⟩,⟨⟨Z357,Z5322,Z357,Z357⟩,⟨Z1879,(R Z6781 u88 88),Z1879,Z1879⟩,Z2802,Z4628⟩,⟨⟨(R u96 (R u80 Z822 80) 96),(R Z5574 u87 87),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6972 u88 88) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3322,(R Z4821 u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5031,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z6116,Z1103,Z1103⟩,⟨(R u45 Z2330 45),(R Z7508 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3690⟩,⟨⟨(R u65 Z226 65),(R (R Z5182 u78 78) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1423,Z6436,Z1423,Z1423⟩,(R u49 Z2579 49),(R (R Z4136 u78 78) u87 87)⟩,⟨⟨(R u80 Z390 80),Z5385,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1943,(R (R Z6823 u88 88) u104 104),Z1943,Z1943⟩,(R u113 Z2934 113),(R Z4733 u78 78)⟩,⟨⟨(R u90 Z920 90),(R (R Z5701 u91 91) u127 127),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z2206,(R Z7007 u94 94),Z2206,Z2206⟩,Z3433,Z4884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5067 u78 78) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z6184,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7571 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3794⟩,⟨⟨Z273,(R Z5214 u79 79),Z273,Z273⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6488 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2659 120),(R Z4232 u79 79)⟩,⟨⟨(R u107 Z542 107),(R Z5425 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1990 u104 104),(R Z6872 u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u107 Z3033 107),(R Z4759 u78 78)⟩,⟨⟨Z989,Z5829,Z989,Z989⟩,⟨(R u107 Z2236 107),(R (R Z7128 u92 92) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3495,(R Z4918 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5095 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1173 u31 31),Z6324,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u113 Z2508 113),(R (R (R Z7643 u88 88) u92 92) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3875⟩,⟨⟨Z309,(R (R Z5284 u79 79) u127 127),Z309,Z309⟩,⟨(R u107 Z1818 107),(R Z6664 u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2714 113),(R Z4392 u87 87)⟩,⟨⟨(R u45 Z627 45),(R Z5502 u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z2046 u104 104),Z6944,(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4785 u87 87)⟩,⟨⟨Z1005,Z5960,Z1005,Z1005⟩,⟨(R u107 Z2270 107),Z7276,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3550,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4978 u87 87) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R Z6056 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2316 109),(R Z7454 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3639⟩,⟨⟨Z190,(R Z5160 u78 78),Z190,Z190⟩,⟨(R u90 Z1343 90),Z6406,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u113 Z2549 113),(R (R Z7776 u94 94) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4088⟩,⟨⟨Z365,(R Z5333 u87 87),Z365,Z365⟩,⟨(R Z1886 u104 104),(R Z6794 u88 88),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R (R Z2839 u87 87) u127 127),Z4656⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5585 u87 87) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2155,(R Z6977 u88 88),Z2155,Z2155⟩,Z3353,(R Z4841 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5041 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,Z6128,Z1107,Z1107⟩,⟨(R u45 Z2334 45),(R Z7529 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3710⟩,⟨⟨(R u65 Z233 65),(R Z5193 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1439 u26 26) u32 32),Z6444,(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,(R u113 Z2604 113),(R Z4164 u78 78)⟩,⟨⟨Z455,Z5394,Z455,Z455⟩,⟨Z1956,(R (R Z6842 u92 92) u104 104),Z1956,Z1956⟩,(R Z2970 u26 26),(R Z4739 u91 91)⟩,⟨⟨Z932,Z5793,Z932,Z932⟩,⟨(R u43 Z2216 43),(R Z7073 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3454,(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5073 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z6198 u94 94),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7576 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3800⟩,⟨⟨Z285,(R (R Z5221 u79 79) u127 127),Z285,Z285⟩,⟨Z1754,(R Z6556 u92 92),Z1754,Z1754⟩,(R u120 Z2665 120),(R (R Z4252 u79 79) u127 127)⟩,⟨⟨Z579,(R (R Z5453 u91 91) u127 127),Z579,Z579⟩,⟨(R Z1995 u104 104),(R Z6895 u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u64 Z3063 64),(R Z4765 u78 78)⟩,⟨⟨Z993,Z5840,Z993,Z993⟩,⟨(R u107 Z2241 107),(R Z7141 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3501,(R (R Z4923 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5101 u78 78) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1213,Z6340,Z1213,Z1213⟩,⟨(R u113 Z2513 113),(R (R (R Z7654 u88 88) u94 94) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3886⟩,⟨⟨Z320,(R Z5293 u79 79),Z320,Z320⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,(R u113 Z2726 113),(R Z4494 u91 91)⟩,⟨⟨Z688,(R (R (R Z5531 u87 87) u91 91) u127 127),Z688,Z688⟩,⟨Z2051,(R Z6950 u94 94),Z2051,Z2051⟩,(R u62 Z3167 62),Z4793⟩,⟨⟨Z1009,Z5980,Z1009,Z1009⟩,⟨(R u107 Z2274 107),(R Z7402 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3572,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4997 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z6076,Z1095,Z1095⟩,⟨(R u109 Z2321 109),(R Z7458 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3668⟩,⟨⟨Z194,(R Z5167 u78 78),Z194,Z194⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z6416 u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u113 Z2553 113),(R (R Z7782 u94 94) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4100⟩,⟨⟨(R Z374 u16 16),(R (R Z5339 u87 87) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u45 Z1892 45),(R Z6800 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z4676⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5681 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2178,(R Z6983 u94 94),Z2178,Z2178⟩,Z3376,(R (R Z4848 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5048,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,(R Z6148 u104 104),Z1111,Z1111⟩,⟨(R u45 Z2338 45),(R Z7535 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3719⟩,⟨⟨Z261,(R Z5200 u79 79),Z261,Z261⟩,⟨(R u95 (R u93 Z1506 93) 95),(R Z6466 u88 88),(R u95 (R u93 Z1506 93) 95),(R u95 (R u93 Z1506 93) 95)⟩,(R u113 Z2614 113),(R Z4172 u78 78)⟩,⟨⟨Z477,(R Z5402 u127 127),Z477,Z477⟩,⟨Z1965,(R Z6851 u94 94),Z1965,Z1965⟩,Z2986,Z4746⟩,⟨⟨Z958,Z5804,Z958,Z958⟩,⟨(R u107 Z2226 107),(R Z7098 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3463,(R Z4905 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5080 u78 78),Z88,Z88⟩,⟨Z1154,Z6296,Z1154,Z1154⟩,⟨(R u49 Z2490 49),(R Z7600 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3816⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5234 u79 79) u87 87) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1778,(R (R Z6578 u94 94) u104 104),Z1778,Z1778⟩,(R u120 Z2672 120),Z4296⟩,⟨⟨(R u80 Z592 80),Z5482,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z2018,(R Z6908 u94 94),Z2018,Z2018⟩,Z3080,(R (R Z4772 u79 79) u91 91)⟩,⟨⟨Z997,(R Z5851 u127 127),Z997,Z997⟩,⟨(R u43 Z2245 43),(R Z7215 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3519,(R Z4931 u79 79)⟩⟩,⟨⟨⟨Z160,(R (R Z5108 u78 78) u87 87),Z160,Z160⟩,⟨(R (R Z1225 u32 32) u56 56),(R Z6356 u88 88),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u113 Z2518 113),(R (R Z7658 u88 88) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3985⟩,⟨⟨(R Z348 u79 79),(R Z5300 u79 79),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1850,(R Z6722 u94 94),Z1850,Z1850⟩,(R Z2757 u56 56),Z4592⟩,⟨⟨(R Z695 u16 16),(R Z5561 u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2058,(R Z6962 u94 94),Z2058,Z2058⟩,(R u62 Z3176 62),(R Z4799 u87 87)⟩,⟨⟨Z1031,(R Z5996 u94 94),Z1031,Z1031⟩,⟨(R u107 Z2278 107),(R Z7414 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3583,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5024,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,Z6092,Z1099,Z1099⟩,⟨(R u109 Z2325 109),Z7497,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3680⟩,⟨⟨(R u1 Z206 1),(R Z5175 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1385 u31 31),(R Z6428 u104 104),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u113 Z2557 113),(R Z7792 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4118 u127 127)⟩,⟨⟨(R Z379 u16 16),(R (R Z5362 u91 91) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u109 Z1925 109),(R Z6812 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2921 113),Z4700⟩,⟨⟨(R Z904 u26 26),(R Z5687 u91 91),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2202,(R (R Z7003 u94 94) u104 104),Z2202,Z2202⟩,Z3392,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5058 u78 78) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,Z6164,Z1115,Z1115⟩,⟨(R u109 Z2360 109),Z7562,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3758⟩,⟨⟨Z268,(R Z5205 u79 79),Z268,Z268⟩,⟨(R (R (R Z1540 u26 26) u29 29) u32 32),(R Z6478 u88 88),(R (R (R Z1540 u26 26) u29 29) u32 32),(R (R (R Z1540 u26 26) u29 29) u32 32)⟩,(R Z2650 u56 56),(R (R Z4200 u79 79) u87 87)⟩,⟨⟨(R Z507 u78 78),Z5409,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1979,(R Z6863 u104 104),Z1979,Z1979⟩,Z2999,(R Z4752 u78 78)⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z5817,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u107 Z2230 107),(R (R Z7109 u88 88) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3488,(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5085 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,(R Z6304 u88 88),Z1161,Z1161⟩,⟨(R u49 Z2496 49),Z7623,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3854⟩,⟨⟨Z300,(R (R Z5255 u79 79) u91 91),Z300,Z300⟩,⟨Z1782,(R Z6592 u94 94),Z1782,Z1782⟩,(R u49 Z2688 49),(R Z4366 u127 127)⟩,⟨⟨(R u80 Z604 80),Z5494,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z2038,(R Z6937 u94 94),Z2038,Z2038⟩,(R Z3102 u92 92),(R Z4779 u79 79)⟩,⟨⟨Z1001,(R Z5867 u127 127),Z1001,Z1001⟩,⟨(R u43 Z2250 43),(R Z7234 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3545,Z4937⟩⟩,⟨⟨⟨Z165,(R (R (R Z5114 u78 78) u87 87) u127 127),Z165,Z165⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z6367 u94 94),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u49 Z2524 49),(R Z7700 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4020⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5311 u79 79) u127 127),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1863,(R Z6742 u104 104),Z1863,Z1863⟩,(R u120 Z2773 120),Z4612⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5567 u87 87),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z2067,Z6967,Z2067,Z2067⟩,(R u64 Z3270 64),Z4810⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z6032,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 Z2306 45),(R (R Z7424 u88 88) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3601,Z4963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4972 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1065,Z6050,Z1065,Z1065⟩,⟨(R u109 Z2313 109),(R Z7432 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3632⟩,⟨⟨Z187,(R (R (R Z5137 u78 78) u91 91) u127 127),Z187,Z187⟩,⟨(R u93 (R u90 Z1287 90) 93),Z6396,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u49 Z2530 49),(R (R Z7738 u92 92) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z4052 u78 78)⟩,⟨⟨Z359,Z5324,Z359,Z359⟩,⟨Z1883,(R Z6783 u92 92),Z1883,Z1883⟩,Z2807,Z4640⟩,⟨⟨(R u96 (R u80 Z823 80) 96),(R (R Z5576 u87 87) u127 127),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6973 u88 88) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3325,(R Z4823 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5033,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,Z6118,Z1104,Z1104⟩,⟨(R u45 Z2331 45),(R Z7510 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3694⟩,⟨⟨(R u65 Z227 65),(R Z5184 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1433,Z6438,Z1433,Z1433⟩,(R u49 Z2588 49),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5389 u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1944,(R Z6824 u88 88),Z1944,Z1944⟩,Z2942,(R Z4734 u79 79)⟩,⟨⟨(R u90 Z923 90),(R (R Z5706 u91 91) u127 127),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u43 Z2212 43),Z7018,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3434,(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5068 u78 78) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6186 u88 88),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7572 u88 88) u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3795⟩,⟨⟨Z276,(R Z5216 u79 79),Z276,Z276⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6534 u92 92) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2660 120),(R Z4236 u79 79)⟩,⟨⟨(R u107 Z547 107),(R Z5426 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1991 u104 104),Z6879,(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R (R Z3047 u91 91) u127 127),(R Z4760 u78 78)⟩,⟨⟨Z990,(R Z5831 u127 127),Z990,Z990⟩,⟨(R u107 Z2237 107),(R Z7138 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3496,(R (R Z4920 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5096 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1202,(R Z6328 u104 104),Z1202,Z1202⟩,⟨(R u113 Z2509 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3881⟩,⟨⟨Z310,(R Z5286 u79 79),Z310,Z310⟩,⟨(R u107 Z1819 107),Z6676,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2718 113),(R Z4404 u87 87)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5507 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z2047 u104 104),Z6946,(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u109 (R u93 Z3151 93) 109),Z4790⟩,⟨⟨Z1006,Z5972,Z1006,Z1006⟩,⟨(R u107 Z2271 107),Z7398,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3553,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4993 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z6064 u92 92),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2317 109),(R (R Z7455 u94 94) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3641⟩,⟨⟨Z191,(R Z5162 u78 78),Z191,Z191⟩,⟨(R u90 Z1353 90),(R Z6410 u92 92),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u113 Z2550 113),(R Z7777 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4092⟩,⟨⟨Z366,(R Z5334 u87 87),Z366,Z366⟩,⟨(R Z1888 u104 104),(R Z6796 u92 92),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u120 Z2867 120),Z4664⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5674 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2175,(R Z6978 u88 88),Z2175,Z2175⟩,Z3357,(R Z4843 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5042,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z6132 u92 92),Z1108,Z1108⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7532 u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3712⟩,⟨⟨(R u65 Z237 65),(R (R Z5194 u79 79) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u95 (R u93 Z1503 93) 95),(R (R Z6456 u88 88) u92 92),(R u95 (R u93 Z1503 93) 95),(R u95 (R u93 Z1503 93) 95)⟩,(R u113 Z2605 113),(R Z4166 u78 78)⟩,⟨⟨Z459,(R Z5396 u127 127),Z459,Z459⟩,⟨Z1957,(R Z6843 u92 92),Z1957,Z1957⟩,Z2975,Z4742⟩,⟨⟨Z936,(R Z5795 u127 127),Z936,Z936⟩,⟨(R u43 Z2223 43),(R Z7083 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3458,Z4895⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5074 u78 78) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,(R Z6200 u94 94),Z1149,Z1149⟩,⟨Z2435,(R (R Z7588 u92 92) u94 94),Z2435,Z2435⟩,Z3810⟩,⟨⟨Z289,(R (R Z5229 u79 79) u87 87),Z289,Z289⟩,⟨Z1755,(R Z6560 u92 92),Z1755,Z1755⟩,(R u120 Z2666 120),Z4280⟩,⟨⟨(R Z587 u16 16),Z5475,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1996,Z6902,Z1996,Z1996⟩,(R u64 Z3065 64),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨Z994,(R Z5842 u127 127),Z994,Z994⟩,⟨Z2242,(R Z7142 u94 94),Z2242,Z2242⟩,Z3503,(R Z4928 u79 79)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5103 u78 78) u87 87) u91 91),Z141,Z141⟩,⟨(R Z1222 u32 32),Z6350,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u113 Z2515 113),(R (R Z7655 u88 88) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3976⟩,⟨⟨Z323,(R Z5295 u79 79),Z323,Z323⟩,⟨Z1837,Z6718,Z1837,Z1837⟩,Z2731,(R Z4496 u91 91)⟩,⟨⟨(R Z692 u16 16),(R Z5553 u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z2053,(R Z6959 u88 88),Z2053,Z2053⟩,(R u64 (R u62 Z3169 62) 64),Z4794⟩,⟨⟨Z1018,(R Z5984 u88 88),Z1018,Z1018⟩,⟨(R u107 Z2275 107),Z7406,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3575,(R Z4952 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4999 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z6077 u104 104),Z1096,Z1096⟩,⟨(R u109 Z2322 109),(R Z7459 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3671⟩,⟨⟨(R u1 Z195 1),(R Z5169 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z6422,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u113 Z2554 113),(R (R Z7783 u94 94) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4102⟩,⟨⟨(R Z375 u16 16),(R Z5357 u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1913,Z6801,Z1913,Z1913⟩,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z4690 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5682 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2197,(R (R Z6992 u92 92) u94 94),Z2197,Z2197⟩,Z3378,Z4868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5050 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z6152,Z1112,Z1112⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7536 u94 94),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3735⟩,⟨⟨Z262,(R Z5201 u79 79),Z262,Z262⟩,⟨(R u95 (R u93 Z1507 93) 95),(R Z6468 u88 88),(R u95 (R u93 Z1507 93) 95),(R u95 (R u93 Z1507 93) 95)⟩,(R u113 Z2616 113),(R Z4180 u78 78)⟩,⟨⟨(R Z480 u26 26),Z5403,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1967,(R Z6852 u94 94),Z1967,Z1967⟩,(R u90 Z2987 90),Z4748⟩,⟨⟨Z959,(R Z5806 u127 127),Z959,Z959⟩,⟨(R u107 Z2227 107),(R Z7101 u104 104),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3464,(R Z4906 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5081 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z6298,Z1155,Z1155⟩,⟨(R u49 Z2491 49),(R Z7601 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3823⟩,⟨⟨(R Z297 u78 78),(R (R Z5249 u79 79) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1779,(R Z6584 u94 94),Z1779,Z1779⟩,(R u120 Z2673 120),(R Z4312 u127 127)⟩,⟨⟨Z593,(R Z5487 u127 127),Z593,Z593⟩,⟨Z2020,Z6913,Z2020,Z2020⟩,(R Z3099 u128 128),(R Z4775 u79 79)⟩,⟨⟨Z998,Z5854,Z998,Z998⟩,⟨(R u43 Z2246 43),(R Z7218 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3521,(R Z4932 u79 79)⟩⟩,⟨⟨⟨Z161,(R (R Z5109 u78 78) u87 87),Z161,Z161⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z6364 u92 92),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u113 Z2521 113),(R Z7669 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3987⟩,⟨⟨(R Z349 u87 87),(R (R Z5302 u79 79) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1853,(R Z6725 u104 104),Z1853,Z1853⟩,(R u120 Z2763 120),Z4596⟩,⟨⟨(R Z697 u16 16),(R Z5563 u87 87),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z2060,Z6964,Z2060,Z2060⟩,(R Z3237 u31 31),(R Z4801 u91 91)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6012,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2294,(R Z7417 u104 104),Z2294,Z2294⟩,Z3585,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5026,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,Z6096,Z1100,Z1100⟩,⟨(R u109 Z2326 109),(R (R Z7502 u88 88) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3682⟩,⟨⟨(R u1 Z213 1),(R (R Z5177 u78 78) u127 127),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1386 u31 31),Z6430,(R Z1386 u31 31),(R Z1386 u31 31)⟩,(R u113 Z2558 113),(R Z4120 u127 127)⟩,⟨⟨Z380,Z5382,Z380,Z380⟩,⟨(R u109 Z1930 109),(R (R Z6819 u88 88) u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2924 113),(R Z4708 u127 127)⟩,⟨⟨(R Z905 u26 26),(R Z5693 u91 91),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2203,(R Z7004 u94 94),Z2203,Z2203⟩,Z3395,Z4878⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5059 u78 78) u79 79) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,Z6176,Z1127,Z1127⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7567 u88 88),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3760⟩,⟨⟨Z269,(R (R Z5207 u79 79) u127 127),Z269,Z269⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6480 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2651 u56 56),(R Z4220 u79 79)⟩,⟨⟨(R u43 Z519 43),(R Z5411 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1986,(R Z6869 u104 104),Z1986,Z1986⟩,(R u43 Z3009 43),(R Z4753 u78 78)⟩,⟨⟨(R Z985 u87 87),Z5823,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z2232 107),(R (R Z7112 u88 88) u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3489,(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5087 u78 78) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1164,(R Z6312 u92 92),Z1164,Z1164⟩,⟨(R u49 Z2499 49),Z7628,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3861⟩,⟨⟨Z302,(R (R (R Z5257 u79 79) u91 91) u127 127),Z302,Z302⟩,⟨Z1784,(R Z6594 u94 94),Z1784,Z1784⟩,(R u49 Z2694 49),(R Z4368 u127 127)⟩,⟨⟨(R u80 Z609 80),Z5496,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z2041,Z6939,Z2041,Z2041⟩,(R (R Z3103 u92 92) u128 128),(R Z4781 u79 79)⟩,⟨⟨Z1002,Z5882,Z1002,Z1002⟩,⟨(R u43 Z2251 43),(R (R Z7248 u92 92) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3546,(R Z4938 u87 87)⟩⟩,⟨⟨⟨Z175,(R (R Z5129 u78 78) u91 91),Z175,Z175⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z6368 u94 94),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u49 Z2525 49),(R (R Z7734 u92 92) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4032⟩,⟨⟨Z353,(R Z5315 u91 91),Z353,Z353⟩,⟨Z1866,(R Z6754 u92 92),Z1866,Z1866⟩,(R u120 Z2776 120),(R Z4620 u127 127)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5569 u87 87),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z2072 u56 56),Z6968,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u64 (R u62 Z3276 62) 64),(R Z4812 u127 127)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z6036,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u45 Z2308 45),(R (R Z7425 u88 88) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3602,(R Z4965 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4973 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1067 u29 29),Z6052,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z2314 109),(R (R Z7444 u92 92) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3633⟩,⟨⟨Z188,(R Z5157 u78 78),Z188,Z188⟩,⟨(R u90 Z1341 90),(R Z6402 u88 88),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u49 Z2531 49),(R (R Z7739 u92 92) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z4056 u79 79)⟩,⟨⟨Z360,(R Z5326 u127 127),Z360,Z360⟩,⟨(R Z1884 u104 104),(R Z6784 u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u120 Z2816 120),(R Z4648 u127 127)⟩,⟨⟨(R u80 (R (R Z825 u78 78) u79 79) 80),(R Z5578 u87 87),(R u80 (R (R Z825 u78 78) u79 79) 80),(R u80 (R (R Z825 u78 78) u79 79) 80)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6975 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3351,(R (R Z4825 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5035 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z6120,Z1105,Z1105⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7522 u92 92) u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3707⟩,⟨⟨(R u65 Z231 65),(R (R Z5186 u78 78) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1434 u26 26) u32 32),Z6440,(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,(R u113 Z2602 113),(R Z4156 u78 78)⟩,⟨⟨(R u1 Z414 1),Z5391,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1946,(R Z6833 u104 104),Z1946,Z1946⟩,Z2946,Z4735⟩,⟨⟨(R u90 Z924 90),Z5790,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u43 Z2213 43),Z7032,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3451,Z4889⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5070 u78 78) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6188 u88 88),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7573 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3797⟩,⟨⟨Z277,(R Z5217 u79 79),Z277,Z277⟩,⟨Z1731,(R (R Z6536 u92 92) u94 94),Z1731,Z1731⟩,(R u120 Z2661 120),(R Z4244 u79 79)⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z5448 u91 91),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R Z1992 u104 104),(R Z6889 u88 88),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z3052,(R Z4762 u78 78)⟩,⟨⟨Z991,(R Z5836 u127 127),Z991,Z991⟩,⟨(R u107 Z2238 107),(R (R Z7139 u94 94) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3498,(R Z4921 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5097 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1204,Z6332,Z1204,Z1204⟩,⟨(R u113 Z2511 113),(R (R Z7648 u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3884⟩,⟨⟨Z315,(R (R Z5291 u79 79) u127 127),Z315,Z315⟩,⟨(R u107 Z1827 107),Z6680,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2719 113),(R (R Z4420 u87 87) u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5526 u87 87) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2048,(R Z6947 u88 88),Z2048,Z2048⟩,(R u64 (R u62 Z3160 62) 64),Z4791⟩,⟨⟨Z1007,Z5976,Z1007,Z1007⟩,⟨(R u107 Z2272 107),(R Z7399 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3555,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4994 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),(R Z6066 u94 94),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2319 109),(R Z7456 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3653⟩,⟨⟨Z192,(R (R Z5164 u78 78) u127 127),Z192,Z192⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z6412 u92 92),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u113 Z2551 113),(R Z7778 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4096⟩,⟨⟨Z369,(R Z5335 u87 87),Z369,Z369⟩,⟨(R Z1889 u104 104),(R Z6797 u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z4672 u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5677 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2176,(R Z6979 u88 88),Z2176,Z2176⟩,Z3373,(R Z4844 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1109,(R Z6134 u94 94),Z1109,Z1109⟩,⟨(R u45 Z2336 45),(R (R Z7533 u94 94) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3715⟩,⟨⟨(R u65 Z239 65),(R (R Z5196 u79 79) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u95 (R u93 Z1504 93) 95),(R (R Z6458 u88 88) u94 94),(R u95 (R u93 Z1504 93) 95),(R u95 (R u93 Z1504 93) 95)⟩,(R u113 Z2612 113),(R Z4168 u78 78)⟩,⟨⟨Z466,Z5397,Z466,Z466⟩,⟨Z1959,(R Z6849 u94 94),Z1959,Z1959⟩,(R u90 Z2976 90),Z4743⟩,⟨⟨Z941,Z5796,Z941,Z941⟩,⟨(R u43 Z2224 43),(R Z7086 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3460,(R Z4897 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5076 u78 78) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,Z6220,Z1151,Z1151⟩,⟨(R Z2457 u16 16),(R Z7598 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3811⟩,⟨⟨Z292,(R (R Z5230 u79 79) u87 87),Z292,Z292⟩,⟨Z1768,(R Z6564 u92 92),Z1768,Z1768⟩,(R u120 Z2667 120),Z4288⟩,⟨⟨(R Z588 u16 16),Z5476,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z2006,Z6904,Z2006,Z2006⟩,Z3067,(R Z4768 u79 79)⟩,⟨⟨Z995,Z5844,Z995,Z995⟩,⟨(R u43 Z2243 43),(R Z7203 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3505,(R Z4929 u79 79)⟩⟩,⟨⟨⟨Z158,(R (R Z5106 u78 78) u87 87),Z158,Z158⟩,⟨(R (R Z1223 u32 32) u56 56),Z6352,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u113 Z2516 113),(R (R Z7656 u88 88) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3980 u78 78)⟩,⟨⟨Z333,(R (R Z5297 u79 79) u127 127),Z333,Z333⟩,⟨Z1844,(R Z6719 u88 88),Z1844,Z1844⟩,Z2734,(R (R Z4510 u91 91) u127 127)⟩,⟨⟨(R Z693 u16 16),(R (R Z5558 u87 87) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2054,Z6960,Z2054,Z2054⟩,(R u64 (R u62 Z3171 62) 64),Z4796⟩,⟨⟨Z1019,(R Z5992 u92 92),Z1019,Z1019⟩,⟨(R u107 Z2276 107),(R Z7411 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3578,(R Z4954 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5001 u91 91) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R Z6080 u104 104),Z1097,Z1097⟩,⟨(R u109 Z2323 109),(R Z7489 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3672⟩,⟨⟨(R u1 Z200 1),(R (R Z5171 u78 78) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1362,Z6424,Z1362,Z1362⟩,⟨(R u113 Z2555 113),(R (R Z7784 u94 94) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4104⟩,⟨⟨(R Z377 u16 16),(R Z5358 u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u109 Z1918 109),(R Z6806 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z4692 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5684 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2200,(R Z6997 u92 92),Z2200,Z2200⟩,Z3382,Z4870⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5055 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,Z6156,Z1113,Z1113⟩,⟨(R u109 Z2356 109),(R Z7537 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3741⟩,⟨⟨Z263,(R Z5202 u79 79),Z263,Z263⟩,⟨(R (R u93 Z1517 93) u94 94),(R (R Z6472 u88 88) u104 104),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,(R u113 Z2617 113),(R (R Z4186 u78 78) u127 127)⟩,⟨⟨(R u90 Z488 90),Z5405,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1969,(R Z6853 u94 94),Z1969,Z1969⟩,(R u90 Z2988 90),(R Z4750 u127 127)⟩,⟨⟨Z960,Z5808,Z960,Z960⟩,⟨(R u107 Z2228 107),Z7103,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3465,(R (R Z4907 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5082 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,Z6300,Z1158,Z1158⟩,⟨(R u49 Z2492 49),(R Z7602 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3830⟩,⟨⟨(R Z298 u78 78),(R (R Z5250 u79 79) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1780,(R Z6586 u94 94),Z1780,Z1780⟩,Z2674,Z4350⟩,⟨⟨(R u80 Z596 80),Z5488,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z2021,Z6933,Z2021,Z2021⟩,(R (R Z3100 u92 92) u128 128),(R Z4776 u79 79)⟩,⟨⟨Z999,(R Z5856 u127 127),Z999,Z999⟩,⟨(R u43 Z2247 43),(R (R Z7229 u88 88) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3524,(R Z4934 u79 79)⟩⟩,⟨⟨⟨Z162,(R (R Z5110 u78 78) u87 87),Z162,Z162⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z6365 u94 94),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2522,(R Z7678 u88 88),Z2522,Z2522⟩,Z3988⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R Z5304 u79 79),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1856,(R Z6736 u88 88),Z1856,Z1856⟩,(R u120 Z2764 120),Z4598⟩,⟨⟨(R Z746 u16 16),(R (R Z5565 u87 87) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2062,(R Z6965 u104 104),Z2062,Z2062⟩,(R u64 (R u62 Z3265 62) 64),Z4807⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z6016,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z2299 45),Z7418,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3598,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5028 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,Z6104,Z1101,Z1101⟩,⟨(R u109 Z2328 109),(R (R Z7503 u88 88) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3683⟩,⟨⟨(R u65 Z221 65),(R Z5178 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1421,Z6432,Z1421,Z1421⟩,Z2575,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨(R u80 Z381 80),Z5383,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u109 Z1931 109),(R (R Z6820 u88 88) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2928 113),(R Z4726 u127 127)⟩,⟨⟨Z906,(R (R Z5697 u91 91) u127 127),Z906,Z906⟩,⟨Z2204,(R Z7005 u94 94),Z2204,Z2204⟩,Z3415,Z4880⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5061 u78 78) u79 79) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,Z6180,Z1128,Z1128⟩,⟨Z2382,(R (R Z7568 u88 88) u92 92),Z2382,Z2382⟩,Z3763⟩,⟨⟨Z270,(R (R Z5210 u79 79) u91 91),Z270,Z270⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6484 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2653 u56 56),(R Z4224 u79 79)⟩,⟨⟨(R u43 Z522 43),(R Z5416 u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1988,(R Z6870 u104 104),Z1988,Z1988⟩,(R u43 Z3018 43),(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R Z986 u91 91),Z5825,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u107 Z2233 107),(R Z7114 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3491,(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5088 u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z6314 u94 94),Z1167,Z1167⟩,⟨(R u113 Z2506 113),(R (R Z7634 u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3866⟩,⟨⟨Z304,(R Z5279 u79 79),Z304,Z304⟩,⟨(R u43 Z1789 43),(R Z6596 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2708 113),(R (R Z4376 u87 87) u91 91)⟩,⟨⟨(R Z615 u92 92),(R Z5498 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z2043 u104 104),Z6941,(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R (R Z3104 u92 92) u128 128),(R (R Z4783 u79 79) u127 127)⟩,⟨⟨Z1003,Z5956,Z1003,Z1003⟩,⟨(R u43 Z2252 43),(R Z7260 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3547,(R Z4940 u91 91)⟩⟩,⟨⟨⟨Z176,(R (R Z5130 u78 78) u91 91),Z176,Z176⟩,⟨(R Z1278 u26 26),Z6384,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u49 Z2526 49),(R (R (R Z7735 u92 92) u94 94) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4040⟩,⟨⟨Z354,Z5319,Z354,Z354⟩,⟨Z1873,(R Z6758 u104 104),Z1873,Z1873⟩,(R Z2785 u126 126),Z4624⟩,⟨⟨(R u96 (R u80 Z820 80) 96),(R (R Z5571 u87 87) u127 127),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z2102,Z6969,Z2102,Z2102⟩,Z3318,(R Z4817 u87 87)⟩,⟨⟨Z1042,Z6042,Z1042,Z1042⟩,⟨(R u45 Z2310 45),(R (R Z7428 u88 88) u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3603,(R (R Z4967 u87 87) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4976 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1068 u29 29),(R Z6054 u88 88),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u109 Z2315 109),(R Z7448 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3635⟩,⟨⟨Z189,(R Z5159 u78 78),Z189,Z189⟩,⟨(R u90 Z1342 90),(R Z6404 u88 88),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u49 Z2532 49),(R Z7764 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4060⟩,⟨⟨Z363,(R Z5331 u87 87),Z363,Z363⟩,⟨(R Z1885 u104 104),(R Z6787 u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u120 Z2819 120),Z4652⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5580 u87 87) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6976 u88 88) u104 104),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3352,(R Z4840 u91 91)⟩⟩,⟨⟨⟨Z35,Z5039,Z35,Z35⟩,⟨Z1106,(R Z6124 u88 88),Z1106,Z1106⟩,⟨(R u45 Z2333 45),(R Z7526 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3708⟩,⟨⟨(R u65 Z232 65),(R (R Z5191 u78 78) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1435 u26 26) u32 32),Z6442,(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,(R u113 Z2603 113),(R Z4160 u78 78)⟩,⟨⟨(R u65 Z437 65),Z5392,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1955,(R (R Z6839 u92 92) u94 94),Z1955,Z1955⟩,(R u62 Z2958 62),(R Z4737 u87 87)⟩,⟨⟨(R u90 Z926 90),Z5791,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z2214 43),(R Z7044 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3452,Z4891⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5072 u78 78) u79 79) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z6196 u92 92),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7574 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3799⟩,⟨⟨Z283,(R Z5219 u79 79),Z283,Z283⟩,⟨Z1742,(R Z6552 u92 92),Z1742,Z1742⟩,Z2663,(R (R Z4250 u79 79) u127 127)⟩,⟨⟨Z565,(R Z5449 u91 91),Z565,Z565⟩,⟨(R Z1993 u104 104),(R Z6892 u94 94),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z3061,(R Z4763 u78 78)⟩,⟨⟨Z992,Z5838,Z992,Z992⟩,⟨(R u107 Z2240 107),(R Z7140 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3500,(R Z4922 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5099 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1207,Z6336,Z1207,Z1207⟩,⟨(R u113 Z2512 113),(R (R Z7653 u88 88) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3885⟩,⟨⟨Z318,(R Z5292 u79 79),Z318,Z318⟩,⟨(R u107 Z1828 107),Z6696,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2720 113),(R Z4488 u91 91)⟩,⟨⟨Z676,(R (R Z5527 u87 87) u91 91),Z676,Z676⟩,⟨Z2050,(R Z6949 u92 92),Z2050,Z2050⟩,(R u64 (R u62 Z3162 62) 64),Z4792⟩,⟨⟨Z1008,Z5978,Z1008,Z1008⟩,⟨(R u107 Z2273 107),(R Z7401 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3557,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4996 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),(R Z6068 u94 94),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z2320 109),(R Z7457 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3654⟩,⟨⟨Z193,(R Z5166 u78 78),Z193,Z193⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z6414 u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u113 Z2552 113),(R Z7779 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4098⟩,⟨⟨Z372,(R Z5337 u87 87),Z372,Z372⟩,⟨Z1890,Z6799,Z1890,Z1890⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),Z4674⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5679 u91 91) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2177,(R Z6980 u88 88),Z2177,Z2177⟩,Z3375,(R Z4846 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5046 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,(R Z6136 u94 94),Z1110,Z1110⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7534 u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3716⟩,⟨⟨Z247,(R Z5199 u79 79),Z247,Z247⟩,⟨(R u95 (R u93 Z1505 93) 95),(R (R Z6460 u88 88) u94 94),(R u95 (R u93 Z1505 93) 95),(R u95 (R u93 Z1505 93) 95)⟩,(R u113 Z2613 113),(R Z4170 u78 78)⟩,⟨⟨Z472,Z5398,Z472,Z472⟩,⟨Z1962,(R (R Z6850 u94 94) u104 104),Z1962,Z1962⟩,(R u90 Z2982 90),Z4745⟩,⟨⟨Z957,Z5802,Z957,Z957⟩,⟨(R u43 Z2225 43),(R Z7095 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3462,(R Z4902 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5079 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1152,Z6228,Z1152,Z1152⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7599 u94 94) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3813⟩,⟨⟨(R Z294 u78 78),(R (R Z5232 u79 79) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1774,(R Z6574 u94 94),Z1774,Z1774⟩,(R u120 Z2671 120),Z4294⟩,⟨⟨(R Z590 u16 16),(R Z5480 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z2017,(R Z6905 u88 88),Z2017,Z2017⟩,(R u64 Z3070 64),(R Z4769 u79 79)⟩,⟨⟨Z996,(R Z5846 u127 127),Z996,Z996⟩,⟨(R u43 Z2244 43),(R Z7206 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3517,(R Z4930 u79 79)⟩⟩,⟨⟨⟨Z159,(R (R Z5107 u78 78) u87 87),Z159,Z159⟩,⟨(R Z1224 u56 56),(R Z6353 u88 88),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u113 Z2517 113),(R (R Z7657 u88 88) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3984 u79 79)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z5298 u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1849,(R Z6721 u92 92),Z1849,Z1849⟩,(R u62 Z2754 62),(R (R Z4512 u91 91) u127 127)⟩,⟨⟨(R Z694 u16 16),(R Z5560 u87 87),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2056,(R Z6961 u92 92),Z2056,Z2056⟩,(R u64 (R u62 Z3173 62) 64),(R Z4798 u127 127)⟩,⟨⟨Z1025,(R Z5994 u94 94),Z1025,Z1025⟩,⟨(R u107 Z2277 107),(R Z7413 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3581,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5023,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,Z6084,Z1098,Z1098⟩,⟨(R u109 Z2324 109),(R Z7492 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3675⟩,⟨⟨(R u1 Z201 1),(R Z5173 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1383 u31 31),(R Z6426 u104 104),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u113 Z2556 113),(R (R Z7785 u94 94) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4112⟩,⟨⟨(R Z378 u16 16),(R Z5360 u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u109 Z1924 109),(R Z6809 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2893,Z4698⟩,⟨⟨Z883,(R (R Z5686 u91 91) u127 127),Z883,Z883⟩,⟨Z2201,(R Z7002 u94 94),Z2201,Z2201⟩,Z3388,Z4873⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5057 u78 78) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,Z6160,Z1114,Z1114⟩,⟨(R u109 Z2357 109),(R Z7546 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3756⟩,⟨⟨Z267,(R Z5203 u79 79),Z267,Z267⟩,⟨(R u62 Z1539 62),(R Z6476 u88 88),(R u62 Z1539 62),(R u62 Z1539 62)⟩,Z2628,(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R u90 Z501 90),(R Z5407 u127 127),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1975,(R Z6854 u94 94),Z1975,Z1975⟩,(R Z2993 u126 126),(R (R Z4751 u78 78) u79 79)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5815 u127 127),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u107 Z2229 107),(R (R Z7108 u88 88) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3467,(R (R Z4909 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5083 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,(R Z6302 u88 88),Z1160,Z1160⟩,⟨(R u49 Z2495 49),(R Z7603 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3845⟩,⟨⟨(R Z299 u78 78),(R (R Z5253 u79 79) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1781,(R Z6588 u94 94),Z1781,Z1781⟩,Z2678,Z4352⟩,⟨⟨(R u80 Z602 80),(R Z5493 u127 127),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z2022,(R Z6934 u88 88),Z2022,Z2022⟩,(R (R Z3101 u92 92) u128 128),(R Z4778 u79 79)⟩,⟨⟨Z1000,(R Z5861 u127 127),Z1000,Z1000⟩,⟨(R u43 Z2249 43),(R Z7233 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3540,(R (R Z4936 u79 79) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5112 u78 78) u87 87),Z164,Z164⟩,⟨Z1254,(R Z6366 u94 94),Z1254,Z1254⟩,⟨(R u49 Z2523 49),(R Z7683 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4016⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z5306 u79 79) u127 127),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1862,(R Z6739 u94 94),Z1862,Z1862⟩,(R u120 Z2772 120),Z4600⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5566 u87 87),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z2064,Z6966,Z2064,Z2064⟩,(R u64 (R u62 Z3267 62) 64),Z4808⟩,⟨⟨(R Z1038 u88 88),Z6020,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z2301 45),Z7419,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3599,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5030,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z6112,Z1102,Z1102⟩,⟨Z2329,(R Z7507 u88 88),Z2329,Z2329⟩,Z3684⟩,⟨⟨(R u65 Z225 65),(R Z5180 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1422,Z6434,Z1422,Z1422⟩,(R u49 Z2576 49),(R Z4126 u78 78)⟩,⟨⟨(R u80 Z384 80),Z5384,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1939,(R Z6822 u88 88),Z1939,Z1939⟩,(R u113 Z2930 113),(R Z4728 u127 127)⟩,⟨⟨(R Z907 u26 26),(R Z5699 u91 91),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2205,(R Z7006 u94 94),Z2205,Z2205⟩,Z3432,(R Z4882 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5066 u78 78) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,Z6182,Z1131,Z1131⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7569 u88 88) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3793⟩,⟨⟨Z271,(R Z5213 u79 79),Z271,Z271⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6486 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2654 u56 56),(R Z4228 u79 79)⟩,⟨⟨(R u43 Z531 43),(R (R Z5419 u87 87) u91 91),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1989,(R Z6871 u104 104),Z1989,Z1989⟩,(R u107 Z3028 107),(R (R Z4756 u78 78) u91 91)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5827 u127 127),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z2235 107),(R Z7119 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3493,(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5090 u78 78) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1169 u31 31),(R Z6316 u94 94),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u113 Z2507 113),(R Z7639 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3868⟩,⟨⟨Z308,(R Z5282 u79 79),Z308,Z308⟩,⟨(R u107 Z1815 107),Z6640,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2712 113),(R Z4388 u87 87)⟩,⟨⟨(R u45 Z622 45),Z5500,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z2044 u104 104),Z6942,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u62 (R u45 Z3108 45) 62),Z4784⟩,⟨⟨Z1004,Z5957,Z1004,Z1004⟩,⟨(R u107 Z2269 107),(R Z7261 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3548,Z4943⟩⟩,⟨⟨⟨Z184,(R (R Z5133 u78 78) u91 91),Z184,Z184⟩,⟨(R (R Z1279 u26 26) u29 29),Z6388,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u49 Z2528 49),(R (R Z7736 u92 92) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4046 u127 127)⟩,⟨⟨Z356,Z5321,Z356,Z356⟩,⟨Z1877,Z6780,Z1877,Z1877⟩,Z2787,Z4626⟩,⟨⟨(R u80 Z821 80),(R Z5572 u87 87),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6971 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3320,(R Z4820 u87 87)⟩,⟨⟨(R Z1063 u29 29),Z6044,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u45 Z2311 45),(R Z7429 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3613,(R Z4970 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19399 ok19399)
