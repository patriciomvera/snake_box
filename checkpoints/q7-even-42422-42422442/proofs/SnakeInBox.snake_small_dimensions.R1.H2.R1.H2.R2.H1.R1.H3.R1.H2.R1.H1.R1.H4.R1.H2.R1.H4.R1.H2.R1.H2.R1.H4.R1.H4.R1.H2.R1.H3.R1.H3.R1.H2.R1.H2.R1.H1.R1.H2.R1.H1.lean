import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s41016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664461525) (lf 8707718961494147710984) (lf 57349)) (node (lf 105014032031887) (lf 3449251) (lf 105014032031887) (lf 105014032031887)) (node (lf 99517749035156) (lf 6420178589958019465240) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728659) (lf 7084369471799921393704) (lf 1728659) (lf 1728659))) (node (node (lf 92918464454791) (lf 8389501021) (lf 792711603501269006) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 136352529055772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 138001260109995) (lf 7822284261949826400280) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 7084360467899201519662) (lf 2056347) (lf 2056347))) (node (node (lf 96216999387271) (lf 3416479) (lf 855774093315080228) (lf 96216999387271)) (node (lf 130303739125925) (lf 1144030866671910996) (lf 130303739125925) (lf 130303739125925)) (node (lf 105015642808479) (lf 954862082686615580) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892455) (lf 105565330604086) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 3195197) (lf 8781505960878864318514) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 6862972500923845558288) (lf 4362477615) (lf 4362477615)) (node (lf 57729259970569) (lf 95668115193886) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324271) (lf 116011227922488) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1335431) (lf 16712130791) (lf 6493893502061884063756) (lf 1335431)) (node (lf 4362280977) (lf 3539327) (lf 4362280977) (lf 4362280977)) (node (lf 100617327796375) (lf 7600815246673852039192) (lf 100617327796375) (lf 100617327796375)) (node (lf 778329) (lf 113260972589096) (lf 778329) (lf 778329))) (node (node (lf 7379454313395251101828) (lf 70927023726655) (lf 9003083042754686468110) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 1409187) (lf 57727649128485) (lf 57727649128485)) (node (lf 8389042205) (lf 756691601501437980) (lf 8389042205) (lf 8389042205)) (node (lf 17181671640) (lf 9297996778346138517550) (lf 17181671640) (lf 17181671640))) (node (node (lf 7600842271574581174406) (lf 3293461) (lf 7010555472807673069606) (lf 7600842271574581174406)) (node (lf 61026184060971) (lf 9371630615761105649680) (lf 61026184060971) (lf 61026184060971)) (node (lf 70922862583865) (lf 1144016568389681180) (lf 70922862583865) (lf 70922862583865)) (node (lf 8121032807) (lf 9298059835337991585850) (lf 8121032807) (lf 8121032807))) (node (node (lf 954862087250813060) (lf 3408201) (lf 1099005860212703288) (lf 954862087250813060)) (node (lf 864788446912544936) (lf 9371756716550672252944) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 119310502109321) (lf 9297978755151535980574) (lf 119310502109321) (lf 119310502109321)) (node (lf 8657952873) (lf 639585917635510280) (lf 8657952873) (lf 8657952873)))) (node (node (node (lf 4630814725) (lf 113643491687329514818043960) (lf 7010555458514021908492) (lf 4630814725)) (node (lf 99517413531813) (lf 107212584484888) (lf 99517413531813) (lf 99517413531813)) (node (lf 31339772715033) (lf 6641611576436974796824) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108004269683425430) (lf 12081004596) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 10403045515) (lf 1148555360443678910) (lf 8781442893991406600212) (lf 10403045515)) (node (lf 128104447385737) (lf 878304193998700596) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823350956063) (lf 864783491727163420) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 9298276001523035996206) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 3326245) (lf 8560145027595900534826) (lf 79724190736521)) (node (lf 61027123585039) (lf 774706006990241808) (lf 61027123585039) (lf 61027123585039)) (node (lf 140750441922736) (lf 954876376337989660) (lf 140750441922736) (lf 140750441922736)) (node (lf 1117020815994978472) (lf 9371873836529263165504) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1677910025) (lf 3391835) (lf 8707908152260916215888) (lf 1677910025)) (node (lf 133603213615283) (lf 7600923328666862616592) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028331806735) (lf 113260301500446) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380159482652917808) (lf 6272640657369000624136) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 9597689991) (lf 8523833403) (lf 9445777877827245113356) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 13087637532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 94300641405253634983526424) (lf 9371756720948718764056) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564270233) (lf 1116998272247857216) (lf 14564270233) (lf 14564270233))) (node (node (lf 774698310208405636) (lf 141304358969537) (lf 8781713109969049321492) (lf 774698310208405636)) (node (lf 96218878664843) (lf 954870336271843392) (lf 96218878664843) (lf 96218878664843)) (node (lf 106115691405495) (lf 810743593928343580) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852630117) (lf 9298023803242437673012) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3211569) (lf 8781505959779352690736) (lf 1204243)) (node (lf 105015105904783) (lf 92368640737296) (lf 105015105904783) (lf 105015105904783)) (node (lf 8412670170696942895236) (lf 783720903766032414) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 139654620758136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3959676955) (lf 3375473) (lf 3959676955) (lf 3959676955)) (node (lf 7852171315) (lf 756688302966538264) (lf 7852171315) (lf 7852171315)) (node (lf 1071971074416623758) (lf 1116987276863143976) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528305913909) (lf 8707655911099364409352) (lf 66528305913909) (lf 66528305913909))))) (node (node (node (node (lf 155655) (lf 9298276040563618513108) (lf 8781532959386884407304) (lf 155655)) (node (lf 104464276209806) (lf 3187075) (lf 104464276209806) (lf 104464276209806)) (node (lf 134152566636692) (lf 7379409281792660979736) (lf 134152566636692) (lf 134152566636692)) (node (lf 102762089264516544363790356) (lf 9371765736944066543656) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110512261111943) (lf 139105067245805) (lf 8707655914397899292686) (lf 110512261111943)) (node (lf 26940786663461) (lf 13087522846) (lf 26940786663461) (lf 26940786663461)) (node (lf 1126004372998013082) (lf 109961363914776) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820701) (lf 7822230230848925761582) (lf 6241820701) (lf 6241820701))) (node (node (lf 113811198713999) (lf 3195149) (lf 1153011673150717988) (lf 113811198713999)) (node (lf 130304007577741) (lf 5829855753602429288464) (lf 130304007577741) (lf 130304007577741)) (node (lf 7084410014100092207262) (lf 837769590141796380) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7986798631) (lf 113261912113206) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190675) (lf 3162431) (lf 9445831941913494585394) (lf 99516071190675)) (node (lf 4362477585) (lf 7600842263873569800208) (lf 4362477585) (lf 4362477585)) (node (lf 99135754527527676485877768) (lf 6862999530218191224862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773452495) (lf 1071984262045827155) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1597579) (lf 17114783975) (lf 9002677717688710758412) (lf 1597579)) (node (lf 352291) (lf 107213927612432) (lf 352291) (lf 352291)) (node (lf 855784546461073558) (lf 9371702677753190219800) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974919) (lf 139649252048936) (lf 974919) (lf 974919))) (node (node (lf 1138699) (lf 115457138711701987074490430) (lf 9445471637450629873684) (lf 1138699)) (node (lf 31339370061833) (lf 139649520787582) (lf 31339370061833) (lf 31339370061833)) (node (lf 1423205655862738972) (lf 819741997224149020) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 876645) (lf 9298023799943902789678) (lf 876645) (lf 876645))) (node (node (lf 1140973581) (lf 3359007) (lf 855775192826708006) (lf 1140973581)) (node (lf 34637904994319) (lf 783705503086903312) (lf 34637904994319) (lf 34637904994319)) (node (lf 8657575993) (lf 1116998268757737500) (lf 8657575993) (lf 8657575993)) (node (lf 66527500509225) (lf 138550948364346) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3691241495) (lf 3440975) (lf 1153052355081388088) (lf 3691241495)) (node (lf 864788446778294416) (lf 100065222246416) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8560262142083443769540) (lf 9150422816960100646942) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449747505) (lf 7674512142180183867400) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 13221568645) (lf 141303956300009) (lf 855760899175546892) (lf 13221568645)) (node (lf 125906229469349) (lf 864780748853870616) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953542169) (lf 7379481339386699038744) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385241) (lf 837769597792239670) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624500363) (lf 70927023841345) (lf 9002812830075578630164) (lf 13624500363)) (node (lf 8560081976655523119240) (lf 954870335600754742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 34638576082975) (lf 1116985074618007580) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892547) (lf 100067638165556) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059465) (lf 3260711) (lf 8560090987698906873904) (lf 114908697059465)) (node (lf 105015240155307) (lf 6862900443329807499280) (lf 105015240155307) (lf 105015240155307)) (node (lf 1630403) (lf 1144050653250650140) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 9372081002112122585152) (lf 7315742795) (lf 7315742795))) (node (node (lf 5973155865) (lf 3162467) (lf 8781713156148537688168) (lf 5973155865)) (node (lf 6863008549520194945170) (lf 9298059812248247402512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929432590) (lf 139648580960286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332403) (lf 7674593206973476683784) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 10134610055) (lf 16980598971) (lf 6125057700878335901710) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 102265520603164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228341811) (lf 9150404799263056248856) (lf 4228341811) (lf 4228341811)) (node (lf 680011) (lf 13825835086) (lf 680011) (lf 680011))) (node (node (lf 1171471) (lf 17249018049) (lf 7010510435711887654948) (lf 1171471)) (node (lf 129204227498123) (lf 13423370312) (lf 129204227498123) (lf 129204227498123)) (node (lf 106115691372719) (lf 900815587817930780) (lf 106115691372719) (lf 106115691372719)) (node (lf 7852564517) (lf 9298059832039456702516) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3227955) (lf 8781587024572645507120) (lf 12013707411)) (node (lf 131404458746023) (lf 783720902826508304) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893181639) (lf 864785697058848798) (lf 13893181639) (lf 13893181639)) (node (lf 1639378441399517284) (lf 74772361183240) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 12550627475) (lf 3482023) (lf 12550627475) (lf 12550627475)) (node (lf 3825639445) (lf 819738698689249304) (lf 3825639445) (lf 3825639445)) (node (lf 44535523123217) (lf 7084333443002902364200) (lf 44535523123217) (lf 44535523123217)) (node (lf 112434676543674628493180980) (lf 9445534681248343408648) (lf 112434676543674628493180980) (lf 112434676543674628493180980))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298262528114529304756) (lf 9002947931467330224136) (lf 77978150488493595035746308)) (node (lf 2080612369) (lf 3416479) (lf 2080612369) (lf 2080612369)) (node (lf 34638441930791) (lf 9297870665461944008728) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 9150422822457658785832) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 110511187370117) (lf 139104664527069) (lf 855761998687174670) (lf 110511187370117)) (node (lf 31339370061863) (lf 837761900606865448) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362559517) (lf 113259898847256) (lf 4362559517) (lf 4362559517)) (node (lf 16980353237) (lf 6863008546213539004462) (lf 16980353237) (lf 16980353237))) (node (node (lf 96217938911367) (lf 3162383) (lf 8707800041680603316260) (lf 96217938911367)) (node (lf 8707655931444491223180) (lf 6641512492847125954576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9371810785588483047582) (lf 1135007169977434140) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638257831) (lf 9298276005921082507318) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 3547567) (lf 1071961172301299768) (lf 117108257235077)) (node (lf 97318524526737) (lf 6715425569931664982032) (lf 97318524526737) (lf 97318524526737)) (node (lf 110514274869385) (lf 9297969747952281223198) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712696983726) (lf 6493884492663606050824) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1089541) (lf 2039929) (lf 8560027917512914272268) (lf 1089541)) (node (lf 1400995) (lf 878304191582781456) (lf 1400995) (lf 1400995)) (node (lf 1107989974220062870) (lf 837764098891923480) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023641) (lf 819750801236213806) (lf 2023641) (lf 2023641))) (node (node (lf 5033271307) (lf 141304358953199) (lf 9445480644649884631060) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 837765199141748782) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356244527) (lf 927828389891653660) (lf 35738356244527) (lf 35738356244527)) (node (lf 942183) (lf 9150485876150976970798) (lf 942183) (lf 942183))) (node (node (lf 3288473615) (lf 3490079) (lf 1153012772662345766) (lf 3288473615)) (node (lf 25841409253391) (lf 864770297587531792) (lf 25841409253391) (lf 25841409253391)) (node (lf 4362543153) (lf 1117002666804314140) (lf 4362543153) (lf 4362543153)) (node (lf 128108608430249) (lf 9372080998813587701818) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282175639) (lf 3391829) (lf 8560226103384309628990) (lf 12282175639)) (node (lf 92484965266054652776169490) (lf 9371765723749927010320) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8560262142083443769480) (lf 7600923336363444011038) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657936465) (lf 6493992579054663139336) (lf 8657936465) (lf 8657936465)))) (node (node (node (lf 11074183301) (lf 9445854497302812360920) (lf 8560145011103226118156) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 927848735823216664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 66524279119897) (lf 9297942723055982067736) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777877) (lf 1144014372453990454) (lf 1777877) (lf 1777877))) (node (node (lf 9887580933094851559428) (lf 8658067577) (lf 1098959680723943444) (lf 9887580933094851559428)) (node (lf 1400875) (lf 878307492936286266) (lf 1400875) (lf 1400875)) (node (lf 69823216672815) (lf 98967589650460) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925283) (lf 7379535397975390371892) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559501) (lf 3244331) (lf 936845484885475376) (lf 114910844559501)) (node (lf 97318524477583) (lf 9297870661063897497616) (lf 97318524477583) (lf 97318524477583)) (node (lf 11953940559313576148996) (lf 6862945487022662680606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 139651399532616) (lf 16846266603) (lf 16846266603))) (node (node (lf 84122707067016) (lf 3211625) (lf 9445831971600308535400) (lf 84122707067016)) (node (lf 8929061901273685835922) (lf 136349106503696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858267791) (lf 9372062969021915398174) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 765686707202113544) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13356032135) (lf 16846315707) (lf 6494001589552452780046) (lf 13356032135)) (node (lf 100616656707719) (lf 109964249595932) (lf 100616656707719) (lf 100616656707719)) (node (lf 8254873643) (lf 102264782405656) (lf 8254873643) (lf 8254873643)) (node (lf 104576584825608356753915930) (lf 17047060606) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 43433863553039) (lf 3195139) (lf 792723698129174564) (lf 43433863553039)) (node (lf 8633913991695816810658) (lf 14228414548) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200686117039) (lf 1116988373152940060) (lf 140200686117039) (lf 140200686117039)) (node (lf 15638241477) (lf 138550545711156) (lf 15638241477) (lf 15638241477))) (node (node (lf 7748434236364146507923) (lf 3473719) (lf 8781713125362212110384) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 864785696119324688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893165191) (lf 954857689606422558) (lf 13893165191) (lf 13893165191)) (node (lf 1135037413930598572) (lf 950373879711924232) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 237589) (lf 3195253) (lf 237589) (lf 237589)) (node (lf 3557072917) (lf 10200776728) (lf 3557072917) (lf 3557072917)) (node (lf 14027448465) (lf 9371729708147047514152) (lf 14027448465) (lf 14027448465)) (node (lf 136905641320629) (lf 1044909887320424456) (lf 136905641320629) (lf 136905641320629))))) (node (node (node (node (lf 1335429) (lf 8121147447) (lf 9445777875628221857800) (lf 1335429)) (node (lf 4362330129) (lf 3408255) (lf 4362330129) (lf 4362330129)) (node (lf 93696104730989123407757334) (lf 6715371531134182948888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 9150449844055423057960) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110512261177481) (lf 1153060609606910172) (lf 1152999578522812430) (lf 110512261177481)) (node (lf 57728185999399) (lf 1135014319756378152) (lf 57728185999399) (lf 57728185999399)) (node (lf 8389091357) (lf 139648178307096) (lf 8389091357) (lf 8389091357)) (node (lf 17248788689) (lf 9297978763947629002798) (lf 17248788689) (lf 17248788689))) (node (node (lf 6420178585566483398790) (lf 3178773) (lf 9445777891021384646692) (lf 6420178585566483398790)) (node (lf 1433647) (lf 7379382255796850196496) (lf 1433647) (lf 1433647)) (node (lf 4362592305) (lf 927843783054671900) (lf 4362592305) (lf 4362592305)) (node (lf 16577781927) (lf 9298023806540972556346) (lf 16577781927) (lf 16577781927))) (node (node (lf 954846693886673028) (lf 3260741) (lf 1062963868517138488) (lf 954846693886673028)) (node (lf 106114751766697) (lf 98965710602256) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311039013061) (lf 7379517371482252951582) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976937) (lf 8559919828922833928200) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 2483134469) (lf 70926621024313) (lf 9445480640251838119948) (lf 2483134469)) (node (lf 10773348927599102173218) (lf 1116999919636250640) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 66524279136309) (lf 927836091439497240) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728663) (lf 1144009974407479342) (lf 1728663) (lf 1728663))) (node (node (lf 9597722763) (lf 1153061709118619886) (lf 6567833605142233874452) (lf 9597722763)) (node (lf 97318121824393) (lf 1135002774548742190) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356211743) (lf 783718697226534940) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 138550143057966) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288473613) (lf 3195173) (lf 8781587019075087368230) (lf 3288473613)) (node (lf 61026049810447) (lf 1116971880478375952) (lf 61026049810447) (lf 61026049810447)) (node (lf 12953567408) (lf 14227767324) (lf 12953567408) (lf 12953567408)) (node (lf 1117020816129425608) (lf 136352327729216) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12282224791) (lf 3359063) (lf 8781713133058793504830) (lf 12282224791)) (node (lf 102816619602099) (lf 9297996761853464100880) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893197963) (lf 9371810767442782191646) (lf 13893197963) (lf 13893197963)) (node (lf 7047094321) (lf 7674584199774221926408) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1105927) (lf 1153058410315186392) (lf 8560226075896518934540) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1144021517937393688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 66524279021593) (lf 7084360455804573614104) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777865) (lf 1116994973712973882) (lf 1777865) (lf 1777865))) (node (node (lf 95117487743115) (lf 141304359002361) (lf 9445669795834234535956) (lf 95117487743115)) (node (lf 10994736874783047434250) (lf 1135014320964337722) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 96114251527134608856891438) (lf 116559775957020) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1876069) (lf 9371783757939645825076) (lf 1876069) (lf 1876069))) (node (node (lf 7674638247921714299016) (lf 3359023) (lf 1098975073886732336) (lf 7674638247921714299016)) (node (lf 131403519221903) (lf 6715371526736136437776) (lf 131403519221903) (lf 131403519221903)) (node (lf 117111478853765) (lf 7600815249972386922526) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 136353669906516) (lf 16040943819) (lf 16040943819))) (node (node (lf 118757524684936) (lf 3260781) (lf 118757524684936) (lf 118757524684936)) (node (lf 31339638579221) (lf 9298275985030361579536) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405532684431) (lf 837764099965665320) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 792708304966385672) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40133852274697) (lf 8389615725) (lf 8707610878401625505806) (lf 40133852274697)) (node (lf 127005338427527) (lf 1597468) (lf 127005338427527) (lf 127005338427527)) (node (lf 138001528610995) (lf 9297996766251510611992) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810587) (lf 1144050656337707128) (lf 1810587) (lf 1810587))) (node (node (lf 87420906365067) (lf 3285391) (lf 9445525689442251440164) (lf 87420906365067)) (node (lf 97318390292645) (lf 16913031292) (lf 97318390292645) (lf 97318390292645)) (node (lf 140200551866551) (lf 837768490630152220) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676901) (lf 7084387493895012302902) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190542357) (lf 3211577) (lf 1071954575231483954) (lf 46731190542357)) (node (lf 1450033) (lf 1135001673762045968) (lf 1450033) (lf 1450033)) (node (lf 40136939708425) (lf 6641611579735509680158) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 116010288349232) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (node (lf 99517816152213) (lf 1134990677302804504) (lf 99517816152213) (lf 99517816152213)) (node (lf 942163) (lf 7822230227550390878248) (lf 942163) (lf 942163)) (node (lf 139104933028053) (lf 1152996279987929096) (lf 139104933028053) (lf 139104933028053)))))) (node (node (node (node (node (lf 90117) (lf 139104664461493) (lf 8781505937789120135176) (lf 90117)) (node (lf 105014031999119) (lf 3473785) (lf 105014031999119) (lf 105014031999119)) (node (lf 134152566751396) (lf 6641539518842936737816) (lf 134152566751396) (lf 134152566751396)) (node (lf 1744981) (lf 100066832859176) (lf 1744981) (lf 1744981))) (node (node (lf 110510650499207) (lf 114852675792889672658419804) (lf 7010555459613533536270) (lf 110510650499207)) (node (lf 8486322021408760414342) (lf 138551552344092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 855786745484361882) (lf 9150449835259330035736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1126020867216195738) (lf 7379508373079091216430) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 113809185431687) (lf 3514795) (lf 1044925280483213348) (lf 113809185431687)) (node (lf 130303739125901) (lf 1144052854756982908) (lf 130303739125901) (lf 130303739125901)) (node (lf 140200551833775) (lf 1116991671687872540) (lf 140200551833775) (lf 140200551833775)) (node (lf 7449944167) (lf 9150449851752004452406) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840614172431630340) (lf 3244349) (lf 8707908135768241799218) (lf 83418980840614172431630340)) (node (lf 3288719377) (lf 7084333429808762830864) (lf 3288719377) (lf 3288719377)) (node (lf 57729796874249) (lf 9150368773764572102686) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438094895) (lf 127550328823864) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 1597575) (lf 16712130743) (lf 639588116658765836) (lf 1597575)) (node (lf 1297071879068287000) (lf 878285499884830736) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 135801968418983) (lf 7822176175558769311768) (lf 135801968418983) (lf 135801968418983)) (node (lf 729159) (lf 116559507521576) (lf 729159) (lf 729159))) (node (node (lf 7379454317793297612932) (lf 115457138711704186634747998) (lf 6567779561946705330196) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 1597612) (lf 31338833158153) (lf 31338833158153)) (node (lf 1423172670513905692) (lf 94568603435036) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 17181671632) (lf 9371783754641110941742) (lf 17181671632) (lf 17181671632))) (node (node (lf 7600842271574514024582) (lf 3375385) (lf 8560081975002093977638) (lf 7600842271574514024582)) (node (lf 34637904994343) (lf 711647907975233552) (lf 34637904994343) (lf 34637904994343)) (node (lf 4362592305) (lf 12885426204) (lf 4362592305) (lf 4362592305)) (node (lf 8121032777) (lf 113262180548666) (lf 8121032777) (lf 8121032777))) (node (node (lf 1237015) (lf 3424585) (lf 1153049056546455608) (lf 1237015)) (node (lf 797232803100295312) (lf 6863008529720864587792) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 128106595131529) (lf 9371765731446508404766) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944145) (lf 7674485120582419595272) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 9463472261) (lf 113643749955258445145505848) (lf 8560081960708442816524) (lf 9463472261)) (node (lf 95119098552453) (lf 878294296514854936) (lf 95119098552453) (lf 95119098552453)) (node (lf 66524279136297) (lf 6715398552731947221016) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 954862088592457780) (lf 1777753) (lf 1777753))) (node (node (lf 11476787339) (lf 2105473) (lf 9002803822876323872788) (lf 11476787339)) (node (lf 128104984289417) (lf 878304194132918326) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638576148527) (lf 900812289282998300) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876131) (lf 9372080992216517935150) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015053) (lf 3162407) (lf 9445804915917683802154) (lf 97316511015053)) (node (lf 91277957943850287122169870) (lf 6420178585559972954128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 17181450416) (lf 1135020364117164060) (lf 17181450416) (lf 17181450416)) (node (lf 1925227) (lf 9371900858127027437632) (lf 1925227) (lf 1925227))) (node (node (lf 1677893641) (lf 3440987) (lf 8781695128555888640080) (lf 1677893641)) (node (lf 133602810945683) (lf 9298023783451228373008) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644900102929465414) (lf 116558836432926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380158383141290032) (lf 6494001586253917896712) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 10134560903) (lf 17114833147) (lf 8781713105571002810380) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 107214061027356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 94300641436780481776779288) (lf 7084369463003828371480) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 16711884953) (lf 1144019870012129344) (lf 16711884953) (lf 16711884953))) (node (node (lf 94567664820362) (lf 17249067201) (lf 9445804903823055896596) (lf 94567664820362)) (node (lf 129204361732267) (lf 1135014321366990912) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691405487) (lf 819750793317302300) (lf 106115691405487) (lf 106115691405487)) (node (lf 7315693637) (lf 9371810779537410097204) (lf 7315693637) (lf 7315693637))) (node (node (lf 3422724115) (lf 3244337) (lf 9445615768031868780592) (lf 3422724115)) (node (lf 131404458746027) (lf 9150341744470226436112) (lf 131404458746027) (lf 131404458746027)) (node (lf 1026937276495052932) (lf 810742501530304542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 139654889193596) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 3408241) (lf 10671579283) (lf 10671579283)) (node (lf 29140480991253) (lf 94568200765464) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071970524325265550) (lf 6641611585233067819048) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727329169461) (lf 9445525674049088651272) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 548871) (lf 9298276040563618513076) (lf 8560226073697495678984) (lf 548871)) (node (lf 104464276177038) (lf 3219847) (lf 104464276177038) (lf 104464276177038)) (node (lf 1499191) (lf 86871619387416) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 7084387486198430908456) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 84122371432581) (lf 141304224719085) (lf 8781442890692871716878) (lf 84122371432581)) (node (lf 31338833174565) (lf 1135014319085289502) (lf 31338833174565) (lf 31338833174565)) (node (lf 1126002723126591642) (lf 7822320290746845429784) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369885) (lf 9150395804158429397038) (lf 8389369885) (lf 8389369885))) (node (node (lf 96217938911371) (lf 3244301) (lf 8560145024297365651492) (lf 96217938911371)) (node (lf 130303739076749) (lf 6198790635077291409424) (lf 130303739076749) (lf 130303739076749)) (node (lf 9371810785588751548590) (lf 864791188308672540) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16040927463) (lf 116560447045686) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235091) (lf 3211583) (lf 882809985133166648) (lf 117108257235091)) (node (lf 11215908654132681310224) (lf 9150368766067990708240) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 99135754527527676485861384) (lf 7084360459103108497438) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773452463) (lf 1153049056546455635) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1335443) (lf 17114783927) (lf 9445399575458545303564) (lf 1335443)) (node (lf 417827) (lf 810727101253836816) (lf 417827) (lf 417827)) (node (lf 1107989974220161190) (lf 783720903363379224) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 9298086847040151207976) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 1006739467) (lf 115457101795695841518534718) (lf 6494001592850987663380) (lf 1006739467)) (node (lf 57728186064937) (lf 139651064365182) (lf 57728186064937) (lf 57728186064937)) (node (lf 1423205656265392156) (lf 837756396002066460) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 942181) (lf 9371810776238875213870) (lf 942181) (lf 942181))) (node (node (lf 26939175854093) (lf 3408159) (lf 1044926379994841126) (lf 26939175854093)) (node (lf 61027123601455) (lf 810727101253779472) (lf 61027123601455) (lf 61027123601455)) (node (lf 532529) (lf 1135012667535654940) (lf 532529) (lf 532529)) (node (lf 108807751456828358694338600) (lf 139650460008506) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10268893331) (lf 3457359) (lf 1153055653616320568) (lf 10268893331)) (node (lf 1466419) (lf 7600878292670588829712) (lf 1466419) (lf 1466419)) (node (lf 7969930299079227113608) (lf 9297996769550045495326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8657936489) (lf 8559955857719852957704) (lf 8657936489) (lf 8657936489)))) (node (node (node (lf 10000375941) (lf 141303956283625) (lf 1044912086343680012) (lf 10000375941)) (node (lf 99517413499013) (lf 878307490654584856) (lf 99517413499013) (lf 99517413499013)) (node (lf 66524816023605) (lf 95667712540696) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 864791195556511798) (lf 8120901705) (lf 8120901705))) (node (node (lf 7453250302387237781643) (lf 8658083961) (lf 9445534687845413175316) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 1135014320695902262) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 69823216705583) (lf 1134999473395925020) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892515) (lf 9150404814656219037748) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559503) (lf 3457321) (lf 8707664940288851722288) (lf 114910844559503)) (node (lf 97318524510351) (lf 7084261372214724771856) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663171) (lf 1144052852273938460) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 113263120072776) (lf 7315742763) (lf 7315742763))) (node (node (lf 84628054252196339615170568) (lf 3228003) (lf 9445795942803289505896) (lf 84628054252196339615170568)) (node (lf 8929061901273753084066) (lf 9371846788543219826704) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405666967755) (lf 9150539910550412492830) (lf 131405666967755) (lf 131405666967755)) (node (lf 111830139851395719213236274) (lf 8560036922513145774088) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11208351879) (lf 17114816755) (lf 6567779558648170446862) (lf 11208351879)) (node (lf 100617059377319) (lf 107214866432028) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228341803) (lf 9297978751853001097240) (lf 4228341803) (lf 4228341803)) (node (lf 1007699) (lf 14228488276) (lf 1007699) (lf 1007699))) (node (node (lf 25839664226315) (lf 1157564759124410560) (lf 8560036937906308562980) (lf 25839664226315)) (node (lf 129205167055019) (lf 1135017070347386952) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691372703) (lf 11677319196) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 113261777895476) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403111059) (lf 3277107) (lf 8707908134668730171440) (lf 10403111059)) (node (lf 131403384938639) (lf 810742500590780432) (lf 131403384938639) (lf 131403384938639)) (node (lf 15503794375) (lf 900814494077878302) (lf 15503794375) (lf 15503794375)) (node (lf 139104127639725) (lf 116007603994632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12550627467) (lf 3506545) (lf 12550627467) (lf 12550627467)) (node (lf 7852204085) (lf 837753097467166744) (lf 7852204085) (lf 7852204085)) (node (lf 5436465169) (lf 7379481348182792060968) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187076642734132) (lf 855758700152291336) (lf 112434676557187076642734132) (lf 112434676557187076642734132))))) (node (node (node (node (lf 1106053) (lf 9298276040562678857908) (lf 9445669789237164769288) (lf 1106053)) (node (lf 4362330141) (lf 3506557) (lf 4362330141) (lf 4362330141)) (node (lf 34638307680295) (lf 9371657641756916432920) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 9297996775047603634216) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 110512261111941) (lf 9445872513900345131228) (lf 1044913185855307790) (lf 110512261111941)) (node (lf 26940786663433) (lf 878304193193394216) (lf 26940786663433) (lf 26940786663433)) (node (lf 8389140539) (lf 116558433779736) (lf 8389140539) (lf 8389140539)) (node (lf 778319) (lf 7084369475098456277038) (lf 778319) (lf 778319))) (node (node (lf 113810124955783) (lf 3244303) (lf 8781587017975575740452) (lf 113810124955783)) (node (lf 1062946280693907596) (lf 6715299469142098378768) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9371806279240076607646) (lf 1144014369366392860) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16577847527) (lf 9372080996614564446262) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3178821) (lf 1153025966801928248) (lf 117110136316053)) (node (lf 106114751783081) (lf 6862999522521609830416) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107132035271) (lf 9371756724247253647390) (lf 128107132035271) (lf 128107132035271)) (node (lf 1076488969238724782) (lf 630578718380752904) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1409359877) (lf 70926621122665) (lf 747674507715854348) (lf 1409359877)) (node (lf 1466531) (lf 878307490117713936) (lf 1466531) (lf 1466531)) (node (lf 35737953558581) (lf 864785696656195608) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777815) (lf 837765199745728558) (lf 1777815) (lf 1777815))) (node (node (lf 2885804043) (lf 141304358887615) (lf 765693304271880212) (lf 2885804043)) (node (lf 97318121824421) (lf 900815593925050414) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356244511) (lf 1116979577059786780) (lf 35738356244511) (lf 35738356244511)) (node (lf 843843) (lf 9298059828740921819182) (lf 843843) (lf 843843))) (node (node (lf 5435957263) (lf 3522847) (lf 8560145025396877279270) (lf 5435957263)) (node (lf 61026049810471) (lf 900799095143366672) (lf 61026049810471) (lf 61026049810471)) (node (lf 70922862534705) (lf 1135017065582231580) (lf 70922862534705) (lf 70922862534705)) (node (lf 136904835899561) (lf 109964048269376) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671546515) (lf 3424597) (lf 8707908142365311565886) (lf 10671546515)) (node (lf 92487031319406406334308386) (lf 7084387473004291375120) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8560262142083443753096) (lf 7822284265248361283614) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8657936433) (lf 6567779555349635563528) (lf 8657936433) (lf 8657936433)))) (node (node (node (lf 13221666949) (lf 1153058410315284712) (lf 8781505939988143390732) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 954870333587488792) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35737953443865) (lf 9371729699350954491928) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 864793394579767354) (lf 14564368585) (lf 14564368585))) (node (node (lf 1206980094371930122) (lf 70926889590849) (lf 1153002877057695764) (lf 1206980094371930122)) (node (lf 58827831861259) (lf 900822190994817082) (lf 58827831861259) (lf 58827831861259)) (node (lf 69823216672799) (lf 100067101294620) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 102266661453876) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559497) (lf 3260715) (lf 1044931877552980016) (lf 114910844559497)) (node (lf 131403519221927) (lf 9371657637358869921808) (lf 131403519221927) (lf 131403519221927)) (node (lf 97926681115941660810297348) (lf 7084306415907579953182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 116562057658446) (lf 15906726091) (lf 15906726091))) (node (node (lf 972861642219094152) (lf 3260777) (lf 9445831974898843418734) (lf 972861642219094152)) (node (lf 1482805) (lf 138548129792016) (lf 1482805) (lf 1482805)) (node (lf 131405666967695) (lf 9372080983420424912926) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 7010528434717234380808) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7305658333200028598407) (lf 16846250171) (lf 747675607227482126) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 286748) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576115755) (lf 7600896311467144855576) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 1117005968829251662) (lf 1810643) (lf 1810643))) (node (node (lf 43433863667727) (lf 3219847) (lf 7674638258362913259556) (lf 43433863667727)) (node (lf 8633859947400709554314) (lf 14228676692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200686117023) (lf 1135002771930857500) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241445) (lf 139650057355316) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3506487) (lf 9445804919216218685488) (lf 1220629)) (node (lf 8781442908838841073806) (lf 11543904272) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8486430125394151096454) (lf 1116987276192055326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307833233580) (lf 936823495659749384) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 237581) (lf 3228021) (lf 237581) (lf 237581)) (node (lf 7852171301) (lf 927825091356753944) (lf 7852171301) (lf 7852171301)) (node (lf 14027399313) (lf 7379508369780556333096) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 1062924286098341896) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1597573) (lf 8523800631) (lf 9445804897225986129928) (lf 1597573)) (node (lf 1946361873) (lf 3441023) (lf 1946361873) (lf 1946361873)) (node (lf 105015642841255) (lf 6862945483724127797272) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 9371810772940340330536) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110512261243017) (lf 1139548161054703836) (lf 9445588727742406836238) (lf 110512261243017)) (node (lf 57727112241161) (lf 107214867365946) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362510365) (lf 9298275989428408090648) (lf 4362510365) (lf 4362510365)) (node (lf 17248755921) (lf 9371765740242601426990) (lf 17248755921) (lf 17248755921))) (node (node (lf 7600770206283894702214) (lf 3195157) (lf 8781713118765142343716) (lf 7600770206283894702214)) (node (lf 26941189349415) (lf 83572547584016) (lf 26941189349415) (lf 26941189349415)) (node (lf 532543) (lf 954865381221548060) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 9371810782835944980538) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087250813074) (lf 3293509) (lf 1071971067906097208) (lf 954862087250813074)) (node (lf 97318390276241) (lf 7600869285471334072336) (lf 97318390276241) (lf 97318390276241)) (node (lf 128107132035269) (lf 100066161770526) (lf 128107132035269) (lf 128107132035269)) (node (lf 8657952877) (lf 9445363544462503018504) (lf 8657952877) (lf 8657952877)))) (node (node (node (lf 4630618117) (lf 113643749955258445950943320) (lf 8560054939110678544396) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 1134996725959720976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35737953558569) (lf 1116987275789402136) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 819754099771097140) (lf 2023623) (lf 2023623))) (node (node (lf 10403029131) (lf 1153061709118619838) (lf 792714902036152340) (lf 10403029131)) (node (lf 128104984289447) (lf 1135014320159031342) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823350956087) (lf 810740295393411100) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 139649654702126) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398541) (lf 3227941) (lf 8781695105466144456742) (lf 44533509398541)) (node (lf 34637770711055) (lf 1134986279256293392) (lf 34637770711055) (lf 34637770711055)) (node (lf 140750441922736) (lf 16643981340) (lf 140750441922736) (lf 140750441922736)) (node (lf 1117020816129425576) (lf 138551351017536) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12282159239) (lf 3408215) (lf 9445804926912800079934) (lf 12282159239)) (node (lf 100617462112403) (lf 9371783738148436525072) (lf 100617462112403) (lf 100617462112403)) (node (lf 15772246155) (lf 109961766567966) (lf 15772246155) (lf 15772246155)) (node (lf 8657707057) (lf 8560027915313891016712) (lf 8657707057) (lf 8657707057)))) (node (node (node (lf 1006706695) (lf 1153058410180968664) (lf 8707908114877520871436) (lf 1006706695)) (node (lf 1368103) (lf 107212987154460) (lf 1368103) (lf 1368103)) (node (lf 94298575369917379513745432) (lf 98966247473176) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2040025) (lf 1144016571477246010) (lf 2040025) (lf 2040025))) (node (node (lf 95117487743109) (lf 17249067261) (lf 8707908119275567382548) (lf 95117487743109)) (node (lf 10994736881380117200906) (lf 1144021520219095098) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 96114251527134608856891422) (lf 136350985551900) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 7315726437) (lf 105565196386356) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248256140) (lf 3457327) (lf 1153018270220484656) (lf 936845489248256140)) (node (lf 105015105904807) (lf 6862945479326081286160) (lf 105015105904807) (lf 105015105904807)) (node (lf 1026937276696404162) (lf 9150341752166807830558) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943787) (lf 138552693194836) (lf 16040943787) (lf 16040943787))) (node (node (lf 118757524668552) (lf 3309933) (lf 118757524668552) (lf 118757524668552)) (node (lf 64325255864371) (lf 9372062961325334003728) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074416656582) (lf 864785697729937448) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727329415221) (lf 7010555456314998652936) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 40134926016521) (lf 8658067573) (lf 8781397854696597929998) (lf 40134926016521)) (node (lf 127005875298439) (lf 113262784528412) (lf 127005875298439) (lf 127005875298439)) (node (lf 105015911211163) (lf 9371783742546483036184) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 1144052855360962684) (lf 1728667) (lf 1728667))) (node (node (lf 96216999387275) (lf 3293443) (lf 801730897383931940) (lf 96216999387275)) (node (lf 97318390292621) (lf 17046986878) (lf 97318390292621) (lf 97318390292621)) (node (lf 105015911243935) (lf 864790088797028380) (lf 105015911243935) (lf 105015911243935)) (node (lf 16443547845) (lf 9150422830154240180278) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3277113) (lf 1098976173398360114) (lf 46732801155093)) (node (lf 26941189333009) (lf 1144008873016803344) (lf 26941189333009) (lf 26941189333009)) (node (lf 57729259986953) (lf 6715398556030482104350) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735119) (lf 1044951123838697520) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080563215) (lf 3375481) (lf 2080563215) (lf 2080563215)) (node (lf 134702322573477) (lf 1143997876691763224) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745107) (lf 9150395800859894513704) (lf 1745107) (lf 1745107)) (node (lf 139104933028021) (lf 7231979435594699227144) (lf 139104933028021) (lf 139104933028021)))))) (node (node (node (node (node (lf 155653) (lf 139104664330421) (lf 9445588724443871952904) (lf 155653)) (node (lf 87421510402190) (lf 3506553) (lf 87421510402190) (lf 87421510402190)) (node (lf 134152566751380) (lf 6862900447727854010392) (lf 134152566751380) (lf 134152566751380)) (node (lf 64327135043605) (lf 9150404808059149271080) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 92919001325703) (lf 141304224768245) (lf 7674638246268285353998) (lf 92919001325703)) (node (lf 8486322024707295297670) (lf 139648916504604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1126004372998078634) (lf 9298023787849274884120) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 98967723868206) (lf 1810525) (lf 1810525))) (node (node (lf 96217938927759) (lf 3547567) (lf 1071946878650089508) (lf 96217938927759)) (node (lf 97318390243469) (lf 1144052856904466556) (lf 97318390243469) (lf 97318390243469)) (node (lf 140200551833759) (lf 1135006070465789980) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274535) (lf 9371810780636921724982) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840616371454885892) (lf 3277117) (lf 8781695112063214223410) (lf 83418980840616371454885892)) (node (lf 4362477609) (lf 7379481334988652527632) (lf 4362477609) (lf 4362477609)) (node (lf 99135754527527676485877828) (lf 9297942726354516951070) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773485263) (lf 1044951124778221630) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 1204363) (lf 17114783987) (lf 8559928838321111941132) (lf 1204363)) (node (lf 303139) (lf 107212047613968) (lf 303139) (lf 303139)) (node (lf 105015642742935) (lf 9150341748868272947224) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 136350717116456) (lf 974937) (lf 974937))) (node (node (lf 7379454317793767399558) (lf 115457138711704186634616894) (lf 738671706507608084) (lf 7379454317793767399558)) (node (lf 57728185999397) (lf 136350985904248) (lf 57728185999397) (lf 57728185999397)) (node (lf 1423205656265441332) (lf 783713199668314140) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 17181638864) (lf 105564793733166) (lf 17181638864) (lf 17181638864))) (node (node (lf 1187857) (lf 3490073) (lf 9445525690541763067942) (lf 1187857)) (node (lf 26941189316623) (lf 756683904920027152) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362543153) (lf 927847081589604380) (lf 4362543153) (lf 4362543153)) (node (lf 8121032745) (lf 116560715481146) (lf 8121032745) (lf 8121032745))) (node (node (lf 2080579607) (lf 3457353) (lf 1071986461069115448) (lf 2080579607)) (node (lf 864788446912544912) (lf 7084369458605781860368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 128107668971721) (lf 7084387480700872769566) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944113) (lf 8559928836122088685576) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 10000343173) (lf 113643749955257345633878072) (lf 801717703244398604) (lf 10000343173)) (node (lf 125905692598437) (lf 878301993096364056) (lf 125905692598437) (lf 125905692598437)) (node (lf 66524279136281) (lf 6862972505321892069400) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 1116991675178090548) (lf 5973385289) (lf 5973385289))) (node (node (lf 13624270987) (lf 70927023841401) (lf 9445525680646158417940) (lf 13624270987)) (node (lf 792726454291169416) (lf 878307492667850806) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 34638576148511) (lf 11274616860) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925351) (lf 6863008549512073887796) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059469) (lf 3211559) (lf 9445831937515448074282) (lf 114908697059469)) (node (lf 91277957943850287122137102) (lf 6641539514444890226704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 565315) (lf 1144027563506122780) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 9298276011418640646208) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410069) (lf 3318163) (lf 9003056057440805912656) (lf 3825410069)) (node (lf 102816619585683) (lf 109960827043856) (lf 102816619585683) (lf 102816619585683)) (node (lf 100948774286038799349235726) (lf 136350046027806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 747672308692598792) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208302727) (lf 16980599027) (lf 9445804899425009385484) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 100066497314844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 94300641436780481642561560) (lf 100065759117336) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 778333) (lf 13423181896) (lf 778333) (lf 778333))) (node (node (lf 94567463469188) (lf 17249050873) (lf 6494001601647080685604) (lf 94567463469188)) (node (lf 102815948431499) (lf 1144019869408149568) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115691405471) (lf 837765192095219740) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315693605) (lf 109963242962996) (lf 7315693605) (lf 7315693605))) (node (node (lf 10134659219) (lf 3162419) (lf 8560226095687728234544) (lf 10134659219)) (node (lf 131403384971407) (lf 9297915697060171284496) (lf 131403384971407) (lf 131403384971407)) (node (lf 1630279) (lf 819749700785061918) (lf 1630279) (lf 1630279)) (node (lf 8389501035) (lf 9372081009808703979598) (lf 8389501035) (lf 8389501035))) (node (node (lf 10671579275) (lf 3441009) (lf 10671579275) (lf 10671579275)) (node (lf 64324987412517) (lf 783709901133414424) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 6715398561528040243240) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389300) (lf 801715504221143048) (lf 112434676557187077582389300) (lf 112434676557187077582389300))))) (node (node (node (node (lf 155659) (lf 9298276040563618382004) (lf 8707800026287440527368) (lf 155659)) (node (lf 855771350710796430) (lf 3375485) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638441930803) (lf 7600770210677578252312) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974708232082422267924) (lf 7379535391378320605224) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 92918464454789) (lf 141304224719069) (lf 9445525677347623534606) (lf 92918464454789)) (node (lf 22542605918217) (lf 783718705078321192) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224227823600260169882) (lf 9150485864056349065240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 9297969756748374245422) (lf 1810645) (lf 1810645))) (node (node (lf 113810124955787) (lf 3293453) (lf 8781505953182282924068) (lf 113810124955787)) (node (lf 792728653582860428) (lf 774702708455309328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9371810785588751548574) (lf 12214255644) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16577798375) (lf 138550679928886) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283283) (lf 3277119) (lf 1044939574134423608) (lf 117110136283283)) (node (lf 97318524526761) (lf 9297942718657935556624) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912455614661) (lf 98966650126366) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773255855) (lf 1153052355081388115) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1597587) (lf 16577781943) (lf 6567779557548658819084) (lf 1597587)) (node (lf 1351843) (lf 810737552788455440) (lf 1351843) (lf 1351843)) (node (lf 1107989974220161174) (lf 810742501127651352) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 9372080988917983051816) (lf 1777875) (lf 1777875))) (node (node (lf 1812045835) (lf 141304358985967) (lf 747678905762365460) (lf 1812045835)) (node (lf 57727649128457) (lf 878300895061114926) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564735) (lf 864777994168942620) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 109962840309806) (lf 827427) (lf 827427))) (node (node (lf 44531361898509) (lf 3440927) (lf 1062940778772758566) (lf 44531361898509)) (node (lf 61026184060943) (lf 819734300642738192) (lf 61026184060943) (lf 61026184060943)) (node (lf 8657575985) (lf 1144019866924613660) (lf 8657575985) (lf 8657575985)) (node (lf 136904835915977) (lf 9298086856935755857978) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671562903) (lf 3490127) (lf 7674728344649111994430) (lf 10671562903)) (node (lf 32439284441139) (lf 9150404794865009737744) (lf 32439284441139) (lf 32439284441139)) (node (lf 8560226109437932765320) (lf 9371783745845017919518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726417) (lf 9445399573259522048008) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 11074117765) (lf 136905641238745) (lf 1071933684510556172) (lf 11074117765)) (node (lf 125906229502117) (lf 900827138058944536) (lf 125906229502117) (lf 125906229502117)) (node (lf 31339638497305) (lf 7600842268271616311320) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973286937) (lf 12215222326) (lf 5973286937) (lf 5973286937))) (node (node (lf 1155085) (lf 70927023808577) (lf 1044916484390191124) (lf 1155085)) (node (lf 1044931881915957384) (lf 1144021519950659638) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 69823216705567) (lf 1144006672784883740) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990891) (lf 9297978767246163886132) (lf 1990891) (lf 1990891))) (node (node (lf 97316510998665) (lf 3162411) (lf 8781451916583824146480) (lf 97316510998665)) (node (lf 131403519221931) (lf 86871082516496) (lf 131403519221931) (lf 131403519221931)) (node (lf 1613893) (lf 6420223629252828135454) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 116561655005256) (lf 7449960491) (lf 7449960491))) (node (node (lf 84122774184073) (lf 3342691) (lf 9003083092232709718120) (lf 84122774184073)) (node (lf 8929043885775664726162) (lf 113259361976336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858300559) (lf 9298113863140357341214) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 8781397851398063046664) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355835527) (lf 17114816747) (lf 7010501416418004992014) (lf 13355835527)) (node (lf 96218610196615) (lf 105564055535644) (lf 96218610196615) (lf 96218610196615)) (node (lf 3959840811) (lf 9371765728147973521432) (lf 3959840811) (lf 3959840811)) (node (lf 1007691) (lf 16644407416) (lf 1007691) (lf 1007691))) (node (node (lf 25840603766799) (lf 3162371) (lf 9445480653445977653284) (lf 25840603766799)) (node (lf 129205167022219) (lf 1144024269602144328) (lf 129205167022219) (lf 129205167022219)) (node (lf 140200686117047) (lf 927837185984806940) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906709733) (lf 116560312827956) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3359031) (lf 8781695110963702595632) (lf 12013723795)) (node (lf 131404458745999) (lf 819749699845537808) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512007) (lf 11544018974) (lf 13490512007) (lf 13490512007)) (node (lf 139104127590573) (lf 74773166489608) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 837756402512576650) (lf 3391859) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339638464533) (lf 864774695634042904) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 7822203205952626606120) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028083) (lf 882780298319167496) (lf 139104933028083) (lf 139104933028083))))) (node (node (node (node (lf 1138821) (lf 2023543) (lf 8781695088973470040072) (lf 1138821)) (node (lf 2080579601) (lf 3359103) (lf 2080579601) (lf 2080579601)) (node (lf 93696104730989123407855638) (lf 6420223625954293252120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 9371783751342576058408) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 92919001391241) (lf 1153060609606975724) (lf 1071934784022183950) (lf 92919001391241)) (node (lf 57727649128487) (lf 900827139132686376) (lf 57727649128487) (lf 57727649128487)) (node (lf 3959857181) (lf 136349643374616) (lf 3959857181) (lf 3959857181)) (node (lf 1040479) (lf 100067235512366) (lf 1040479) (lf 1040479))) (node (node (lf 113811198697607) (lf 3408145) (lf 8707908128071660404772) (lf 113811198697607)) (node (lf 1062944631225090188) (lf 6862873421732043227152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1581121) (lf 864793387331960860) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 105565599039546) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283269) (lf 3195205) (lf 1153029265336860728) (lf 117110136283269)) (node (lf 97318524493969) (lf 7084360451406527102992) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912455614601) (lf 6863008537417445982238) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144045712696787118) (lf 7010393326728413020168) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 4630585349) (lf 70926621122617) (lf 7010510422517748121612) (lf 4630585349)) (node (lf 55528894308389) (lf 13087408144) (lf 55528894308389) (lf 55528894308389)) (node (lf 31339772813353) (lf 900814493675225112) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 864786797510000686) (lf 1728711) (lf 1728711))) (node (node (lf 2885902347) (lf 140204578824383) (lf 9002776801278559600660) (lf 2885902347)) (node (lf 92919941079177) (lf 13087653934) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823350956091) (lf 1134993975837704220) (lf 69823350956091) (lf 69823350956091)) (node (lf 942187) (lf 116559910174766) (lf 942187) (lf 942187))) (node (node (lf 44533509398543) (lf 3211553) (lf 8560226090190170095654) (lf 44533509398543)) (node (lf 34637770743823) (lf 9663905808) (lf 34637770743823) (lf 34637770743823)) (node (lf 8657575993) (lf 1144024264971190300) (lf 8657575993) (lf 8657575993)) (node (lf 128108474212521) (lf 113262583201856) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159251) (lf 3490133) (lf 8781695118660283990078) (lf 12282159251)) (node (lf 92487031301390908245950482) (lf 102264245534736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1663051) (lf 9150449838557864919070) (lf 1663051) (lf 1663051)) (node (lf 7315529777) (lf 738665109437841416) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 13221798021) (lf 1153058410315284696) (lf 9445588726642895208460) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 1116999920173121560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 66524816023593) (lf 6715425574329711493144) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 12483657786) (lf 16711885013) (lf 16711885013))) (node (node (lf 1206980094170578948) (lf 8658067521) (lf 8781505944386189901844) (lf 1206980094170578948)) (node (lf 10994520702000933650442) (lf 13087752250) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 69823216607263) (lf 102266124582940) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990819) (lf 9150422829054728552500) (lf 1990819) (lf 1990819))) (node (node (lf 792713258540826760) (lf 3309867) (lf 1062946276330897456) (lf 792713258540826760)) (node (lf 105015240155279) (lf 6420223621556246741008) (lf 105015240155279) (lf 105015240155279)) (node (lf 11953940565910645915652) (lf 7379454321087469649950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 138552290541646) (lf 15906726059) (lf 15906726059))) (node (node (lf 118757524684948) (lf 3178861) (lf 118757524684948) (lf 118757524684948)) (node (lf 3825639475) (lf 139647641436176) (lf 3825639475) (lf 3825639475)) (node (lf 113813078204559) (lf 783720904437121064) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 7231889363602151653384) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1122313) (lf 9372081034555501134010) (lf 7010510423617259749390) (lf 1122313)) (node (lf 100617059360903) (lf 1335324) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015911276715) (lf 7822257240352062128152) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 1144027566593523790) (lf 1810635) (lf 1810635))) (node (node (lf 81604190059559036492267526) (lf 3227907) (lf 8560081973902582349860) (lf 81604190059559036492267526)) (node (lf 8633913990596238000266) (lf 16644595832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 105015911309487) (lf 1144009971319816220) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443613413) (lf 9298276004821570879540) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801122323) (lf 3522871) (lf 9445831940813982957616) (lf 46732801122323)) (node (lf 8781505959783715651726) (lf 927836090902626320) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1646665) (lf 1135001674701570078) (lf 1646665) (lf 1646665)) (node (lf 138554371817644) (lf 950356289404665892) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1946329101) (lf 3277173) (lf 1946329101) (lf 1946329101)) (node (lf 7852171285) (lf 954846689523630104) (lf 7852171285) (lf 7852171285)) (node (lf 114912791167120) (lf 98967321215016) (lf 114912791167120) (lf 114912791167120)) (node (lf 139104664576181) (lf 1071931485487300616) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1138823) (lf 16712130803) (lf 9445831918823750402056) (lf 1138823)) (node (lf 4362313753) (lf 3473791) (lf 4362313753) (lf 4362313753)) (node (lf 105015642841239) (lf 7084306412609045069848) (lf 105015642841239) (lf 105015642841239)) (node (lf 9002984002601856041108) (lf 109962437656616) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 6198790635083801870468) (lf 1153060609204256988) (lf 8707908115977032499214) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 105564660326464) (lf 31339370061861) (lf 31339370061861)) (node (lf 8389140533) (lf 9372062965723380514840) (lf 8389140533) (lf 8389140533)) (node (lf 140752254075088) (lf 7084387489496965791790) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 7600842263877932630150) (lf 3227925) (lf 9445831934216913190948) (lf 7600842263877932630150)) (node (lf 34637904994347) (lf 9150269686876188377104) (lf 34637904994347) (lf 34637904994347)) (node (lf 35738356228145) (lf 1116994970222805020) (lf 35738356228145) (lf 35738356228145)) (node (lf 9076870068535266164902) (lf 109963645616186) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230218758660702340) (lf 3342661) (lf 1062977062656868408) (lf 7822230218758660702340)) (node (lf 106114751766673) (lf 9150395787665754980368) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912455598217) (lf 7600878300367170224158) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976913) (lf 6124958618387998687240) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 2483200005) (lf 113643749955258445950943288) (lf 9445498654650347634700) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 1135014318145765392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35737953558553) (lf 1135001674298916888) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 837768498280611892) (lf 1630359) (lf 1630359))) (node (node (lf 11476770955) (lf 1153061709118554302) (lf 8560081965106489327636) (lf 11476770955)) (node (lf 128104447402121) (lf 1144009973803499566) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356146207) (lf 819747494782369820) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925349) (lf 9150512897748741242926) (lf 1925349) (lf 1925349))) (node (node (lf 3288473609) (lf 3260709) (lf 9445804913718660546598) (lf 3288473609)) (node (lf 61027123585063) (lf 1143993478645252112) (lf 61027123585063) (lf 61027123585063)) (node (lf 17181450430) (lf 16912449564) (lf 17181450430) (lf 17181450430)) (node (lf 1049465172316979368) (lf 139650862661696) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6715326495144419672198) (lf 3424599) (lf 9445831948510564352062) (lf 6715326495144419672198)) (node (lf 133602945179827) (lf 7379562399781945344016) (lf 133602945179827) (lf 133602945179827)) (node (lf 1053955576127045770) (lf 9150485867354883948574) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380159482921549904) (lf 8781388844198808289288) (lf 13577380159482921549904) (lf 13577380159482921549904)))) (node (node (node (lf 2617319431) (lf 8523849851) (lf 8781695091172493295628) (lf 2617319431)) (node (lf 30239724216359) (lf 107213658325020) (lf 30239724216359) (lf 30239724216359)) (node (lf 94300641436780481776877608) (lf 9150395792063801491480) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1777817) (lf 900825490133680192) (lf 1777817) (lf 1777817))) (node (node (lf 774698310208405636) (lf 141304359002305) (lf 8781695095570539806740) (lf 774698310208405636)) (node (lf 90068884532267569981440010) (lf 12886237248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 96114251527134608588390430) (lf 138550008840220) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7852597349) (lf 7600923348458071916596) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845489248256136) (lf 3506479) (lf 8560145030894435418160) (lf 936845489248256136)) (node (lf 96218744414351) (lf 7084306408210998558736) (lf 96218744414351) (lf 96218744414351)) (node (lf 954873085387358340) (lf 9297915704756752678942) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846250155) (lf 139652204838996) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080612379) (lf 3342701) (lf 2080612379) (lf 2080612379)) (node (lf 3557187621) (lf 9372080975723843518480) (lf 3557187621) (lf 3557187621)) (node (lf 936862535504150670) (lf 11544100904) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867093) (lf 7674638242969750470664) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 40134926082057) (lf 8658067565) (lf 9445480641351349747726) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 116559171977244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 138001528610987) (lf 105563317338136) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 6715425586424339398702) (lf 2056395) (lf 2056395))) (node (node (lf 113809185431691) (lf 3318163) (lf 9002812838871671652388) (lf 113809185431691)) (node (lf 130304007577771) (lf 17047249022) (lf 130304007577771) (lf 130304007577771)) (node (lf 140200551866543) (lf 900818886352863260) (lf 140200551866543) (lf 140200551866543)) (node (lf 16443547813) (lf 9297996782744185028662) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509573) (lf 3309881) (lf 1153019369732112434) (lf 46731190509573)) (node (lf 3288719401) (lf 6641611572038928285712) (lf 3288719401) (lf 3288719401)) (node (lf 57729796874309) (lf 6862972508620426952734) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735087) (lf 1153037514895786032) (lf 8523735087) (lf 8523735087))) (node (node (lf 4228112399) (lf 3408249) (lf 4228112399) (lf 4228112399)) (node (lf 134702322573461) (lf 6198817661073102192664) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 9297969753449839362088) (lf 1728707) (lf 1728707)) (node (lf 136905641205941) (lf 7674701293364533772296) (lf 136905641205941) (lf 136905641205941)))))) (node (node (node (node (node (lf 90119) (lf 134705544077493) (lf 7674728314962298044424) (lf 90119)) (node (lf 104464276209814) (lf 3539321) (lf 104464276209814) (lf 104464276209814)) (node (lf 1098977826827436180) (lf 7084261376612771282968) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632900) (lf 9297978760649094119464) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110511187370119) (lf 141304224768237) (lf 8560081961807954444302) (lf 110511187370119)) (node (lf 1384489) (lf 139651063988252) (lf 1384489) (lf 1384489)) (node (lf 1126004372998078618) (lf 9371810764144247308312) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 7600869301964008489006) (lf 8389369941) (lf 8389369941))) (node (node (lf 113810124972175) (lf 3178765) (lf 1098968476816965668) (lf 113810124972175)) (node (lf 130304007577765) (lf 684626310076760080) (lf 130304007577765) (lf 130304007577765)) (node (lf 140200551768223) (lf 1144013269854748700) (lf 140200551768223) (lf 140200551768223)) (node (lf 7449927719) (lf 109963377180726) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980840616371656237060) (lf 3326269) (lf 8781713126461723738162) (lf 83418980840616371656237060)) (node (lf 3288670225) (lf 95667175669776) (lf 3288670225) (lf 3288670225)) (node (lf 99135754491495030974873608) (lf 6715425577628246376478) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 140203773485231) (lf 1071972722542493758) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1335435) (lf 16577880247) (lf 8559955859918876213260) (lf 1335435)) (node (lf 319523) (lf 94568939913232) (lf 319523) (lf 319523)) (node (lf 135802505322663) (lf 9297915701458217795608) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 138549740404776) (lf 729111) (lf 729111))) (node (node (lf 7379454317793767399556) (lf 115457138711704186097745982) (lf 9002749779680795328532) (lf 7379454317793767399556)) (node (lf 57727112224777) (lf 136352529481848) (lf 57727112224777) (lf 57727112224777)) (node (lf 1423205656265441308) (lf 810734797835190300) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 843877) (lf 7600923345159537033262) (lf 843877) (lf 843877))) (node (node (lf 9346855575561) (lf 3522841) (lf 801731996895559718) (lf 9346855575561)) (node (lf 61026184060967) (lf 94567663894544) (lf 61026184060967) (lf 61026184060967)) (node (lf 532537) (lf 954868679756480540) (lf 532537) (lf 532537)) (node (lf 7047028777) (lf 136351925076026) (lf 7047028777) (lf 7047028777))) (node (node (lf 3691192343) (lf 3359055) (lf 1099008059235991608) (lf 3691192343)) (node (lf 864788446912512144) (lf 7379517363785671557136) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 128107132035209) (lf 102265185058846) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657952817) (lf 666607515399782408) (lf 8657952817) (lf 8657952817)))) (node (node (node (lf 11074084997) (lf 136905775554793) (lf 8560090967907697573900) (lf 11074084997)) (node (lf 99517145063557) (lf 878304192119652376) (lf 99517145063557) (lf 99517145063557)) (node (lf 35737953542185) (lf 7084333434206809341976) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901717) (lf 1144013272942362676) (lf 8120901717) (lf 8120901717))) (node (node (lf 11476885643) (lf 8658083965) (lf 801722101290909716) (lf 11476885643)) (node (lf 1044931881915957412) (lf 13087719478) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 69823216705591) (lf 954855485616750620) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990887) (lf 7084369478396991160372) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015049) (lf 3227943) (lf 801737494453698608) (lf 97316511015049)) (node (lf 97318524510375) (lf 6715326490739862650896) (lf 97318524510375) (lf 97318524510375)) (node (lf 1614019) (lf 1135043453861691420) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 9372062987713613070400) (lf 8255283307) (lf 8255283307))) (node (node (lf 3825410057) (lf 3514795) (lf 8781713142954398154832) (lf 3825410057)) (node (lf 133603213631667) (lf 9150485859658302554128) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465358) (lf 138549069316126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 7010510420318724866056) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355786375) (lf 16980599019) (lf 9445831921022773657612) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 107214597963804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1531963) (lf 7600878297068635340824) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 1117002670294368328) (lf 761883) (lf 761883))) (node (node (lf 94567664820356) (lf 17249050817) (lf 747687701855387684) (lf 94567664820356)) (node (lf 129205167038635) (lf 1144021520621748288) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200686117051) (lf 864786790262095900) (lf 140200686117051) (lf 140200686117051)) (node (lf 7852564549) (lf 9150485879449511854132) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403094675) (lf 3195187) (lf 8707800048277673082928) (lf 10403094675)) (node (lf 105015105872015) (lf 9371702673355143708688) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302198343) (lf 837764099294576670) (lf 5302198343) (lf 5302198343)) (node (lf 8389501029) (lf 9372081032898448162936) (lf 8389501029) (lf 8389501029))) (node (node (lf 12550660251) (lf 3457393) (lf 12550660251) (lf 12550660251)) (node (lf 3825639461) (lf 810731499300290584) (lf 3825639461) (lf 3825639461)) (node (lf 5436465225) (lf 6862972514117985091624) (lf 5436465225) (lf 5436465225)) (node (lf 112434528969722038816768052) (lf 7674647250169005228040) (lf 112434528969722038816768052) (lf 112434528969722038816768052))))) (node (node (node (node (lf 548875) (lf 9150688575524852891828) (lf 8781587002582412951560) (lf 548875)) (node (lf 2080612377) (lf 3391869) (lf 2080612377) (lf 2080612377)) (node (lf 31339772796967) (lf 9150296712871999160344) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 102265856147496) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 92919001325701) (lf 141304224653533) (lf 8781451897892126474254) (lf 92919001325701)) (node (lf 57727112241189) (lf 878297596123529256) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362559541) (lf 9371846792941266337816) (lf 4362559541) (lf 4362559541)) (node (lf 2072797) (lf 9371756733043346669614) (lf 2072797) (lf 2072797))) (node (node (lf 113811198697611) (lf 3326221) (lf 8560226089090658467876) (lf 113811198697611)) (node (lf 1062946280693907620) (lf 6420151563962208682000) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9371810785588751483038) (lf 1116992771199516700) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638257863) (lf 139650191573046) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 3350935) (lf 1062953972912341048) (lf 99516071190661)) (node (lf 106114751783085) (lf 9371729694952907980816) (lf 106114751783085) (lf 106114751783085)) (node (lf 128106595147973) (lf 9150395795362336374814) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983758) (lf 5239505895649074839560) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 7158066364012550996100) (lf 9372063017957968363702) (lf 738667308461096972) (lf 7158066364012550996100)) (node (lf 1368227) (lf 878300893047848976) (lf 1368227) (lf 1368227)) (node (lf 1107986125593821334) (lf 819749700382408728) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 810743601981456430) (lf 1777863) (lf 1777863))) (node (node (lf 2885787659) (lf 141304358985919) (lf 9002758786880050085908) (lf 2885787659)) (node (lf 57728185999369) (lf 819750800632234030) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356244535) (lf 10603446300) (lf 35738356244535) (lf 35738356244535)) (node (lf 876647) (lf 7822320302841473335342) (lf 876647) (lf 876647))) (node (node (lf 1140973577) (lf 3473695) (lf 1071947978161717286) (lf 1140973577)) (node (lf 34637770743847) (lf 837748699420655632) (lf 34637770743847) (lf 34637770743847)) (node (lf 1056833) (lf 13422362652) (lf 1056833) (lf 1056833)) (node (lf 136904835915945) (lf 9298276008120105762874) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268893319) (lf 3375445) (lf 8560172060188781084734) (lf 10268893319)) (node (lf 63225610018867) (lf 9297978747454954586128) (lf 63225610018867) (lf 63225610018867)) (node (lf 8560262138234951729288) (lf 105563719991326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315726385) (lf 6125057697579801018376) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 13221601413) (lf 141303956185305) (lf 1152998479011184652) (lf 13221601413)) (node (lf 125906229436549) (lf 13087473688) (lf 125906229436549) (lf 125906229436549)) (node (lf 66524279119913) (lf 9150368770466037219352) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901657) (lf 1116992774689718326) (lf 8120901657) (lf 8120901657))) (node (node (lf 15944059559941) (lf 8658083905) (lf 1071938082557067284) (lf 15944059559941)) (node (lf 1044931881915941000) (lf 864793393975787578) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 34638307647519) (lf 95669054717980) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925315) (lf 7084387492795500675124) (lf 1925315) (lf 1925315))) (node (node (lf 114908697043081) (lf 3195179) (lf 855780690384846896) (lf 114908697043081)) (node (lf 105015240155303) (lf 9150296708473952649232) (lf 105015240155303) (lf 105015240155303)) (node (lf 11953868501719538221060) (lf 6641584558137745408030) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 138551887888456) (lf 16040960235) (lf 16040960235))) (node (node (lf 119307280490633) (lf 3178857) (lf 9445804950002544263272) (lf 119307280490633)) (node (lf 8929061900174174208146) (lf 116557896908816) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 131405666967751) (lf 9298275992726942973982) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 6494019600652427411464) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208417415) (lf 17114816699) (lf 9445471634152094990350) (lf 11208417415)) (node (lf 127005338443943) (lf 107215269134364) (lf 127005338443943) (lf 127005338443943)) (node (lf 3959775259) (lf 7084387477402337886232) (lf 3959775259) (lf 3959775259)) (node (lf 1007643) (lf 16912842876) (lf 1007643) (lf 1007643))) (node (node (lf 43432789811215) (lf 3187075) (lf 9445498667844487168036) (lf 43432789811215)) (node (lf 6862972516324592599178) (lf 13826023502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115691307167) (lf 954858784151683100) (lf 106115691307167) (lf 106115691307167)) (node (lf 16443580645) (lf 136351522422836) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013756563) (lf 3424567) (lf 9445777897618454413360) (lf 12013756563)) (node (lf 7010555477762724118670) (lf 837764098355052560) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15503843527) (lf 927836091842150430) (lf 15503843527) (lf 15503843527)) (node (lf 138554371817700) (lf 936823494854443016) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1946329101) (lf 3178869) (lf 1946329101) (lf 1946329101)) (node (lf 64325255864357) (lf 900803493189877784) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448521) (lf 9297942731852075089960) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320661) (lf 936823494652919816) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 1204357) (lf 8523817079) (lf 9003056017858387312648) (lf 1204357)) (node (lf 4362330137) (lf 3383707) (lf 4362330137) (lf 4362330137)) (node (lf 93696104703966975552176150) (lf 6641584554839210524696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 105564391079976) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110511187435657) (lf 1153060609606975708) (lf 1098956382189060110) (lf 110511187435657)) (node (lf 31338833174537) (lf 927833893154439208) (lf 31338833174537) (lf 31338833174537)) (node (lf 8389091381) (lf 138548666662936) (lf 8389091381) (lf 8389091381)) (node (lf 778271) (lf 9150404811357684154414) (lf 778271) (lf 778271))) (node (node (lf 113811198828687) (lf 3440913) (lf 8781695104366632828964) (lf 113811198828687)) (node (lf 1062946280693858444) (lf 7084234350616960499728) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 4362592313) (lf 12482723868) (lf 4362592313) (lf 4362592313)) (node (lf 16040911015) (lf 7600923351756606799930) (lf 16040911015) (lf 16040911015))) (node (node (lf 810731505810817156) (lf 3227973) (lf 1044949469739221048) (lf 810731505810817156)) (node (lf 106114751783057) (lf 7379508356586416799760) (lf 106114751783057) (lf 106114751783057)) (node (lf 128106595147913) (lf 7084369466302363254814) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712428351662) (lf 7674476113383164837896) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 1409392645) (lf 66528306077753) (lf 8560036924712169029644) (lf 1409392645)) (node (lf 10773132748219717271556) (lf 1116982327450206224) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 31339772813337) (lf 11543969816) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023635) (lf 11678351406) (lf 2023635) (lf 2023635))) (node (node (lf 5033517067) (lf 140204310388927) (lf 9445498659048394145812) (lf 5033517067)) (node (lf 128104447402149) (lf 1116988376039227438) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356211759) (lf 1144001175226662940) (lf 35738356211759) (lf 35738356211759)) (node (lf 942147) (lf 136351119769646) (lf 942147) (lf 942147))) (node (node (lf 1140957193) (lf 3178789) (lf 8707800042780114944038) (lf 1140957193)) (node (lf 61027123585067) (lf 927820693310242832) (lf 61027123585067) (lf 61027123585067)) (node (lf 141300197744817) (lf 13825064988) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835670185) (lf 116561118134336) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671546503) (lf 3539285) (lf 9003056047545201262654) (lf 10671546503)) (node (lf 92487031319405306755432466) (lf 9150422809263519252496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15772278987) (lf 9298023791147809767454) (lf 15772278987) (lf 15772278987)) (node (lf 8657903665) (lf 7010501413119470108680) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 7231862348606289805445) (lf 1121531563521933528) (lf 8560172032700990390284) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 1135014318682636312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 66524816023577) (lf 6862999526919656341528) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 927843789363068986) (lf 14564368537) (lf 14564368537))) (node (node (lf 1206980094371930116) (lf 8658034753) (lf 9002893894868871446548) (lf 1206980094371930116)) (node (lf 10994736881380318601250) (lf 954870335869190202) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 96111964126363120197550110) (lf 1409052) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8929278100447367282850) (lf 9297996781644673400884) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936828446616682632) (lf 3326251) (lf 1071953475719856176) (lf 936828446616682632)) (node (lf 131404458762415) (lf 6641584550441164013584) (lf 131404458762415) (lf 131404458762415)) (node (lf 125908377215173) (lf 92369580261406) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 139651802185806) (lf 16846282987) (lf 16846282987))) (node (node (lf 972861642219094152) (lf 3244397) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638579237) (lf 9298086833846011674640) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717199) (lf 810742502201393192) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 7674611221371986198536) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 22541666230281) (lf 2072701) (lf 7231871352502177021966) (lf 22541666230281)) (node (lf 127005875364007) (lf 548892) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911276699) (lf 9150422813661565763608) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056413) (lf 1117009267364134996) (lf 2056413) (lf 2056413))) (node (node (lf 81605370723245044522893318) (lf 3252619) (lf 8707655926492527198244) (lf 81605370723245044522893318)) (node (lf 8633913991695749628042) (lf 16912769148) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 105015911309471) (lf 819754091852234780) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676933) (lf 9372080995515052818484) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004497941) (lf 3178809) (lf 1044932977064607794) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 1116987275252531216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259987013) (lf 1144008873956327454) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554371768492) (lf 116009617260582) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 6241361933) (lf 3342709) (lf 6241361933) (lf 6241361933)) (node (lf 64324987297813) (lf 1116976278524887064) (lf 64324987297813) (lf 64324987297813)) (node (lf 696403) (lf 7600869298665473605672) (lf 696403) (lf 696403)) (node (lf 134706483601589) (lf 1098953083654176776) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1204359) (lf 17114800375) (lf 6124958620587021942796) (lf 1204359)) (node (lf 4362313745) (lf 3506559) (lf 4362313745) (lf 4362313745)) (node (lf 135802505322675) (lf 92369177608216) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002017000365523092) (lf 9298059825442386935848) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 7379382255801213173892) (lf 2089087) (lf 9003056021156922195982) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 107215270019136) (lf 26940786647049) (lf 26940786647049)) (node (lf 8389140509) (lf 9372080980121890029592) (lf 8389140509) (lf 8389140509)) (node (lf 14765719760) (lf 102266258800686) (lf 14765719760) (lf 14765719760))) (node (node (lf 7600842271574581174410) (lf 3277077) (lf 792724797640802342) (lf 7600842271574581174410)) (node (lf 26941189349391) (lf 9297843639466133225488) (lf 26941189349391) (lf 26941189349391)) (node (lf 4362592313) (lf 1135009369000722460) (lf 4362592313) (lf 4362592313)) (node (lf 1908841) (lf 9150485882748046737466) (lf 1908841) (lf 1908841))) (node (node (lf 954862087049461892) (lf 3375433) (lf 1071984262045827128) (lf 954862087049461892)) (node (lf 106114751733905) (lf 9297969740255699828752) (lf 106114751733905) (lf 106114751733905)) (node (lf 128107668906181) (lf 9150404802561591132190) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976881) (lf 6493893499862860808200) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 4630683653) (lf 113643749955258445950812216) (lf 792710503989641228) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 1144021517400522768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 66524816023607) (lf 1144008873553674264) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 864790096044884020) (lf 2023575) (lf 2023575))) (node (node (lf 13624254603) (lf 1153061708850118846) (lf 8707655917696434176020) (lf 13624254603)) (node (lf 128104984289445) (lf 1144021519413788718) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823350956079) (lf 837761893560287260) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990885) (lf 9298086850338686091310) (lf 1990885) (lf 1990885))) (node (node (lf 82209907429028706310520840) (lf 3309861) (lf 1071950177184972842) (lf 82209907429028706310520840)) (node (lf 61026049777679) (lf 6198817656675055681552) (lf 61026049777679) (lf 61026049777679)) (node (lf 140750441922736) (lf 17046683676) (lf 140750441922736) (lf 140750441922736)) (node (lf 1117020816129196200) (lf 9298086860234290741312) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1253401) (lf 3490135) (lf 9445804930211334963268) (lf 1253401)) (node (lf 102816485367955) (lf 105562780467216) (lf 102816485367955) (lf 102816485367955)) (node (lf 1695823) (lf 9298059819944828796958) (lf 1695823) (lf 1695823)) (node (lf 13577380159482921353264) (lf 9445471630853560107016) (lf 13577380159482921353264) (lf 13577380159482921353264)))) (node (node (node (lf 2617368583) (lf 8389615675) (lf 9003056020057410568204) (lf 2617368583)) (node (lf 56628540137479) (lf 11544059932) (lf 56628540137479) (lf 56628540137479)) (node (lf 94300641436780481776877592) (lf 9297969744653746339864) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 16711885001) (lf 12886310976) (lf 16711885001) (lf 16711885001))) (node (node (lf 79174300680324) (lf 17249067257) (lf 9445777882225291624468) (lf 79174300680324)) (node (lf 102816082665643) (lf 13087801408) (lf 102816082665643) (lf 102816082665643)) (node (lf 96114251522628260181950494) (lf 139649520484380) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7047258149) (lf 9150449850652492824628) (lf 7047258149) (lf 7047258149))) (node (node (lf 936845489248239752) (lf 3178801) (lf 8707718983484380266544) (lf 936845489248239752)) (node (lf 131403384971431) (lf 7379454313390888255504) (lf 131403384971431) (lf 131403384971431)) (node (lf 1026930679425286276) (lf 9371702681051725103134) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 138555109113976) (lf 15772246187) (lf 15772246187))) (node (node (lf 3959660571) (lf 3285391) (lf 3959660571) (lf 3959660571)) (node (lf 3557187605) (lf 711652306021744664) (lf 3557187605) (lf 3557187605)) (node (lf 1071971074416656526) (lf 954857690277511208) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727597867061) (lf 8560081958509419560968) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 84122371432583) (lf 8389566573) (lf 6494019603950962294798) (lf 84122371432583)) (node (lf 8486322024707362447522) (lf 116561319460892) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102816351084699) (lf 7600923333064909127704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 6862999539014284247086) (lf 1663131) (lf 1663131))) (node (node (lf 87420906365063) (lf 3350935) (lf 9445534696641506197540) (lf 87420906365063)) (node (lf 95119232770189) (lf 1135023667417153620) (lf 95119232770189) (lf 95119232770189)) (node (lf 140200551866527) (lf 12080021532) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 9371783759039157452854) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 3178813) (lf 8560145031993947045938) (lf 46732801187861)) (node (lf 35737416622097) (lf 6715398548333900709904) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535120437257) (lf 7084333437505344225310) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 104459175182392) (lf 7449731119) (lf 7449731119))) (node (node (lf 86441664369572064459407374) (lf 3424633) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 134702322458773) (lf 774706007527112728) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 6863008542915004121128) (lf 1990867) (lf 1990867)) (node (lf 136905641074869) (lf 8560145008904202862600) (lf 136905641074869) (lf 136905641074869)))))))
set_option maxRecDepth 524288 in
private def p41016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c0cb81b10cae0762489c70524da49ec14380dd024a0e7c0a18fa301660cc402f923919c23a044a3821311ee244c07a527b81723e8c1988e2ea4db0e5407351dd8db608b402882590de6402c8ee89c91f2e02f4179834d240f1e6480749c99392481c7eb805107f20ffc9365279850e0acc15f8fc92016103c41b87e513de23bc4a1896524ef16cc939c009076949b68088fe70db63fbc116926d04aa0acc15f8fc92016103c41b8e4d1cda208c217863310ad49b636d8fef045a1aec35e86f30492402c6ee82991f920d1c934c28124cb00741795207815e49a44e4c0510db63fbc11682590dfa40441f58e408db708b4183830505f240347cb8fd70e9602bc93289c9200e1bfc9368257050e0acc15f8fc91fde402c38292071f5249cc0cf86db0a8e180c30a901110fe0fac41b87eb13e223cc4e892758e5615d42af5273845205840b48fe708da103c16d895113f20f544b483b0a40f3fbc2a38f9702e607d41f4855f0ac6194c2d8863d240e478c5f3526d9392401c37f8307201a0c147cb82f91fae4994057874b07a649a47d489191fce0fec7b8926ca4e31da406a926f93b624364e2890ca4db151c2af85630ca649ae346861a923300dc0fa8547015e08a4236816305b625344778919030a180c2b1526987a61d2c11483f907fe3fbc7f3901108da1b8443f87c705b625344a888ef11ee25fc4f78969094a1f9421f83b293930c147cb82f91fae02bc183900d0e9608a4371803b1392499c7f3846d05b62534477890713aa03543b481f510fe3ea41ff9010a4cf00ec2a283f907f63ea480881f50c0a03542aa890b249327e44cb49c9860a3e5c01d8307201a1b8c2a282f91fae4994057874b045208b44e482570d7e1bf4808887f0ed227544eb88ef11ee25344cb82db0aaa119c23686051fce49247d449c9860a3e5c01d8307201a1b8c2a282f91fae4994057874b045a0a1c15982bf1f923fbc8058705139223bc48389771326275406a85550aa21da40fa8603093e12843918fa908ca06fc0d049c9a01a3e5c3718545015e1d2c114894d13920b6c35c846708da1f147f383cf02d23ea40fa83e919fd4996057874b045208b400b803100aa092c02890071f52151437181f501aa241c48588ef11ee25344cb82db0aaa119c23686051fce4044931c7d1079d1c0e1a482ee849f01447d4804d1f2e00c400b80150a8a08b435e86bf0db21bcc37c86fd049e402c80690110c0a15544c9899711de23dc4a189c912161c0c7eb80af03ea0352381c2f306320d341a58347201e3e8c7e487450e06017c11386b904d21f1c20583cd1fcd496e11680550dfe095292bc0b31f4602bc7cb814301520c1402680dc954338dc5508333067e3f5c7d1925701860bba92bc75b201e0bac71b92571f920cf47fe84751fce498492d8e4ca4c3103c7f7525f93ae49764fc893aa4b7138427b8e5f1ada49661098cd6a4af1d6c3af82eb1c6e495c8078755201a1b14550806b050a0a0492c8ffd06563f7415d8799201549662708fef0a4e397a92bd00f1f46177c1a08e691ffa1e0c0798e7109fe35b292ac6e5007a08fa929cfa924a30fa47f7524f8fa20f3c00b8258a49b3fbc925c3eb202149260b483cea48f2a8412c86f9248b1ebc806524391ee272c35c5241864a0c9c91fcfa3201e030c3ad82f2a47b0f241e580170d7e096291dcf9706f23e8c0ac812b16e51dde34686510d3d1dd63ba86bd0eed48e6114805f0662099291bc70b23d2404441a8fee9253285c49452358e1647a2090c6f71125047e08f801d02413d2e3e883fb101d2f167a585ed17893d2e5e285eb1e9548ce22a843f08ae30627e9c44308b2318a7e7d0130a523fba419cfcf106e20cc8d44fcfa39e20d48cf4bc5979a179c5e24fc18f564032733cde10e4e399a18dc31b1f823f3c1918fd286370c6c7e3831d1f850c6e197831b1fb548c616682c50de61ce2917c0c90d0548b63e886ef1011407680e8ff910663fda80ec839106e4072915c0c50d0548a6061875505ed36f62368e328e831d046aa87251b79489e50189a593d22692912cfc91fba0c6c7eb50098cb217cc34f4fd59faa0ccc807857d20113f567eb857d1fa91d0639387231ab51cfe3a086bb0e7d488e2fd86510c81488605e82fb01b9487e1af921aa43b167c2c78640a4371d6c3c9521988ea0f4436682f6a42f1d741795215a42a1ee43da919ca42b454c3d69154a42748243c752118916483e43988710dad47c68f8820d241b079401745b38e0a099a2d6c5b30c5e16b2905c5470c2a1bec2b152098eb21d5c34152078cc2075a902c66103b1480e50889b0a40316e42f14903920626b28ffc70b0f2147f643482df091147ee2b485e0a3f315a42f785dca3ef21bc45e51f58d1a1a3c6e651f390d2226a3cbcfc31fb20a647ef47958eb60bda242c7970d8a1e520edc66303b107460ed863303a1120e2428681090547c60d981e3041947be1228735058d47b63c28787023947ae1b58284a3d31bbc39c51e78ed61db436b51e583ce081a76fc3ad082919963278445107d18862fb86210cca182a765d1e51d963c0c21b8edea3cb320c634843318b93b2e224843d1d95478e7d481c51fdd4786807900d0f3e3f728efc0bb017e1a0a8eec6d10d7a014412c51db84520cdc23582d6a3b305a41e651d7844a08ea8eac04b01bd) (ReplayFast.packedGroup 6 0x402a395c7b320251b6e05782d488bf1d3c806403f9fde244c7d483e9007d0e864a2824f9416253a01fc6db045a0e841598aa11fae117c7fe834f007e0954009827d08363f9c23686db07422a847eb82b308be3ff41a7822d007e095400982810e2e403c3a6827d08363f9c0268f97015e102c12789131f5226544b488f712a20b6a22fc3a1049e1cac22f403f92263ea437e90110db60e84159925b0de616b44be8fef201620dc36c86bb15423f5c1279007007e1514116827f050201640358fa30166493c2358ffd08363f9c0b187c700221f9c7ea88eca49f102c4898fa90dfa404436d83a10566496c37985ad12fa3fbc80588370db2093c22f8ffd0836493a550c2b3045a0d1c4e982550d761af4934424f8566093c36d822d045208ac7eb8fe7068e274c12a86bb0d7a09fc1dc825093a7004c00a82810d8a0bca395c2b30db608b4233846b1fae0d1c12882ef0d7a005412a4251868e0bc2127c6db24b6401c1168253049e094222fc9130db60e84159925b200e274c8088fef045a2a8402682550de61be4805900d106e1cac22f524f9fce1f1c4ca87e712ca3f5650489ee88bf3ea430286e71fde145c43f87eb13e223cc4bc91e308bd1cae37c900d0d76274c80883a105663fbc116840b050609fc0358319068e3e8c7eb80b30a2e21fc39584a49543244c36d927c93a70e8415989131f521b6c7f7822d0dfa0954129804d07f63e5c7f381f502c611a420685170762495c4b2499582c60ec21d4c32f15423f5a1d0c3a91ffa0e8480886fd0db608b44ca846708d23f9c1fd924e932b08b436d8fc907523ff44ca8fd715423fbc28b8411044e244c7d489d31f2e07d47ea834d0696403c7d1870700be09a44a1925791de25fc2514fd5845a3ff46678aa186320cf419d923e93a73f2436d8fef07523ff420883a120221bf411389131f5208b402680bd04aa096414382bf07f6402c7f3870502c60ec44b388f3128a098c18c833d13a30bcc3ad900e932b1b6c7f783a91ffa145c7e484110742404437e822712263ea4116832f08d623c47cb804d04aa096414382bf07f6402c7f3870502c6098c4e483b091e307d405784a30e570b542d9d27b12fd0ea67e4822712263ea436d8fef075240342d98fd70e5600c402680551f2e401c0fa80af0dc6390493380d51fce241c0b1840f08da23bc4b283b08e570e8480883a9201a16cc7eb874b0dfa3f2411389131f521b6c7f7822d04b20fec7f38163081e11b41d8896911ee254492b82da8b670e8480886fd1f92089c4898fa90db63fbc11683490e56095412c8287057e0fec8058fe702c6103c4ca80a9018602f47d18f9700be00dc2d9894511e623c44b380110d6e0ed24cacfa91fce058c38282271ee20bcc17786cf0ebe1d6c233847b201e0ec44b388f3128a098c2d9833f00b23e8c01781710c7a080c2ed81228e5708b400a82f30eb62a848074461a3c606021d4c6db0742404437e822d1ee20ea47eb875506921dc417882f31122222423d922e87530e848088fc912261b6c7f783a923c6074461683fb1fce103c2368c2f09c230c21d4c9130db626521d0cfc9044e244c7d486db1fde08b423084111ffa1cac80582bf0de6496c12a9007006201343028f9703ea49e429b83a90742049418c834906ae3f5c807874d015e034416c927b120d1cae36d8fef08223ff4489872b10f6404c29b89959fde246e8f181d10a4e30ca395cfef106e1b744898fa905321c1448d872b0aea25f43f589f511f226644e78995200d273e2a380550dfe157a4cac545007e15524bec6030c0a401c2a380550dfe158248dcfef106e1b744898fa913a223cc4f887eb0c06181480388fd8a8e015437f856288c33f244898fa91fde23f414382bf20161b7441b87051236180c30290070a8e015437f85610aea1cac4e988f912f6118248dcfc911fa0afc80587051fde20dc36e828712263ea44be90070a8e015437f9275106e1b7411389cf13a2274c47788f311f2250c48d89f112f616cc3f5845d0002002424f818492fb244c7d4803f0a9a151447e82bf20161c147f788370dba0a1c113897d11de250c131846112f223cc4ca89f10aa63f543f5446188c23fba7eac6db10ee3f54940c87f201949fe32a861c9fab1be43b8874f0eaa3f524bec5450dba25f247ec9131f521b6c7f7925b200e1514373803f0c0a49fc805883711fa250c477897d93261552490c775201923f67f782990e0a089c13185b3063200247d48fef0742145422e91e312fa060c47e8920a4ff244c36d822d0de60954026927d9f2e3ea40fa8cd6a4f728244a652798dce3fbc8098fcf10f620d43f589f311ee260c25552778eaa1dca8eec831106e15d439f900a88c3478c23049138db63fbc11680511226403437c825504b20a1c15982bf07a60fe41ff8fc920163f9c80882270e0a103c36e87c723ba21dc3b8874f0eaa403c7eb833308da098c1d989c9928a282c4b3491380a21b6c7f7822d13923e5c48983d307f20ffc7f3901110fe08ac3e386e123ba095435d86bd0de6402c41b87e513de23bc4a1896524ee3f2493c83b308ce11b47eb80bd05e949e6205840d04fe0d3c7fe527784560a642079276a3bb1f1c11592791fdd244e4e48f9700a21b6c7f7822d04b2094435f86f30dfa0acc80590111f9247747eb891307b63f9c0b491d924db)) (q (ReplayFast.packedGroup 6 0x1ad43f5d28f0fd1163e4f88f97007e3f7429289d32022033c018805500a2401c7d4854503ea1814255898311ee265c4f9855323ba1faa129c1870df2274c1168fe70b1e378412988ed80a210122c7c22b030e00fc7ee8525019e0c047eb923d2535061e4f88f97007e3f7429289d32022033c1168f71201a1b8443f927d11da4a742a380552526163c18983190ac6273c3018653030e0fe47f387c70fd227cc47b8983094a119c23492951ffa3f2493392530502109c21289d980e219022c7d23b0b1e3f5a48ec8b30f21061e301901110fe1b847b88fa90c3607d401b86910956332c4c188f7123a27cc0c384590fd5163e94e9293007e3f7429289d32022403443f88ed0dc227c47cb80cf0b1e3f9c1fc8fa903ea12ac4c1898511ee23e44f989d90ed21ad4951458fa53a00fc7ee852513a64044806887f11da27c47cb80cf0756163c4ec88f9254d163e2a389d32022403443f86e1007e3f741168f710ed21d0c3d791e120161c2c36b873b0e7a20742c787d70cfa21ac3c8878f06ca177294ec03f1fba14944e99011201a23b437089f11f2e033c11690070a8a00ec94e8fa900a2095c1fc8fe70f8e4a942a885750f5e478480592a98e161cf2953c98503e612aa952c9d32022403443f86e1019e00fc7ee899911f227d4951c7e50f5e4784418900b25431c2c39d529f93be27d294ec03b0a8a21fc37081f50c0a12ac2aa9249130549f64f88de100a249f291dc9f1007e0b44189923a93e300fc7ee852513a64044067822d009a378417f830b1fae48f4806822910fe23b412b89f11f520fe47f3929b88da1b6c2d984a493e301346f0830b13a6404447689f1251f180c3029007249f151c2b149f1807e3f74292804d1bc20c2c47682ff1fae48f44f882ab0522402c7e4871113a64044806887f0dc21d2c11480cf007e08b48f0873b10621fac4f788ef129a1b6c16c846b01663ff47d18369253127c64e99011201a21fc370874b04520134067803f1fba1ebc8f0900b0e161cec41887eb13de27c447788f3129a258416c838b0152493609280de9bc300fc7ee822d249e09526efcddf24fe37820c1c1630f8e08ac4c9899911de23e44b2891f13ea060c1da523b9fba377491d8e3723c20a441b58fc883071f9c222818293a7493437e803f13a60c04947529980d60a02484c909252f282c4b05295863200fc7ee822d064e0c94943d00f1f46030c3ca5267863200fc7ee822d0d8a1c5c17b900f01860cb47d1525384fa09fc00e86c505ed4946388900a93a7493437e80cf007e3f74116825304aa0ffc1fd8015006201347d48fef1fce3e5c0fa85250456494c251925112fe0c6447789d312ca3f242078994a4a700fc7ee822d08ce11a41778ffd06c248ea928c22b02c6128c4bf898311de23dc4b2891d132a060420684411ffa37546ec84e31bb5493637e80cf007e3f741168fd7045248f4926825304aa0ffc1fd804d1f523fbc7f38f970a4a11b4478524d8dfa00fc9478fd70dfa08b4926846708da3f9c1fd9263002e095a926c30b1f2e48f47eb8229019e00fc7ee925107fe49347d4523d9fae00fc7ee9225063e48f40358fa2a4a30c2c7cb8fd704521bf4067803f1fba08b412b801300a23ea491e924d91e214947f7523d9fae00fc7ee822d0632489419082810e2e403a4eec22d2479033e067928684f723fc4ee40cf819e05a492940cf84f6033c23383d3045a499a925ca09128509ee1e9822d045208ac7eb8fe7249a3fbc925824507d20fac7d4901102d2498c3e882e505ce11d4240847f04f5492e7f783d3045a49447d4805104b21bf4925524d84523f5c1e9822d249a1be41808252819f0f4c067822d252a1be412b805124a54a56067924c91db403401f8fdd0de623b2949c22d00aa1bfc12b52918dc2151401d85550fc61da2926d24d007e1bf4947d00d1fba1ebc3d991e12016404c946c70b2517212c39d528991ee251a923c03f248e3f724e6c6b911fe2732067c0cf250f3f9c941c3d51fdd49a62a4806d0bb21c542b940cf87a600fc7ee822d24a23ea402880cf04b2493e37986f9248a402a91ac74b05ad033e0678fee88c71edc3c888b32025033e9288fa907a608b406791d90fa2492a067d269249e3f5c12292511f5205a4028828707a600fc7ee840b078e49b436d894d11de257c4bb897f13264a0c1858f9707d61494808838b019e20c423181bf032d153e3b7852d8ea21d4c34140cf807e3f747a5880b0c061854445852d200e404c06785450f6e1e9c2a7900b201e15d491a5283a49e3f5c01f926d0db6253c4798945129a23bc4c9840b24a24a0c7d4528591d6404a941d00d048a0a1c01f8fdd07d640443d787b323c2402c809870b056e212c7e491e91e96098413185750c061854000800b0d4e49e62a99006a4eb262c26c87af0f4a227c806900f0e9e1e42936cfd724da3f72934d2511f520f4c934526da44a0c7420d8ffca4d305a411683c900a249b2927d2511f5205a41e9822d249e499e931924ca49f091423a848108fe0b94173924f0fa2493292bc9431412257a927c3d304f64932309c3eb1fdd09ee11691d902d201447b8827b0a961a0c309819e84f71b5c017827b0dae00bc41681bb08613f5601282e5079d25f63e8880a8a5b21dc44584a70a5a404a36dc6db05ae3e5c3a5830b2019244e15b88ed8f5e) (q (ReplayFast.packedGroup 6 0xba401f92251fae08a405486af05b22534477895f1fba3fbc292838b0ec6213c18943019fde060c180824105d200fc9128fc91fae033c7ee88f11fce103c73e846d0a4a39fc74084e1090523c60c1830104820914054802505d200fc9128fc91fae08a41438fdd045a333c2928a2b07920f3c20586c704c62514479894f11e20b646dec74d201d28ae0c18241048a02a401282e9007e48947e48fd704520a1c116846705aa25344a788ef11e625fc4a28a2b04c648e42058fa3079a02e4366876f0625333e0c1830104820914174803f244a3f24380870711e2403a556d1e308b523c601282e91fae033c01f8fdd045a149474088f11cfe0f241e7846b0d9a3ff4276879091e300a401281eb241e1224270872b89ce0f34193c6cd0f210c06054802905d200fc9128fc91fae08a40c180cf1fba08b471782490602119c16a894d12a223bc47b897f12d20c9c35887010e0e403c7f7925b1fce0fec1e090110dae14943a7928109490c9e05482e91fae08a401f92250602119c16a894f11e625140678e2f1f92060c143826324723e8c05c832d064e3ea2196c3f924c23f9a193cf9705d23f5c11480cf007e3f7429588f0860300fc174922506023e8c01f8fdd026205745b4430185d23f5c0678e2f01723e5c6de8fe707f23ea40fa8cce85d300fc7ee8fef0a4a0ba401f8fdd045a0c047fe83271f920d6c395801d017a030c7cb81591f4604ac5b48b71065a403c3ad871705e21384142472b864e2ab47e4432786023ff41748fef007e08b4193840f1fce11d439582ef05ea0d8c489c75523c11cae1808ffd1fde0c9c2078fe708ea4a54205822705d2060c143803f1fba08b401280bd01860f447cb8fa30d9a04ac178838b24ae2592193c3011ffa0ba401f8fdd064e02f40618f9702b23e8c095832516d22dc42748b6c864f089c1808ffd1fde060c143803f064e0d8c1b08fa312ca250c477897f12264782193c3011ffa0ba401f8fdd045a0bbc179875b201e0c9c71a84e11c610c061748fef03060a1c01f8fdd045a0c0447789430e563f2411383230822249c13182610e0e017c91f472b955a02f4061872a955b060c15b900b05d200fc7ee822d0f5e1e94806900f0eaa0d7c179472b9f2e060c15b900b05d200fc7ee8fa302b20ca4095872b16d10c064af830103060a1c01f8fdd017a030c7cb8fa306522276095838a860325fc01f8913113a257c0c18301048e0ba4143803f1fba08b4179831907164784092836501ba3e8c0958f969227060c180824905d208b43aa82f514561dc2180c2e91fde060c143803f1fba08b41808913056e1bcc7e48259009a27c41b283611ffa1474493894323c223bc3aa897f0ee248f4515c877019e119c25249f19f2e033c01f8fdd1f4605640958b6a92270c040c1803f1fba402c166872b86be2412180c2e9030600fc11689f11f920adc805830105e61d5444e4301a4820ba60c180cf007e3f7417f82411f2e28ac18082e505d2030c7d18de102b204ac7e48b7d056e0ca4196926720163ff4231900e860300fc7ee8301201a060c39589131f911cae515803f1fba0c048068183045a096c16692470eb61e5455683231ffa1cac93ec70b12392ab67f78183048a0c041208a2b007e096c16692470eb61c2c7ee8525019e08b45568e810dae49f47f3840f1cfa1384413842aa4fb11d41e38ffd082239f292dc227081e0eca923c03f23c128ae01f830114560d948f04a2b863200fc7ee8fef0a4a0bfc7cb818304820c0414380cf1f4605640958a2b0716257c477894312ca3f241af91e092cb0c64493805f1ffa25941325241802a491a91ec01505e937e63e890109bc327c417f8ddf9f2e033c01f8fdd1f460564095832516f927ce4fc898293e3033c01f8fdd045a490471749d3840604624ccc2270632098c132841300be3ff41b08fa292cb1c1c1b1900e924f0c64113841104c60984383805f201e0d947d149058f4a403a47cc8770ee11d763ae8682913b1d6c8f0489593f2275a427c0b90fcf04c47d146dd8ca6186a356ca0912c9146628c846b0945094e48289268307060c7f74187912a19dc44e418393a64044067822d1ee227c47cb81870df2060c35486ab0d5a1b74373900b200e496c94983011fae48f405782d9129a254447788f7120e25a42c78fa907f23f9c129846d10f60ecc809840b081e213c7e4458f9f2e02bc01f8fdd03ea00dc93e41839ee200fc7ee80cf13a640444f980511f52015480386051bbe402c4f88f9703ea1514018801b0b1e21ec8098877030e1be4292822d1bc20a447e4884f0e221cf439d85751062154c4cb8999030623dc47c8fe7130627d420d84a30fce3ff43e2846b0dae1d547eb4de18eea092c65d4ddf80a2015415588371bc2092c6ef4de19bf249fc6fd49f3830e1be44f88f97007e3f7429280cf045a378412b83011fae48f411489f307f23f9c23686db129a23bc4bf928f83e6128a427c71105061cec0378071109e212432049f393e23e5c0c38de106023f5c0578229247a00fc7ee8fa903ea00dc4f982d9129a23bc483927d8272034291dc6030c0a158c80351dd80da19024f9c58f10ee061c37c87430edd163e0c386f913e23e5c01f8fdd0a4a274c80880cf045a094c2c78de104ae0c041fc8fd7247a3ea411480af03ea12ac4bf898311de23dc4a689f305b2) (ReplayFast.packedGroup 6 0xc2c7cb8ddf02b2149409584e917290b4e205818304820ba401f9225019e3f74116836d065a14c4740801f09da0c9c1e7425f830600fc16682e9244a3f5c114825f0db611bc16986b288df08b40c1824105d200fc9128fd70452097c36d8467079205a47d482cd0e163fbc1438fdd05b21d2c806830b1f2e00dc29281f508de0e2c48480d088df002c174803f244a033c7ee822d024a04ac2378fa284bf060c01f82cd0e1609040be8fef00160ba49128fc91fae0a1c0678fdd045a25344a788ef11e6257c4a292391f4614941c5812508dd05f60c1803f059a3fbc17492251f923f743578707201e05f412f840b081e10447f38ffd0d662534477895f0a4a11c2359c18304820ba47eb8229019e08b436d82d908ce02bc05983cb1f2e3e8c36687d106160db4808900d24fa21fc0c38e8c88e33fbc7e4825f08223ff42078fe70816060c0be82410e0e403c380800b05d200fc9128287019e3f74116838b024a1f9c237c36d1d0211bc00f811909e613943c886cd079511be39583c884bf060c0be82411f921c1c80786b1007e0b347f782e9244a3f5c1148287019e3f74116825f000e003405780b304c23e5c7d18943128a0c2c47788f3201a257c4a789670db60ed4233846b1fce1ecc7fe901306da0cb493e801f0d9a0f3a12fc18302fa09041218fc90e0e403c38086b30d5e1a9c7f7800b05d200fc9128fd704520a1c0678fdd045a1b9c16c8fe7129a253c47788f312be25dc4c9894504c2000402c805f1f460cb47fe851d04be117422d8fa9106206fc0b4819d246200bc30185750a8e49e2196c00b05d200fc9128183050e033c7ee836d1cfa14c41c58e81024a13ac08c425f82e60ba401f92251fae08a40c182870d5e0b644a688ef12ee3fbc0678fdd0a3a2ab20becfc90e0e403c38086b30d5e1a9c0c1803f059a1bcc7f782e9244a3f5c1148287019e3f740be8031009a015402882471f2e27c48038fa91c5e02bc1b686e705b23ff47f3894d0a3a104447789771326117441892310aea154c30186051e9640420bec17d030600fc7e48707201e1abc7f782e9244a3f5c1148287019e3f74292825f05ae0b64235800701663ff41308fa306da250c71a8e3111de13ac4af89771ac20e2c180c21508b5097e01f8fdd1fde14940be822d03060b3437982591f920ba49128fd704520a1c067894d129e23bc4798977128a116c13080070dce3f9c1fc91e282fb08b40c1803f059a1bcc12c8fc90e0e403c38487010d661ac435786a71fde0ba49128fd70452033c7ee8f71081e097c208832d1fce3ea41fd90110a4a0c04238846f0fd600b40b083c302de1b5c3a79209201a1a1443f87b3109e0b644a6895111de23dc4bf89ef11ea12ac3f4817d0021213e7fe900f202622cc1748fd71ee63dbc05b80b30ce23e8c4e0836d120238e450c88a88fd70ba401f92251fde060c16686f30d4e1abc3588fc90e0e403c1168259065a3ea42078fe707f6404418084671fba14942088ffd08163f5c11483d10d9a1fac477894d05b202cc7d1836d24fa150c71a47eb807e3f747f7822d03060b3437982591f92103c7f3852507f640441968fa90816002c1749225050e257c4bf838b1456146609281f501ba3e5a180c03f1fba14941748fd70452033c16b894d11de25fc4f784a50fd64a02005c84f1fce002c180801505d200fc9128fc903060a1c7ee822d1fde0b34379825907f23ea429289cb129a23bc4af897f0716049444e8707201e14647d1812b01ce3e5a667c87f0ed11fae067874f0fd528ae01f8fdd0a4a033c11684a30956119c43f83d1201a1b3447c451985d23f5c067803f1fba02e41b68f971ffa07d428c489d807e213c7f38015045a002c0c182cd0de60964174828713962534477890707f23ea444e8fc91fae48e47d180b90b1d272e44e830101520ba401f92251f923f5c1148183050e0b5416c846b0d5e1d347fe923911e3403c1b68fa2913b213c7f3800b01520054174803f244a3f5c11480cf045a250c4a288ef11e627bc4a782d90d521ad43a1874b201a1be412c83f907f63ea480887eb91f21faa427c0a905d200fc9128fd70452213c4a288f3129e11b416a484f81521b9c174803f244a213a373c2e9007e48947e48fd70452060c14380cf0d5e1ac416c894f12a223cc47b8fef128a25a4478400b85d200fc9128fc91fae08a40c18287019e002c7f386e7129e254447988f7128a25a444e86b11fde23c6207927304c12276174803f244a002c7f386e7129e23cc4a2884f9f923f5c1148183050e498413146e785d23f5c114846d0db5002e05482e9007e48947e48fd70452060c143884f00164034189874b01720b647d186b992a24a2491c400b909e060c1208245060202a40148025002a0ba401f92251f923f5c1148287045a3dc41858f97113a098c13292390816002c7d183c9079a0314060846710e2122436687c50fa21a0c16a836d2022254480788f70e9a272c35c86e7200e158c348876e913b060c1748fd704520a1c01f8fdd1286251447788f312be253c36d82d908d61d347fe900f06da3fbc7d185251139213e18080a905d200fc9128fc91fae08a40c182871fba1abc380870705b2403c4a6894f11de23cc7f7895f131614941c5884f201a0c2c3a78f9702563e8c087836d0f1e3ff444f846b08221362427c183050e)))) (q (q (ReplayFast.packedGroup 6 0x1b9401c8fef07ce08fc49e89df13ea08cc1e792630d7e1b1c36687c5202221fc3f487e50c0620c441b819d2016005417b838d0e7528ae0058fb9044a1b9401c8fef07ce08fc49f89c5133624ec4fc898308ce11d47fe8517094a128c43f81f520223ea41fe8169032e066c0298a2a9c73250c4a688f29bc3002c7dc82250f660b5480780b306b23e8a6efc6af04d128ae80386030aab15142aa49f783fa135a4f8c1f11f5127be93d893693bb27144cd485390ee1dbc35d86f50f224044459885293971ba48084987a49624da484c1f301a124160058fb9044a0c641ab8dbd05ad24062b585b091ff07c40c048f983e207cc7d48f9702d2012c0cb48f780be09a2479c32f08d60b5c16a86af000e09a2477c74b0ed122762b6802e90b702bc06a485390f6404a427c611033d21363c981f90b7e03da423c2330d8a1b3414287eb803e0f423dbd00f1ffa1ece3a691da863f08cc18c831f0c27007401282850d8e0f4218fc31904661ecc142801f00d60f447d186cd063e184a3d9c3190d8a1c5c17b900f06423f5a384c00b1f7200c4020803d200e3ea430a8169033d158e37a800b1f7200c4020803d200e3ea42a386150ac51b9e11286e907e608e2359c94d12860b5c16a86af000e0992309c2f71fad060e057800b1f723ff4112818308d60b520c1c95111ee25a40c18fc9129e23cc4a2893700163ee401c8ffd00163ee4112861323ae1a9c13184111fdd184e0058fb90b1f0a2c7f744638ca619020c1c993126e002c7dc80391ffa08bc0c1900b0e22118c7f3851907a6163c8eb8613200e1b9c80686b3200e0a1c3e887088e573f7414e8fee8e131bb42a2873b0e7a21342ba85ab0aa6152430191e710211b9e2a2800b1f7224dc01c91d7050e27544c9874b2522154480885750db71bbc39e461387a6002c7dc861320223fbc1f68fa902d2014c30a819e8d6740441f78fee8b1f0f4c0058fb90db21b9437486eb201a404480387d10a8e479c40886151fde0fb47d445198e2208bc0058fb9044a3dc411f82370db21ba437582872022401c39d873d108e4874210806f0505118e49b800b1f7200e41128473250608fc355845f87660cb62068fee85d30f5c7f74183926e002c7dc80390dbe475c1528fee82fb01c414140cf80a6482a01fc7d123b1002e116803f1fba060c14382e91fae08a400582b71fde402c067832d0a4a05f47fe846b0db625344a788ef11e6257c1c587a50f5e403c806871706163e5c0958fa300d60dac8f5840b24e905f601f8fdd0306002c06782b7201605f47cb830b248905f601f8fdd0306002c06782b720160ba406683130f4a403c38b83690e9e118a067c2e91fae05f43a5900d0df21d0c35a86a90306002c15b900b1fde033c01f8fdd0a4a117c7fe846b0f6e1dc48098877111612948088987106e1f9447f89f688bf002c1748fd702fa1d3480787170e86060c15b900b007e3f741b48462865b0ba47eb803f065a3f7212fc8530c62216a0bec18300160adc805803f1fba117c28c8ffd083605f412f8467120a002c20d8183056e402c01f8fdd045a0da438b8285003e0f44366846282fb002c1748fd7007e3f74116817c8a330ba47eb803f1fba0c74235825e88bf00fc7ee82e91fae3f9c236825f065b0c741968ffc84bf060c12f8249007e3f740058fef0a4a0adc80582e91fae08a406782d7129a23bc4bf84a50f4a1ebc43b900f201a1d3c3b8432d80160ba47eb803f1fba0c8480787170632060c15b900b0f5e117c23142d383d607a4017425f807e3f740058fef0a4a0ba47eb80cf045a38fc12f8fe708da38f424184e109c605f4717425f807e3f740c1800b1fde149415b900b05d23f5c11480cf04be3ff418e846b05ae2534477897f094a1e943d7900f201a1be43a788f884bf002c1748fd7019e00fc7ee822d065a106c0bec321063e403c7d1871700d647aa005c2e9007e48947e48fd70452060c14380cf1fde05f40058fe7081e098c4a288f3129e259c236925b0d6a0b5a005c17d1fde0ba401f92251f923f5c1148183050e002c7fe841104c62514479894f04be11ac36d425f83060a1c1748fd704523f2401f922502fa3fbc0058ffd0822098c4a288f3129e250c477897f1fba147416686f3019e11ac16b9235094a1d0c47c900c801700fc7f78fdd0a4a097c0be800b05d200fc9128fc91fae060c14380cf1fba0cb412383f907f63ea480882d3201a1d2c43f847111de257c4bf838b0a3212aa196c32d1c7d0b4e0c1803f059a1bcc169874f04be1dca169c25f02fa060c01f8fef00160ba49128fc91fae0a1c0678fdd201e1d34169847111de241c4af838b024a1acc2c78e3e8d67403c01f8fdd05d248947f7818304be0b4c1438fd71f9205f43a6847111de257c1c58125120e033c005832d0b1f091c1fc8fa901ba163a238c22912862534132846f800e0b62196ce2f09d2138c4ee42d3807e14947ee425f82fa3fbc174803f244a3f247eb822903060a1c7ee825f201e1d341698265000e0b644a688ef12be14c41748183007e48941438fdd0716478418581391f2d0b4e1748fd7201e1d34114803f128a23cc4a782d9015e3e5c18591e084bf060c120817d007e0b347f782e9244a3f247eb8229050e033c7ee870b04be102c1318943128a23bc479895f129e1b6c23382d31f4602cc16c874b201a) (q (ReplayFast.packedGroup 6 0x402c388923b1ffa145c23582d512a225344fc8a09127625fc0c18519094a3e5c0208309200e40342a386f110fe37e436b4001833a3f5c7f7800b1f720a2c44780011f460f9c6f1c05f066208946f182650d4e1abc11c89ef248d378e1128943128a28245058937129e08e43549246911f002c7dc828b044a3ff420883e71c72282449b87eb84721b9c11b86e52022158c80642039bca378c1dc8de680033fbc0058fb90516096c3f4819d1fae3dc4000820324b6403c23c901306aa1fa47f7800b1f7208947e783e70fd6402c3858791111e0c2480686e510fa08e449c893b141627e44bc8983094a119c92b488f80163ee47f783e70fd6402c1aa87e9033a08cc7cb831500721bb428c8939141625e422e8831106a1cec808839b0fa21b5c0118029158a141408c447986aa49f4459923705961e44242850f247a1aec2eb847908ee050c3418315111e1dba92dcfef00163ee414582250e9a0ccc383847104c628244a289371416253c16c800307ce146291bc35524c1080e1aa800104b61fa4005840b040648dc92d900f24c349f445982cb090a041c91e525b9fde002c7dc828b033a3f5c3a6833308e2282449b925b0a4e311a92dcfef00163ee41128437087a478c11c8e8113970ff44e5523780023fbc0058fb9051606747eb85111166403c2938333188e35fc6f4821507362e0a43dc0690c81080e809800108163fbc0058fb905161fa40ce8fd7046614d41018437088a478c4bd846710f640443e883fd23b121ee373887b127a12944c2c9df130925ee0b4823300163ee41e887c50fa2404437486e710f624f494f87e484073fbc29a835500163ee4145825b1ee2311c60e833307360b2c8078b170e161e443c988b70bb225dc60382030c82196c32c9237190525de1088bec84cf11dc100850880033fbc0058fb9051614dc1cc839d20260f9c000826712ee1a8c352865b0d1e30944688c2692ef3fbc0058fb905161114352865b1992086c5b1426798322d6410d8cbc800314547f7800b1f720a2c112840b09c2495c4bb897b1412277c4a1893d046e08e400086a704cd495e7f7823308ba116c41a91e3202248fe0b491db87fa498a3f5c2250dbe20e411c845d1272282c4bc47e99fde002c7dc87e91f2e0c2480691db1f920a2c3f5840b247d491e059833105b148fe0058fb9044a1b947f783e7047224e450589790a4e116c8f1816900961ddc0cc47eb833a3f5c3a191db1f923fbc0058fb9051608943f48f970612403437283e7047224dc5048471201e250c4a688f31ffa24f44ef891f127627e44c186cd046648fc1cc839b071a47b423383d10a12142c012816f02da1fac10251ed9fde149c0058fb907ce089416d84a50946003443f924120220ff447c47eb8d9a08cc27f87eb23d911c61998470a47f002c7dc82251fde1b941f3828b047224f44ef891f0e861b34119923f08ce0f44922c16102d24902238c70708e149060058fb91f5200f47f783e723c623fa91fc00b1f7208947f786e507ce0a2c11c89371412250c4a688f31ffa24ec4fc898305b624140598fa3028648f48098fcf10fa129291ec537074d23ce20888f2a3b73fbc0058fb90fd23e5c1f38309201a1b943a186c5033a3f5c11291db047e495411c803100063ea4143816924763ff428b846b05b62534504897f094a21fc80883fd032d48ee119834f083609fa8edc74300163ee41128937141225348ed82db08ce2ab28edc93b13f2260c49c8a0b12f224dc504894d1fde002c7dc83e7061240343628233015202cc7d1806b02860d441408285050e0e64205841b1ffa145c3d9846b094a1174807887710fa20c48f69284955b1d0c0058fb9044a0b6c16c846b063228ac7fe47e98e8606747eb8fef00163ee41128039015e1fa4806874f201e0f9c28c89371412253416d82d90f66119c18c83331ffa3f24515c41b108d14667f7800b1f72089411f82370dbe0a2c80585191f911fa60ce800b019a1d8c18a419d9fde08cc0058fb9044a0bf417d900d1f2e0f9c3728039047e24dc49d893d141227e44ef894313ae247c5158e7f033a3ea40fa87e908c20f441e5802502c2102417b8795030a1af43a1900f0c061da443b887d0f322024809884b20151fa60058fb9044a1b9401c8fef07ce08fc49e89df13ea08cc35f86cd0da61f143e882f72022005443f923b0fd1118617d8f971f5207d40058fb9044a0bf480686e500723fbc1f3823f127627e4485846101520352230c40b05f63e5c7d481f51fde002c7dc822505fa4034372803907ce08fc49b8a09128639fc49e89df123e24e4505897904660bdc3ca86bd0d8a1d0c80791db10fe21f4808901308c23ff428b8aad050e0a94945900a955b2ab47f7446188163ea40058fb900723fbc112841b1f920a2c3838267001211828edc00b1f72089437280391fde0f9c11f8e7d927627e44eb8768833b3fbc0058fb9044a0bf480686e505f63e5c01c83e7047e28ac49d89f913ae08cc0ce83fd202221fc73e91daa41708cc20d83d124321b1c00e8284a3b721fc0b4800b1f72089437280391fde0f9c11f893d13be27d449d89f913ae066430187e90d6a1da219ec22505160cf41314e7f80163ee41a383491f923ff414589269cfb002c7dc86e5002a1da43a1874505ee0d34807419d82d20bf480682fb1f2e28ac0058fb9044a) (ReplayFast.packedGroup 6 0x8fc49d89f91306099c254851703ea3ff47d484750e291d263e8800b1f7208947f783e703063f5c17e900d0dca0bec7cb8039047e24f44ef891f000206fc11987e504ce145c24f8ffd08ea1d223f2c7d100163ee41128fef07ce060c7eb82fd201a1b9417d8f97007208fc49e89df123e00040df823308ce12643a4c7151f5211843a3c18102c20f4238ac233247d099e7f781831fae002c7dc822507ce0bf480686e505f63e5c01c823f127627e44c1928e83ef3fbc0c18fd700163ee411283e705fa403437282fb1f2e00e411f893b13f2260c3ad81f704ce404438a846708ea3ff428b928e88f31bec405426780163ee41128fef07ce1b9401c823f127627e44eb8cce83ef060c7eb875b0ef23fbc0058fb9044a0f9c17e900d0dca0bec7cb8039047e24dc50489431cfe24f44ef89f5127627e44c183791ee63dbc35a87470e92099c80984791ffa145c41c901110fe12ac25287e503be07dc41b8671138228444f187c09073060c7eb82fd201a0bec7cb8fef00163ee411283e70dca00e411f893b13f2260c38a8467251d1c563e88fef03063f5c0058fb9044a0f9c17e900d0dca0bec7cb8039047e24dc50489431cfe08cc17b80251faa0f441fe846088f31d6c119847511660bdc3c884850186032438a85dc84cf002c7dc82251fde0f9c3728039047e24f44ef89f5127627e44c182330a5221f425584a503ea119c7d48169033a476c808419d906a1f920c1cfef00163ee41f38001037e3dc40c18fc90516223c6f187eb1f4624dc49c83551412282c4bc819d07320b2c28c900f0e1611e48098fcf08b61194205883504ce404441c87430e961e443c9900d116a175c44886829073060c005819d05963f247f78fb905160f9c3f58937141214648078479202600040df8939141625e47e78465106a404437787d108b6102c385839b127627e44c1894d1bc63e8c1688233044a20e47cb8315015e1d3c16d86d708ce00b41e848918dde22443b748399fde002c7dc83e704660c2405c900d10fa129423380df002e0f4228cc74d08e111e60ce83991fde002c7dc83e703063f2414587eb1272282c4bc888f1bc63e8c1aa82d1000206fc7b884790a4e22cc22d8465081620c413388eb0d1e48220cecfef00163ee41f381831f920a2c3f58939141625e44478de31f460d541688001037e3dc40ce8333201e14648098537247a11e40a187b78e9e0c5228cc00b1f720f9c2948465106220d441c901120161bbc950419d9fde002c7dc83e705161fac49c8a0b12f224dc504894d111e378c7d18355044a146416c8471015e403c7cb8143247a404c7e7819d08ca232c6f8451980163ee41128fef05160f9c3f5893714121acc2338939141625e44a1888f1bc63e8c1aa87430d5e1d34131900f0816067428587910a2a14dc3858465202620e4805419d9fde002c7dc83e70fd624ec4fc89831272282c4bc88b320263f3c6f48465073a13cc4688b551a9a084425541839fde002c7dc83e7046608940ce87b7054a402c388925124763e8c7fe80b3066a145c23582d512a225344fc8a09127625fc0c18519094a3e5c020803d10ee0c248038fa9201a1bc443e887f2026404442587d107fa202a3dbcfef00163ee41f38001037e1fac49b89391412282c4a6897901ee37e41a783530f6d37e6119800b1f72089492d827f003e01ac363871707a23e8c807846701661d3419c82dc833b3fbc0058fb907ce0894143838d0fd624dc504894d033a1c5c922884da01e3e8c26dc74d067202cc16c419d800206fc1438fef00163ee41f387eb1272282c4bc80f7126e2824488894d0576402c1c6839904660894142801f00b201ac7d180b3033a3ff426d8339201e213423382db0e861d2c3c8900d1166404c41c8df8909b3fbc0058fb907ce08cc1e8850b07921f444598409202640744bd44db8166002c7dc822505aa0b6423387430e9a1424426900e833b02cc2568335246d03de7f7800b1f720f9c205841b08b6145c7fe4001846606747eb80011f9203dc035835124b60e6426d87e9a48a0a1226dc4db00023f2407b8351033a3f5c7f7800b1f72106c7fe83e70a2e11ac74083b91d39136e11980011f9203dc03583511f821fa40ce8fd71fde002c7dc83e70fd624dc49c893b1412282c4fc898912f2260c92282850816106c7fe851708d60cdc22d84a3201e1e4444f820f09b54916035925b1f823fbc0058fb907ce1fac49e89df123e24dc504894d0d8e1b241398717201e1d34922823300163ee411283d108ce0b6c054800d015e00bc7cb804b2481496e7e08fef00163ee41f387eb126e28244a68233050209f438b841b0f6d49461a8871105764a627e0cfef0466002c7dc8287054a494414040f780023f243f4819d1fae3e8c07b8319066a0ce47fe900f08361c5c91d828705761e4480588b31fde404c41c8fc11bf33fbc0058fb907ce1fac49d89f9130614a418488531f2e12ac25281f508ce25ec7d440f7833a3f5c05980011f921fa47f7823300163ee411283e71bf248dc1a7841b0fd624dc504894d12220b6416a874d08ce403c38b879324760a142df839900b203dc0fc85088fd7002c7dc82250fd548de0058fb9044a3ff423582d512a225344fc8a091276060c11c8f970dca0c248064df99fde002c7dc83e700023f243f4819d1fae08cc1128287054a))) (q (ReplayFast.packedGroup 6 0xc423a8fd700163ee42338fef07ce060c3f58937141225344828001044a094416a80a9016603947d1418380623fbc0058fb905160a947e481832015094601884751fae0004119831901c6007405c80e79f460ce4198900f1f921c5c20d828481cb3fbc0a180e10026012c08c84e51235038e072804b1f52478c0e881f117c500fe071801501cd00c67f7800b1f720f9c12880310772102c133851500023fbc01f83411bae20dc1cf893916d6282c4bc821b08b50d0612880310772102c13384671ffa00047f7823300163ee4112828b054a3f2480592511f460d0418c83471fae02cc28f82d5131a277c4a9451f8a2a27da1a0cfef00163ee41458fc904663f04717801d066a0d044e88fd687db0c641a38de11fad00fe128803107720004668403184ce1454128846700020fb41438031007e0f4c3f584a308c327cc49d403f807e3342018c03103e63e5a01fcfef0466002c01f8fb8806300c413383ed073e0e4c143825108ce3ff40008fef0466002c7dc8225244203747eb801d004a02a405c8fa3066a38c416a841112a23f244fc82bb050a24ec80586c70dbe0f341e982388063099c1f6839f07260a1c28a825108ce3ff4000800b1f720894018851f07a608dc49d89f91306128c0f984611f2d147e00b80131fde08cc0058fb9079a1b1c3e8828520223f241f784111c75118600a80e287db099c28a825108ce00041f6846107a61fac49d89f91306128c25289f110ee00041fe901110fe2482230cfef0466002c7dc803f1bad0fb623380011fde08cc0058fb91ee20a2c1528fc920161c4413f8283068e0e5c009801d003e01c40378fd708c225444a689f9141224ec4bf83ed079a1afc3e9873d0e76145e32f864087db1454233800b1f7208941e984a301ba3e5c01c81f5047e272c7d442679ffa00047f7823300163ee47b8826707da145c7258ddb0882104422182a518663f24730900b0cc61c4413f828306a601c4037900f0c82212440f90131142398a230cfef0466002c7dc822505160a947e4900b0e22494413f8fa3063202cc16a43ed84a23ff40008fef07720ea428b8e3e87533fbc00583e71f71099e12884671ffa00047f7823300163ee4112828704ce3f5c2308fc908220ea43598a09126e147c1dc883707da0fbc7d490110e1208ec37580cf200d20de0058fb9044a08e411b86e90e12404228fcfef0a3e392a230c28704ce3f5c12884671fde08cc0058fb9044a0aec80586df08c20c641358353201e1d3416b895113f224ec11c83d3007f0fb41f78fa9007e4042230c00b1f72402c36f82671fae09447fe80011fde11841dc851f07ce38fa230c4671ffa3fbc119800b1f72089423082850e2e403c3a6833705ae38d47188951086627e449d823888c33ff47f7806b1f460cd428b8e3484cf09447fe80011fde08cc0058fb909020f9c28b87eb1c7e24dc1dc8a091c96250c2088e7f1f9238d42688e6304ce403c46083410e322242133c7170eb6499414242519ffa00047f78233001607dc1338461050e20dc16585170fd624dc50489431072394c54f846b1fae39fc12882ef1c6a211c00e80150186132421091f11ad120e60fb828704661fac49d89f913063fbc28b800b106e0b2c000839f1a9a403441c8fd708d630c4251821b16dd35360fb82870fd624f44ef891f127627e44c18937141225346a68fd708d61d2c8f64d4d801620dc165900b000208cc128875b240d20e63aa8250906f0a1c15d8fc9046600041d48fef082207dc0058fb9044a1fac49b8a09128638e41318fd70e0e249c807875b05e111861338ffd00023fbc119800b1f72089441b828b054a11847e4900b1fae49447d183350166145c2358c3105aa11044a78a0b131627da41bcffd000220dc41c8fd693c72d5c10d8cba907311ac6ec48379ffa07dc0008fef046620dc73f8943141224dc3f548379baa0bbc17883a9003a1b141408fc884cf07dc7fe8267106e3f5c41c846180023fbc119800b1f720a2c1528fc920161c44230483784663fbc28b800100163ee41128f7108d6376414582a51f92402c38892511f460cd405982d5129e282c4c58837081627da41bcdd9046639241418443003e01c40378e5907a2198c3e9864084cf20dc1198fef1ffa145c0df81f700020a1c1c987eb126e24e45048a0b128625344bc845b04ce102c2088fd71f9211ac3d98e33201e0cd445ac71711233e8c447c06b050920de7f78ffd0a2e07dc0008e5308d63f5c41b828710731fac49b89391412282c4a1897904cd20de7f78517000208cc729846b1fae002c7dc8ddb106e0a2c1788fc90d8a118241bc51700163ee46ed8e53051611ac7e483471fad1f9631f81d68e931bb43a3c71105761cea230c34705de00741404267837e07dc7fe80011fde08cc73f82ef05e2007400a80250052030c366875b07a23e8c807840b03620d0422d91f11c6612cc6b041f79fde002c7dc83ed07de3ea438a9010830708cc20d871105760d3c13f40019fde002c7dc822507ce060c7eb82fd05f640347cb86e5007208fc49d89f913ae07dc80787450002333c80840018002119c13340018fa2002c7dc82251fde0f9c0c18fd705fa403437282fb1f2e00e411f893d13be247c00081bf04661c547d4846103ea1d1a133c74900163ee41128fef07ce060c7eb82fd201a1b9417d8f970072) (q (ReplayFast.packedGroup 6 0x3e8c7f7800b1f7200047ee829d001e0b1407292251baa038418680b9151e24f44ef891f04660164004924102d2012c01740e581c6080c7d140e3801e3f2401881f701c224dc50489431fde002c7dc80011fba0a741198225064a378c02f8fd704ca038c38387051ffa403c805875b0f2a49f405e90131f2e14cc194400f806207dc070893d13be27d449b8a09129a00047ee8fef0466002c7dc8225001e3ff420d831f0256211c07380e505ee3e8c7eb80b309b60b6480786a90d6a1d2c38b900d050a09fc00f82cf07a249f437687d1202640443b78877033904ae0078ffd01c224dc504894d00163ee4112835b06d20d9c4268fd6801f00c407089391416258449b8a09129a3fbc0058fb900023f7414e8233044a1474007840b063e0e2c1918f9702563e8c072836b06ba403c7eb874d015e0b62072c06b01ca0b3c13e43238646038c7eb80011fba00c4007840b063e038449b8a09129a08cc0058fb9044a11ac6fc82d5059e02cc0728fa2864700047ee8031001e102c18f8fef0a3a002c7dc829d01c224dc49c8a09141625344b0838b06563f5c19e8fa306d60c8a19ec00102623f72195c031000208cc1af833c801f3fbc0008fdd0a3a00c4119800f06320cac7eb835d06be3e8c1948f97067b0bd48f043299fde002c7dc80011fba0a7419442f58eaa02f418182f48657003c18c8fef00023f7428e800b1f720a74070893712722824505894d12c20e2c191836b0fcd003e0718fd701c224dc504894d001e0c8e3d9900e801f0cac7f7800b1f7200047ee829d01c63f5c18e851d006207dc0708939141625841c5812512f21174418893f138a266c49b8a091312253411982251ee21c5c191900d0dca1ebc3a5900b05b2000c00780b31f4601ac07281190842108c0fc84dd113e1e4435e87390aea48742a8900686471c5c0008fdd01c63f5c18e8fef0a3a002c7dc829d006207dc0708939141625844bc838b08b624dc50489890e9e0c8a195c0011fba038c7eb831d1fde14740058fb9053a00c40fb80e11272282c4b0838b12f2116c49b8a091312253411280a905b21d0c3a6900f0e2e0c8e3c8889f042a1372071cfef00023f7428e800b1f720a7407182031f460c8c05e8f97065304ac07080f707150c8e018800104661e5448982f6840700c40008233018648a43ca91e081ef4a5c49c40e3806200047ee823306560ca494340319fde002c7dc80011fba0a74119846700623ff428e83e701c224e449d8a0b13f225e44c184a301c60c8c19583291f92403c7d1871700d647ac1dc80f7037e23e2071c00b1f7200047ee80e31fae038449b8a0912863fbc1f380311ffa119c14e833d1f920b14208892704050cf60718fd7067a1d6c7f7800b1f7200047ee829d01c224e4505896100623ff428e838b024a119c49b8a09131208cc38b835f0f22227c26c840b050a004c00e806b1f4604ac06f8f96867b002c7dc80011fba038c7eb80e11fde00c47fe851d08ce0f9c49d89f91306129443b900f23c21e943aa900b046f1bb43b7418388221c1c19e40e58e22223a071cfef00023f740188ffd0a3a119c0058fb9053a08cc112831d01c6038449b89391412282c4a689890d66258416a82d71f920e2c05480b30e861c5c0928fa306d601ac3c891eb0232227c20581f909bd038e0188ffd00023f7418e800b1f72119c112900f0e9a0b5c4a889f9127603867f7800b1f7200047ee829d07ce1faa018c4671fde002c7dc80011fba0a7411284751fae0f9c3f5893714122534018900f06421d3416b40319fde002c7dc80011fba0a741f38fd70fd624dc504822500620c641b486b31f9100c67f7800b1f720f9c0008fdd1fae149414e87eb127627e44c184a5126e28244a680310e861d2c429900c806300040058fb91fae08cc11282db05ae02cc912926d116900067f7800b1f720f9c0058fb901c23e5c01c81830062000411280e308ce11d47eb8237015e24dc49d8a0913f225344c1890505b61d0c3a5874d201a0394807426783e60352072c8530ee6129435d891d1f9d038e0c187eb126e24e45048a0b128625e41338fd701c6404c7e780e50816495a072c18304661fac49b8a091286099c7eb80e3202624f44ef891f1fde039441a90110fa21c541e88161248103960c187eb126e282449c8a0b1286099c7eb80e3202625e44bd80e484cf060c01880010466002c7dc822506920bbc178802501861b343ad83d124163e8c807840b1f920cfc02f826081c700c40c187eb126e28244a680e301c23e5c05780310a6e060c3f5893b13f2242c0058fb9007200041d2812512110946063868281cb3fbc8f1853508c9038611980010062039412880e11fad094605e870281c3060c07281f70fd624dc504894d00620384071c3571b7a0942070c0e3201a060c07281f70fd624dc50480310466099c070900f0e9a11c47e4841b00d61fa2070c0b9028600c4000800b0e9e0e8c1d280e1023213cc3c8871706831c2c16540e180260382133c0e3201a060c07281f70fd624dc504894d00620004119800b1f7208947d180b31bc63f2420d8aad09b6403c38b8285003e0f4435f877281cf08cc30940e3830603940fb87eb126e28244a680310466002c7dc82250e960944071801d015202e407382d884a3002c7dc822506320d5416c80b31f45038e00080e281cb) (ReplayFast.packedGroup 6 0x211e34585f70fba07c430548398c7e081a41bc8e70fd120d627f91e48fd7236c3f4c68f0d41186e0c9861a8fcf192c391884288e31a5426a84708fa7477c01747c790ca225a3c5c82310a91d1e275874700c2082a3a3c4eb08ca060c0f1802e8e5713948f247098d22186a381c5fb24d51ace01786b183ca0812353c9911265184e0a481d88b1f28044b745639042207436b453590d2225a299c4f311761a04103452590da21ac36b452390de13fc46045218bf6186a28fc5fb0c2d029e0b483c8814b029400980a68a3b1a3c44b45198e161bb439e44df8f0e1e2c36b44dd8fe21ff436b44d98772120a26bc3b9090d11ce33181d488e31df4453446f886e1052232c4eb08bf06e4103445d8cc60b7222dc1e501f20812209c99112e90c9619289b08823285c50a43ed904606e41dac3b908590ece0f391e5090e06cc0dc83cc87531a5440d84d311490cfe32a868d067d0dde2b485b086db2844507433f91d21a8219ec9b114222682196c66306010cae50089b2865313dc0dc91e4864b284450c432390de207c47084e7117508ee32d823a863f196c45d86770d410c060d681d485d31c2c45c42dd8362075211ec9c7126108ee34788e50d4108d60d8882b0859080e0d691e483ef07ac2dd8682833b195442a418383ca081a0bec041047504ae38d87190c8103de3ad879081c321bc007c82b1175002e117871b02f9002636686d102de0f3a002c9c7124900061d480e1001e00147ee80091ffa0c640008fe700163ee47f7840d053a14743f5893712722824505898912f20c0426b40dd817a0372070c0051fba00247fe852301c10396356893681c303847f740e38dda1cea070c0051fba0c640008fe700163ee41eb829d071603dc3f540318dde1cea007c0011fce00242348ffc800b00247fe831900023f9c0058fb9044a00c480883e50dd21f1c00784731fae0d2c1a3834d1f463f24807805f08261c1c1348943128a2824505893712ce0ed4002858f0479003e0008fe7006240443e3800b1f720f940048ffd063208940708fd7001e3f241a880e51f4602cc16e895113f225a422f400f81c23f5c0008fe7006240443e3800b1f720f940048ffd0632089420983b312d6277c4a4895301c63e8c1ac900f0e9a1c1c00740e38166017c6ef82dc81c300047f3803120221f1c0058fb907ca00247fe8319044a0d2c1a3834d1f463f24807841300be1c1c1d989c904d100c60058fb901c200c436c86e5201a038c073c2fd24ed038e070803100123ff418c80011fce002c7dc8fd708e6038c7d183511f9204ac209895113f2039a095c0091ffa00047f3847306323782073c6ab0d4e08944a3896904c608d41d940e380123ff40008fe71fae11cc073900f00163ee407080310dbe402c372900d0632089407480b306ee0b743a48951129e212c4fc8a0b1fde404c4a3898b1142038a073c0e100621a9c0048ffd063200047f3800b1f7208941a6835306b23f5c7e48fa308e6104c02f80b304d20e8416e40e180123ff418c80011fce002c7dc82250d5e03947e4841301c2403c1a683591fae3e8c239805f04d22514505894f1bc103860008fe700123ff4234831900163ee411280e51f921abc0008fe700123ff4209874d1fae0d2c7d1805f04d2251450589670d6a0382072c34706a636f47eb403180123ff40008fe700620cb40048ffd063200047f3800b1f720894072900f069a0d4c1ac8fd71f923e8c239805f01660b744a889f9128e163c13040e58d6200247fe831900023f9c0058fb9044a1c1c7e4834706a23f5c7d1847301660b744a889f912d2038617483b2806300c480680e501c2403a072c0091ffa0c640008fe700163ee4112834d06a60d647eb8fc91f460394209805f12a24a2413440e1806240340048ffd063200047f3800b1f7203845058939129e03947eb83471f923fbc0008fe700163ee41eb828b0fd5039611284732469038e0048ffd063200047f3840d1cfe14847eb847309b10386018900d01c21e6c80940e1928a00247fe800b1f72038480586ef10963fbc0c187471f9103864a28031201a3fbc0048ffd063200047f3800b1f7208941eb8e7f054a3f5c239923513de08e2018c56300023f9c0058fb907ba00247fe84690632089411f89371412250c4a682d707da3f5c7e4834b082623dc7d1400f84d2001c16e40098012002c7dc872b0012002c7dc834f0b1e3f22004c0011fce002c7dc8225001e3f241ad836906ce3f5c8078fa309b625444fc893b0011003e0008fe700163ee41ee800f1fae002c7dc87eb1bc624dc7d18a0906da1464807400f80023f9c1b1900f0e0e26644a18a09126e00047f3800b1f72002617487ea8003002c7dc82251fde00047ee829d01c224dc5048943001e3f2400480e31ffa00c47eb836112ca3e8a018c0e31ffa00240078fc9006207dc070893714123fbc0058fb900023f7414e85191bc623c2071c0090632003c7e480e1126e28244a689431fde002c7dc80011fba0a741128411124e098c1308fd70d5e11ba004c00b001e3f240708937141225344a18fef1f7208940728fd7001223cc7fe4009801e3f24070893714123fbc0058fb900023f7414e80e51fae146480782c5244a2a3c6ea894304660894187874f0012099438087050f22402c45988b70dda1b5c39d873d0fa2197c42a400981c6))))) (q (q (q (ReplayFast.packedGroup 6 0x9a6113826884c7089c13142d984520b6216ac22905a90b6e11482da85af08a416b45518a8a15422a9c5450aa518362fb860c8473089411c423f844a08fa2e2c6930b89182e2fb860a8c0f17dc30348a58d2a22920ffc69703fd229e34a88a691471a5445148ab8d2a22aa2e4c6930b91170e34985c28b8f1a4c2e349bb938e26ea008c9f9002126065058980929727a44a5462b940218aa4deca0113fd1f2e50887ca933b28444de4959942e25624c7c98f1339247e4ef891e9223282448847cb93da1f2a338c9c30ce126f64e086708c5726f431549bb937e18aa47ac9bb0c55004647a80109fab06b410348a98d2a22a2332c8190cc930ce3318c329a9b19846a640a78466029a26dc22909b53f3e11792989f9b08c49144f4b8dfa3d2a7e4c23324c53f0638b921e9f7b08c490b479584621e5212cc22d04b1095e11682568ab7151c2ad45618a8e15823ebc5ff0fad05c6300817084ab08b412a4283845e0a0a142c22f05090bbe11882ee850308bc140427f845e09fa13ec22f04f9187e2fd861e8c3317ec30c461d8bf618722dec54b0b7915762a3855c9f7302ec8ea455f8a8e157a2b9c5490ae50bde11882f685e308c417842f384620bca1e7c233079d0f4611983d0879b08cc1e643c984660f221e5c23307953ea611991d89f4706c40ed494f89ee253a4a4c4ed12910bd611882f49f2f08bc9284aa185f22a827b9c1ab03a53dc632c86a09edf196c3504edf8092027273fc56b0c81398e0828e6183ce13ec1044e5d91ee20fa729c50508bd392e37788091c7f1b1c39d42e990520ba271dc863001d38e631f81d49c6b15a43204e3383aa07640c5891a9c6301d42a685aa932f165c3204895912a265a4f9c097035a48124d1c7c113e6268a717c9b5142537e632787dd126637a648e88409bc303e407f802e9267193c34589329bbf18f42d84ddb8886206441f49b187721002423c817118a191c3ee883f13fa28444d888469bb3064c4a34dd7843a30fa6eac17303a90c6e72f8491063639526dec86710ca1b5a6b7c6790d02226a6b5ca01134535a610f821d1619358610e8c3a9a9b06b404b81d2942b210c4fd8a170d2a2854452496993f225a23fdc8230ff6215261ac8610d2a131c40d88a49867208c42c4c2b82ba081403f808b03c648325b8c8db0c2d2da62218aad9032210a30dc6570c35003e282800e953f045c8fd46098bee182230bc68f134d0c6e18d82131cbd155e30b85570ee52a764f087c0951f235c392916e941f159c2c449f78f8627d64ff89f394022792384c6550e1127c642c870f0c81271640f885491f700444e288fa846b13e411a461b900a186a4e8c63d03a50c6e11d831b1ad227444e449ef821247e24e8c31b1ae637744e887251ad20e1446d8d771186115434789ef043e2d024f7c65d102e402434f8d6b0bca17c43258d6f1343210c3bd89a11405274618d8d690d1e269c4e4c21d17fd26d64e389b4934f1974350431b84760c6a4b7c06d023925b680a8fbd051e3f32223ca17134d0c6e18d81e71bba25b422a843b088e393c72284f709ad25b618d8ddd139225b226bc86909ad25b60f3868f043e08741948c3b161a30bc8048819186a1ca4325896d23ca082431981a301d2041408387eb0d3e30ac61c8c3f0bca12fc4f3878312dd25b61948c2f1032079c25684ff09f630fc6158695119a210c4fd8a1712da28544f388a903461e0c10281071871272618d81e70d1e377432e81ad04061a7c3f586a1040a12b427d85e511860e14309821f1391184e0d6861293932ddc5b4872516f626e634a881713710c6e18d823b1cc10c6e34788691bba272461989d10635279e268897a86372a740f38ddd0436279c19491e504122dc431981b72012041434f827d1cba38d40a5814900fa0c6a4f3ca9d03ce086c8f2820916e218e408280f90d061d7c17949d1939230cc22c864f0d1e21a425684ff09ee13ec7318e4b1c6a205c0d3825d083225b450b89fb04362dc48048e5d0e52210c42088c313971f6444b49c98d1e197419482030fd61a7c3508e4b095a13ec73185e51186206471a869506fa1c944dcc77d0f8222a44d9c41113c11c262fd8708935b189c3128418935717dc323817f0fc21a2430549a18f82266e4f489e6933318cc31f885493231c944214235877208d24c6c81f11751b762fd8691100a1b724c5c4ff04051c263fc87088c3717ec348861a931306b410281d903aa03e44c44797a2460abc3cb49898312246a4b7c69512e625bc4e38a01135a286c2e3866d115525ee12e841892f328744adc9e912b525d62fd861a92d7193c34585f702f21f743058967923a20fa499c5f702f224ca4b2c195031a00ba4a7c1b9129b079c10649218b2a1902215c687124110a6214863f0855248642e88170bee191c3ee8920929320ac4a149478362251632b81d492872374448493b8cee19e424349398bee24ce3ee860a92631c8c3e040e189f20382493c5d3023d117e33c845e924b025c90249218c1626c44da8a11138e27f450c8a131076228c3cc8882923b480c4fe491b811601fc01749138cc20752482c85d075123e650b896c8f0f1e1c41248f7882227ea479c56711e3285c4dc862a904b209441486d6916f196434e48b5943a22864f489aa9123218c45d488f900a1a4444b4853903210e476f484d8c8e) (ReplayFast.packedGroup 6 0x14829cfc70b0e724e7635e8792a7370a1441487171181170e33485c2a4831dec2b39240a73319b42e15397841619fc31e85e2a72b26f43f3538d8ca21a349c587d11f524e329c9c6f510154e46328868d2713147c9c48520a71f479c44c538d90161bec30c538b8a42147c0b4938980a6065a9c3c6770cf212229c2c2df061d4e0e462885d270320fc47b88a2a6ff004c06f537d82560a129bdc04b009e18626f0d36d1bc248369b6820b041206dc9065379904a22fa9bbc0fb020200ba9bac08d010200ba9b9c0b902391e1e45d878711794dc635f83caa6df079c10445af8c6618f42d741038ae2040c2ee531d986a104c98e536d83c606cc103536b87c210529b4d2dd0aa147860f191e090a713140d4885303c225cc11e81fea6cf1394104536585be0c4a9b1c1e30d054d8602180dea6bf0b7c24151bd91a246f29aec1e907994d6e3ea83cca42f06dc90b5359820a08229abc1f121bd4d562f886a29917191c3258c8a8a67238c29953539032205c689535189de0414105453390721a8431886330a654b1e9638842a69f19642f985b0a69b232c9a748398cf219dc279883926994d3e4688bdca69b13cc45d48f38d2623ca9a5c21b173d37e640c8df8a69323444b553478cb217cc3524de98c8e37a43055345822e08229a1c6930ace4b1a429c1a910a54d063668772a67f16f4341533d81e6496e92d81fe90a71314429533b90324c7a99cd25d12154cde40c88171e254cd631986a0837b05940de5333a6121ce497dc6c7101d096602886fd04b126de4db84d5099636524dbcd7b099a3a424d7c57b098e134c6be460d8e4626e22bdc4cf098613446d642538bee18344d789b7240623c412989fd039615ec4204a0780a6493a310c8f7108518362fb86210c1a4ccc0e5892304a623c450392faa66715e42c088f113f621022d2c4131155164e2d285930c814cc6387870d0c814cbe3c78372a65b232c63053098dde4c22995ced511963b6211cc239265311842555327902e20645d853258fbe397642e8e5d11493ef62438fbd09054c8e1cc8316a6430b9c36b44138826288298fc6470fba1a1c4b3531d898e214a332c66512c323dc61a424f849e258298dc09b0362481297fd2ff0b514c6693d82d8834313841dc893a8337068400b819aa62f1f7441f53158e220a12989c015013d4c4632d878aa61f1df4454530d87061df43e0530b818600ba984c6ed030d253e27581e7129e0ee42148483090e0d740618fbca60f1d6c1af82f2a4b7496c2e453058cea1a72981c86109962292980c0bd05e54bfe024924ea5fb152c34152fb8aee210297cc70b0a494bde31f820ca4af132c92b43b58c6618c427083b489af079c26b52f584d60b1a979c7310e6a1b5a978c26d05894bbe3a786d6a5db13c445d49c591c2271229dc3930a754bae1dc92e990de121a973c36b0f254b9639b8858a5c70bac24452e1853e456a96fc23f25bb263c4a052db8f121e1436b52d98dee157a96bc02f25ab07940868204a5a7285c0e852d18ae61902967c09b03b14b3632e81d48c0f181c965c91d10754b264d48a1b24814ac66b5862b0b12068c95852c793762812962c1a9120a4b0e40d862b14354b0637791e9257f1b1c40552bd91be271295dc7cf10154ae621c883ea56f21bc46052b58c7616c2959c1b1256301d40ec52af8ad2176a956c1b103b1403e4de8d6b201d4aae1b2921aa54f18f490252a5813607423f2c6310fc94a8e081802ea53f042c088802ea53b1ca45b4529b812a074294cc81f11714a5e04a81d8a52b0f1c3eb49d18c5e2742948c81b240d1cce39986d6a51f10049168408a51718fc0ec5287835a0762942c74f0ee54a0e03282c6a50315343ec851e9c77236c71d527f8a0a081a4b3c9670c1538be7178882a4f31a540d3881b1376287c45152778b8622d44515275942e0b3a939c273105a1c72936c82b0a0a2302935c8d110ba494e40b9252a4cf13fc9305265813e498e00f8196a4c321bc45d525b914224ba92bc77d114d495642e88a2a4a71dec45152518c762162923c411133d491641383bd0fad49062e1923f8cda228a504c651141148f642e881711451206240868291eb17dc2d885ad0aca153447a92030c0d48de022809ea46b00940cb52298dde47a4912c6c71011175e90485d70b792ab62228aaca44315a42ee4a01809215720ddc1bb1401487e32d88e50d3948762e488b5114d27ae32887ea9207240c4f5521982ce081290bc1b3005d482e40b920790ba22928fcc20b23db08140f3850aa3d71bec2af48138efe1722406c8130d7e20328f1c6df23ad47860d98170a3b71c5c14251d990c22292808c8db2021407646d80e0a0271bc42af500fa01e20ea808c82b1121403e3148584a01b218c45c500b87f20adc2175007877210a27f3c4470b853f76029855e9faf1df426888a89fa709ac2144e338e6e16b2547c85d08e1285e02280490c3128460dd8a0b80ce1902504c68d0d3928060da802e92330f7c48c49ff8cae38ca2abc5fb0aad26e646589b88e8f06e43a349f9870a2a3a4f3c81b13cd10ae465842a92ef08544bb49ed846648620bec6eb02f927a6118925293bf089c92349c78dc615524e1c3572479265622a8fd2845708ac4ca49c1845248d24dfc22524a909861138260876f08ac1db43b184560ec2132c22704c9)) (q (ReplayFast.packedGroup 6 0x4a36377928ca5d70a94a024fd790363f5a4dbc1b3040926be4db889f135d2ab627c92ea951f231c54747cb8c9e2ab22fcc5f90f9525de10c8976a92f2334a4b54018e16038a9f7c06f27dd4c4603194009917193c64552bd91d24c4293fc65b2579135e0dc927e844b13dc26b417d844a05f24e3c03b138d10ae34a842aa93706b439554698ca251a2a4cc65d106d09661ff8258a43f1a3c90f549790c212d4a38549583624b32a49c77b2732229aa38c817114909261dc8249048e51c2231c5fb08c5175e34180c50bad164603385910ae5522e20484010fa22022976c1e70409470e0d681d908b6246a831c8e7275d3e2604a873c947f28641b688828383418c51f8a4325da238c36486cf14f61e3c36085a90e721a5c57c8af515d22bf45778723102e192c2f3877b0ace49ac7c491c314361a6c6b592b10c56283c0e08a4ea90f1944346851e94f7152c36785490d9217c453d85dc8b53151c2a486c90d8219642f985a90b56026439d52ed8da61b2436093af268e202439c8af9003600b4014802315ea4fd457488d10e461f748e84a3f91d2196c35286a10cee28fc3bc929920c617c457e877b15dd28fe474865b0d4219dc3528a3f25da17c483152ed8d9e1b24976878e947f23a436486c1147e418c882d34729161cf2831ca79042228d251fc8e90cb61a8433b9299220a524c521801b0052502431f81d927f228fc06f949520c641940f98a78a0c71eac463948720c552568e491cf20ba21f4a43c1f315054416527820f14f125b64b69487055e0a9c882549394861b3c360876e91c3207c4709408a923151c36986c10cae186428f8193101528fe5438211147d523643a8682a5db1b2440f88e125d9522633189c4a90b073432051c1a38245943cf91c294f704243c885da94a31e442f14a4391ce1a3c4d386a314f617c452888370cb218c411d801b0d9e1b2436080230e725214a46878f2906150c1cf839702a6290c12a82812911523e47384e10a795236364886325db4bb445c548b873e150aa42ca4d041e5212526ca550e462932521ca43041e2972a44d487157f1dfc3bd8abea90f405489d828d222d29ee53d8a41042a289253dc20f0422288a528ca7b041e2942a42d3db150116be2d79204a9070e742a1548188f61a0aa3fd3dd061d51f64348898a8eb20aca3a547b90d21a0aa2bc2bf28ad51e632a8618a8ef198c2fe8549104651d60d88640a8e706e4218518184820e64167510da32244341eb9180a8e310a4138827305a6483c243546f8482100aa36c0fd0b721772a35d3eb0ede1d4445c4e2f8d0e38bc3054fc39f864f34a35910305523eeaa35d3cd21e951a63468618a8cf09ac27a84308e671cbc39954659186150a4b0c64f12c22ab220bc64f1032069c556844513f623e420b5463809e518637b924ea8bf13246bb545d87fa0752a2dc2330462122a072c0e5076d51661dc8510a8af1bcca2ac04d04a9514e388827e930f261c1305449857a5122a28c71101c5513e1078a8aa89b13a429c5425807202aca12823e84f31b2413c802ea89701940308372a83b50746dc4ef9899a3be2a24c711288f019414154458e960b62a21c3f9091551066b58a0ea87f1dec75f543d8e2e09fa98cc74d06664c62a1dc06b04f950e626a8f1aa86f3a9c0778b82a86b0114050543380ca0a02a18c06504f950be3888280a85b0e6429c542b873a14e2a14c84b1011509e26084bb096a3652a12d33901a1508e14080230dad386e2668e1aa84312d46af541f89a6131c6d2541d898a3c6aa0dc33501660b62a0cc74d05b1505e2608e14a82b36e41088d2ca8272c5c5a5820f166150460618794a81f018408d424f849e0e2aa06c7171f9d502e392837d0886454aa04c66310b1501e26584d51acd501615082a71fb1500e32f8663014550060e681bca5cf1d3c38b85d325cd4ffe01c91d6a7fb16744e7424f849e0b629fdd3fb218e0fc487d53fb87be0f74852535989de4d629fcc8e90d4a054c2a153f78f06229a9facaf315e200ba9f9c8171196228a9f8c3970a714fbe31f88b911761c5c1b4842505094fb63e883cca5db1b3c9d192ed0f1d4ea6021814127514fae3a7876ea787018c0e693c2a7d3195434887f90a3d482e462920aa7cf1bb437a8850a7cb059c060802ea4af218492b53e380d64e6a9f0c8190e5221029efc64b0e46403a9eec2f105ee02f418b45a380921bc42d1855ea33346648a887af232d4f6e3918a70a7b34f6421a843718494f6662e84411bf54f5e12e84d122514f56227843908a230629c0c81727014f4e392844304ba44aa9e8c38f0a7d4f3e9e6910321d60a5c7dd53cda79a0a2c1518fcaa79b3fc4146912aa7971a4492753c98aea1ce29e3c6f70df6061a9dcc725198537ce3918df29f873f0c1508295055a3eba7e1d3b9054e0a3c7e153b9a7723ec29e2c01701bd399e6ee87251ccd4f0e02280a2a78300941e653bf881205a41e853bd802a00940cc53bb8026007c0cc514183da1a0a234c46908da4502984d3090e75048634888010242147a9dcc29b21c9250e4a18631106d4ede012819ea76b147c0cf53b38fc237a29d8c04b033d4ebe34686510d414eb6386882ea3b3205c8ec410d8226043401753ab809e4ea605c80dea74f02f406f53a580a2015430c53a38d921b3c3c953a18d86006436a81971016) (q (ReplayFast.packedGroup 6 0x56aca9c95d781160742ae8c17303265742aeac5f3012e52d431e8924aba35744ae9c43f1a1957466868819263e34e2abdc2132af5573e22a843f19794a76325929cab9b084cad995ab1a7e08d4abd4bef8e462fbaa5ec1e92979572e1c083891719572604a839b03b20b3c16281af2629571e04795c5831e0742ae1d33123d1570675f80ef171956fe27e95a08dbf1b7c11f557b8926345a4d8c63d03b124e6172848a8d570edc355823e907f564450d89bd1432480c40b86470d0e1f7449c883f042655ec0b9845517d226c45f1824117c156f6375823eab7713d49af55b9a3be16f22acd37b01bd015e2ac8a1726f64e9402b55b789be5612adac687127116263948624867b1a1c2b3864b03aa07640b9807512720cf42c455b3842633fc24e95b1842634f2ad7c64b0e46159c2fb92c6ab5b085c5f855ab842e084c5f855a98e4a1c8c70e55a78be61ddaad2c65d0d3d568e24d8d1e92071f0448185c888f3186423c8520908b1c8c32589bd108a18a43f355a185be4e1a62ac43f0896115c62a559f889e565a77cc4d31df12e565ca8439174956763928e0c9cff20b473f40dd85fe037227cc82b09f24adaacdc8030fea1b5aaccc9790685181e32386068d3b19642f7869cab2f1c9431255958912564e3af85bcab231304905558f887e1f9aac6c383188d562e3bb8c80913b1c8c3e547038ca21c0a2b4c6590ad217bc2d545498a922272ac4c451088a3b1aac3d4b5009e16aaabac26b298d4bfe6de9574a50317bc2b4865925fe5322422c9bd1ad621149408584ab0b20ac28188c0ab0709ac16241038be2040aac0c5f10eed55fe47593aeaafb217442f8f1aaaf7206421f883eaaf31bb439c545988121bd4a45541f8916516424442f5820209b41ca941f05ea0dcaabbc8010eda226aabac899112e1fcc8f349f58c4a27d43de55738d861b544055571809a53c295fc6bb257d55be1f89106aadb1b04369880aaad70a142b787170bc555a632094f7105e544635d9510aacf1b24369882f29854cbe117932ea91b1b4c367854b2919559636086c90e71558e998873894a31b242a486cf0a962942ab0c6c30d961ceaaafc6c30d9608bc1168739058d259e3238966aabb0d6c163555b8e4a554aaacc75505ed555e03e9018aaab4f1c2ad4ecd88a211147665553902e21842668a14a6130ba4984555180a2095aaa7c5a70e7d553604c82cc9f9b0d847e653bfa77e100aaa5c6bd0d7e21d2aa4c169079d551e416882723cd55169418089059d54963919524aa87273ca4355418f9a202ca9fc6bb105d54f613e827f00de04aaa9dd013139e4a0aa9cc6510e0647aca345537a31a07f484955358b3a285c2af51a7a34e45643d791a0a683032417b51b78d7e4d0284fd1b703fa427a978c08125e154ce1168231061954c6120830caa5f2374a76552d87be45f2a95c3df228d54a616782c50e2247a2a72c8e329c9549e23a830eaa4b0e0c4dc552391ee1f9a991c241264537ce3928df2a027166c809552182d2121aa8fc3930a715476230817c9273191c49c551b8b9a1a0aa8cc6f904ad545e1cc8542aa2b1d543b755138dda1ce4a88c6c50edd51361c7944ca39721fc8e5550f8c6218cc216550d8d7a1b344055393a9ee4e4a51fc85d147d542e40c88171c11542635e86cd1011515637e830528a9541e2148431036a0f3aa82d155233a1e948d255038df65406027924ea9ff53dca7754fd883e107432054fba2b646a43d291a2947f28fc90554f98fa2536aa7bc6bf0d9a1dba0e1d0d303863fe2a7ac56d0b6153a63aa82f0a5470b94a74467181fa4a8a195c32b0ce153ce1728488a9e31bf412b5325902e4c92a77c6f5101115c62b885e2a9db218c44c54eb8212177aa74c271005d045608a802ea5074a0c16754e7a3020904941d283013d5396273853ca9c713348ec54e184820b1aa6fc4e724c1537637b8a06a573206495c54db8dfa202aa6cc22d08014fc627493f0a9af13c44a154d58126091c16245578ca6155aa69cfa927da1afc36687731135534650b81d2a99f1c8c95854cd8e461c945af5427897212cc77f5423a84e508c6d654cb8026005408c54c98cb217bc1bb49f793ee210aa63c4f5200d404628190109123236c44845e18d3e18bc2f054c59032205c782532f8d9608c4368932ea98715242fe8640a98317ec348886323bd52fe06c80db005d3dce32b818b1ee552f61df94ba8b83454484085c122ad52ee0d58170a97318b431c81d49c7318c471c54b7846608bc21751958a4e14ac8ad514f8a4e146c295914e8c0b46ac86986052329508e2599422a96b16c42d586f1249d52ce0308043014129f653e8a7f005d52c65338a65005d4ee639193b89fcf1dec4d087c10c463f9c4f049a1902e26820fdc817088e07eca50483d83264a6a312c83d0c4a2112a57c1b1252d52b620484010fa20f42a55c1af010e074a99ac4fb23c91716104820b0cf24cd20fdc1fb0b8952a632c85ef0d3d529e10582090c6619e434f54a58372140410554a382121e342f052278a4251a43ec854d108a489c2c2549da93a2eec25d8ba2a9431a5420888f10cd651c2a4fc5f10d3e18bc31985dd0cfe0812a4ec4af096a2ec2a11c4af096a368aa0fc395020202040aa53e1845e508a90ac44327c1466690a9198a707205c9c14279845e09e2a02c4bb283d) (ReplayFast.packedGroup 6 0x138412441f583ea0612883d10721fa0f9c8bd510787aa0f7488345c7888e10442e3562b89d614f2b14c8e3275d589e12e8344ac4b198c42a5479902251e44055623806e07d40685621a1e2440c14a90e6ac3f04ac968561d90c61a3c46d889698ab145462a8ecaac37206c20c5619871e14e2b0bc167032d585625f930ea3db06b48f69612a47f026ca6446299032110c4bd45c78b92171c314923ea93f041ca4f86750cf2177431e8204ac2706b4105561190de22e219bc74d066e0b5ab07c0b305a9583623a8794ac170f241e5801f2c131b1c14250a5a1a20fcc85256078442397a4c4c98903c6470ab02c65b11be1a823afc75f05e510b621482b9885a20b40ec853900ca0ae4140560391c614f2b00d2770cd24ac2a5bc1b1104652daadbc5252b6d508e00e82f6a44f489ca1152158c964852a6cc1e929b14a564139294a9670504a5954ab8cc252aa4dbc1e3136d4d063af9340a563192c95842538c9a094a124c22d04914e8601593a0a6674ccc960500f8c96403a962c69525890ece2c483b2abff1cb442855fd87f657ee3e88810a4a318bc92855f98dfa2042afbc6f5102157d61f58882abe718042ff83cca92722a43149492abe31dec75e55ef8882279a978c39525e14fde26a93f6ab13562462c843918c5037602680dca00b049c80252fd8bfa4bf2af6c4552b2d579e39187bca9b30f14a5d4bd78466536208ac0f317ad043e0878114a10f0e1c3929086aba71f7441d55b189fa1e1aa67c82b09da22fa965c7251c0d05c61e28170a5930e549bb8154a4831f648f9461fa596182a19ec61f03f60cf434b92412b62192c79b868f0cba2dc434f85f71e7a17942f888171e6a159c3bd94cf259156c60fd833d0d1e574a3e9c639035e1f4a920c61f03f60cf434886572b624904af38f0116e21ddc21c8f3d0bca17c426988451e6a26a450d85672925490619e81fb0c3e56c432b8691295e579c70b8b710eee113c79e85e50be2205c4228f351352286c92055eb86fa26e29c2c391270957a62b78640abcf0cf40fd86912ba7402479955b18c363b6aa5ac729089e210aa50c1d103b218f4a5a80530b553c5e76e84951e2d462e4308a1496d31c945b44f7f835606240e948938ef6349230fc1fb18fa083c0fd8d228af3148430f8653139d07ee10981fa89730ba4abc91e9112507ee0fd95b10c960cf4ad68b710af2112c347865d295e1a7c25c85f11a1a06a440c87e713f634fc69b8567294115e60fd95ad0cba52bc67f95d3067a1a3cad6865d2b6207ec5b894af09721c8c04a8575106207e430d929b2b8e06240ec855d034618e40d785790a1a14444348395297a557c53c802e8af3192c34b8f7f1fd6462c69f8579102e4b1aaf2d4bf02a9578e32e94aeabc317943bb54d382d2534a945c6312515402e166900b058907ee10981faa82f06c4286466d8966505a2f0c61923d614820fdccc504265784ad885e1067a1a3c32e869f0bca17c422a87290c9634fc40b84c1142a210c33689fb1a6e192c2b381fa942b205c50a55e18bc22dc419e55bb8ace179c48145e18426085c5f08217042656c419e868f2b76192c394845517f6205c260884313f6104445487790efa1dec5f28bf30be204242f055bbab620cf410988db0aea20c439f95e12b76468aaf0c575277156ee22a845717c156c619e868f2012084c69754bd81f6477c0aa54a3831252f2a13c0c502a912e625c84c11a25015e330819100ad489e260942692532014381491d877256ea448c4fd107b1fac31888908fcb0e6c0ae46078e4a0e143e04589846608c4241433d8fca3cecad887e50d2e20f463e8f370cba17dc3ee86470c0e3ccc391833d1e0206a440c883b13f624a420888f1120a15942b38f3d1e6a17c4a51869f1d4a19d426785dd1a4603a40ee81fe867b1c8c3ee865d106206c4a578e17067a1a944758d23244e3b6c4d5891d0b11489e11a88f589323c5219ec65d0bca17c419e8f348c0f1f7434386072bbe3c02303c0970be6191c2fb865d0d2e06a440c88f5244e1c7c3035227812e20ec38f89250c7a4d3a41ed5b10fca31f441e8edb0942348a41ec7770be63ccc2f88f350ace192c39185e50d1a194441e8dd90326385c7808443244d27d63bc89f4a5a71a34328819325a654e2aefc1b11249181e30389fb0a9a23c42b285aaabbb01ac14155d99ee600ba4bdc1a9099e25eaae8c6f70dea147a95cc7df2571573e2f3856701e657363bf8902ab67012c0cc55b1841e56c25fac5e70ace03cc5fa5307a60e120aad8c7e51a455646120839b062d55fe327844510324b1aabdc4c91d554c5e50d925b937a20ea2c4c44f0b110c9690583252b692fd6264877f24b527463bf83429027159c409487b80da21ea41fc39f0a711f96ad881578426086459a81572b222864901889f042e084cad98515106255fc3f2883f02e656d469c483f8cba564450d89bd102e4a6c16e95cf1a72191c98b47e597ea20fc2498bea82af084c10c8b352b56573410995b32ba255ecad5865d0a2a20c40fc929b2bb24d1c80485f3012e52ac33a868d0fca27449a785ab296a1bc400a804f02ae23ac39d870b255e4adc27e8122abb3084cae695ab2536573c34b95d91a7e4ee46868819097206a46628d2f1a72192c3f385f7258e27ec2b2856711f234dc20c85f12946576e12e8ceaabb3)))) (q (q (ReplayFast.packedGroup 6 0xce47d042a1a2560a8488f52f98c8a182a354c81f0d524be445d570b8cee5812b84c36928795c1e029855cadd7084c6bb4e7b847639ea9cdd6eb19a125ce4b9823d273520a613f943d10524032b82c27f287609f4364801324195c0e014802d03da4bf2b80c21b179d5bfe10d8b72a76705fc9d956fd96ee086c61d56fb919639c29d9c68927655bc60bb96f0adf3085459356f78636336ab7ac21b19bd5bce5bb821f19b55bc60bc8e42addf49740be56ed843e2dda61ecc3d1cbe5bb410e8cdcaddb235472f4c3d9cbe235461e56eb82f605dc66c56e99186269ab73cd730426336ab72c2131ae95b8e10b8d72adc3195c28f56df9c725022206c40d04555b7602492d8adb71b3440856d98aea027ab6bc09503b52bee69f8afb0426372257dd6d91a7e2becb6b52d7835a571cb4b81d903aa17d4042818925ad2beeb6d8f630d1e197434f8afd15f65922b6dcd3f10ee127c7b156d99932087469f54678362519ab6bc21f17a95b561c6830ca60b19642f79305255d19be33788aaa5bb4b740be56d391ae0cf290ec56724395b4632980a4a4db135c340926cad9f0414a5256cd905610c22f4c39f012a05522e4c5670bd2172290ec783243926b62c789ac9cbb1f7440b8e5c8603197418056cb89f6080a304c1790c11498646f881f24c159b641a84ff10de18fcb368208890311fc24056c9903e499ab63c043013e5b1600e80dead87239c35156c18cb623a435256bf903e237c9334f6f91d23dbab5ec6910d055aee3318988ad73074471c85a728115ade1cb854083af023c0eb56b58dde4cc6998873cac8f06b422d964712355ace3ac85bc90a31aec385881110a15ac632f8e34ad5f132c3c1886111555ab62e98484ad57236ca3cd4c909093f3637e8fcd09064e1c1fd87d1252651e2b54c1ad2cd15a9e37e8fccad4b2d9c46588c71c4a08ec5b256a38c82165c0ec431f903e0c7ab50c233045e10a2b4fccbf199a32e426a84d119420ca465e523983ce21bc27f848884cb1c1c3a6833304c91abe925927b24721abc4ef51bfa036473c2c091be9153233440b88a8ad3b196c352420d8a0e045c460867d0d02178c31e820cad371f844b3569990ee055aaf9d5f31f521f54341569781364812b4ac37b2c4d5a4e1be877f06895a460d5818908e559f61dc84e1200e59f42414773900a1a444739487030e225c37b88670ee55a3e2f589a0ad1b02ec06f568b8042009c08e5689835a0812ae6c0f12b993aa61c18ea8ad0f0e1c5df5161818a04726e6cdcd1b9e1f8c6e54dcd8fbe1f846e6515fa2ba45843cc915e9f2304bc0948f90ab731c9c5e3551b835e282a810d5b90d0515ce2ca80670ae53e7e117823106e51f4e7cf813720411cee0d587d289ef0804a8d43ed89ee0fb228bc73d0e76208c28b521980a64ebc4458702a38706b40ec91c3028e4862ab7c817262e538a8e5d1cb23a14b7e02092df0aa14c264319308a14b42941fa956ea1f70fcc87d568587c2441ab41c4e7128553ce01782d329e55226a0486ef29115a06331881f035a237c4d386730cee19e4320929924d208129ffc6e527fd59fe0d692ec8a77138c29d567d88062a8429c567b89c20ee42419007068e14e2b3cc45d1f4659de022819eaceb10d44bd5673888a1f9a99ec56726794af62778538857b198c0d88823257a23a4a4a89a72cc250247d187150ce6164c3779331085e0af439e56718cee269a8fec1e723f959be1208733058d47f627d91fcacdb175c460566b87021832b34c65d2c6358c4b0945d18cba06e4415850509ae394cb0981830cf61a7c32085d112dd599e0388280accb1b1c4085663835e021c90248fb91f625528c5c6ed04bd22fe42e88c711451ae6265918a8d6b1ae44ef46a9903e22fa16ac2d505ae000c00680e58d521ad4072823e8b7716ec3b086810195506e3a5941aacc31974352565f8b261cfa355c95124ba25a4355565d8d8a1cf2b2dc603101d59663789500acaf1ddc2cd9468acab1d2c16d565380160a0c0378640aca3138c9af415791a6055a87ec01d002a0282864d0fd07e20fcc1ee90c8a1fb59441ef83f521f9594685183e1214d027600e80150139593e372823f126e49ec3a589de84cb099400382d8ac9b17cc45b534589de4d12a49c4f31285171e20884470ef6171c0fe9492ac9701849b95649835a07648e196478292078c1025645822e5292a4fc5f1293d590e0d780ff040959060e895350eed06060b18180a153590485483df21fd59061f883dd219558fe1fe8fa88b6f16dc2f1563d803e009408e563b9c4e3894711842b1c5158e60b381ecac33138cb0c45af812e0e742d785f302bd16be04b9205035e06ac2d785a9297d16bead38097073a1b0c36580192c6e493c04b873b0b5d58de116822f058958d6187889b23e6219c17b563381860bda1d0c2cf058e0194142426385aa0e84131512186fa4482b18c20703b20754030804527c958be023962d8de6095aaa8c0c305dd546630085fb033d534632b819129a14f8e3e883ca985706b4615539b83c206a426281fe9f9b0ffcaa8436186c20c5c7e6830c86c30144a8c825706261af4061836105ed25964b28702a5ef005408e517b8bae4bda420c7dd108125d69cd93e3036e0832176c65712e9092627082490772120c2148401080609cc1388965100e1fdc17686d68493) (q (ReplayFast.packedGroup 6 0x27ec50a84470822218466c8e56865f2bec72f431b8476081c3478e630aee38dc5528e5f06361a7c2f28e6d24b22bea18dcaa51cbe398c71b85770476081ca4f81f90c66197497680e91ac22de4530821d065d07ee3b983a503f639bc66b831b13762a9641b86330e5526ee18d8577040e08ec3478e5f1552334432e96cb0d3e38dc2f2821f24b22dea2bbc4ff10790c6e11d85771376397c18d8433087e28a47228aa7154a2dc432e81ad2cd207640ea95c70a1602140c4802f253e1ac24ddc2070d1e14cc47394990d461794b7e8443088a37746188c3f098e150c1bc83930c1a38da2bbc207047630ec29988e7293220dc4e493af0c865bf42bb821b16f230c461f84c717fd15de5bc8b6f16f62c345e784c70d2a218461a81a70bee1a2450a8a19143e26ec90185770c1130ee103823b16f2397c554864b1ad2087c5b88b6f16f652745ffc86115571c8c50a4aa9adda397a514c43d087e30ea4e4c81b103239e23b9c1fb1c990e961d28e6f047607ec5bc87731aca393c19e949919ba30ba3b9ce6f074a08ec6b68e6d040e1a3c5bc833d11ce52649aa93af186e1c8c0d4869716f239a473585671cc90e9673783a52932397cb8c8219043e328a1d2c3a519462ffc10d8b40874b52241088d7484a72db4669821b185d07ee73782530ee628a4738894911b6218c00789c91cbe20c471b868f16f20e0410385750e4612e48b781fb074912e643184b89393397c6518b711391298673a83810e461dfcadd4a2994c228a44a48e5f04765b9a530ce3b145308ec73c4773a022337c5548aab0ee628a428096cf2d5235a2514d01119be5bac3b9d0111cbe526461f820f043635dcb678b7a84a739bc3b982528ff7239432d87fa8ee71dcc5309713145133662b385e70ef64e649f9477394c21dccb678b7719a129865148a612d9e2c9c1108e5f16ef239cb154a619452328c10a8217164e397c1cb88e72e1d28a63b98be31452397c5308b0d2d9e084c5ff4a618ee62f8cb8b8a298ee6239c5308b0d145258ac5ff4a6189d25ada514c7732df1289e14591528ee7526472f87730432289c5308a5f1872328a513c77329325c5a3b9c77316ee28a45138b4118731404b544b77a9325b3caf1831b19451dcea4c8b790ee60cf461c4773a932397c1098b2684a739bc1298b770ee533466b48e5e96ef20c471b868f16ee30dca4c865d2bc6402472f869f1bba399c25f85e52bd50cbe197820696ef33445f18b0d24d6397c5bb821117fd2dde4738e370efa227c3478b7909d60ca45bb86a318625ab426591ba99a338dca4c8e5f0cba1a3c103869f0bca49623b9ce6f04a633443b994991cbe08ecb794cd19cde094c3b98c39a932578c11d96f68ee708ec61d432f97fe4964a4f85e718710c762f6925884a739bc129823b063a5b8c1038e37097e2de43be832e84a739bc18e81bf1cbe239c12987730a8635c4668961f1ad93346473868f0d4608ec1038e37113e2de42f8839f02a61df424295550e7e46fa129ce6f1cbe239c103823b275e1a549cd8d6d034a083c66d8cd119b2205c3f0845104a50c7671b8b790efa0c745bb8e5f097e081c10e823b065e336a5bbc8e709d6171218ece37063a179490f877d0d1e2de410386a30bda179c4738e5f097e0cbc5bb949f1ce50cbe40b84572a4622a218ec0e91c6e1df444f868f16f2081c194823b2aa2487472f88e709d61a8cb5691bb2286132c18e832f1cb245cc89e87231f2e473a90ec20716f2088425f92591cb22ddc430949f243a39ca92cc4bf2cd511be209846e9ccb17dcabf446f834e0eb42374d7383261872556c4e709f22ab41dc900703d64c1a5b9c7ff0e052a7e04d81da840f399454f82071ae6397c5b9821f19ad2dce6b98e5f24b235b44f98b729ae7526c6b68d732df72dcca50c21119ad081e54f820719ae528472a56f18fb20bb2a50d499093239ba6b9d5a70cba17cc04b94a0840f399454f8cd7040e397c10f8b72840f40243478679012e4d1c72f96f119ae084c10388df13e635ca103c8eb1f4635b40d68207040a041428556f196f20cf44f98d6ca20b23a48824a9f953e30da935cd6917c52a7e54f8e5f043a335a54fce6519ae35c461b8a9f1cda5b042f996fe953f14cc7388659106e39bc5bc96f124d648f473487790efa17bc54f8e36ade3196441b8e6f1432480c4998e6b2b4e5bfa6b8cd7119ad35d610a8be29ae330dc10d820f168235c49a388e31aed35c632c8837168235d49a395a711d235c46b9928582f210aa5bccb79250a5bea5bccb791cd94e6eb78939a96f32de4463823b1cdd5c66b8d8b26adf308445f15285a50a227c5bc8e6ca50b23449428e6eadcb17c4b30528591861fa4318900d0d1e218cb0e88990dea4a12b0fc20f2df152265938e7b841e2c3266ec20f19a530f6117822d058d2de6a448b790476397c46a8cdc93b32764b0f4b79a912397c46a97191cf6397c46a823b16f2397c46196e5268e5a0461e56e591aa5b92b8dc21316815c66a449717843e397aa44d7171ce2230c299910519ae35b41088b72a20b23844d3867705d2207ca449104ae2f39c42999715986e335cb89c20f1ad94be634392f8ac7f1f44b1f512784ba10d487383dd224d5c460d781d8ae1f13a42a055ef834e57ba246c2eb091949960229264ae1b02e48ea554d873e553219ccff51fa2) (ReplayFast.packedGroup 6 0x66458088e70ef607c48714a4194e21264577893114b230d452d8a410c9e119c2a385fd005a00a40119469290e1a3474a87150fb252345828e4f03da1dec9c0844508b22b2c54c8ab189d606e410584290a7220fc1a8811c94e312644988a59186a296c52084670a662a54a274a5ba93235d45794a4194a6290474a849914ad296652c849914f1296653c8af90036180c0168a5b033224c461a846715de1b3c36488e7152a1e3c5588a4daaca2ba40bc8a59149a29c2574d0df21c61c8c3bd8aec952b1a3c54a4a5b9262526452d8af8951707045454a5b926212645748a87085605cc0e092cd035a296a574c5331cc92a56a498e90950313cc7ea48398cf220e42328e9e946b1c8c3928a94926330d449885a914f22b7c10f8a3494e31dec8e74931986a2b7c577893115d229c4540821d149d2a062498a8294e32a0446b956508ce1a4c00d802d0052008c347886311b65c0c0078eaf14e24f6c52094b10ace3e2c758c1a72afd3abe46d88d7043a2934522843f23453a562a3801b005a51a4a438805032d2a0674a8a8095d3124c5b88491150524c661a8af515be2bbc57e9497102e1dec50d8a1d137a266c4988ae89d5b087452c4e9f835a559a498c8d70fce14c42f389309bd737ac5204e99820a5a2274ac21d14a93a0e7418a329d23218cb814e8f9f064b1a745c8cb06790966a348259290d2fd60f08bf49d07292c10d8a6e9cf304741024e7586d60472739d08f212a103c83d4ded89e24f426efd10721f60fac8834c359bda2b7c61a865b11d2269cb3086791bbe39960e08a889bbf00a40118fd5035a4a1c27782050292047261aca4f15de39946f68adf1bbe30d453c821b146930d6474865b0d26006c016802900463dbc41b93470cf22be454493f515d2119429985f70c92159c5638afd118e30d2732cded0382292c1078a6e9cb308645124e57842629e2727c86110be2c126f6c23b09262be26f5c221144930d60d392c31869229e430877b114d29fe10e8a7e9bbf151c00d802d28d2521c3ff81969aef21a46bb4dd78ffe35ca6bbc1e725f935d634694909ae7195c6b94d71858258ba6b2c8230372530a6b0c88b0edd32e67a0877f1d55313e348851e985748143308dde8fcb02643f24a298dfa57f24e6c4ef1452196441b89cd1d7128a651484ef1d592ac632c8836945313bc2798ebb145213bc4638eb9156228a627584ef1d2a358461a8a1b137a206c2778c4f2ce628a424c8cea945328a42778c2b04763ada615c1bf18562e32627cd61186a286c4de8d6509de13cc25689cd189e20c494e8d71035a52649668173197135c66288c1511ce545c71b4c4f9ae2313c11d8c509ae3526475c49cd9ac212644e64d698c8a1c8cae94d659ac228a427784f30ca220dc6b28b8f1d8635a4629821b19e935a627784f3035a4b340c984971d1d35969d788c30ca220dc19f868d1ac213ac27784ad10c2359474c8ec1103630d43258723143628544de8439088a20ec74696f118a135966b08861275e14dc19f8a2909d613bc2568d6509de35a462781ad259a064c67884951d1535a62778a291716086c6784d65a75e230c3bb85e50ca215d4905864b102e1c8c50d8a15137a35ac41d87d9290e1c0c2a680530b1601d49438d65188601e45bf4d6588861114a9d8c149ac313942778e9e99df0a246f14c3f987e2d5266ec0b926fe4dca669c7cd2a7e2022668c19f00264bda65ccebb1d6e3ad41928eb8989323142228e5c987f305410d8cb8957b2af460a80791bd530ae679821b18a12af603b807b18912ace4629324928b064c4a24aaf83260cb2514caaf09ca13ac2778a291d2212646714a29955e28a427284ef09e612b455e8c2b15663ada615cc2b09323a8a615c819088a23444b5864f034e12b442e92910942285450d871f0e4a1c8c2c78c2b2c3614dc71b825b187e0b1caa682411d0530fe6f595a71bd92af667a88c710364a4450d89bd156633c432784450fce397467495a719dd2ace47494831c6d2abe27784f31d762abc2778eb9156313bc11d88cb1d6d2abe27284ef1d3e13bc557823b1d712abea4f8861145213ac2778aaf09e613bc24284eb1d2e3b0475e95f1106e239c7c686430cb249e42b38eb0955f12b440b864f28e2286c4de858f155e239c74c81a7088a2da43e5961b0fce37bc38f825b2a9a3aca557d3471d2a22747564a2989de28a46254a8d838a0c92514ca8d187e06b427584f30cba559c5144a8d987e06b449284e509d613bc2798abd155e2ac45598ab7119630d450d89bd0cba4a7494b8a8c987f06b433193f903b130ee4628e5c98574ebc9a38eae945306b4966865d238606b432e81d9252e4b3427284ef145226240a083611c6d27362778cea844f089c38389cc97ff4dc412b4aa9853a4492553c65d03b128a6b2491c3185527261629315059d26ee14292308ee707cc0f89026874b07cc818432f835a5b5a18dc4c7103611bc61a41fb9cde0e943b981fb19ae08ec103949f0d1e40245bc831b065e19744e489bb11b614cc25c8e5f1452298639191a29377527c18d89c9065e197432186330476081c4dd8e5f26a238dc72a8e710e462de435c8445186d26ee40c8a291376298472d49bb903212bc4dd8dd6939308ec736432f847639b441b8e5f04761fac4e48207087e0cbc530c4bb1377192c5bc87e70e46))) (q (ReplayFast.packedGroup 6 0x8fa56dc71706d20a12355c2b52865039607286ab05b52b66190941895af15d439e4ad58bf623f2568c6390c5a0762566c04928c12b2e3f187df1ced2b2672287dd1c852b163a78792958716745004ac18aea157255fc9cf2d4e147a55dcafb1e792ac635d86bd0f2100a6011802902312a8e46788d51ecd175631a85d50d052a660d8842e9517084c6c64a899a062e741088d8e950f007c0128118950718ec2174a7fad0a377a3dbc79101ee1eda53ec6ef101d29ee85283e907ce0fac8534a6f8d1e4faa23ec47d2901299e0b4819894c7079c9744115ab8203b408a4a59a65208fa52bc0b9028a174c0358e7494a721bcad841f5806e07d2420c647108122a602088a894a3232c9294a4f83625b32304c6490c1123be37288ee9497233cb0a48b58dd622d218fc8df063d291e0a293aa937f0fc44df4a45918a48f2521c3632c1928fe5288156946b29ec0ab4a33860a515a513c0c92b251d7e064875e93b70e64a7349d5a95e57224d0c8cb1341264e4658fe68c3f191c30f498f802655124c3c64b2969181e46b86069263231451f491d91ae57b2488c4c11df122d602085549147228c45a85c8921f21c494a40d58e9602bc4c989dd131e49ec4ed890f05b61da424c80d491531bac9b4817c9123142c4e68512800f001c001898723ad0dae1b5940c8f2f27544eb927b24ba5114001823e852b440c14d90e685270a4c14a879705560aa47e5429585263f1488f82ad22550a4e44888a905260a547f848a991223f6414d915291230a4414c82971fbd0a8615088912c420a4414c90f4854322a4150829d054a448a454d0e721ca0aac875489185120a3c513483f9ff23fcc3cd8ff48da71af4b6d43e3a29643dc1f190be81eb309c10d8cca81a304a4055805f01a203d448889068d9f0d94a0846c99b6e36cc3ee8db48d831afc71f420d8f1a08322a5c19f005e06bc4ff41c1add20cf20abc54b02ae07041098ade8c0b006c36786d300521b2436084e1200e06841dc949109062024201860527c2247412a4605877255d4a3782f28bfb09049474157838229bc302854b0bfa055c54148398d1e1a8a302c54b0c0a20e441f8a4314dd20fe2a585fd148608445738e8b146520e62a585fd04261454b698e588c0b2b5436786c911221fac46d87930b5318c480641c18382152e2fe883110722bbc00d86cf005a1b245448a990a9629ac3028adb107e1a3c74a8ad7033216a47b889308b532a6441c854b148e29ac41f88e70b5120fe2a588390bfa2a2454c860515b629ac5238ad9107e4a1456b483f9072152c57785fd15122a643028adb14d6291c2508ac10c9e151ca4387d9107e151c41c854b28d2521c1fe8a99148e2a242fe80290046115c222845915a22b0c5588a92907f1dec9c1460594d6291c29985a9843a2b422a5ca8906522bbc2fe8a89153222a431981e70a9620c401480230b52181429984e526ce047441f8a3514ae28f410d8a82946b293c00d802d0052008c51a8acd29624a145644a358c9e006c01680290046111451a8a8714fa1dec3ee9382946b111440c934915e520fe2a3948715d22b1a302c5a90c0a2a6474145a98c0a2bbc2fe8a89153222a431f88310b52398c9d18523157e2b7c7318831003600b42728aed0332008c36482851062559441f8a45146a29745338a6304ba44ea522c8312aca20fc51a81f121b918162fe8a99148a2a240f3854b14b2292c28a883111d6151c00d86d3005a1b049d7819914a620243024a5394fe294a52cca89115218fc0f386cf0d9213fc95b879314b22a8a525c8d3119a2c12454ca89106a22a2522c457087e2912454ca8903ce152c54c85fd1062559c321865111521cac8f28a4b15c62b145708ae7095a3122454c5fd10622a24ab386510cb2190c0f3854b15322bbc99a91e5095a22a44698a8b1592291456684571cb92a2e2568515151610fc469801b005a00a40118e5d14a6087453e48a98d26295c57f8acb15764cdc5758b050bee069c3c185670c56286c4544a99951217f441881ad15aa2be432e8a9895f32a244c58ad590722b524d4c9a91436336257ac51f07fe1862576c1e726b21cac31984e50a8e1b3c0148a95158e2bd457c8aed0c312be61fe942b1f792bd62a386cf0052147c576d38728560bca574c54715da18641fe8ae909052bb69c38ae9869614e2563c547003600b40cb956d0c392a661949566952b1a446bb4a8b95ce3ab45434a4d944a148a518d267144b18fc41a49318f1e232c52645fd92622a240e08e5715bd152e2a585fd0d1e51ea511c4fd24c124c654a8a8b144620e4498821f14d524c65118931043e37aa511c839146224c4511821d14492a565458a9510722b54014802314820474b0c8aa2952b29bc519883915a224c410d8a4a95172bd45458a9515fa14cc56f4a958cb6359411d883915de1b3c364889f0f1e2b7c57c8ad5158e1394474877b118e398c8dd84d115692a2e57a823b15f2127c53c4a7185560a947d84a5b8e4e283a52cc4fd10de152c2fe95a10d0529060f39366926300a4011967f2d96047241ccc3515ea24c461a8a411072119c46888cb14b22a0c54a8a8694b3232c2338a59152a2bf252cc8cb11a2295c5828533289d20e6461865d2932269c41c88d11515290653c8aef1262296461a8a5b00361b3c01686c9093229c43c78a4115fe) (q (ReplayFast.packedGroup 6 0x334c8e941ef8cba4a1c0d692cd134e1a7c29b961300363054b4540f5983e2d8410d8cc4804713ac22f962b2d42239c00d80f5187e2d84275845f1ede3894b1588e7118606e410596a1065214cc54980230eee5ab40f78c2309d65a8410d8ccd14ba1df426590d5232206540e38747200507be0b9870328d21f6452381ef0436193c0e28ccd0efa4e0a0f7cc2917c21df426581ef20a5008e0118b67184712645f04b678436193c0e28ccd198e132c72e40238046086c666842b198d008e6118c2880375aa432e80230036055c9438b670d3d308e613842b184532f62f295a4997700949e2446f88de305e1ce839916c23b146ab49e3a75e067a237c9e30a6e0e3c1ce8399275e11bcb3089a7035a197433c92cd040a07646688c15808a01845b3c5ef014111be60a89e309e613ac272839d07322d9c2378c1b043632fa237c399073a278c27284eb09e630545b389cd095a11bc24a8be088df086c65e8ccd10361df4430846f11552d9eb528b5b16ce2d6418d8b0a982b0e646fa43278d8e0c9a4f1c39d0732429460a8cbb1a9e080c4f18c1699770e6460a839d19762d5a60ac53d073a0e6460a88e71d3e3b146ae84a119413b161088cc49d3f2c942508b64982b14f4852838f073a0e649b6820303ce0ca43958633036e305476282f914f63a7c346819a9d8b120c9ad8488982b0ca49b781e704064db423393ed1276298c241848705f238144428c3f182a03d42508ccd0efa1a7c2f78ec5221903d607a8b64982b30fcb4f8c15043643aa852c53d0732239c8524dff8d7e095a549ca93197e086cb548c1a9977084465d4df19a9e305c1078cba9bcf19cca9e4d5f9abe083c6144de59bfe37946f384c71be137fe6ff84cb098638226ffcdff09a23852875cb5909a22d9a873cfd5183319e44d34b3f98322cfc5fe4c1998322cfc5854c19842a439a60acc15183213446144b3f967e08541078b24967f2cfc10d8ca0a1cf08445f04d61862e0c342a186f50eaa35821c9c39329a943961dc82750851437e46f843705d10a7e14f82a3055243d214fd153053e440a868c69f0d46196c47550a59bea429466584951c25429624b84a1197d3346b1e8cd0a11f19ecb1c91df0182055283dc65d250d091e009839f048e272246cc86311b22262818c1ad03a540464e68fd48f7b22fc4d987bc9fcf27642174fdd8e4617b43e04fbd8dc6154444ac8950ed10f6e1ed849b091e34721edcd0309223b521ebc3d707b644723afc19b14ce100a178c2f30ebe0bc40f586829f6318fc318815303b13e3665e84551a1d3e2e60e923308a610ec6344f838c6e45ea788c4e50a793be6a438fdd0e05298e27f8a629daf0feca7845518dc600ec2a84e058186047260ece05183a48cc6124e059c0a38042228e189c0b10f49198e049d8b174c2fa42d98e9a0ccc16c4ec18fda1f5a75ec14326e5195632a86409d771bcc15f873c93a7190403489d29d6f201c2904eaf8be253aa756c35d02a93a7e9c4819a9d2b21ac43684df26f10c461888ae29c7f38fc6014e91a87a4642745ca7b2a9229fa741c01324c539de1078211162138fe10d8b44990305fc0bb8c809a03005491a4affa826086c1088c06886f340421b849915fd346ea6d954295ff10dc6808aff10de346c2508ece9a37346c4378d010cee14cc7328d89041e315a68dc4370942340668d88e30cee269c6808be7086e21bc24b8bea9a372bfc67d8e3f086d3406b85843715fe21ac431886f1a3633e467d8d0311c614cc6538e83105613b473b84592a0e32ec1358ce109924ebc4068d010fba46f273bcaff1a3633ec471843710c658a473b8d029d07346c57f8cfb11c6340c21b886319ee1114b148e779a021f7440688d12355395e8c6918f0f32464268dc1bf10c621bc72b819b101a39dc68e8db31a3539de24b84369caf58a421b8aff1c7f21bc24b8d149a4f05ec6934db388a205ec3f090d0950318cc6d9899890a703c46794437886e218c4298aff2c0634aa457ccb5042a2cea429c863086e2a045fc886f1a3e2bfc6958e3f0cee22bc27684f109e634446798cb52e16351c429821501e61a8c59d85f11a852a0633b89a710c610dc57f88e31a5510de34084371cae2a0471f8aff10c621bc7414e57886e19dc4d3843710c62bfc73b8e570cee237c7a281c104222f0a73bc8630cee36dc732c8e3134d373637886ef0a3d10de7488e6511c6533c7458e771c7e218c33b96052c52066c4068dcd08a210dc7884dcd82ee083c6e690d09d233a2c73b8aff10c6083c6db4e8b9c7e2bfc431886f0a663a0e24a8f189cef38fc431886f092a31e2732c67710c622b473289a7192d399657f886310de399478c85331ceb083c6d54e65892a38fa72cc21b041e2d4271fcaff10c63b8471f85331b2138fe4318d051c7e218c57f8ee11caf238cb384e4f802e028271fc20f18bd2bfe57f8e3f10c621bc721ced70922341271fc86f15fe2be26f5c4b1096e3b126efc81f0cb649fc6d9c6ef10b135961098dc488f3194423c4c49a526147a57fc49d15fd30d646f93ae960b084c6d54b01843a304257fc86f10c62bf624795a295f3127c2498cf881a302541ca82ce806f00dc0fe81ef01a12bbea03945f1cb52bb643b81fa95d717fc2fd942895d318dc316885695cf5164445840895c70b1c1508ddc95b7106c56d4ae18dd2) (ReplayFast.packedGroup 6 0x119443a8e41270a0a047e18df08b231ddc2f896290d1a569c77c86bb0d7a194436186bf0a3e1c0c029898701a228d4831833f2786028c2c89223003a007c41785bd0e8e4e242fd967d2a9645024c3c0d10d1a58a451a87770be20cfc32895a70bf60e7caaf8987134a3a3c77587031df2014c0c686bb0d7a1afc6e682cf26ea3c1cb3e92f52ba251fc7384f07873e0b1c1d08e1d262207949ac4eeb934a201ca9a95289d1f569c328868d130e269419f839f2abe0344b148a350eee17c483185fb28d2521c0ca87f72a52053c0a48d611cde39c474793111482335c72ac4991ca93a3e70e95c3058d39c63a397149a37109421389d8934b273c57a49879a36569c328839f067e418c88687770be217ec4d282c7130e27642138538930f346cad3833f20c61a348868651073e261ca9c80d1036a065a68dd5a70ca21a341cf833f20c644344c3953901a258a43bb85f10bf626941638d1b1c3a05940cb4e1d93b204ac4174d1b8ca21a344c395390bf61afc3668ef919234aec60a49a58eee569c328868d073e0cfc831910d130e54e406885f10bf6273c8758d1a81a3418c19f86512b4e4b4c88680d12b4e0cfc8319629275e230c3bb85f10c4e4b4c3288ef30d2a17947778ef12b523b94775881710ba26a43bd85672c010966334927681a30e7ca579297012a03440d782cf059a582468d40d1872e569c19f90630d1a443485d9629146a194494b8095035603444c392c92196273c06c8258930f4e9493a4627930e1ddc2f885e5275e230cad389a5220e189c6488e1d089e205cad48e210ef61ef270ed5a70d1a0f4c6488627220e0cfc831910d214a56a48ce4c918c4e441c4c387df2b4e0cfc831868d07a6443485287770be258a41cf8f0f0c4e261c4d291070fbe1ddc2f885e5275e230c32895a708a210e470e8723192252bc7834e1d902e1ef43bd8c91295e3c22313c9a5220e205c4c387df10ba569c19f906307a644343bb85f1275e230c3288e1d1ea2189c21c8f071d1e3c22313d5a70ca24ebc46187770be20cfc83183d3221a26944c3885d220e1f7c70e8f51073e58a473887230f321ebc78382072706189c98e8f1d2c3212148ab4f51873e52bc648864f08a24e043cf879922a5324640b8c9119123a3e32587231d1d387640b87df2b5239c42278e211c3a192c747d25b135139c63ef885d0c4a27ec2088a51094234da4d2c9870d1a569c19f906307a642943bb85f10bca4ebc46196290ca244743ef8e8f1ce23d5c7a890ed157e38a4acf8d3f140612644d28f2b14b64e1486a8c98a1db261c1e996290ca252bc8768f2b093234fa787d1a72a0a543495f878e9d1f261c88e87df2b4e0cfc831868d07a6443485296290ca217ec7478abf1e1e0e747384f0fa2463c3c8d35123889e10e47044f0f87a64afcaa09653054238a2747d11d2b4e0cfc831868d07a6443485d9629146a1ddc2f893af118619442fd839f1d1e326494b8095219606bc16782cd139e346ca4386c70f9e448a747c64f08a23d5c7878f510d2620640d387230ace3a3a891d4bd0509447619f96291ec1443634686512582373477c436d90ba206c0d484d30752286450d836d0b1e220cafa936aa20f0cfc4c384a11a75440e93b866924f1261e831833f130e3d7a52dc64d00fa296a4c3c7770be217949d788c32c52418c34686512b4e3d8c7a78f55102e26a44de8845130e114421c8e27192e52bc78650fb9ba6083c64f4ec3a1f63d943bf8ec2a1f71df4a1f50f7944e1a0a876c39f067e418c876868d2b4e42943bb85f10bf60c3c513847d0a7143b63bb85f10d1a1944ad385fb139e4e9468d946921d7521c36687cf18294356ad3833f0e7e1ddc32885fb073a0c5c0a792ad2a7a3f0a55fd3a5157e53c42bc50cba52e4a6c0d581910a9542ee36195731df1429632893932ba23be2818c4e50a7118d632e90308bab01b431a86830baa4582770d2dd1169390e57c8ee095970c346ee4ac995962b2257ec49d15f92be657c8e429a4f3f0c6ee4c819902349c5f64ee19d9e3b8424c8cfa9f7f19e424543ef8f9a20ba1ebc3d722fa43fc1f7918887cb0f541f490ca87af0f5c88483e523552aa6169848a852321a4245428985224294a248aa922b60a248984aa985162aa2148d10921f20aa41488fbf289243b285cd0a5221243e41548fbea14b42947fc829d1fc5429615192e0a0a71a4443287f3112d2f5e00c802b03322f5a808d053202242ea829d52b20230fa41ea90b89d3f17ecb5e4e89839e5464a424c75a11e1a0a0bbc17f02ee31d272ed29f2419310622093d683db3a246708179188105be0b781ec9bcb1d3c8ff4c5782f2315a669c8230861331e26a8ce4987f00549db478b8cc61e2a611c8cb1a0d305e35d9224982b3404b0b933e94bb1c44a198a5c949f13b45274b6798a236141078cf28b5316a43f44a9383aa06aca5643b580f2355215cc3b50362401c1dc82b894bb06c47d192050e7d22ae16883429067064c0e8446f825650ca0f7cab1254203d62428ab12501008e60b853308de0e3c1ce839906f2008c07a81ad2936526432e8945259a379494381ef0ce619e47ea9011040a4ea429b80612cc250d42f296ad260a169c2ca8e050c8238a440a877d1066389412f83ff062a1d8c52e8a1d115622fc4308e1294bb266c3df88c71c4d20ce41888cb1066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb410f8989179d17a60de859111c62a0a2c8c1a11b86189c7ad8d390b223c2c1948aca8b233d742f48c930342370c2c884c709a23c9475a8e632e0116462f48c93034e06f42c88f3711d23d6422286271eb63d742508eed0c9e205c42e88c3114a285450d871f0e4a163c71184191cd6096c01194e08bd3189c7ad85911e6e06842f48dc28b2334e4313849f1eb5071e4378874837b16446498a830b22324c0d08dc30c4e3d6c2998f5d118e06f4b6086a50d463d6431986590cf21cac7a684651e4a1c8c4b08f0a837b06846e185911926071c75a89cd0b8a04140de41c78c4e3d6c0d08dc30a663d7446385911926071c52085c51e4a13ac92b8f0b1436163caf78e6b0cd7008c2a141c78342370c3138f5b0a663d74463877d06325ab42c88c932352071c80d8149037916460d08dc30c4e3d6c69c85910bd3526c56545918342370c4d38679035a081407496610bca19743138f5b15e62bc479b88d50b22527c9a39647020a052c7a98f4d03a63ad42b3877f2e0e0e0448191630b023f8a2c8c5911e6d06f655f8bce834306843fb8bce8343209c79b81a11eba238c50b41a19a722a747ac866b104e3cdc4c38c930cba189c7ad85e91e1652bcaef8e231e9a1284ad48eed037a3d4c2f8869f03422b2e24c8f248bd3077442e8f5915e62bc40d483a909a6286c50f89bd047a07fc73580e90b5e3d34325929d2572388c7769297012a17a47bf81af297d2a764138f3711d2285ea418e6a8cd7261c64988271e6e189c7ad866b1eb21fdc5e79105118e3d723fbc2111a7119ae31388d11eb5189e3fb8dc3104e3cdc47386271926069450b8f5d0d2a1a3c5658bcf26aa3dbcb268f530fd23d647a6877b0bce159c3218817119626a431582598cd609623fbc7f7153a189c6498457088a3cdc5bb8f0a953b285c7ae88cb102e1a3c5658a9d179d2b2e3138c93157f086c69c4627a9323cdc2c88a171eba526479b86271e16209c6e1861711ca3d6421f88c310361a3c54ed49f20123d4c7a693951351285e5b88c93142e2a0e79b821d1a71285e5b88c930a66370c4c3c20f1a7121d60f384ff24ce3e0c8fb462790ea324c31387f784763d62313c627179e2334347864f08ae085c6e196cf20120ca475a8f4d1e4a1c8c35c46278c4e08646e146278c4e1fda43ac8750c4f2bc457987471e6e19740d896a9187212b42828eb51eba189c7ad868f04761a7c7ac85e524b20e044dc8f4d0e4a5a5c71147478cba4ab43a380452929171e3bd85c7153921d66e18827842634e23fbc221192519a604a92868b2316445e74627893e34e22c8c21f1a710e9634796c2837b23442f385670d26205c42e877b135249dc6b5866914b64ac464940d1ab4e1944346898701a2269455f40d1867e261c06886272c5228d43bb93af037a0e5c29b814b02a605441ce8591074a08bc9069714874b569c19f9629130e06f41cb877702a605441ce85f107491dd61478fc48b231ddc2f895a70b220e96242873f1bba399c71b896d279a1df41d28d3e8b23004c32885fb2a7a0a040958e410842065420041bdab4e0cfc346898720c619440de8a1726f61644177c31705de0c322c8c73f1bba399c14f8fdf1fe20a747dd42efaba254520ded5a7067e261c39f9063037a1b0c11782310da21dbc1878ae2837b569ca9c8591067e261c39f80d12c52418c3bb82ef037a053c9e180a300ca019c91183ef2a220c5c57141bd85de569ca9c8591067e1a344c3873f01a2189c3bb85f12c52418c32885fb104e1fdc4038a830a7206f47e188750eea4fac3b7854f0eaa358405d963904020dcc56548758bf6569c328833f2c521ddc2f880d1130e54e4177859120c6189c41387f70a7206f439f887515c506f6a9e8e1d09de01bc0de4875ab4e54e42c8833f20c658a43bb85f10c4e03444c382ef104e14e454187f70e7e19442fd830f10ea54f47e18aca90eb1ddc2f88a272c52418c34685fb05c613bc43a8c749597261c3bb85f12c5212147014a83ab4e03444c3859105de2a0ca9c963f067e1cfcb1486510bf6594429c953d09ca3f0c5658d5f19992b2e3bb85f12c5212146fa4a83867e1cfc32885fb0a72138ca9e8d269423289c23e48278e7e19442fd950d257e55043c78ef32ca63f0c6fd8c1f1bed0bbead395390b22034434687770be2418c19f85fb182a0bbca868c9085df58a451a8c1505de569ca9c8591067e261c39f87770be219442fd818d07fa14e468d8ae31ac2051406c94bf03762a0c03942efab4e54e42c8833f130e1cfc06890630eee19442fd814f014600740328a11104e202c1fe84290542358456584e909c20bba60ac7770be258a434686bd0b22201c35f95a72a72034483185fb182a21d46f8c4e10a7116463469629146a1ddc2f890630ca2569c2fd87030a3e3be402986bd0d8616446f88e212cfa552c714908f0d0616f48ef94269c5313ac6f04e218ca216443bb85f12c52569c77c86bb0d7a1e3c35f833f130e1cfc2fd882f2ca63f0c4c396291c0738a46fac987067e3894ad3873f01a21ddc2f895a71c42307e3bd95a9183e380c222919e9be3164432895a71df21afc35d833f130e1cfc31396290bf637c44179653052637d26f8c5910ca21a34ad38ef92ba21afc35e86bb0a3e1c0c029833f130e1cfc06886270eee17c4b1490630bf6065cb0b8c15003e) (ReplayFast.packedGroup 6 0x42ec4ff4d659936124c63b4bcf8a2a4ebc55188eb04261a342fd896f1b8928e6551821f1ea2084c5a793af0a2a23ac4c5848f176d25be0f3966c87b72a8c18883db12de087c1098bce946f373439c496f8d1a0f6c55184d703721404b67821f1ea252949b694d1146e28e494f47838316536226bcaa31ac90f6e18881a10d1a1944350869f04260f6c55185151d2a06e4475882b09ae49b4282922303ca082c3c1896e9d2b2a8c6e247838a0a06e4804926d24d2082a1edc31103422a8c7a98aa31aca186c551832907b517263c185c89c5320b4af447879d2a1e1a551c213043a3e0c8758aa304761ffc7144aa3843e087455187ff0476127c24d8b9e955f4b542fa4aa38d1a06b4b0287770cb6145422d8aa3155e184c8f64aaf9cc608ec55750eb862206827c1c23b1f0543961cd95e4891b13d4b50890f09ea531c872827705a61232720c8e5275d026604c8e329baf237c40f865b27ce29ba246c3b9298e13d4117848c8fff198c3ff81931bae074471c8e40a037120c9ae84888a07140cac296a109bd3c3e472901a9c83168c42b4aaf9c822abc78750d98bf657442a7501b8ff21a4429a4827835a116c0f3886921b2590c34188270b79164e2c9802e954752dca3b89fe8b27062ca5d43439d723c3412e8e2686230d0c2c98311043a233c4618c9d0c2e2a8a7a8c21d1ea13ac610e8eb08687126c1888eef06860c442488f269eb33c2434f43438426087c10e901b0622447464a91231b8a43ac347865d0d3e1794434822503ce59fc0d6910701d22e2c7ac8bad0efa3f5c50e895b13360d0c3df82d10ec6122ca2e91f2a2475b2c6e2511da23a084c18885930a2a23ac6e289a70cee087c188910717a143ae256820321d5447610e83111929441ea51967f03ce03fca2d891aa20b03fc48d50ed82ae4dda48dc1ad08b6527c0ab891b005e063c31a50eb897e13046c150e3843e2d4286fc18f0496100274dc875086112be2578eff09623a6a257c4b7095e3a8a188c23b06213d363018f4ca1b3041cb3f50d59ef254f488f4f819f0254f49eb50cb90ea10ba852d5b30096009406f4fe7808a27227d1c35b05893e7e0d7807f03b13ad610f8eb48623127c188821f17a52c161098b5093e70e34a9848758c8204acb33478f84820b7cb6a445d843e2c82188c5930c063e8c852849f062211741098dc686230c442488b04862314541888f0e8d97491c5074311835a527c51a86632d764a1c365822f0da20c443c791ed040a3e7c33c815321a11176a4f81ad0cc6208c43a845d2cf227cc30081691fcd42967d1821d1c81406e2c98afa8db7215436d88589f47164c1098fa30652127c6e34fa39f12084c24f8fa32036371a847c5f30e6e30aa80dca350a2a47b4197943b0622126c7784fa3893e084c7318dc686230cbc33196bb13e64a1c36186cb045a08c4368814729661dbc39e83109f1308747c1c49f192d12ee25f84bb18853d7613982c69eaf436487187a92189164e7ab8b711eae164c109849f1eba262c6e749d58cba27527aec491093e3cba7adc49f03f5075e0c781d69eb30e041c48b8a9eaf164c7a9c21d19291fde2f387f69ea3087c58e425585e6005412a4f4d82fe07b27a5c82b0a0a51ca79bc507041a4db40ab8e5c841b141c10681170c7e082a747d00d0ed62092733c50706e9288e02190fd01bd204e00f81ab25a1164e733823b0b26204c7874593843e204c301859291731b1c74745939bbe08ec511881f11be10dc45c85930cc649fc42c881121be1b343c996e51e49377e46f8dde89bf1e340ab84de9027164c10f851510263c961098b4c9027207c46f866310b2377c93f9661134e0c7c9a385f10cee19e445c82e910261cf47d181d103b20ff41ff93ef058a0e54284921b0915164e46f8663103e06b4b409661134e19cc320859324a1149629292989e3b497c4774f0f8a2a126c7214f0b8cf60812784c67904093c1e6088211163d3ac610f8eb09ddb0874775c21f16353ad6248849f17713ac61098b089ccf399cb5f821d092231c2747c6cd0f2539c6121808d139139ae39387c094b7179c52d4e67843a084c6054e418922127c63c4e298936127c6c84e2391be1e34757867d2531388696a8113005d380e32e850508be135c9369613201219ec93494748b9303c42e44dcb84824a6c04a92f12b8e06247014bcf979e5b3c6e54e1d8d1e1a7a303c5eb0ef6181a701d4bf259137de07f80729beb13fc9b7496f8ba625ba6e1c5e724b1358634788db0d45170e3498819088a1c8c2f387e70ace27ec75884470b85285e2b38a169abf1c94af54ae795ce0c3a2f4c5e923e534e612093231a4f4e9c1874d1b88862852246d20f091a1b5a649c08b2b89275612089d499230df48b74c758cf252a261cc5f12d39307e00996c48a83238c2a04c158bde1a922a0c4e70a812bce36586d10f252bc640f93e728d52b8e0258a6695974c344d98a44857359ec27082b8957f13ac29c4a9da88226a2541c5e72bcd1d1e27596a10e8d228e3bd88a2942f0e0cae649878bda5492481c72508b21ae2452c8e90a8521d6a5b94772d75209e368802e9027025c7c4428985120a823fbc0f310251cae37986fd10ad189e0528ff88bd33d2c1874591903e23020dec11702ad06860de81a11b86189c7ad8af315e216444718f371a7217a4649865d093a)) (q (ReplayFast.packedGroup 6 0xc4424f868f0a02197434f85e5032a06843448647102e23341c2872513ee07c43b1924112cd14062f08b91043b227c24f868f032a0c4410e865d0d3e06843098501201228d440384910b09201ea4f86470bee179432e8817119a1a54391880710c2525c25a8a1b142a4ac422a8567250e592404a8a96900f1974466880708aa4a1cb2480951521201ea4f88170fce26f44d48f228a03184c10f8491176906f628096a10379184e24f821d0d1e197434f967f0c260874b658329093e1974188821f1326244c0ca849f0d1e08740d696cb043e0c4432e81a1040612b4323869f0bca201ca54969716c2357c1c2872513422e22403c1e7093e21a40ca849b0d1e08740d6967f2d96087c188865d040612b44c9880728b61a7c2f28b851abe246c5af4807972e52a440349938d1e1a7c2f29259170d246e24f868f1aee197496b869e9227115421f928716b2026c5d3480799a2244a10ec21d043e201c24f868f1636402464448078622205c4668eed293e087448d88072d9e26943f3843f0a62264c63349a593f626f420889a9292e31ca403c3111dda087448d949f0922201a4c9c5e7088d246ea4f8817119a398c19484bb12361f9c21f85311886319c2f3860c9237205c4fd89bd082226a45258c4c900f31cc6e18c44888f1c8c22345e1893e17845b88afa8bc32e44248849f15f615dc10e8c70837b584c0de96a8893f084c24f8dc7043e178424f891b1f121454551889f100e2f4a48dc49b093e3e2432e891b1326361455c8e8d156a26224c9cf891236127c2f0889f06222a8c28a88eb2cc24d1c4c985e524b236fa4c9c65d0936527c0ab8ef115ee262248dc49f12363e2424f90e30bc212fc551889f0a2a23ac32e849b062259842f2821f173e28f451d86691abe2d9248dc21f171920be0c4891a8bc3178424f84911e5117861098f89093e1784b658dc68bc3126c24f8f890bc20ca46e982351b2117867c4849f043e126c28a85e11316371a2f0cbdd1ba62c0c77b85e123d9201e74c88eb18311786a5191048bab17ac3918a1689ef3c244d343db8d1205fcb4d41958426087c24d85e1032a186c34683db20122e621edcb95062206542f0861b07b6126c10f8ed3292e286c4de8817119a1a3428a8d8d035a1ddca6885e52a72062c27b949f145a28bc5cb8e2124b21f9cb098b7d0a02175227bc1950622178430d8b95093636343bb85e507b63b4c27b88072d9e3b9492c8e84900f0c44a4b8a1b137a205c4668ec92b1e3b922decd992bc635522c2cad32c9113de2fa877687b7084c27b868d2012087c1ed8b4c8ae71c942c244f7832a0f6c2f0861b1516084c18884f70896087c1ed87770ae656045a645738bca36ec46b86510ae516161c28992888f1dec3e089e1088e104466c44f789ee178480e8afa89ef084c1ed821f0d1a13dc8048f2489ef0c440ca83db0bc2186c4038b9509ee36ec32895810eee179446b85738d1a21144d48dc089ef0f6c10f8f2487b7178443481950ca21a342fd8aa3152a06b40f38329040659fc4c594d10d061ddc27b80c507b616f222ec38114961df4acc43db8bf61b1436886cd105e190403685732bb1065610e82131816087c346819520122c6a0cac68d0ca2178422e88050a3e24a40ca877706222e5410f90130bca2bf446b854d134a2c64a4f8c890c961c8c701925908aa10fc6389497143635ac2c2858b0ace01d46338c4d07b6308258cc5e511ae2c542fa8b1910c212d4325872324b22854587843f2c8a2c4a57ec5e108ba201434691f30ca2147c494819515fa4b6222ec21d0d1a117457ed0091dd5117610e845d15fa1174188844b1d62316c18888cd0ca21a341098777181217942f888451352303262dc5e10ca21fac22e82131825117662d85e10ca20c44225845d0fd2230c5ca8c891c071ddc2f2949f0ca21a344229259143626a4a4b8c731cc631325cac5e10ca21fac57d445d8bc219443f5831108961944346845d119a087c3bb8b190bca17d4422925914362c3ca4b81171cc22c5257ec213180517562ea8b948ba3380c2e84af995fa2be274ac5151f1530ee3238c3a8b53236c2d44df9903a3b02575c6ef15d52a0631f8a809b0f0feca7c46098d1218226bac04f20252a8e4188aa29ad30d640a589268cd319a496b4d658cc25a8a62ec8cb2d1d2f3e4688d68960b11146fc496f845e5c122f0d3af11860c4428a85e1160a0cf46e385e112de145418893af11862c1419e84991b4d17863468651062220c47c48d75035a534458295a708b617840c9818b2176152a582c96f1d692c0621f845718c925be34683110a2a127c4b78b01160a07046e34b05843e2c12580c49f12de4ebc46183110a2a2f3c19e8b00979f087c5a8820f163d2e4610e8c0a92df4ebc34685fb062220c428a896f11d528e63468651062e0c3c05e85588b6315242d849ffa3be1562403c43f0896361a2eac43f08962e421edc26b072a0b22188c31103420f6c3bb82130d1a19445518dc50baa06b4176819303a6201ca9a94688bab2a8c7a944d7835a25121edcaa31dde2a8c10e89ff07b6135c2ea84951e4d209e63b849518b9175632887eb0eee1a342fd88691aee079c3418c9504065b2c0d6967f29a2031427b85bd0d8a1b3441786410baa15cc7b9882693ff2a8c7778aa3179e135c10e8d65035a35d451c95a708b6) (q (ReplayFast.packedGroup 6 0x24469138910a2772d4c4638b50a24b23544638d2c9ba3231c6e840678e4e3eaa031c09f00c6019c91151238b3a1dda54ec7230bce2a7288ec20f18f9441e0ca8219195d441675b81a0a20708445ae4f099e123ce2774c1951dd143ae72f8f03832a335a5decf1515bf065468b4a7995be065453c4a7595ba065453a449f893e32ba5d9cbb3032a2cba599cbbd032a2cca766cecd1e053e266838f8917f5438e73a8c789d6f197434681931d6e2ad285dcb3d2083085465b503f8422374a811c21117613c0e62f843918d53b2eac48eca932b06fc4ca84411e05296e1a98ac493471c9c4d18a5a97232ce45c88cb29fb708446094f919a0a351c21c8d109f1f3e3c7c8821b1f2b08546594f919672083c5a74f8f95ee2fda7a6cbd9157308446e747d38efe170a09ccab9190504c60988f910fa504c609e813102723e3a65cc4cd099635fa50bca171971386e7a68139027a3e52705cd531c36382a7a6d041026e3f6a782cf8b06aa3d347824f8b9f1604e409e8f929e9b04dc09790229e0b3e4c0948fa092232444a0e8f04922324447a64f8b9fb204dc81f4f89833636ca7c1cd051b662fe2555c64b15553d6e34995ae9ea7086c6374e5da6da39727a8ca450ef214027a6d4051b2d3c960bc81a09e4706546864f09832a34ea74fc1951d3e2ce2776c19504422fc2775c65d25592cde0ca8b37043232c2764c1951d913ba67748cb6972b2e546574ee984322cf26e5cdcb13a93b960ca8b349da7065469e4ec9842e32ba760c9e50f853ad65fc822116753ac64ca8c1c9d333a646944db79a5608446db4e9f843232ca096c12d1f413a6610d8c829d1f3a3c03b807b19193a3e5e3807d1639336e0ca81fb19b65a646514963adde258a01fd1e7007d1b760c686dc9d1b0504b2541ed83da3d340bd8be49d0f36844638da28faf36f43eb91e69d0b1df45d34e71803a4c4a1e4c0170791380e1078c269b871bd48c54dbb8eda3a3a6d3c6f30a2f145ca2947cd8f9a536a1afc71706be03da28bc711285e01c428b4d9d8e16174c90d4b83970606545944a0b80c6282a6ccc04729e135de949880511f9356640f929906ae22ea640cc8118b1145e037851696ab1bcc9544abd87a6596a3acc70b090a1e44558875924424aa2513cabd16aa2c3a099c12f0266000232ac5fb0ca923ee02f88fb13bd1aa63ad870b0de61aa43c9478d99961e3467948c99a7634fc4628d3c8fdf1fbc46988c91a911fbe6a388cd1a951e3612e8d108d531e340ab823106c61aa2051c01d002a028a0cec7ef033909465138a1104a13496385871310b121463638850952f2a5c16740d7837610ba069c0d30006035a08dc11b1a4a47726aac0a1014a198ca8d4d2580d2046a132d27b04c933662ba85f48ee315d42af4119824a0462178c74f05fa0d34a7482f110d221bc55887708d6b1d2c35a425585f20d343ad825499870d343ad8c72991300e442d4c7385f64c020a4c0610291319e0a88309007d316e2cd89ce989b1abc49b817c829305240504be1964a2f8403c8cc29887174c95545c5820a141c2e24893912634b2610c0f11a492e5e5cb8c19983212c425f8d209833339425a8cf4982b30546738389165130561c183811661302632c8c1497832e9c3bd877d19d913de0d684f6970b0cf45fb43b5876a302403d8bfc96ab2e1403e8b54876b01dc1da4b4b969650dc07680f317812d2e5a58db101e235fa606ccc91876332a5f7cbef166e03cc5944bef81da03bc6764bcd970e03cc5e64bb597de2fda5d3ccf50efe35125d2c7552682094612882f6972f339c68a84cb1a592e56691821916692e4610a8bf696bf2d7c79e84b31e5525de4bb8cad164608845ef497792ee2cc410b8b0696bf13042668f1496b32f943be8bfa96332cec65a821517f12c0e5f88caf042a2cd23aed3410eb92bf664a8afb841e371257bcb1d15a708446074ab9867a301a517c195145e365a55ad4690ca21a34b204aa3832e585ca904a9780864a0a54ac21117a503160628e9e9523206c7eb84132ce927fe2fd89fe885b06c432e961909c210b2545d29b1be528f626a8d5e94773c0c19e8ba4945f08445d24a2d8c9e1c9435c4a178efa1dec75349f784362efa4f3ca1b0b1e279a4d4c0131ce126963b7947e93431df43bd8e869327132c4c3491b892a2ee2489c5e70c99201e0b293888c9b193440d877b0ace440a309d3e3271517861be96268b7b0e3c95e4259902e1dec2de856704b116f640b86950e4626a42b392b08b0b1c8c30f4531832a3ce2280c4ef268a045c9cb449f832a36ba24dc9871dd10f6e21c83da8923206421f8842888f1f643ee82ed03410eee40b930f11ee2da21cac157020e28fa188c1890776478210fc72900f60ac2109c5ed108906561098194843b1a240d041958bc208740ca84911b4d0656280865d0bc2087418888cd093e1a3c34f85e5043e40242f8819508aa10fc29885bd088e3564af18d9c832b178444f821f146a140424d849f0d1e08746c694a310d219743098195012a0e54ae3963703b21cec9644195893e1a3c280865d0d3e087c2f885e120120c4410e8aa3032a06843238817119a1d0442189bd0b0a35644d48d548c27127c34785010cba1a7c10f90090622126c2f0821d1b1a17946c084bf070218346af8d5513aa3d6a10fc5e1043a087c5a645858bc2) (ReplayFast.packedGroup 6 0xeec7504c579dfe4a1477e4bff82f24cec73a417782ee315a1e4c3c917fd4bee24c84951bf9470e46591c29e3f2cbc93a8b071672470c59640679daa3c7c0bf8066a5af4b5c40b872927664cac9ab4729850e1ca296bd2d71775303e10d8c0ea5ef2d3c73bc20f163938fe73b8e3ea5eb49ac93a904191964102978c8c716414ba610d8c78a5c72f745d78bd9163e2ee49a691c2a5c312645c952dd84960054328868d12754b5e10d8c7a9b5308446d44b9389422e4a96ac20f1b5915ee2bd89af1d45187658a8ba317762edc30e8b80a5a31c9458252c9842230125a4cb49041e2c52963c2111b214b0e5dc82111b554af64638bfaa57733d412e8d12a57334744688d1ea56f30ec3c652b19a3a2fac68f8d2119ca18746845297870e2cb27a8c4cd098e32a262ecd1d17d62cbc68f8d211a124a5c32783870e4a2da462e89fb1a3210447a8529fa4f2132c671529d9a3a347c61d8d20a52f2fac597821519554a5624b8d06a51f0e1c59e46259a3a34846848cf90e4a45843ef862513f61044522890514a21de465585011a314a0e68e8beb1a42339467c864f22c21df43ef93808637352c6888d0506362fe267bcd111a12125c67b5279a4f2130c2688d20a4f333942638cf4a15707c485551bb84ba46ea53ec6c114f932466488ceaa4ef17742ef856f01ed49d659e88cb1671332666488cb1999309661288cb185149b64658b20a4d7232c5fd526986fa0e1c5944c6198c212845fd5263841e364a930c8cb1fad21066a48cf5196e344c31488f913f621024f3c8c713cd300e1088c0309423042588cb1109422c7a420d3530e4a210292fcb191627085465b8ca91626329272cc20f1cb22d4c5a18b471627231c2094b0996422c7c58988c71611496e60f9252a4b334146818c3b1a0d3036108934c8b2b3034666427f81221654ab48d26801709fc13e800b0e324eec03792229847308c68150f7a95243da5abcb2516ca12845ab460b8c92182a890c27f04fa1b1c00f83cc96132c3c4f38b08a1772dfc26a8b46882757bc26884132521279e0d489e7120933a626a84d319c51876af784d10b1e286c90543a98752206c50d89bd0b1e25ec678929d19d1186632b86190c393b9e1be838716fd3afe267825d224137fe85d8bfa9bf7232c6094dd19ba223444658dd2947f232c636493b8ab20bba30cd2932d4e53c430c801727da24ea30ec65725265b8430e893b032237fc7d44029805228fa527c1b1105621d45274d73ad1a43622a3cdf31bf61c9c773440585f23f32176d4a30326195c1768d730812101433b854704963afca55858929e5494e186831705ce1dba75fc3f9139e1872715cebf0c5238aa394c7292b394946143844304ba20a48984e4f803e393a923cda11b9e2da46ae437b90322f3a10fc44306f6097410f5241a482373a922c18f03a2011c0228408a48336441ed8da0a47b5a9c6cc81d0a46b1c9422191a299231c946485233892a36428ebd1d71fad265e42489969a4f349c18b5221a4423cba913c4ef1cb9489624c8baea443128476a51bf84ba46fa90fcbb717760c945dc521d9df63bf41928efe9acb1cfc36093ad1ac94836a6695b8a3ff14dc89851699abe2ec2832c79922d1246e48d8b9f09322e4a48dc4a11235418635e947e9e1750ec785953ca09f5a9c949805127693e6e7cd904f055e418236ac2330d8608b436a8809080540f63638c17277d38868f0802f1c42030c05c848503e6419481e83332071479622680771f4d40d60ca8c6f0932321247ac19511ea3cea7a2d3bb13913cfe0f883249c0f07cc81a4c4188b211147034b6396c62eb46208b8a9e273c4c2208e2c93a30e0c4e84be1824a2f82765cf3f1e8907b630181ec9b4f0adc6d3445d897e11726ced53515852656229899498ab3154765436586ca36723f7c1950fdd30660ca8c188f2f1b943cb419d903a06726fcc8651bf1152e2a5819695270b7454948138c02204a744c0451d11297652e94528f7b231c3de49f1904227c201bc33b006d11e634684788877065421d51e1822e055c94f51dd84961024025830c90e721cc97143bb89a20eea8ebc9790bc13deea1d827d036e25324e8c0f113a11ace0d696910d653de60d696309eeb3dec7ba82a51ef1091e65b81951b710236046824685130a24a2390b8997312d465c51cf9a3a0ca4659499188b226428e1c72512c10ac6393807d056146fe89490e905463f1a8dec7f1248946ee221929d0e5201ec501894b056146a63ee91589d6709bc1644def9bde4a74759519d8bee1a1c4ce51919032111498f511fa816514c88f43db90320f6a8c7c91b173d44f689e8bd0a317086c62c4f399b5e3ce419e88d11e7536ce0df86031b653e3635d92fa887f235c2e1443b9f1a10ec21f8cc8a31308445ee4bd584222f528bdc21517f5302e1088c0a9e93097c42a85a72515370e7a48bf094df370c5375173841e2d328b1c5f32cc144760ca911d1b5d30ce4638f3a95ff065457f478b934e19cc9a3865b18661e2c0d895e32d692f860df807717c1458642e88611a3d44968928d3c9903180c0ca81791901456e4658aba9b67066c4068db2a28706545df51419a4656b46574f3f91ae3cfa89ec2111b893d26a4c8d3c9e8f17d43514a9990462a627a2cf47118e3d1279fc8d111963d226a1cd43032a3cfa6e8cdd11b9d)))) (q (q (ReplayFast.packedGroup 6 0x13bc4e692691e16097420c44c788865aa45348a852ac2131c4a34447878a0bb46558cb51952110c39288d1101612b424b8ca712460e3c2788eb7088e0682491cca91066329429b825d23462974898480b99521974b018539196e0e3c7a88f8119491e0e4b79128883347fc86a43c588320f145b0462584222d6a20cccc5078b0f145b3841889932f6424c8bb6883334ec1e2c2ed078a0e3c29c8543095a13c446184190992281431281a11e9e408a264c419078a0e3c2a188c30a7213c425682ed09920684312ceb70422246a264c4430c8e1324312821117ba1c94491462584222ee2264c4991e9e10b61088bba88330f141c78543118614e427884ad05da10646888d131e9e068475b8cf688330f141c7853909e24d4c2a188c3095a06a4221842d0992139c75b82a104b610642c78a1b23b24a546a544c98342191c223955b1a95111e3ee8f4f251e1c948ac8e4b22a510b61c78543118614e427884ad05da347c312929d22090f1617683c5085a08444688bd2885b132421687830eee1794223478383f206843c1821124491e0e77f8efd135e3d3a216c1f90992144c32e8783034217ec346953d08591e0e3c184c5093208446488bdc8f0707e42bd821103e2487a264c65d1cca238cb148673034254f42648a05093208445d144c9888644c40f8821104ba4cec5c643c583f20bb440583c51a12338c26487831082344c0d089b1abc2357a3c1c65d1cca238c339953d0f050f160fc8443078a144c42092790342139c4a3c72523190f1632e8e6511c619cca9e83c4906714e42a188e30a25202e95c880b106623c44688d1090672344679480b91a22cea3c1cd0d078b110caed913085db119cb0c949b078a17ec32b82ed09c206c46ec8783128e37c49568a4f0a7a064401188c30eee1a3427385e5209e0ea4237880b0676473c6e784a11b1d0cee48289b113de20cc6c28d910e4a357c2279093067644aa419c4a1106635e24f7cb5109422d124d8cdd30942364a482cca5196a2c8c4198cb69017202c482821117b212845ce49059a922ce467884d501da2ffa405c4050422202c51e8b7d09422e32405cba109422f72202c80b147a1014670480b9a0e1016392844f2a6d0ea608f85ef02910bb61e2949b05da0ea46ae8ca11d6e12846a743a9a9360bb46e2949b29ca0bb46e883c50cae17ecb0c877709ce54f42f284050752202c6d08d7b1b4620ce392877d1595202e22193d31b0a1c940f884a1219a064c6bc46198e4a44aa150c68d0cae3adc150851fa47a31221d4cca5195232dc2688d5e85db0f141768eb71d8a2d5a176d4e5078a58641768d3b04220ea45d644e78d1a1ddc32b84e687534ebc4618bdb17162a4475b8b9c85db58641e294e50752195c2fd82ed0eee4ebc346953d0bca230c29b842d088f084422344e78d821cfcaa7859b1b9a20cc405851e888f2dfc51e8bb0885b3cb4108842c85db58641e294e50752195c2fd8777275e54f42f2853705da111c6718a3d1a25111e2218f2d19ea33a4392912922024634146954f1fd50ea632b85fb0a72150c46187770d1a54f41d48d3b17aa08445ed8b8b15220df412e8b9d032642aa1d4c5e5095a526c1d48211088e45a45bf4447888610b412e837d21a910b62218b8f171a241450d89bd2b2e1f7c2238b7c875312b41d48ce31abe344a1d4d2692a7a110c86a878d257621741d494a9090a047c50889ee880b2d1c9e98b4285db10141768618878b139c15c8eeb085a52541e2967689cf526c4d88dc513620684a4d961909ce008ca728dd11d423722606cd85077636825e8cca519520eec65b44e7936258642a188c30a72139c256949b1aae06846e48e751e9e36124d8c9b117a12f561088bac9363526c0d0961917aa008ca728841181a008c4d88f65042231c2420c647119221046748f4f1a220eec6794f4f8c8e3d6a5eac1a1293614e42a184ad09ce230c32e8bd5198a2d861088b6097ab3d3c5ea8f658422191c6488f5b175d32463238443187632427a7c64724d221047a784431a223d6e39289729e9f4adc86a48419082352a796c44304ba133c89448419082110c6894ea19b0239d66cd8647077538c643782d30911376e4638bd899230eec5c64c7189a642ea4d8d18903e226c262bd09920fa0a2c8374bffa12241d4145906c97a334ec5b3c21117a128161088bae93df2fbc6629269210241fc838908b08860ccc67149b18c8e1f74ada920313fa376c811497b8c5e26c24b9c8170fba4c5c9054971aa4e100a4a5c76b23ce158caff49239196554a479c7252add087e90a8a031296087a478c62901da25ca349c8c719311596b1d85331aad07be0bc80d111c658ea0e5c5f7034e3d3c6e3807d293e072c7aa88f31245001606893470cb217cc80488c30cea126499b81ef000a3c320f7c5f313de07bc95740058e4a069c24c81790c8e17dc4b088431eca27ec4fe8a050d2623c490180050aca182471881ca8a7f126464b42b197e20e74158853f1a22211e8e18d4a8a7f0e745f882b1119203440d087dd1a7e199468642b18a66238c9a3853f0e7e13c44238d1116ce32d4699878d103225ec1be82b1129625c2423c8d119211ca66388729108e315c40c81a7160a3cc479088cb1eb62ffca4f8f2c908f31ec4238c7898e3191c9a39009118619e4638817918ae4cec5ff8f3126b2) (q (ReplayFast.packedGroup 6 0x497c5918b3b167a279c59440ed960e2fe45f48bfb17ca4af405080e901da29045ef40f3803614cca7280f303c20732111c21b041e2d1a0f0c20f04362d2424c8b50839b14cca728157829208440ab41c398ee126464d4157980a12646084149962a126458f40f38a662c0a005d131001650c40e140f191c614cc5838beb17d22f7c5f281a903c223c40768bf703fe3dbc497867712b64a643bc85e0814313443be91d68037006c05080231149028600d88e90a7a028427082bc8143006c4748543071e14f425696c11ede19cc331953d0292088c078851311220c040d6907b09ee011403080e9014230242d381572d1658f4a048e21102a03cc7b18f291eaa0d0cb5789792d2503ce46384991e5503c600d833f0292088c7b7867311d2150c1c786632a7a14f433c86770cea5b04a4d8029054209fc2ba8c092d720ea4067963f09160bec17e80f109ce371c2428a052312045412e8e7320f241dc80f87811f7903c6474949b0446150c1c780f11b02150c1c782ec81e323a42a18f6f0cf219dcb6096b9075258fc24582fd039a30241c7949b00520a8433986632a7a03cc1918b4d01e23702191cc570646097474343a98cc63d2213fc5f5085a09fa150d4cb05420ea4202442da8b6198c216963f09160b9c263863d0c7e2a042f192a910b1131e33181d913e2011472784dd13c510b642a825f0c76208439e8ab10bc509fe3318e3903a211ccb1286db098e2a04b3240f391d2150c1c7949b00523dbc33c867728b619cc331953d0cea5b04b318c092d72047c0e680f329ee0c2417e80cb091605a4b1f83cd248a00ba079c21101e5073617c944304fd03cea4d8543071e047cb5c802928b6198c27885a7039a097c4f8963f09160b9c26e842d01e6315c191825d118e2ec2278c543071e1214a4d811f0052198c94581d9080a58940d593ed085a03cc3bf8e73175110b65cd91271755088e7b7867311d2150c1c786632a7a5b0433b8ddf0a662714470929915e20ba439e892718125ae42d396a7044610b4273cd8504222e32216cdc7140a045412e907320d20a8c7ce422384463604176c211170d088e1118b4d1b8203c462b832304ba366a111c211179a315c191825d1751052600d8f6f0ce623a42a1838f0cc614f425686770cea5b0419f81bf0a2a0bb42168513112207e418081ad20f613dc02289f101d2052403096ad1812169c0ab968b19a23814a04825f07a613743b088150fb21d8c1118935130212ac69f8685166a231c251885f110628344ac84112606344c5d39694885b006c7b7867311d2150c1c786632a7a5b0433b8ddf0a662714470929915e20ba439e892718125ae4b538d3d195e2fbc62b832319d60974686432390fa41e2176c01b11d2150c1c7853d095a5b047b7949b06460bb459d8d11196a352c67981a9103603b43be969512ba256c11e8a1d0cde07fa176ccaf0ce6198ca9e8b35005219e433b82ed080a34fc2638ceb01da231c21644c7ad22198c71c96b91aaa43f451186db21be092c4f69511062910b60c783a918ae0be4a214405ad22516c33181d1251607640c79625035e00bcb1f893885db09fc69f82a1118e315c0768cea85432a1ca6583a913c6074213fc663247a097c42a8d71251500864cb93308037006c011802105da14e42758419198a09fc1088b6484ff1264312401b80420bb413f801b09d644f469d401b803634ec15084991e990a866d48bb684ff0084a2682ed04fe13ac15081a1098e1014263827f09da13ac256949502e64b0c192842d1b59131e13f84ed292a34f4256817306770c9469f42a180425134775865d036217ec9d784e708de14dc150427f803609fc19d840589322a546e3433b84fe006c961827f003614f446196031dd6525402281730cba06c42028dad085606842fd877709ce064c23785e507520cea202c42d04222e4c6ec842b034109fe00d9603080a09fa00dd6a108be006a202cd3d0a7a230cb01949502e610144828cb70bca10ac1e24405ac063baca4a804502e6131c266832503421ddc27381930bca0ea420244c7ac0634fa1e2c777034109fea4a81731a42339468f8a6b0e8e10ac65581a109aa26c2010c0211c4a00841e282ed0832331413f92fb060205cc26b856484ff0bb41e28021004614e4256854311c610641808173139a41ec0d6865d1c262d6c70a8325130e068470685fb09ae1ddc346818b209e09fa20ccd511aba1264650402185da106401084479e4e12647af4021883219741768447060206b429981732ace008425684ef139a3c2c27887251dce131c24c8f0c898f3bfc90e84c689e306b4221825d1eee359430c4021860241ec02281ad1faa5aa429c9613030619e4010838f023a52a40504447878a366c17683c50832111c25684430af613c46e884992466374c75b88610e4a06843238a1489e30bb41e28419088e15ec32e8e6511c613c4339953d101623446e3480b88861264898825d1b0915ee22184ad1b5623442508d890af636b47a791048af758a40d081f12675111e29c838f088e365424c8da0888f580c221857b093236146e984c3088d15ee6be8dad0af6111e3be8e9127ad106669d865d05da111c18081ad20f614cc0b980451192559c20c8d091a22299494b8d131ef2489c392929f064a2734263c1a12bc226e220cc1ad0cba14ccab38443098e) (ReplayFast.packedGroup 6 0x2c1cc85410cba526cb0c8029010a0d0c15084a1173211961088d8c88bf2a241928ef286870904a5195c71392026caaf802f05ca0c3ca89951107410a86005865d010a0e642a0949b2c3200a402b82a1187a4afc40683a1048a090c6c38342810b0214b88434385a6484417285928543002c1cc80570a82526cb0c8539095a150c1a1824504860a84263845f035611940e88ef9033d119600583990a82526cb0c802900ae30f429c84ad0686091412185430542131c22f81af035600bc169863d08ca230c74487030342132426682e529ee54441e69210899b33fc3f183e9234d117e1cc8543118614e42568541259a05cc22f84c9885a0c9440d8d0e898f344c6838d491a6a10e43ef872323410a8661e88c3005212b4233923f0136598cb4b8d3b195e0b340d181ab26a62fbc142802f0e0202a469f92071432287450f895b047a07fc3338b3519fe34dc6758d0d14ee29cc15089d088cb0e642a188c30a7212b42a0863f102a38e4b4b8173085a117e77c81a0885b10b490383251432340c69892030fc64be2216c6871a26341c6a484390fc6259a1a1c2c707420b3c38c871b01363a24202405780160e642a0949b2c3200a42a18539068655cc95f880d2a1a4b0457586ef241e1a3436b94a92cc6015c3e88a1115510d0e1cc85412936586432e834304860b040e881d90356067c1b6c77718b6521a1a1c65d06860e6429c84ad06da06bc4e4809b2622101653d83a99656341c6818ce1130e33f21b6c65d07324b34b4b81d9008a3a2438795791a4d0d0e31f8637275a5a5c35f9562864750b400542ed881205a420142bd80160e646f842a380263f9a150c81b10ba0db43b287672caa254492183af0fb617e2111c193152507364718dec830711642208bac823b0af463540f38342392c8d44023899a331a00dd11923460a8c80c400b801603cc011801b0a7213ac59f40f38306002c08e88c301e6006c29e84eb06460bb20c1c11d01e6002c00d88c30a7a13ac0c188af118e37fa0c1d2bd17f10476079800b0036088ca268343065213ac0dc845f08ca14f410581831ede19ec33f811d0c62205434f85e50752101410d869f0bca3dbc0e68c7918a20a8464d41cd8d3e17947b781cd093231dc39284178efa4c344d988be880b086c13f8c9e87530ea41dd840517722e341508bd8880b101424c8b80880b126442e8bb70efa116432787250f7a21fc9c043bb962a2c3c1508b1c87532eec24c8bdc8687088c00d83430436302a1a1c01b044645cc58d433f894238fa111c0f30016006ca268b03065213ac0dc845f08ca14f40c1820b0cf619fc111811c8543132c6af42238c621a7c2f28f6f1a7620540e18bf108b2193c69f87251086280c4cd930d19d50476218836b00d63f3c43a811d0ade1a6c2ed41c3965e2cf45838b2916721164516415789da580a076c459089a340a005c01b0016008c29c80ed02ae070c10d8b6509322d6a0e1c01b0016008c29c84e5167d055e6138b0b04222ff427281498932306a076ccc50017006c00580ed03860e3c29c84ef02ae088c0a482a118d5055e0e1838f0a7213bc256854311862294076800b01e6006c0ab821b25c61324327833f13f62da219fc411041e4a445a942a189324b220e1c00b03860a8410d8ba88543070c076800b01e6006c22082a111864ebc29e889104ba0cfc10d8342867f3dbc32d8de7067d0d0e9a68ddb17b50a860e180ed001603cc00d821b05424b8c24c861c8387006c63280ed001603cc00d81c30d26325a19fc1f303e240cc85290ac8387070c150c33f11d23dbc32d853d0ce654f4448825d03e607c481c90a52161070e0e184431929070e15e81c3039b126462241c3857a09fc0e681c284ff126463d40ed801603cc00d961901da09fc15088c30a7a13941078e86854303b410d8baf16fe2ec43be8e5909ca14f44748bad08b2205c150427f803603cc005961901da09fc461853d09ca0c8e107821b227509fe00d80f300165864076827f11d214f4272821b1cb109fe00d80f300165864076821b003603cc005961901da110472c84e51ef614e41918b6327ae193c3928b8d16d22c1413f885d13f60684208877714a217bc5c4432388822e3c5ed825d0e4a105c1d581f309060bec81940ed864603b46324323918614f427282ed85da3f6c4638f0685db4bc458f40ed81da23a429e84e518162c6a15ecc9b18a2327c0f0c443039903b607684e514823dec07481e10142312a13fc0a5144e1cfc7f841e1993a314c221825d03e607c4819970d215903b60768ad308863f6c0e682111801073612e8fd709a20eec4d68a1a81db2c242218b1c8017343400d80f301da2fc4220800b071e229429c88c909de31740e682151722470c65b41cd9e3e2cf2005c44124d249e40e6800b1186232429e8f6f112209740f08d4b10364584af7877d0b490786339865b2a7a230c59a887d00ee44b47e28a6f014a44bc9828e84801749e400588e9256207844238d468017110429e800b04ba22420f0c44104fe09740f0800a84ff33d48e18cf083c3110412e84130f06352429b911e81db03cc00d961901da07846898d1119c6231c3be827f09ca14f44748d0f26a61164150c64f0e4a1884522427f96262cb20f0c0ed039a139429e88c311d207846a38d4b19e6193c1dd41e199d6104c69f41cd8882))) (q (ReplayFast.packedGroup 6 0xeb40d0938d228e0e0c67981cd11920c6a08ac399114a14e42a18d47095a230c4718d4b23b2286c4de811526365134699898719e504566a388171a0a34447c8931d0fce068cb4b8d3280af002c1cc88a500160e646f8805700160e6481885410126586429c8543095a230c08a92c7047a08446c2423d957240fc2a188c30a7212b41088da12482261c3be8383087247d46df91572952121208acbd917ba2d445d78b8d173e4c9c7eb81dd087206a41ed8a1b143e06844de823d0d1a1f9c0ff8bc92952045202bc00b073222940058399206237c40498d1100160e642a08d4b196a134c58c80931f22351c00583990a82352c59d80572c3233cc4c3877d070634cc8ab809b28f1027e18d8d1e8127002c04982410732101404f4093813e4ebc005839901262afca2688e9013e1a3432885fb00160e6415e82450646090c680963923aa436418982b58eba0bda121c777080a090c23c85ef2a71091615e88e9013e024c0058eeb292a06c498d84c9048a0ad477c87150f9a10ba264c09f0992002a04fc00b0732150c049944d11d2145404f441f84820e6420482ed277a1d7cad991dd2ab24c8a04fc00b013e090415e8093073214e420ec1c50812100c3af841f083a106c022900a8a2b027c474800b04820af404983992b8e4c6c22fc45f0a2a0b1a22fc53911d2106c20181c5aa1253fca3f409f80160e642a188e9101a238c15e81a10126002c1cc8539095a13ac22f81c5013e086c97041c5899a2e442158c3b038a2fc222fc8e9101a238c46181a10d0e3baca4a81b12636023c0b9819f08be05a43f184a114fe0ad421788150a6e481c1928a191a62480c97c45379a92161469a42bd857a024a04fcc031621024e04f800b0482024c264c3990809088e32882228127002c1cc80930a850a8e120875f23ba01147d140938016027c1208093073223a481e85370a7213bc1d085fd0546132229bc09f01260e4a262cbf717f6131419244f19a123474222929c898b2f7c5f584c517d10e4e273800b048223a481e8399106614e427693bb277a0e4c91b92312a520d6c8ee875e8727002c1cc88e90a7213b426491d507260d6c4f944ed84822b9c2fe955c89cf23a400595c70993002c12083991a7253dc23dd4ff277d027e0058399013e150a1d4cb2b194e08545f3409f813e0c64049800b073214e44e683a9092e128468b43a999fe126448d82111b11029e53f80a714f5027e47488e31186024c0058399075220cc29c847b0eee101412184c90bde443404f44c98d1a19449d08ac708f234047419617242e39e223cc68d0ca217ec23c87030d9a1f3ca7b825113fe0c4a202c68d0ca2101400a893a88f714e425681a108f605de264849902ee3b541928ed8899333dc92c8be7088a340a1d4c8e911c6230c049800b073219744198539010a0c0483d81ad095a27340b9809b011e559c1d4955f0992062c3bb8aaf005d13260d0849709421324690447b892e12846848d1d08724a0a1d4c3a90932246c76a8ed9130e3b42150c3a10e7255e4830409380160e64452809281eb54b48694093854203d4031c00b04820e64049847b0ca21a3496e89db146e1c343888063058911ee0058241073211ec8c0898f152e48dca2c932288f709042fe922927760bb491b95b30f1e2722049c00b04820e6432c809325ba10163468a391ae60bba049c00b04820e6419f853b080a46041d0809306d9101612085fd0e6a4ef48ea9252867f09041cc833f2302024c1b683a109c60b7c9af8a6715cd0db635d8c170ebe522a19fc241073215042fe93bb05822724271935f15c61e3a160c7310cb2165c049875f03322bac1f781650c8108de9318c6083db1f744984089811253d207ac2a100160e642a096190a72150c25684e5118608dc160824301ea027c19f81ec813f0db495f809f1d0654e204fc09f13750db632885fb27221c0c00f816524ca4df416641ed8752068440684e7099a13240bd8bb481eb002c15082370582090c1228399187a150429c84e52c3200a425680f503da07a423d968d27224e4c18940f5867e03d20f6c6590bf61ddc346938d21b217bc508921106264afc06f8025272103d60d0880d01ea4a042668d3b195e047c19287dd17de07b43be90a08583002c1cc853909ca12b4b0c8541058e0e8416792bf0e321c6c278819b14f614dc04995111a4d08de00583990a86230c29c84e5095a0a842a0871f046e007c27682c125824e440d0833f09cd0b060058e830e3e0e642a188c30a7213942568541183e0db42508a892cae0b021b6c65900161c7c1cc8543118614e4256854106da19e423d869f0626166c9c99487080913b615082371d06002c1cc853909ca12b4b0c854109da4b0453d85379c7e0ea228ad5131a4d13b639a925a846f002c1cc853909ca0a8419f82368583068432389731de508de38f800b0732150c46185410a721394b0c8029095a0a8411b822d04860b04169836d13764b04386870f09da13c69c8870302ca488a276c1a109cf13345c88c8b12e513367c48d4886db002c122822d0732150429c84e52c3200a42a18731241e0db44068aeb1b0e1a3487b848a86db002c38f83990a86230c29c84ad06da10160d08d3b1f12191c4b94237939208dc91b92c1080908dea24809323de1cc46939253046e1d54a7b80df01761b449e092108543) (q (ReplayFast.packedGroup 6 0xfa41ea90a28017002c11d801a80af249c38e401b80161a3ca4c80f10126019c00d88c302f6524c41b862d0c6218cc32886590a8619ac29e83a52c5616f4a8b965f17ae029474784ad139a015c3fa88030306087c10d8d0f00fa34c210fcc69193a2954646825d047a1df439390150e2e3f2a0c1cb1d175a01f45e3417b801652647c780f18036230ca8b800b0d1e5264078809300ce006c4618223106e18b431886330ca219642a1866b0a7a58ac1d2965f0342273412180570fb205ec10d8a3f043e232c647417b8d1205ec993818302f21c946f4405780ae061a121c0a524ea49ac5f093b908b23fc2111c00b2932088c078801b05560af410d8dfa8447002ca4c81f901e2006c97a820f042205ea078c00b0036230c0338863111e524c04994990d1e58745eb88992e061fd48f38dbb0f121a3c1d28f710be9024e00d88c31e2203c400580932932088c6078cb28447002c04980f1293208445c840f18016006c049968324ea526455292f68127006c0059683118603c40df866b1e22545c22c868f1ee21cfc0528093058249d2078c01b00165a0ca4c80f082f7526493640f191963262076cfe507ba3ed2033c01b1186002c12294990d1e090c1cc80ed044603c40bd831b0cd6418c7b881a1033629f40528e8f02f2019c7d584950a8d0c6e0bd800b00360914121839901da088c078868f2932230c33590631ee211640d0819b14fa05e486692d7092a37ca0bdc00b0036090c1cc80ed044603c4a4c8827003603b41218399001652646128245044603c434788c3265a113c8318f710342066c53e849525ad03c634794991186308c93a8cc901e2418c7b881a1033602940bd91e48447088c19c832300162a9457d422386720c8c0058aa501da090c1cc868f2932091400d88c3063619ac8318f7108b24ccc11143398646006c00580ed154a526457b8dfb042249b2191c00b154a006c076949924ea03c47ca801b01da49d4005949901e22a9482040f1a4d62fda076c24307320e3c005868f2932091400d88c329265a0c4a489432a5e4f8c25683070cd6418c0cd80ed1c7e4fec9ea93d9089a31a2076c0f101da4fec1d4431ba4da0b0610782bd91962d4a155c8cb196d0a8634892fe848b002c00d88c30d1e225c43285352c3a52640c3824307320c1c1848e8b1846418c7b8819b0e7e151c3b94243a8ca006a02bc30700ad03d61f280f4847b36f49c742158cae147a0e1c95b1155015e3e393be8037002c11d801a8047193c4c8401b80ae006c011800b0d1e239c7b8866b2a2e0294747873f20321c9c698821b1919006e005801b16ee006c00581c3074a239c2f285430cd614f41bc8725095a26e44e641c380ae002c00d949300461a3c4738f710cd6545c052873f0e4a48d480c807718d9006e011801b0016015c34788e71ee2545c052873f0e820ed480c4057a932002a011c00b0486008c00d800b00ae070c1d294990d1e239c7b885e50cd614f4a8b873f077613ac0c1920d2345070e00d802300ae2a94005405780162d3c5a188e7054212b429e40238046002ca4c868f11ce3dc4590866b2a2e2f2c052873f241a555a011c01b0016524c4a488dd169e19aca6b8b4724a22d0a00dc00b0476008c108801b001607e4a4c8b908047006c0058b39293239da00dc1c3042208f40e1800b003651340119499042a2f92011c00b289a015c122802305410916a4c917a847b002ca47801a8387015c005801b289a08f40e1820f048a5264587424580ae002c12284d505430e9447385e51abe19aa0e1c00b2932239c0e1866a848b002c59e9499041e2c8211ed48f0015006e02b81f9001608f4a4c868f11ce3dc42a1866b0a7a545c39f80a5071e144ca3e830700361c9439382111a6108f6005823d04870e3c4738542847b015c0fc800b29321a3c4738f710a8619ac29e95170e7e0294289947d060e483400d405783f2002c4a488dd29ae150c335839910520e94a4c868f047616a47b8952f261235a40528309060e315c7cd8129001623742a1868f2a5e19ac1cc94991ee2029411d930929ae25241848f9b03e6250c256968301e2015c5964223814a024a08ac44f2341024e03b8ff1042a1d0202bc66b0882545c39f8057234653345e3407d850e110403e825d014a3fac7e289e92e1250ec19c40638556406202bc66b2a2e110403e86268017002c1cc88a500160e6402b8241080a018c02b944d00160e6429c81150126090420e411580160e646f880628127002c1cc806300ae0904a4a81b10126064c0c796970a86513422f40638016015c1208399022a018c11185330a8614e427784050399088e00583990a86018c005805704820e642028392839b090481e82a1074217f41608f4480c704540318056822b002c02b8241073214e408a949b09ae06b4277903d2d2e0a8208ac00b0732015c2a18241022a088c273411580160e6402b854311c61974042961900520d0a049d4a309c20ee426c86052d42401c86f92a280af002c1cc88a5039a045402b8093047a4d2c62f423da31e125497441cd822a015c049800b0732150c4718539095a463c0e68ef71dea08446c881ad139a5a5c24d41cd895a12547988f2f042236ac0d689cd2d2e261c790411580160e64452809300162cec02b8d1f022a0e640e68abf163107366828bf91a8e114468f8d111b66) (ReplayFast.packedGroup 6 0x1a44abb417ba206354a0bbc231264105264428a08822b04548b2916b0f3a45b208ac1150f5a1e8c8b84115a0ca459a079d1c10f521ed48e4409f8f4a1ee48e3407d89d6547a005c08d06e90016002800b11ce520a033c1eb05ca0a42002c00b073a22940a48f5f001603440d0809f02ee05e4324839d00fa50ac27984ef09d62734a4f84e5072a03cc11b8149114a150c03381cd022a230c0fc8817188205ec0f786b9000a072c965417b82ee002c03e942b09d60e7427984ef09ca0e540798237114a03442a18067039a0524620809f03421ca4709417780160e7403e942b09e613bc272839501e608dc04f8149043d04562428c9f1e2638b4761837d22ad019e04f814900160e7403e88a5285613940339221092a3bd2033c177001603440d0809f022a05e41ce807d2856139427784f3072a03cc11b819b0292527c24288a50a86230c27580671d9a268486741778292002c1ce807d114a150c461942b09e6071208ac14900160e7403e942b09ca13bc279839501e608dc45282230a85027e0a4800b073a01f4a1584e509de13cc1ca80f3046e150c46184eb022a027a0a4c00b073a01f4a1584e509de13cc1ca80f3046e03440d088a50a86230c25689cd09d605dc0e68115029205e40bd832509323bec2098e1082f7002c06881a102ee045403e942b09e6139427784eb095a0e742a188c3114a0e540798237039a05247b0818309321164394414984fe32547a78148822b002c1ce807d285613cc27784e5072a03cc11b88a501a2150c27581cd118612b408a8d3a82ef002c1ce807d2856139427784f3072a03cc11b80d10342229425684eb02ee002c06881a1073a01f4452942b095a13ac27284f302f613c424b8cfe82f7002c1ce807d2856139427784f3072a03cc11b88a502f6150a11bc30120f606b432e89892c9202547ac814106c1088e4618c9b00ce317a0e2cf6700ce3bda0bbc4a102ed05ee4618bf700ce2f9a079c6c3045a1b444d240f186fa39aa049c7270d96229a03ec07d00160e74452402d802e00b40b480d6811b0424876407d80160e74a3280f1011a2bf404680f1012601f4223800b0cba3e7c06886d5146a372c1ce8539095a324c27184e129460b4c01794bf05ca0c34189824d2a2248443b783f90ea64b3406581a301d23d7c7b080f31b3e360c0508d5a81e721740ee81ff0d4e288494884711d2d0236078809300fa002c1ce80d10a720684256808d09d213840bd81c501e643ec11b881721c6476450d89bd0046325a0e2c00b073a07120bdc00b073a14e404684e109d203c406881a1095a01f436a8093146a16bc32e95e3292a1cfc7cf8189297e047471387251d720df40f99042823b05cc24c83251e550236078800b01a20684344839d0a7201f4a41809302f60234289811d266e088c12084ed02e60a8c3ec861f0e3e0b1c1ad94ff061d088e87d8223046f380c20c4223843e083c6d591c31b41087e29f8c78823b144c25680f309da05cc24c921d064a4cec2228c7a81e703cc24c8f4f064a05e460d40f384fe126496a408d82f6002c06881a10c8e0e7429c84ad01e2024c03e84e3011a03cc87d811d181a357208ece03041e0472079c1a11e7e03ca046c00b073a14e4271948301a20904046833f06da0e84914875f0bf903ce0d0818301e6304c9688da28307542c7048c29088a25aa079c00b073a083c6368c530886502c1be80f282f7002c06881a10c8e0e7429c84ad00fa1b540498a3501e2372c0bd81831ec6389c794821f23b223dc923421f8c8e3ca4a718a1b137a2da478641838016034436a8a351b96068424c8e0f1e9e3caa0bdc00b0cba3e7c06886d5146a372c64985af0c8e17dc1ce8539095a138ca5182d3005e52fc172830d062609343b195110ede48443a983f901964b340748671034605ec99b81831aba30346e941838d2e07740ff892d137a163c3158f0d1bde38ac31485671c3d05ee34487dd126237240ee81ff1256480c42640f19a76024c03e800b073a034429c84ad01e205ec2748183043e071612081c5083d087e00580d10342191c10f8d4b17f2347c665890319e5087e00580d103421f7410f8223199a2a342ca42238342002c1ce8459187633d41be872501e6454a10fc647198a2fac5fd88f317bd060e00580d1034252540b9833b1a7905ee078800b073a14e4256807d01a21b540d09483012628d428981151b9613b415181730fb205ec27881831a9619946884183a6a60c9498f84451a2505ee2628bf8822b002c06881a1198a04540bd84f108b20ac20bdcbfb1e9e2fe208ac00b01a2068466286470b5e4ee408a8d4b1a22458468d41159e9e34fa078c00b073a14e406881a100fa520c04984e309c203c4662824113aa023419f836d074247a4abc897081e3191c4208bd08127002c471948280fb002c1ce854300fa3bbc03e8ef10016034446188e303420e7429c84ad00fa024c67f8f3f046d024e323800b0b5e3bcc192897302e62a2a03ec8e31186019c69d84a11ebd019e00580d103420e7429c8067092a0f6c2508f0d09c23ca2033c00b01a20684323839d0a7212b44068067033613347c18ab307d20c92033c00b01a206843f0839d0a7212b440681bf0b5e370c03395e327721cfc08a8cc480cf4d4c00585af0c8e10b40b9929b2bae29ecb1693b912e6131a00dd3fb07ce))))) (q (q (q (ReplayFast.packedGroup 6 0x10b401444e393aa00a2270c9f3005110ae215802889bb17a4014441f883e00a226bc7b7005113569b2802889a717f401444cd8fca00a21d1c3a3005113268fe8028898f58d401444c5a6be00a2260d5a1005112feadf8028873f0e7c014439d873a00a225ed46f00510c6e18d802889371dac014430b861600a2183c3070051092e125802885ff0bfc0144305860a00a2184c30900510c0e181802885f30be401442fd85fa00a217dc2fb00510b8e171802885cf0b9c01442e185c200a2120c24100510e461c88028862f0c5c01444978eda00a2126c24d00510c36186802887370e6c014438d871a00a216fc2df0051036606c802881b7036c01442e585ca00a2226c68d0ca21c243fc93e920a6123428e818700a6219c96c844d0aad08f611e8028891b4f1c400948684ef09dc1b042ef85de00a20e1c1c3125d11e60d681d703aa02140c491e108ef1ac40174471883a215a22fc68f1135113e1dc840284cb492c13241fb8eb60c4a03ec1fb00f90a860fd82a0847b07ec11e417783f605da226c1fb1295043e0fd810e821b07ec086444783f656da222c1fb0d65110e0fd8f78888307ec72e443b83f61f5a01fc1fb007d035e0fd80d6886b07ec292442d83f64392215c1fb1b75107e0fd8dca883b07ec2b1441983f61e1a20bc1fb0a9510160fd937487cb07ec33443bb83f65aa21dac1fb2b350ece0fd9216875b07ecb5d43a983f61cea1d2c1fb14a50e8e0fd966e874307ec4b2439f83f6551a1cec1fb297d06ee0fd81ba873307ec399439783f64f92169c1fb05a50e560fd8de0872707ec979438f83f64b6a1b6c1fb1b790d860fd84dc868707ec412433f83f6262219dc1fb241d0ce60fd91f0864707ec908431b83f6479a189c1fb0dad00be0fd802e83db05e48c841978d0e07b2090c79d20b903260fd8e30814f1fbc765400587a629ec53f8169032e0014a4381fb07a60aac53d8a7f02d206bc61f802e800b07ec1e982ab14f629fc0b481af005e029c7d488710636001442781fb0c721a0c39d80c90399001653d83d314fe3ea4a6e861129ee07ec53d81ad07a6029c53f8fa910e21b1c31f8633055600140908312800b0014a69431b83f60aac23b82d3035e2a8a189c1fb07a60aac0538a7b14fe05a47d488710d2218cc627805306264c448f986c70c724e2c39d81af05a600bc34185b9019216d496c84890a22402434f85e50b3646dc909830d069e0e3418d83231c3238045ae84391e090c8e4b68893145e07cc21a9033205e0a347c9431b8a22065421d8b371d3e3c1459e857316490c560fd863900d20b4c915802e862729ec1e98a7f1f522394829430f997255ec6dc42f38dea57ea163d2a70b550b063318856857b1c5c52d42b98576145a158c81f1046142a155c1eb14e90a8ea99802884ff0c3c01442538d764e72124c4ff076509160fd82312615090e67081951d0108de38a95490faa226a111c19519fd087e25f9470840f15f47ff41fb83d629e20f7c313005107ae0028028839b0c54014411d823a35f475184c11d39047608e84bd287104766d684bf1b4901f61dc840309ea1234a87872a805300a466b81951cbe01f40fd88e91ada3c4472a407d99ae06541038e5f00525b044748b790a860de4b7d85f1073e0e5c6ee8e371cd21c9cae7402999ae00a45768e6f023a12847228e4700fa055e0f8842a823b2bb408e802919ae065472f9629032a397c4718e6f16f220345648211041e07cc250849916d630b48338e3d0a820544b30411d95da00a466b8e6f0942047424c8d63065238f208ece6f032a397c25084991c7a39146b1949b023900a666b8e6d00fa00a40fd8e4d040e1a2c0ab81f119ad055e40c87dd16f2161208ec1951cbe04746178e4902ae205440b8e5111c6537a0abc1fb00fa24cc90189fd179e081a08ec07d040e07ec1bd807d03f627f49018933186d00a666b8029023a39b40ca8e5f02ae07ec43b807d0c061b540e684eb03d6396c54d96a9250a30c20f5c49903f507360fd84991acd04760fc802919ae08441078e6d03f6335c10f807d19ae065472f815703f64fc471b8aef023a1264618411d823a5252014ccd7032a397c0e684e1200e16241dc8aad09b2253c0fd8877057214e4b3e8aa1080207ac068802904920e8a0f5d509277a0bca0e6ccd7032a59ec72f407d834207ac03e80d121d501f603e81cd1cbe065459341cd80fa07ec0e68b6b09422c9a0e6c07d03f6081c3bb85e5039a2c9c58681ef043f12645b741ef83f614cc5bd885d0e46192c5bc894f14822db4222864d142a2dd426881171c6d07ae0d0807d03f620c466d8e5f01a22d0459384a116d639ec0e6c2070aea4b4a03ed4a1039a328c0e6807d294207ec103857509424b4c6b141cd80fa1a340fd81cd1cca262c72f8195092633520e6c07d0eee179434681ad29a207ec43b883129223c0c72f8747293607344a28499094238f20e6c20703f62de452f8cdf26a6489c39184171c6d01f6103807d2c52397c0ca960717c501f661b81fb10ee20c49d788eb2dea04943bb85750bea17b439194a103f62de440b84171c6e01f450d92550ef214046b6407d96f207ec39185ed102e105c71b94a1024a26f4011889d04363774129807d1945027e1bc809f01e5072e34681c0838b065469b412190c61a4446d889920a60484977900c8307) (q (ReplayFast.packedGroup 6 0x1416a108d5089bf137c3d687a32235137e888879922250ce68ed850503720ce20c8c1910a2510ce0d6941688331124694845117d9105e2198d290872342a1f3c03b0dc649c21f1d5a50d3e1a8c2a1865b118604e21eecc4718de132c6434399805e0d8e063922e863f0d8c0ca831e86c708ec177431f98663cf2177d15b0a62456c17788cf1a910bbe8ad8d288587400c3cc9000855f0e14b434237a3e608da14dc22d046209fa070d5950d05037e07080de853347dc45d874f0685043e0878571005d0a3607480a083f70e4417b41e585de222c18b419d91b653b20bdc1ad040a0d547ea412783ca042c10240e181c244cc1468ffe81c30a9c2c240dfa21643a414d8fb681bb0a641578fae801f07ac46f969d103e237c32d82ab03f6003c0bd83a701be17a40708ddf071e067493f87850f120d842dc862701ba174c2fe801b187e4754093831f07ba3ed481782c322110c7e8228fe522fa0b0e09b852f177d049e1ea83e71f6643fc816906b024e14a45df417b801e237cb858d5881c3237c0fd800f074e207c32d86a525ca17d206fc81f10d621b41cc885881bb0b0c42c400f83f649fc15588df103e196c0f5831f0cd6581433986770cf21a344c685e901ba1fc43fe84df071e0d8c51483ff01c221643548da703de122c02680df048205ec196800f013a0f8c10d903487c707bc66e8c1507c616542c98417092632fc03b8bea87c710643c6907086c70c5c13f80bd1486475420040e1903e28a442c86a909162ecc1f18493032a2cea06ec65b103e237c07085692c0a1a3418f866b0cee17a42d5898d0ce607ac0fd80dd03de0d8c90d85190a1204c48a145699ae22162284c31f0cd6581433b85e90d1a237c06e81ef131a0d8c0fd80e103d649fc60a85092d922e5228cc3630bb2030c4e945098c0a07bc5148795187e404206ed60503f6038493f831f0cd61a3451486770cf20374245844b83d623d457c8d2287c7198c5d9417b8a122a642a140e1863e19acb0286770bd21a3432d88df0b5626340f581fb24fe0c5c13f8665017a540c9b091d5183e290c1b1844b24365b240708569050a05ec37782c5255105ee7e182c902f618ac1f18dfc82f714640bd8cc08a33088c46a90a887c742a41f187ab217a0fc487a4419a11221f484644179fc221f47f1431fac0a19dc6eb85e883f730d40f5865b11be08ec578866924fe207c0fd96bf268e1714a4f96050cee17a445c825310220c7c42c82410a310c7e332844a83f7196c46f823b15e219a40fd831f04fe581433b898d06c617a218fc8df03f649fc15586fd08320c7c1b18666863f49fc37e88df03f6196c11d8af10cd20aac0f7831f0fe2137c333431f809a07ec711823b11be49fc40f865b2bf255c436380d90cde458c94d8813082d07ee0fd88df187107ee18f865b11be08ec578866924fe0aac40f866f0f16269c28486792c2222e412988591a4a07ec13f8a29064519be88e91408cd3237c32d866904762bc2335c68f11b119a646f969d11be207c32d81510be617c4b0286770bd2356445c825310b234940fd8ebb0399199eb8585e88ccb1d6c3a7827e8a33237c4c685e9255214645aa86bd04fe0d8c225466397861264598464d9492086c536464983d62c5c0ca8b068c730acc1a983a68b6716cc252462bab963aa45e146299da63cea313c2bf10b11896022802e8c430d3407b461d855e29c230cc5830afe415a302c22319f517f61118eda8bf3010c02581d0848707ac12145e991be4a62202c45b136e1012163c5f30cb2025c1634471855611c203ec82300f909264378248805b009401644eb873613aa2f1c3d31d1517864658aaa8b7b1964aea444ba7ba09fa219c44b086514ce3978f5c843f12dc29941e1919a087a0e5c8cb03c1034606881ca838307ac0e0433d83d60cf21e3c0412b7901ae117806a83f708c40fd433b89ea162419d848710e60f1c18945b984661f4418942599196096220bc2ab082d0a2614382888b5f179c4d1443b892e10ea2d5c71310a1169e33b8fbe8b4b19740d68203095a152a2cac8531a8515ee7588e950af630722c9cc2119cd16161478fc68af726546414573832a462a26cc4f509b115be69184a11e75159622a845317ed158ea51802e8aaf2e145ef454b9baa0c922a3c22117c904d67d081351fb1150e57f897689e313c40d0406b817201ac017454185a6122a219c1950866343a29ec19519d507ee38581fa88930654225844917ed14ee331929b295e3ea21ecc53b0a7a45548a583d9217d14f629e853f07b243043cc90bc8a7f454c3cc91568a7b45343cc91488a7714ec3cf87af21ba46141ec919e8a77541429d83d921b61e94870453ba3061e948c345398836582a29bc41b224114d614e8fde8a67130c2688f1a823b0c3c08e43f7a1de42dc1fb91448a4b43e486283f722e9147eac68b16855b0a7c15682a721e1145e1ba841b06e50ab6156829e8a2b365c65683db1b69144e0c5802e8a0340d45f644a999f2065476744a58952065425244f3876637dc0174115a4de1da2079c3b30409027e08a809f0f5e03ca278cd291a56065c69644ef8e561ff420144ed903a2084226c36d0636226a033c8e5089900a603380288307060c01444eb935200a2150c2a1005105de0bb802889d3349c01444e7a3ba00a2272d591005110ee21d8028885b) (ReplayFast.packedGroup 6 0xc942b2c7310e82083c12341eb83d615923fec1eb1e7104760f5811c814f07ac053445983d61162156c1eb05590f760f583dc89e307ac27845ab83d616aa3fac1eb1c8516560f58594886707ac219441983d6106220bc1eb082d18e60f58638855f07ac157431f83d60c7a314c1eb0c510bbe0f582ee843f07ac10f47f183d636da302c1eb0c0915be0f5856e8af707ac2bd455783d6155a3f7c1eb2829127e0f5849e8a2b07ac28a44a983d612a2280c1eb0a010ac60f582b0861f07ac18747e583d623d23f1c1eb2069091e0f582468fb707ac449413983d604e23ebc1eb122114160f585048fab07ac62a47cf83d6285a3e6c1eb16951f1e0f58b5e8f8307ac5cb46c983d61b223dec1eb14751ee60f590d08f6f07ac55d479383d647b23c7c1eb283d1e360f5957c8f1707aca6243a783d60e9a3c4c1eb1e791e1e0f58f348f0b07ac76d478383d636ba3c0c1eb1e011dd60f58adc8ee707ac5df476d83d63b723b5c1eb1e811d9e0f58ea68ecb07ac63f475d83d636c23a3c1eb1e851d060f58c868e7707ac68a473983d63b3a39ac1eb18dd1cce0f58ace8e6307ac696472f83d63b1a395c1eb18b11c3e0f58ae48a1f07ac287450b83d6142a326c1eb1d4919260f58e928bfb07ac62345f583d6339a2e2c1eb1b4916060f58d7e8aef07ac6c5454783d6301a288c1eb0a2114360f5850c8a6307ac771452383d63aaa28fc2cd052618aa164cfc3059218aa279c095211d12e617081ee892300bc169839d05ca032a21fc1eb23f110b604b844e882b003c4688200880b07ac2fe43e38b5a113a1cac09b089d0e3e45087f7089d0dfe293919a83f307ac0fc820f07c509467299009034d08060f58f08834f07ac10081a71a4506de0f58f3a834f07ac0db82011e7612640d3420d83d631f2100c195036e34f424981a6836f07ac00781b7040214c4694420183d627ac0db961d033a1bd446d800f0d1e12e4431844f041a527c2e2883d0fd616a4351849b0c5a18bc3198af311721e4c128845b101e1c5cb59868303c608041bf8153029e101418687232d4e1dcc691437f88b613cc039824b085a1ca2106c1eb036e236c30b89eb034e2efc1bf820d11b61a3c7a3437f83d61932106c20d11b6185c71d81eb001e0684b0e819d0dea236c347886308ce10ac1c785ff0fea1f445d2819b18aa092464090b308da431a124c1eb1a4506de46d800f0e1e1a3c25c86171c76235c2278b0114c1069e0d3857706fd069e1bf8249032a069c4c581b71d690dfe0f58249032a069c68f83951766065434788db134e0dfa1cac2490e1e113c0d381951a3e0654a4f8e3b16e216a468c8d0917d61de421f424983d609245df8f150aee06da124c1a7049213fc101839503d615dc6424395843607ac2bb8d2a849307ac78c8d150d1e236c4d38f52834f069c124871286ff08845f5424995be069e0f58249089e48e453183ab13160e540ca870f11a60ca4580837f165a192440c81a7113a27ec47c8415096e0b7c5c1437f865248e416f8249072a06544c58547149a09241ca837f089e1c3c32588d3032a262c3bc87231fba27944de822109222fa21cac1eb1316003c5df8e9903d62894291877924ce230c5df898b089e0e5418c851f17da30542f687230f82279419489bd0f96342a28fc1eb089e289493388c3072a0c642918779177e262c91c84ff0b02147c2f687230baa1f0463f89e50f1226f4194936f18c6310c1bd958a8b0307ac4fb439583d62efc4c59239072a0b7c10d8c46872b07ac91c82df19cd092643b871b036f13fc2c48a632472079c437949f1462398c194883526de29341ca936d12ea036c0db85f5255622e42c0951104920c5c27281470e530374315471b83d62ef2389c1eb1e291be637c876e8ccf4b9c333470f832a003c69d470dac7e08da36bc48f0445113e36b844e8db7212c7be448d891a3be2227c1eb1e650a6627e88db033a587437a829880fb0ee422788ed00f91b5e0ca8d2e8dab1a3cad2462b83d618ac66246cb8d321a6c46d90d90d0227fa35cc98509491ace0218047062d0d861b0825e8a8707ac2a1466d9fd20f7c7d642f388ea28a4179827e86df1af4b2e426f84de0dba14cc86f053115ce0f384fb09111416705866d0a0915962b98604823b306408e44598aca34a422c8bec8acb06542b246b19e3a26fa230c461094912ee1ab84ba8d530684344861e8d4f1e747f94697936e0d549b646938cae5b42030ce8d00c238140e6468785ee0d0c291467185ce189c531419d8d1e0672337c1eb11d519ae01c91e28cd30d64b5646678e2e295c62181cc8cc706ac0ea462b832a385a313c6ef0b7117d60838105273e237c24245e98eee23f2294c14f27fa0c5a156c1951e2d0a5632b937b0751037606e8294854f0ab42944295a79e0a543ba8fb4852b0a9c14a45d98aea47aa063c3b325d9002606380088b570c7c89243bd86c20ef420145958be217bc5994593820209d41b945858d861b443b7829a8b0718c495a458187a20f34172824b005d15c64908d54840f081c7fe91ad0b0246c2103c2071ff6160c8d742078afe081a2b4c7f310020c4a284c75b24f912ee4598484895f457c25787af0f3e46d2257c50923650f761ee84bb095d03769e782a501b914a67f892eb1f69002600482f68a3305fc0d04513868e3ab2284c7a52371))) (q (ReplayFast.packedGroup 6 0x1a344ff41338ea21b3480d81b680030004099813d2109046e5e286590241008636686c50d7a1b442238665061a046c021944b27520dcc1ba826b084a106c213862b039213d4a0182750042053c2b882af1ee9008636686c50d7a1b44223811b0cca512c13f830d27520dcc1358375084a106c21381c909ea09d418d862b0ea6177c0108773055e0a742f587e51a6d008636686c50da209fc08d8665061a4ea41b9837504d613d418d8021036d0a7619a9165054a43ca13ac6c5061a010ca01862b0d7a1cf42cb86410d8a1b44366827f063616ac1868601073a06dc15786db0805072613f80a7840218ac33286cd0da21b1418d80a701c619bc392911929f60a748b7411b8d8a0a9cac1811b039200c208dc665061a046c20182ed0812145c0f4c04b0da202e404691d48237560c153827f0ea2199436886c50d7a0c340db833b09ea15cc33d80bb03d20dc4241837504ea1084211873d01c6197cb58839d02350726153862b0d9a1b1435e86d1088e212c85c823b0b5506de36686d10d8a0c6c22540218cca164c13f87531d5e1b3436286bd0da2111c26c8763061a4ea41b983750eee109420d840308021f6440481730b561ee432d969d073a19cc3428021031207242958501036e1e344418a13136a182c0d041c98b560b3c19a8527039206dc3c68e2f03410cd68a991570f464542167c5010fc6149c2e08bf2854f0b3c315829f854e187414f85351f750cc60ca8bde8553212c17642978e460802103c20707c509f686783df22f109a667681950ecd09863e3849e84572f040ca87ce84531814107857682ab0c5c37a881480c70aa4031413182aa04c2113c51306ba04c6098877283fb107437c839f0af505d629e864c828f06b402841218eee561a02fc8c300bb080402dc33d093d016606c814f008626dc1d9839d040a020c33c81a70f7101464db8476808f08443b9403587e62b82019c1fd0a361e0a008c305060e0be481d905b0e9600cc02c902500ba0e440088f99008e095c35d86ab206e0fec4ef401185f20c1481d8059204a02cc019929320ae1514114830720b6016c01a8051208e11b4b2a895112a600444c28163204e5a9c82f887f07c21292028c3050066017c02894f107fd017e02e8391060a0164812803305f240ec14b8243206e0cd429b905080a301441ea405d85f20c1481d8059204a02cc183905b00664a4c82b86e30a8a1d2c1148773075640dc1e4833100be277c4a89289249201747cc8827006a005c0288011204e05d41fa83df0aa6417c823807b27da102c130405d860a0eac81b83c9006636641ff405980664a4c182830720b60be481d8059075640dc1d3840f00ba0fec7cc405d82420c14019929300b20e9c1ac905d05f240ec183905b0e960eac81b90570a8a1b8c2078957044e1f14383895125120c641e4882700ba005c13483cf075e411a090c30500664a4c02c83a705f240ec183905b0e960eac81b90570dc6103c4ab827b06aa1da443b887f081901660a5814720b216b47cc8619089d00ce182830720b60ec481b83ab006640940a5836b02424162019c305076240dc1d5839107a60be481d8229060e416c0598337208e11b4b2a895112a625a44c284a510fe417cb53902702c608ac1db840b0d6e50c413e8f9900b200cc0084337860a0ec481b83ab0722092c1e9830720b60be481d8ed720be21fc1f4905108d616cc19b43e9a476106c363871704fa417400f84db07a2254c23386b887630be4182903b060e416c3a583e9204a0ec44ef43e9860a0f4c1e4814710523e621e4c3a7060a0a5c17c903b060e416c1d8840e852f0c14183905b05f240ec94983e9074e103c4a983c9130a129443f829720bd0f2617c830520760c1c82d840f12a24a2418c846708d611b482890470792102c1aa8357204a417402f870704d10fa682b839104860cc4812814b028e41642d68f990afe113a14bc3051b320a5c7cc43ab860a0be481d830720b620cc828846b066e254c4c283ab208e0fa431c84a5049621dc43f84a9081b3f3482f43e987d20ffe412905e87d35a9c1ead02707d2412a1d5d05b2076414423583ab07fe120c25483d520950ffe23683d3066e25444a98969130a129443f905f07fe412c2069026866f0cdca0d905d06d6409231cc30505f240ec183905b1dae417c43f883320a211ac252897f24f60cdc31c905c90670d3c1d34829860a0a5e82582970c55209e1d383052526415c01a854504ae1afc17c903b04520c1c82d874b0632209c233846b08da41448238355069e0f3c812903702c202cc47d4827a9e2417c43f903b1382254c4c284a5104b0fac825440f8e960c644e089df08d640941aa905087f71d2c023895704f60ec46cc825720be1b6466743b192a225a41e9882510fe417c1fd83ff208e412c813816308da103c1d8482587a6254c4c2895704f61d2c3b484a50dc211b482f83fb208d20863b9857b209204dc0948feb281e4242161c2c31ffd207633793ae902b0c5ca8a830c90270bdc0e647739dca1dca407c23b0401202e38f8723247e113a39cc659089d1cbe45b844e898737ac39784c30e711d763ae8195196120065f8819504191f7619894448517465c14591348ed735140ca876a829b09fc0a681cc8e631f7440b88c502f1187e31a8f7f031e00ba0bcc61f041a05e412443258402) (q (ReplayFast.packedGroup 6 0x1a44051816d0242168c0248773013a13a405286931dbe15642ce80651d0607343848201074e1c94046807d03650536348816d024201240a684e9071a06640b681210092157c8f596c71ce21af48f98812829b05b41cd81e8814705b40908049038a157c8f58a010d86060c6b785fb0d2221a405181fb029a139404080bd074107ee27496c71ce20e3415a81cc814701242af86bd1402028c052814d03f607a62948776838b048402481990d2207149e541c989be0a3c89b87992271071640181b78806299c20441b38516443a0ccc5a10b3a1a7a0b6cacd22465b720b3c88b141104e6403857882434ff42f4411d8aae065409c411b91ca0a5a053c1c50f0d02361a5834d23f501f62f5833500e306543c3406b8a220ee42874059a98e016426c4045835a5a440ed8473008a043202fc26b071a090400083a30a660ef202ec5ef089d0006171800080b301f41758276804312b408e87d71fa61412005c661089d000613f86bd0d8a1b4436686650002002c18d80211cce016421a820100e2016a02cc8c3001e017201fca7b08090086000827f00161d44332830d2752041401082c906ce22f42c8805e80431b14005830d000204040a2827f275200843a88665007e0d9c13f86c5001e0b1408d403f91821644318863b024255e2005c001007e002c33286d1061a0e74080944b02b900fe0008665061a05141b9814f00161b441ce826d007d002e13f86d1003e005c300805905a614b413f875100b2007c00b86d105a612242a083bf08ce0c3436286cd063616ac0058001024a00843328743063201ac0a2837305060a1c346869905e6029c04682d6814f0fdc202408da4f6257c20285250a560e2a035c27f0da2007c00b875100b215041698489077e15cc36286cd063616ac000800b00421994046837305061a3417980a70cde14ec53d806a814f3d5cb308a7b04461cac7928604811b0c3413f875100b2007c00b86d105a612242a083bf02da15cc36286cd0636000400593a906ce0b2413f868d011a0bcc3378a7b03b601ae11182290e55016613f830d0d8a1b44366831b0002005c012800b0042199402c8679033201ac28687d706ea05143469463040e023433782a90796029a046d69d268e544a035c017003e06cc04640598c02008413f87510ea601649b1850c80b309fc18686c50da21b3418d80010cca0dd40a287b88017008413f87510cca1b44186804b0016007c012860102ce05a42a08059033201ac29641998da24ea41ba80f30a1901ae368827f0d8a0c34005806b00b2007c025875102d215040b28601000200843a9866503323abc32d808d0a1a1f5c1b883752bba051471982072d3a21244ec41998da21b3413f86c5061a002c18d80590b56007c025875102d2150435e866f0d1a20241eb82ed0fe90236082805080b309fc3a880010cca01641ba88bd0b22041402f40598d8a09fc186805927520d9c164800f058a038a02cc27f061a002c0b387510c021d4c34180010d8a1b44366831b003e012c0b485410042199435e83730506003c3468059083e06da038c20111ae1ff2035c61128c50166404875e80171b1436886cd0cca09fc3a88021061a012c000808d06e6016400584fd073a512c038806f04da18ac03580e3053d01ae40f865525324ec414f884b277d016613f86cd0da21b1418d800100b20804332830d00961b44046837304fe1b141ce85ab0cde09b49d7862b01c606644fc84f7067a1e0a02cc0590cca0c3402586d1000202341b9802104fe1d4c36286bd0b561244a25807100de09b431582a70512212439e86550b7a066202cc0010cca0c3402586d10016008428686650da20004046830d04fe01641ce815d05ea00fe2f9862b06de0a7a000c02104fe1d4436686d10d8a0c3401f8cbb000215cc1e8806b0392012c0f481991f725a220e4c27f0802029eafb90c90fe901ae32881c880030c3465d866500020dc41ba806b061a17e42a14001861a09fc01082750cca000418686c5183e008413f93a906e60a0ca248043095a32ec36886cd007e1dcc35e82a5053a0f4427e80a704be150a19ac5eb1a6d097e186827f0ea2196c9b093a90ee6199404d844f0bda097c1fe94b903aa5b7c8ef863d0669097e3b9827f061a113c2f687510cca097c1608ae90c76477c19ac5b70d320b3c1248ee906fe1dec59b42cf832a073e1088782814f080433793af232a522c0cc9311039e06843f8854b0fdd00061868cbb04fe1b4436686c5007e1dcc0108275053a0a941e884fd000219bc9d780a6823718ac14180e31f85029e3378201095a1d8c15380a709a6465438f817309e21e2c35482110d910006152827f061a008413a8cbb0ea2196c0e4800102360ff40e885428237139c204899903b60662000c65b059e0c3413f8751039232ec36887730cca139c20481e9033207644bd83a90b6e1a6408d8000859f212c15342a584fe0c340108275183e1d4436882a5001e14342a0804b08010a9613f830d004209d460f86d10d9a1b1401f8751054a14343378541275e012ca778406854b09fc18684fd054a4ebc3658776854b0c3436886cd04fe1b1401f802108f50a76186827f0da21b34362803f00421af446185ab275e0e94007847a84eb32ec36886cd0d8a00fc3b98751079a09d465d85430cba0724afb93b1219109d623286048393) (ReplayFast.packedGroup 6 0x87c012855900c9028604687730436018431480a1100206545b88788814301f4046877300c218a405186590632227c40081ad0f2603a405092cf0c55028e22780a309a2261c40740a3889e069c10d868f0706065438787470e821974ad2823b040246ec1ed862b07ca14c2030c08d0ee6086c03081950942200418081a103261e1204cc81d03410186030844f01320804007807d063220040d68793153e03a405180a10c55018604c82011002003c250865b011a01f418c8195035a1e4c051877d00c20aac022878480c303a43b985ed07060c640ca881b1fae21740508a1d114618ac4cd876d03b21efc120876300c1026643b819501321f943c485a510010266400819513161264389408d80fa065404693472b4e402446186790d1e18a404c800f040206841ed81ed1002262c6a684992c861ccc41784a881330234804868f268e230c2f995a700fa19bc31484a1032a028c7eb8a191436480c2c782ab0f0a06841d688012bde1824315854d0131028e0ca8788811b527c03e844f034e0234100823b063206543e780a7063e065405189e108223f5c3c440a38c520c7c0ca85e701e218ac3c4832f10ba244c106408d889e069c18f819500fa0234391864b103227ec42184390f96267c15580a30bce283c03a907b0419028ea4f876d0eca197419f409b9506029a046c41124c21eda044c4eb033d01f60ca878080df003c10088d10679019682a90052135018e39d8057841e1cd2010c08d0022008447e89cf0ca6015437f93cb045a009403e80570542019444b886300de0904100862b05de1c948d1806322dd01be47e89cf0ca62b5494982cd027204aa032c9cf0dfe23f41168057054201549e5865300fa004401080251aee201416682730e321c5c3ea900d05de53ea02bc22d0dfe23f402a93cb139e194c03e801100422b5401280571aee20144458885059a0194480856900de466432991df0b6202241bb87d504d6027c90481e313fe048c266406f83de1d6c04f4065804a004402b8d77059a221444588fd100a033c11686ff00aa4f2c4e7865300fa008456a858d013601bc05187d504e219040dd81b523be0192037c88b0e2e15a43ad920908c607bc05d816b00de00ba051c88b0145026e44588050ca601f404d88b110561f54051d5050a7e1e7c3d7919e81370b3438c888b100a0fbc13584230be65aac3b983d903d5015e11686ff11fa01549e589cf0ca601f40088021004a015c2c1809b11360db438c851e813708b424d830b073e17cc3b98f8b03fa09043ea4057804a015447e89cf0dfe4f2c01080110af2026c44380570ca608b4480843b07f24e2a034c1590ee5015e47e80550dfe4f2c2bc822d139e16342318165014601a402b802e81470c2c00880250261027638b8292813715e4116865300fa226c1b6856b1202118c0b2809b0af2194c2f9970d0ee604e410082410c560abc8438725025e3f7a04dc56b08c604c4034806480fb1fe42768856802308ec17c8305060e008447e89cf0ca6015437f93cb045a009403e8d7704ae15e46b78187113647cc1fc86dd0cfa218c1b68011011b316c2f440118ad618ac100822d12021c942f994c900221dcc1d3809b011a19a44e180cb01e610a43eb882081370d440658278811b1c74416857b026e3fc203ec307004223f44e780550dfe4f2c56a822d004a09041cd82bf071a1dcc03e80cf030e226c8f9886306da5aac046407d87360e3415f82b304820be41828307045a15e403e88db0ee65324b55822b0136027431e87d524e606ec0dc8569023e16ea04dd6ab299222143b986530456026c04e87d51cfe15a40fb87610cfe0c8c0b884890a9253f204ed04d026e3fd204dc2012d5653243f9828701360f3cb1e8405013a46948cf913f225e425439086b481375aac3b9809b080a027610084510832112424a8734813709f40f5408d8ad649cc3ea850b1cae1f0410d83dc80fb194ca3e94ed05420bbc03e8e7f0c261f5428580f52326130c121407d8ad618fca3c871c8043009401081d080cb07bc122813080af0e5c062402191fa186c02a86ff279608544e78653010a08b447e8191019e186c02a86ff279608544e78653004a0194010889b060e04c406080c480434a2c902928712f64c6c143822d0cfa1a04433886310d221941b695f3072610cc0108c2b269e1dcc70d82f905660e3402b80ca80cb23f44e78653004a4a1c902822d0322186c02a86ff2796085498d80cf050e0c1418582ff01b24eac05f8295298208dc8f9877310ce21941b6843300420e4c8a7826f059a55ac8ed87cd058604f484140258092019401286ff11fa273c9e5861b01360852012c0650092009406786fb23d64f2c927859d0b4205240b382ab010e07542fd829503560e640e6402580ca009430d8ac30da900960b682ab00ca168c02480a5004a028c04b808701361dcc2749361005e18ac0e6860108be35bc33b8869056a0d341a3808d00fa02740e4910f07e64712051c0a501460192052c0490b3a2b0c2af86910d7e47cc2f18404804b019401280970eee2802012c065004a028e50086910cae1a7a012c049004a028c3bb819e81470124274806501361dcc6b783a714f602763028223042205ec2bb4065809201942ae8ac30b423872032c065013a053c3bb409d824205b4032831702a61dda032c14d0c56)))) (q (q (ReplayFast.packedGroup 6 0x52e0ae87728107020c3b94149885a1dca0a2c3910ee5050e2f88772828305143b9413d82961dca09cc1510ee504de0a187728267054c3b9412f829e1dca084c1090ee50416082877282570e6c3b9408181021dca091c1410ee503fe07f8772820304043b94107820e1dca07cc0f90ee5036606c877281b7036c3b9407f80fe1dca045c08b0ee503ee07d8772824308c4343411f845e0ce208ec7550265040e338923881930d1c113402d8b120322015c02b0059002623f800881fb15d42ad40f78aea158207ac5750e7d035e2cd844e81a3167422740cb8b3e113a052c58d089d028e396844e8143166422740838106113a043c087089d0246048844e812f15b4227409585560c4a049cf230f010236198854680e3179c049406f8bce0962035c42b29d901864a8925d078d015e1df85a6808f4a942274045812e1e12011c0a1017e018402282010046025431487fb00dd008e02b84670046018415684990ff618a2022c071063e0114011806b008e1d72035c0a500ae12643148071063e01140ef808d00de186c03581a10c7617dc34480a30d2a218492b8a19143a26744cd85b50bb617942f8930d0ee501be02b84990c521254022819500de15da035c0610362032c32e8e35089e015c18c804500e20654187806b2bc61dcc4c387ee81970294038805708ce0c64022850f032a0c3c7c380c18efa1e22052c83100c206c402b846706320114038850f032a0c3c2428ab1011a029431b8f8508621c2c95082b7057619943c840a580e20c64242808d00ae12643148495106201840228195061e1e1418c83270d1e12140d8865d1c522ac43c886d1089a482407b84670a1e0294315806b00620df431d846922ba45fc1d38fb128da05ba052c68f090a06c432e8e290f224824af181d704825a3426b40a3848e011e19e804680e301c431480958932015a046c725011901c65b880450189018e060876480af0114030819500ae1a3c038800f203a08042e282110ee607040314071863e028404a805680df011c34781950be207e202bc0a1014618a4037831900c2011405180a500e2032c02b8061077216ac02281dd0be21ee419e82ab0ce619d433b86790402040c32d8823237a5a74243848b09de0344212812b02ed034633a831924ee03f4074882309de10bc06b81a30c7a06d42ed87790eb614240688471073a092c1bc815481a319cc18c84ad29fa143c0ff81c30b4d01ae74d806b2195032e2f881b10cba578cb728eeb2b4a230c339833d08de0804669800f00d62a62038c02300e10306107875c814b06540604057832a015a051c77304220286022849e8113113c8048772808b008c0ca8787293e1dcc0308089008a01f40dc865d06220b74102818f05560432022d49f0ee60224030867b03ce31d422781a70142197416e92ad031e028c41194b7008a282c22240a3832a080438989930f110286a4f807d0ee5026e39b844e80b7113c2f98772804701840ca805b0c521a3c011901d11b638ec389849f16e220047b881a517ea113a011c05b0c520c7c011849f012b084411d8773067a0802011c1950f120c7c02d86290d1e0aac030823b0402205c04482250e26132c4538a1b143a26f44cd802310021974ad285e507ca357c315402380c206e4347877f0b7e0c6432780230c56090410d87732012116c1cd844f0e46026c41d87630fb2131a044c061032a1e1424a83290e25016e030819510ee016c100800f063e1e2425087850112127c1f687e4811321740308211041e4fdc3b98801143a06c4492838e80b70654044805b02ae1e2202dc8d100c202543b9825100b5025604a82ce812f08d4389409580c20c64050408980c20c6404480950ee6025c050c5d100f9025e04480a1012b20c443b8061032a09443fe4089906221dc04c407d84362002032c0950ee5018603e820100c2019402d8088811b202c3154089814a1dca03ec061093e011c06580a3063201f494d96d70356138c044407d8196025c227806100ca127c0ca862b06fa1c9cae7807d2b4a17c43c3407d80fa0184007808d0632144432d862b04ba025c2278727047618a424f81950ce619dc33c953d22663afc1b784991c0e31cc2448712812f032c03e8061001e023418c85110cb6028c052877320120b1c04b84f30ce623f4315953d237d032e03080c5832a1e0c05fc20f1001028e032806100fa065434680a3089e02fc0628201001e127c10787411fae2874450854303f21fdc2f88764818b028c03e8831017e019403080c5089e06542a387d30eba56042a140c5841e04742a140bf818a02fc10040c5832a39043ff80c18c5212843c240bf80c202943b980d1093d029603082ce81470184346900901430b3c3b9408d89a2133c123406580c201f418f800f0402234431488c30d1e01945b885a90d4620f43bc85e5095a02342f88542811b113c0ca849f03ba06a4107933d0ec9019618f800f04022344314868f11863dc2030c06111860c7c0d3800f0cb2080446887e90c5101860468773070601f418c819500c218a434780a10ca20194100821b13d620040d695a50f2653442f280e90c361e14155843903e6028c22785d5108a245c50d813f1fae01d43b58f730219028e18c96ad032a17bc3e78cdd20990196328868f0ee60c6400788e500ce3c3c9f487f9091a1a74013968b0a16) (q (ReplayFast.packedGroup 6 0x66c3808273205242bca31830b0606435c85390b50dd6001c131402d84020f6c01181950c921324108851480530aac0118195073e519c194802c8037125438d81a10fb21a3c00980510052126c24b888b0616269c0cd823b1f1a16e400d40298d1e008c0ca947d1186239410089ab240627f4acf862b00e21934347947d11ca0b7c1c684dd04fe00a4026924c80e31a3ca3e88c311ca08041ed81950256068c16f84c909ba131427a87bd0a2901463ec8023032a01c402888c311ca222c10089ab240627f4acf862b02561354326405182fe1a3c00982ab004606544d3819b20560c7c14c81c700a101c60ca81a500c713240e7405f91861fa40214059819e0742021c0430c5100b61088580802706540098783042200b2021c4150b5500b6016805b008618a40a181950f0e01f402bc23b0402065432e8b7102b501161078782808700b40a1805b002606543c187870086015c0078201032a004c3c180590f02011405f40598bee192c40c837b03524d0a022c3d3032a126402240438d1621dc0ca87890086080404c87230e6219740374043832a21dc2d580130f06010c02bc1a11d6e02fa021c65b032a1e242b381a500261e0c3ba85f70c8a4b143c0805900be1c6c130862b041e01c4959820c805b008c0ca864d00c618a403a8043028a036406d814b0202126438d82df005a196c34f858500ae00ba016c04300ea018c31480db028a052c08084990e360b7c016866f010100b627e802c8103126438d877700260654b3086a3034207c425f84c1095a0c92021c013018a01d402180630c52569403f86770cf2126406c871b28b6158a03ec013018901d60a2814f029a03ec08082a30026031432e808b02e1018e0ca868f1ac208ec0a280890d3e08043218063033e053c03a87b7153a1e1a031c68f0d3e190c31788390112046c3bb823b034208046b082ef2b4a0874009819501b6159440b81790fb201f403a8123153a049c0d985dd00c501f634780892b4a08ec1008839023606543bb81a1043a358417780130d3e159440b81790fb2036c06c862d028a052c084810100fa126c443830b20420aac169839702de101a03ec68f2b4a08ec1008839023606543bb81a1043a3584177881702f21f6414d889b00fa0904126862b01ea0db404e809e80fb1a3cad2823b040220e408d81950eee087440b81790fb206da028c581041e17f2009c01300fa021c04b81650046065407c80db0c9a0514082829b136e052c08b802f00a2020c32d808101ea15ec8cc40f98026021c0d18145020a053204bc023032a03e406c814d028a1932043c07d0026068c0a2808701b212e2043c01300fa016c0a181a3028a0a6c0438f37063e0414730871b136e05940ca802f01261e1c3c488611226083432e81bb00de0802043c14501b61acc0ae407d804606543268013010e08ec31481051cc201f2043c013012e059408381a31cc21c6c085821d03420554347808682ab398438d805b04021c8c0ca817b0c66197434d8155040a0bbc3c58681010e272c0bc417b9cc21c6c0a2805b04021c8c0a186a11186021c3f5932f02f60654049880112c21e220bdc05120f5056e037878882170514328868d2ba2042ca438af5100a00043b7410b828a016c3b88d9d02b5041e0098023032a042a04bc01302ca008c0ca8777078a025c314868f1ac208ec41c95a501121a7c1778201111618cc0bd8105020e192411585fd0b8606aa0bdc43f028a053406d8127861606da04bc01310ee025c100865b034605140828585022f05347ac80d901b60eca087c69f0cea041c2ee863d1eb1025e0098023032a025c08594a6812f1d8c0098023032a12b40cb8097028a148c27f807c812f004c0118195012e042c0a540978026008c0ca8097029a042e082864c812f004c43b80d901b6048c2c280c700fb126438d4013802601f2048c31f001e58740cc4087893218a2009c1950046004c326407393161c6a009c0130c2e13dcb3090e7022e0d542c281530369004e0ca8775035a049c32e810b036a01cc00980910c3d01ce34b81ad024e110401791e1069e021c04b80728217197423c862b070e06b4093872700f605ec19681db2d22042c1dd818f2d123d64017867b0cfe054c505810f10920d5c0de417b8cba11e4315807b0e4e0e1c0d6812701ea06f434b817b0cf219fcad28153022e584c1ab810f031e0c020decfdf03e6410c021924c804f009c00c924d054501de03b880082cb06f40d1807d02c90706194871a837b065401181bd0c9906ee0d7807f03b506e6b48802f031e022c0e841b5835a049c00581b51efe074c0c7924d23c204c20dac1ad024e002c048808702e305c401741b38cea19f444d411189921c6a085c65b0222042c83d832d02e218920d5c02304d1069e1c68ac5057a0d020d2c2490347008c0ba419f828a04240a64199840223443144191894a260c4bf925d24f61b7c001965483071ce434f4177817a49320b8c1890cc505b6249871a82d71a9434f868f0cdd059e02d877682cb0414a52415f8e3e1c8c392862b04d60e341ca82cc82bb0414098415b820a036c09840f18bca03c402d41578cae055a028c07f011606b4082805082b303e4028415783263dfca56406580ca076a0aac507020a082a092c1252db1054e0928cd882a304941d3414f82be1dca0a6c15b0ee5) (ReplayFast.packedGroup 6 0x1b8c28d8fc51f7a3fac7c9834906aa51547e88fa101ee3ed44a880412492593c55e855280d33fb407f8287057e22a47da40518d1e00247f785ed030500d61f9807c80673fbc7f88fed0afa0f8a004c0ff02023e9c0698f9300d23f440a282f905fa3ed47f980390dca0144485925d006a08fc7fb83d301da002438a84751fd6040c7f7813d041200cc7d0410380d23f4417e8ff305f21e743d68ff501863fc2028c0d300a23e4a080c0d31f26040449f890d00a1040607f80691fa20be417e8fb5137e3fca069c0691fa20bec18182ff1fb23fcc15380c30f3e3fd2041c46708d611b47f58fe506d214e2034c0ff020204ac0818ff3020e3fc438580690dde4a3456b8ff90f62016c7f74069820e3fc40818ff3028a04ac08082d11fee1b8443f80d31f6a0734082806907e604dc04186290eb2146c0c388b31fd5034e7fb887f0e161d2c51986f31f262b5c05780bf1fda015406b80d3279618a2083c1031fe61d2c09582d10f5a3fbc09e81391f423e4c0e680b3020e5a9c7fb887f017e3fb494983d307f23f9423685b32ca9041e0818ff30f5a3fbc09e8fa1016604e47c987ab1ff204ac0808fa70c56588c39389070b2a49ec25d941b1fd5040e0a2812b02021d3c18483071f263ed405780391212242c92e80351fee1bd40818ff123c61b7c06e87170211040ea00800f1bc904067fa81071fde040c3ce87a31fe63fc418381008207041c7f781031fe9041e7fa874d05a2041c7ec8321021605047d080f70a5602cc4a8864d049e49741b982870f3e1e9c3d28ff31ff23fc418594511f6a01a442580351fed042e7ec82d11f260c340578ad912aa2434484803b1fda316c3d28ff0820f3fd4168813d02723e8407b8f93016625544868909007200ec7da8fed060e316c7f987991fe1040603482d11ed6040c0a281011f26073405786ed12120ae448393191f8901a67da8041007a00e47f68fa71f2635d47f79659019e18440348ff50202040e3d48fd882030c2435340cb9f6a3f44385810701fe032c3138ff7020604040828fa106320d5c7f5846b2c1e254492e83c7006a3fb401c8d751f25040e7fb86e901fe3fbc06985ed25be3fb40488035007a00e47d38f930c225962048c93f1282243413d80911f260c247f9887f11dd032e7e880ff1fca11b438d84830b4e0d5c93e81051fde17b439740c39f6a3fcc37280ff0e163dac66186210eb60d3490d8f930072041c11f893d127e261448689dd02163e842e986cf01863fbc23387b1094a3fe4028887f116217b47fb855102063fb408c80cb10f5042e07f8cc31f2600e47f986e5047e24fc48680ab04cd041e7da83f301da189c7fb410582023e847da80ff0e163dac7e88105020e0734376874f05723f140848de3050e054456b859482133ed41f980ed012a1f447fb410781fe35d409c8fed02a20a1c15d8c4d1f8904167da8fd102023e8407f870b1ed62b1412981cd057235d409c8fc51fda05441438c4c820303fc3858d691f2e0d642e983650cd23d2c91c8ac511723f440e6871b1d7a11b400f83d11fc903fe7ec852b008903e62368fe480d33fbc06980f91fb21c2c7fb82ab0f6a3fcc376874f06160c4c06d80d91f6a01a41f984050812100c1e083c32c7200bc07f814a81f33f6409d8f9302020c2c07c41019fb23fdc7da86e907e604043768387071201f443b93ea82033f6407cc7b51fe5034e7f780d31fee03e47f986e110fe04047da86f3057e28cc12a8f931fa21d2c08a805082033fbc7fb80f91fe61ec47fc887f02023e4c01c8051267200d2080c145025604dc080875881a73fdc0698fb507e60412069ca3301a63e4c1ac812c820b3fdc07c8ff310fe3ed40828cc31fa223bc4eb879724ba0c64373828702a104167fb80f91fe61ec47fc887f0e1607343108101915a226c31440f99ed60bc47e88309060e3e4c7da8039006a24fc071c90d012101a67b592090e163fbc7fb82ab1fb2038c3da87bb1fe63fe4376854f062621942eb8fa1026a01a418583031f6a3f441f9840519de0f047e2871b08d63fac1b4927c81c73fdc7f283e11fb23dac904870b1fde0aac3da8ff30dda153c1898df901c612f420240f79f423f4426d8ff481a70afc0a84007800e5092062c00708b102fe00383e6813f001c20c409d800e105a04cc0070fb5025e003885a8123001c6444087800e2d62041c00714b10206003818080fb001c11c4075800e0612038c0070945018e00384a680af001c2554051800e034a026c0071a8101160038248805b001c6524029800e181431482010896105c1f5849d11a213e43ed866f23a5008e0038389070617d2005c00b0cae03da00dc0070c561c9c30288e503a203d422c90cd07be45da009c2e92791001e009819500361e140d28007092a018c38d4007832a004c3c28007092a1c6a003c01b000e1a340ca8023100200a43bb4023832a069400d84c90089006e0ca80130ade1e12003c013032a1e142508629000e06540098784800f07cc24a871b10d21a3c00981950036024444d851d11ca08040d085190fc226ac90189fd2b3e001c011819b0cba1a7c014c0890286015c3c340238c5604ac01181952052430ca31830b0716435c4b190a6800f1c6c434851d11ca068410087e1012226ac90189fd2b3e18ac1ed85190d1e226c00982ab004600b448780290636))) (q (ReplayFast.packedGroup 6 0x3fbc3cc8ff100063fdc7da83f301fe0b440e68d751fda02441e3400980063fdc7da80ff0012007c7f5835702a20a1c373802d01223f42016c0ff0012007c7f5835702a200347f980c31fe20b2c3d5835f11663fe200fc0031fee00347f9887f1f6a0fcc37480ff0012007c0a882870dce01f449e8985094a119c23584b309623f4406187950d9e0b2c00e801506be047c016401f80063fdc43f80ff069a0d647e88fa108d616cca0d400d81fe0bf47e88fb500063fdc1f986e906123e4c01c8091047d000e01d846700063f4407f82f91f6a00cc7d383f1003e24fc486893d123e0bec7c9803900963fcc0188267001a02ac0fa8fa10c060d2c36796331fea1b4c3cd879908023fe40308ff08077007c49e898500063f4407f82f91f6a00cc7d383f100e224fc486891f05f63e4c01c800904ce003411088fe8067033c0b9801f127e2774486893d130a24dc35680031fa203fc17c8fb505f63e4c01c804b1fe600c43ec8f691eda3fb42a889c704ce180c054800d016202b40558fa1069600cc01d8fe501da00f423386cf05ee3fd4a84879b0f323fe44258ff0807b0edc25287c911020cac97c403b87fa57ea019c0031fa203fc17d8f9305f23ed401c801f127e2434025826701563e847f986bb0dde3fc4019879918863fd200fc0031fa203fc17c8fb505f63e4c01c804b1fe61b9400489bf27fe08fc7d3828701da1c5416f81508007012c7f982d100763ed40e680410df6000c4a8925d137e3e9c30a95008007014401d804b1fe60b44001893d007a03a405987dd283603dcb2a8fc51fd62b6c04184670836007c1fe94ac8007018c0258ff300763ed437289bf047e3e9c001871508ce595201ec2d1009600ec0e68fa10172018c3e882330082013c7da8f6b123e015c233846b0e2a3fac7d3803d2a06180c307807502c20f44017806d29f9015e031804b1fe65954001800d00ad018e02086fb00763ed401883d307e257ec30a8fa680af261448f804105a2012c01d81cd001201c411088ff1f4e05a41fe861527610146020804b1fe600ec7da86e500123f94076846d2caa000c11f893d123e261403882210102033c7d3404180963fcc168803b039a03347f680511f6a010437280ff06f200247b68fe501da11b41e392df126e24f449f85ed24f626144ee82d52caa12942aa80b501d602dc43c919d122a04fa028c03b1f6a3fb4020804b1fe61b94018800900a20f4c1fe83c725be3e9c49b893f0bda1ac493d89dd1fde21f42aa8ff90c0601847f880570f320b2c7fa86671f4202cc031965480c3212c91640518fa23fb40258ff300763ed4372874b00620144377897d1022212c3018ff9116a21f444a40519fda012c01d8ff31fe2014402bcff11f6a03fc00481510f323fd41a983591f8a03746268fa080a300ec7da804b1fe600c407f8287071a3b8430187992bf620340078ab11fe900ee028803b1fd901460258ff301fe0c147c986fd0e9600c402a80cf0ee23e9c48c8fe51b0e3b5c04d828705663fc47e287ad0e0a1e6435a8fef1fea3e8400786688077012c7f980ff060a3e4c05780310dc600ec06a8097138e241c301927b145203e4b2a404b81fe0c1c37a80ff0096039c7e8404b9f6a1bd401880ff06123e4c01c80af00963f94076846d01ca058c7d3876f019e1d0c7f6806105b5012e7da86f500621dbc3e8823301fe0c247c980af05a21bd401880090d8a1d0c3a78ff500a23f140258ff10f463fbc02b893724f60b6c07b87b308ce0d445158fea80af1d443628629007219ac36f82870e4e0f4c24e815124760474281805d0131012e37a803101fe012c3a440518e9e3fd407f83091f2602bc16c80e312a9012e42584350b563fe2018c0ff001221dc0188ff100960bf418386f51116126c1848fd11f6a3fe47c987a100723fd402885b90e2e3f1406e82cb0cd6054449b83590d5e3e82028cfb51fca03b423684610dbd012e43b80ff1fe6012c18282f91f263f44057874b017e00847f6404b9fe600c47f88f6b1f6a01447e881cd00ae221444691df0f321eb47fa8fef00c621dc004819107e249340258fa680c703fc7b5846708d611b47f58fe5097622cc1ab850b0b9e1a6ca7e405780623fc402b8ff280a33fcc0188ff100a2015e3d58ff880a33dac442888d06c608c40188ff101fe00243cc87ad1fea3fbc3ad834d05ee05441658fc10e2e172c1da848101da1012018c6ef01fe0024028803100d201ac17e8c67060e126c7e88f93019602bc7fa805712fe49ec16c80f71f2e3f1202bcfb510ee018c02b846701da0fc438a8fa680d71a3c44c883f0eae2194385809480d300c4028884b1116236c7f9806901ea4a3402e80991fe901a6018887701fe0a1c15f8fb50dca01f407683f11f4e1c5406784671fda5474031403180a21a3c37780ff00123dac018801300d2212c4458885279203d4362870b0e220a1c15f838d0a363fd47e28feb00d60d8c17d82f71f2604a423e822b0b9a3e82035cfb51fa207341328d75126e05f47f640698a5e3fe2009c86311b6003c009403180a21a3c07f805d0062067446d800f26120bf41838749034e3fe4035838d1fa23f147fa88d706662ada018c05101ae1a3c377806900623fe417787ed01460aac11e403181fe00240a8805101ae3fb437788771096222c94680310d823fcc7fa87110e8a) (q (ReplayFast.packedGroup 6 0xb44450899b002218a424e8405002e41ecae3810d072a172405340118efa004c256865d00be00440e081ad0d1e08ec0118cbd2b4a080430687bf07ca0e543b1870d03a5002e15580011dda197410c849f001618a434795a507ca1b5a005ceed00661edc10c849f096a233c15580010cba0e2401881750efa495c50e88a112b6110c83d8301010a002c1ca808f0b920c740a380a7040203a40868025068a096c0154035893a1012019ceed0cba1fac01a40019dda1974315803302ea00dc1008455007212c424980010c522dc43db40398432127c776803900e61eda01cc62b006e080401981750432072c24f81c1012500de01981750c563bb4007823b0f6e010c88380370382006c1468092806f08ec01ac4930c5100ce31580330062146c314820108aa3bb432e82190fd6127c3db8001003900c610c80311dd900ce776823b0c520864018c493003a127a000c2010e4a235c44f949710c205ac50d8a1d0bc2285400089bd13360174323891d0c0e1f64a43804c805304440ba40279bea1c6a012c4670561008e148871a803b5b2c38d401bacfe1c6a00cc78f0e35005ea51871a8027080c38d401183ce1c6a005c4670a15002627d871a800f0e34151969109c20b840174005837606e2001c2e50e35000600180110002000c06b80d10142002c568862b01ba4ab455381d12516594c35d80048003000c02d805d01ae03440058013071a3acc00082c9004e001c37b876f06261a3c1b685ff0012013c92680bb2041004e00180d701a2002c1658aa7036206bc14286bb03a200160d88053019e281c75b800508090026064830c800f002c00440038016001c3478003004a004c0ce800905360c5c13f814301b6404c52380d90bb20b248f984c71ade3f041ad80f304c212ba009c0070016000c012868f0bca15343b186f709361dc407e80150032005c02780530bf61944384830d0e0624a410087d903ca22242b4840500260bbc854803d1f9211fc16f847501c2008c0a1401380260d0c80687170591000e00380030dee1dc490c80fc8007000c560801b071a001c00185d9030e239407a862b0e4e051403d800b004a3eec80b83f3080a186c0628ff08037000c1bc801b02a20a1c003819d0d1e21dc00580250ee2404c56086c30db24f1c37d8ab10ca2019c461811b23e6080400e802901821932014c71b0442123c0438405255a055a00ed1cd1fba445c01a89e50a4e084a00dc003000e0674347800b028604ac09c813320261dc4242822b0c5607344b686bb0d7a1bec14091f32845000e003819d06f201240298003028604ac0a2862b04760bbc01440038016013c0e680530092005c00c8007033a000c1a3834905be0d2c1c6862b0e4e01ec00e80fd1252019c38184051f920bbc00d866c803b014c024804f00161bc406f8fab1f4a3e6401b8fca8007002c02781cd002a001c34780030d7a1bec8f982f68007014c0248019000e06741bc85e50a9a03f449480670e06101410082ef0fb21c8c80789e51fba2ad404f808700f2000a004c31704fe013c0bb4007808600cc1bc80070092014c004814300610026003804f008600cc1bc86290bca002c2a6801d0c560544393807b001235ac4f287c30ec6073402282df02d900760038053009e00cc1bc86290bca002c2a6801d0fb21bec07e803b039a1d8c01f820116e600e201fc8d1007b1c8c9ef8ec080771bec07e87d9071a014c00a83790c52153401c8b730402234439193df143627943e18fdd10f21de4022817503c2124c3db871b05ce048488340398042101200ec00700a6002c01f805300161022003c0330c52002c3b88ac10d861bdc37d868d0ca2148400e81cd008a127424984050e36064c0c682e505be00bc003815302a2088401d8113007100ee01c82e50766253423a84bc800f002c3b886f7003a0734314804509261c6c172849d15821a342fd86fb0db21b0c8098033028604ac09e8a110c56031c393800710fe427c24f4007a0b64454003909c803b1dc437d8ac10d1a17ec37b90130066002c09c8a4702a649348ef8045003a194434685210d861af435d862911aa127424984050e36064c4378125007619bc42b863b24022ac41c683530e5100ee8e58361052d00e610c808c8067002c01986f70de20c5c13f804f017a493409782a680671dc40278814806304ac0a2862b00531c9c05381752b9e1dfc24f85af0c6a2002005c6ff00aa1dc42f4800b0023004402d4021893a0112008ceed0089002e47e868d0dfe01543b8800b01ae5692005c01125261bfc02a8771001600c4100400b91fa004494986ff00aa00843148771008e062c067868d072a101411688310fbe002c33784370c521014225849d2b4a41ec3c1805b00ba1e1c7758aa701de027418a909680170044010862911a210143ef883125261bfc02a800b11fa1dc402380cf15aa28248d591d100ba029404e802928ea057c2424031872a026c94580590581004647e8eb7002100b627f871a80231bfc02a877111fa059c120862b0022007e0228453100100462f493fd00ee000a006c01d02b100262c386230b15000e07f8009060a3e4c1838ff305f23f443a580031fee21fc05780bf1fda0044314400980063fdc7da83f30dd203fc0068ff310fe00247fa8745003e3f4417d8f93007239f411f401f801a3fcc0048ff50f3a) (ReplayFast.packedGroup 4 0x2280010006002446b800b000a18a4400868f08ae022439180070f6e205c3f389fb0822525c52580288013000c40786288003000424f4007833a58746b085a90ec61f642f289f480030004ad58005800618a434795a50cba022411d8b71028608043db806f014d000e0228493000606fc0228001000e04ac315801f000a127c0a2817511aa07040068093002250ec25b8413225200b43db4007800e0114249804510ee453c46a91950002000c0e08009005a024c0ba87b70cde10f41c0877d0cb6455c2428143021d0036001804511aa0704013809308261eda003c0031d920112002c045042e000e400804500020aac00182012d32127c83d800d0602022c03f802f031200d2001c65d05560114000800f0026000c032812b010a06c48a78511006a0014ae380d9000d000e02282ab0026127c00787b70002235431583850042101400280d90006051407d8131029a05242f281430e4e171c0534003808a0004155800f0f6e18ac0108405000a004c24f865d11aa05d4547877d143a266c078869f0cee19e424980030031004e000800d000a00d2006c015035a0032008c17504ba024a005c0450003441c00582ab00023bb432e8389003a01cc0e0801b00be05d43db809301d23f5c40d845d143a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41016 : (runProg 6 (evenMask 217) (s41016,get4 s41016 0) p41016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h38 h56 h78 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2989,Z6859,(R u1 Z3 1)⟩,⟨Z764,Z3861,Z764,Z764⟩,⟨(R (R Z1354 u92 92) u94 94),Z4923,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5353,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z173,(R u30 Z3178 30),(R Z7108 u92 92),Z173⟩,⟨Z985,(R Z4180 u78 78),Z985,Z985⟩,⟨Z1510,Z5015,Z1510,Z1510⟩,⟨(R u109 Z2327 109),Z5511,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z332,Z3331,(R Z7445 u92 92),Z332⟩,⟨Z1128,Z4692,Z1128,Z1128⟩,⟨Z1615,(R Z5121 u78 78),Z1615,Z1615⟩,⟨Z2575,(R (R Z5664 u38 38) u102 102),Z2575,Z2575⟩⟩,⟨⟨Z480,Z3599,Z7709,Z480⟩,⟨(R u56 Z1210 56),Z4815,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1853,(R (R Z5227 u38 38) u102 102),Z1853,Z1853⟩,⟨Z2802,(R Z6538 u92 92),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 Z3033 107),Z6889,(R u65 Z26 65)⟩,⟨(R u16 Z794 16),Z3886,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1400,Z4945,Z1400,Z1400⟩,⟨(R u43 Z2211 43),(R (R Z5390 u38 38) u102 102),(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z190,Z3220,Z7170,Z190⟩,⟨Z1002,(R (R (R Z4338 u22 22) u38 38) u102 102),Z1002,Z1002⟩,⟨(R u30 Z1538 30),(R Z5057 u78 78),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z5540,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z351,Z3418,Z7504,Z351⟩,⟨Z1152,Z4750,Z1152,Z1152⟩,⟨Z1632,(R Z5147 u78 78),Z1632,Z1632⟩,⟨(R u56 Z2633 56),Z5723,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z511 u78 78),Z3653,(R Z7761 u92 92),(R Z511 u78 78)⟩,⟨(R Z1249 u120 120),Z4837,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1878,Z5256,Z1878,Z1878⟩,⟨(R u56 Z2845 56),(R Z6738 u92 92),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3076,Z6974,(R u1 Z45 1)⟩,⟨Z920,(R Z4052 u78 78),Z920,Z920⟩,⟨Z1421,Z4966,Z1421,Z1421⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R Z5435 u22 22) u38 38) u102 102),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3263 u111 111),Z7235,(R u65 Z231 65)⟩,⟨Z1031,Z4428,Z1031,Z1031⟩,⟨Z1582,(R Z5078 u78 78),Z1582,Z1582⟩,⟨(R u113 Z2509 113),Z5584,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z3496,Z7607,Z380⟩,⟨Z1168,(R Z4769 u22 22),Z1168,Z1168⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5172 u78 78),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2680 u120 120),Z5773,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u16 Z570 16),Z3735,Z7833,(R u16 Z570 16)⟩,⟨Z1287,Z4861,Z1287,Z1287⟩,⟨Z2006,(R (R Z5285 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u56 Z2865 56),Z6793,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 Z3121 45),Z7030,(R u65 Z115 65)⟩,⟨Z957,(R (R Z4132 u22 22) u78 78),Z957,Z957⟩,⟨Z1437,Z4990,Z1437,Z1437⟩,⟨(R u107 Z2277 107),(R Z5470 u22 22),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z296 u102 102),Z3297,Z7287,(R Z296 u102 102)⟩,⟨Z1071,Z4568,Z1071,Z1071⟩,⟨Z1599,(R Z5102 u78 78),Z1599,Z1599⟩,⟨(R u49 Z2527 49),Z5615,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z406,Z3546,Z7664,Z406⟩,⟨Z1188,(R (R Z4791 u38 38) u102 102),Z1188,Z1188⟩,⟨Z1781,(R Z5208 u22 22),Z1781,Z1781⟩,⟨Z2731,(R (R Z5836 u38 38) u102 102),Z2731,Z2731⟩⟩,⟨⟨(R u45 Z634 45),Z3826,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1314 30),(R Z4905 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2047 u111 111),(R Z5324 u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2962,Z6825,Z2962,Z2962⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2993,Z6866,(R u1 Z9 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z3866,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1359 u92 92) u94 94),Z4928,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2177,Z5362,Z2177,Z2177⟩⟩,⟨⟨Z177,Z3189,Z7114,Z177⟩,⟨Z990,(R (R Z4224 u38 38) u102 102),Z990,Z990⟩,⟨(R Z1516 u94 94),(R (R Z5021 u38 38) u102 102),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2336 45),Z5515,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z336,Z3373,(R Z7452 u92 92),Z336⟩,⟨Z1137,Z4734,Z1137,Z1137⟩,⟨Z1619,(R Z5127 u78 78),Z1619,Z1619⟩,⟨(R u49 Z2590 49),(R (R Z5680 u38 38) u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z488,Z3606,Z7732,Z488⟩,⟨(R u56 Z1221 56),Z4819,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1862,Z5236,Z1862,Z1862⟩,⟨Z2830,Z6677,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z3042 107),Z6915,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z3992 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1407 u92 92),Z4951,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2222 43),(R (R Z5396 u38 38) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z194,Z3236,Z7201,Z194⟩,⟨Z1006,(R Z4366 u22 22),Z1006,Z1006⟩,⟨(R u30 (R Z1544 u22 22) 30),(R Z5061 u78 78),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u49 Z2491 49),Z5549,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3460,(R Z7523 u92 92),(R u16 Z355 16)⟩,⟨Z1156,(R Z4754 u78 78),Z1156,Z1156⟩,⟨(R u30 Z1638 30),(R Z5154 u78 78),(R u30 Z1638 30),(R u30 Z1638 30)⟩,⟨Z2648,(R (R Z5730 u38 38) u102 102),Z2648,Z2648⟩⟩,⟨⟨(R u43 Z531 43),Z3683,(R Z7767 u92 92),(R u43 Z531 43)⟩,⟨(R Z1253 u120 120),(R (R Z4841 u38 38) u102 102),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1884,Z5265,Z1884,Z1884⟩,⟨(R u56 Z2850 56),Z6758,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3083,(R Z6993 u92 92),(R u65 Z65 65)⟩,⟨Z924,Z4082,Z924,Z924⟩,⟨Z1425,Z4970,Z1425,Z1425⟩,⟨(R u43 Z2246 43),(R Z5443 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3268,Z7246,(R u65 Z239 65)⟩,⟨Z1038,Z4492,Z1038,Z1038⟩,⟨Z1586,(R Z5085 u78 78),Z1586,Z1586⟩,⟨(R u113 Z2513 113),(R (R Z5590 u38 38) u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z386,Z3503,Z7638,Z386⟩,⟨Z1176,Z4773,Z1176,Z1176⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5191 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2687 49),Z5788,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3765,Z7843,(R u16 Z584 16)⟩,⟨Z1301,Z4874,Z1301,Z1301⟩,⟨Z2021,(R (R Z5291 u38 38) u102 102),Z2021,Z2021⟩,⟨(R u49 Z2911 49),Z6800,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z3141 109),Z7068,(R u65 Z125 65)⟩,⟨Z962,(R Z4146 u78 78),Z962,Z962⟩,⟨(R u30 Z1467 30),Z4999,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2306 45),(R (R (R Z5481 u22 22) u38 38) u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z300,(R u112 Z3309 112),Z7403,Z300⟩,⟨Z1078,(R (R Z4592 u38 38) u102 102),Z1078,Z1078⟩,⟨Z1603,(R Z5106 u78 78),Z1603,Z1603⟩,⟨(R u49 Z2531 49),Z5623,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3557,Z7675,(R u65 Z440 65)⟩,⟨Z1192,(R Z4799 u22 22),Z1192,Z1192⟩,⟨(R u107 Z1815 107),(R Z5212 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2759 u22 22) u38 38),(R Z5989 u92 92),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨(R u109 Z663 109),Z3830,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1319 30),(R Z4909 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2056,Z5330,Z2056,Z2056⟩,⟨Z2971,Z6838,Z2971,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2997,Z6872,(R u1 Z18 1)⟩,⟨(R u16 Z779 16),Z3875,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1365,Z4935,Z1365,Z1365⟩,⟨Z2199,Z5370,Z2199,Z2199⟩⟩,⟨⟨Z182,Z3201,(R Z7129 u92 92),Z182⟩,⟨Z994,Z4270,Z994,Z994⟩,⟨(R u30 Z1522 30),(R (R Z5029 u38 38) u102 102),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2361 109),Z5521,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z343,Z3382,Z7475,Z343⟩,⟨Z1144,Z4738,Z1144,Z1144⟩,⟨Z1623,(R Z5136 u78 78),Z1623,Z1623⟩,⟨(R u113 Z2605 113),Z5705,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z3620,(R Z7745 u92 92),Z500⟩,⟨Z1230,Z4826,Z1230,Z1230⟩,⟨Z1867,Z5245,Z1867,Z1867⟩,⟨(R Z2835 u120 120),Z6719,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3052,Z6941,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4008,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1411 u92 92),(R Z4955 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2229 107),(R Z5419 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u1 Z201 1),Z3242,Z7214,(R u1 Z201 1)⟩,⟨Z1014,Z4378,Z1014,Z1014⟩,⟨Z1574,(R Z5066 u78 78),Z1574,Z1574⟩,⟨(R u49 Z2496 49),Z5556,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3465,(R Z7530 u92 92),(R u16 Z361 16)⟩,⟨Z1160,(R Z4758 u78 78),Z1160,Z1160⟩,⟨(R u16 Z1642 16),(R Z5162 u78 78),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2664,Z5752,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z548 107),Z3708,Z7803,(R u107 Z548 107)⟩,⟨Z1275,Z4848,Z1275,Z1275⟩,⟨Z1888,Z5270,Z1888,Z1888⟩,⟨(R u56 Z2854 56),Z6781,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3099,Z7011,(R u65 Z69 65)⟩,⟨Z930,Z4096,Z930,Z930⟩,⟨Z1429,Z4977,Z1429,Z1429⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z5453 u22 22),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R Z268 u22 22),(R u56 Z3275 56),(R Z7255 u92 92),(R Z268 u22 22)⟩,⟨Z1042,Z4516,Z1042,Z1042⟩,⟨Z1590,(R (R Z5089 u22 22) u78 78),Z1590,Z1590⟩,⟨(R u113 Z2517 113),Z5599,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z395,Z3521,(R Z7646 u92 92),Z395⟩,⟨Z1180,Z4782,Z1180,Z1180⟩,⟨(R Z1754 u38 38),Z5197,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2712 113),(R (R Z5795 u38 38) u102 102),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3794,Z7848,(R (R Z612 u80 80) u92 92)⟩,⟨Z1306,(R (R Z4880 u38 38) u102 102),Z1306,Z1306⟩,⟨Z2029,Z5311,Z2029,Z2029⟩,⟨(R u113 Z2928 113),(R Z6808 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 Z3150 109),Z7083,(R u65 Z130 65)⟩,⟨Z970,(R Z4156 u78 78),Z970,Z970⟩,⟨(R u30 Z1475 30),(R (R Z5004 u38 38) u102 102),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2312 45),(R (R (R Z5487 u22 22) u38 38) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z310,Z3319,(R Z7424 u92 92),Z310⟩,⟨Z1090,(R (R Z4626 u38 38) u102 102),Z1090,Z1090⟩,⟨Z1607,(R Z5112 u78 78),Z1607,Z1607⟩,⟨(R u113 Z2551 113),(R (R Z5630 u38 38) u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z455,Z3577,Z7682,Z455⟩,⟨Z1196,(R Z4803 u22 22),Z1196,Z1196⟩,⟨(R u107 Z1828 107),(R Z5216 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2782 u120 120),Z6006,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),Z3843,(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨(R u30 Z1324 30),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u112 Z2084 112),Z5339,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z2976,(R Z6843 u92 92),Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u43 Z3009 43),Z6877,(R u65 Z22 65)⟩,⟨(R u16 Z785 16),Z3882,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1385,Z4940,Z1385,Z1385⟩,⟨Z2203,Z5379,Z2203,Z2203⟩⟩,⟨⟨Z186,(R Z3208 u94 94),(R Z7136 u92 92),Z186⟩,⟨Z998,Z4308,Z998,Z998⟩,⟨(R u30 Z1529 30),(R (R Z5035 u38 38) u102 102),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u112 Z2475 112),Z5530,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z347,Z3412,Z7482,Z347⟩,⟨Z1148,Z4742,Z1148,Z1148⟩,⟨(R u30 Z1627 30),(R Z5141 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2616 113),Z5715,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3637,(R Z7755 u92 92),(R Z507 u78 78)⟩,⟨Z1238,(R (R Z4830 u38 38) u102 102),Z1238,Z1238⟩,⟨Z1874,Z5249,Z1874,Z1874⟩,⟨(R u56 Z2841 56),Z6726,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3070,Z6958,(R u1 Z41 1)⟩,⟨(R Z905 u22 22),Z4040,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1417,(R Z4959 u22 22),Z1417,Z1417⟩,⟨(R u107 Z2234 107),(R Z5430 u22 22),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3258 u111 111),Z7227,(R u65 Z221 65)⟩,⟨Z1021,Z4414,Z1021,Z1021⟩,⟨Z1578,(R Z5074 u78 78),Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R (R Z5564 u38 38) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3489,Z7554,(R u16 Z367 16)⟩,⟨Z1164,(R Z4765 u78 78),Z1164,Z1164⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z5166 u38 38) u78 78) u102 102),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R Z2675 u120 120),(R (R Z5765 u38 38) u102 102),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z3716,Z7812,(R u107 Z557 107)⟩,⟨Z1281,Z4857,Z1281,Z1281⟩,⟨(R u109 Z1931 109),Z5276,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2859 56),Z6787,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨Z88,(R Z3103 u92 92),Z7022,Z88⟩,⟨Z934,Z4120,Z934,Z934⟩,⟨Z1433,Z4981,Z1433,Z1433⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z5461 u22 22),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z276,Z3291,Z7282,Z276⟩,⟨(R Z1065 u22 22),Z4548,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1594,(R (R Z5096 u22 22) u78 78),Z1594,Z1594⟩,⟨Z2522,Z5607,Z2522,Z2522⟩⟩,⟨⟨Z402,Z3536,(R Z7650 u92 92),Z402⟩,⟨Z1184,Z4787,Z1184,Z1184⟩,⟨Z1772,Z5201,Z1772,Z1772⟩,⟨(R u113 Z2719 113),(R (R Z5825 u38 38) u102 102),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3814,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1310,Z4901,Z1310,Z1310⟩,⟨Z2041,(R Z5316 u22 22),Z2041,Z2041⟩,⟨Z2946,(R Z6819 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z159,(R u30 Z3167 30),Z7091,Z159⟩,⟨Z981,(R (R (R Z4160 u38 38) u78 78) u102 102),Z981,Z981⟩,⟨Z1505,Z5010,Z1505,Z1505⟩,⟨(R u109 Z2317 109),(R Z5507 u22 22),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z328,Z3324,Z7433,Z328⟩,⟨Z1122,(R (R Z4644 u38 38) u102 102),Z1122,Z1122⟩,⟨Z1611,(R Z5116 u78 78),Z1611,Z1611⟩,⟨(R u113 Z2555 113),Z5653,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z472,Z3582,(R Z7694 u92 92),Z472⟩,⟨Z1201,(R Z4811 u22 22),Z1201,Z1201⟩,⟨Z1841,Z5222,Z1841,Z1841⟩,⟨Z2787,(R Z6454 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z724,Z3854,Z724,Z724⟩,⟨Z1341,(R Z4919 u78 78),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5346,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2984,(R Z6847 u92 92),Z2984,Z2984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2990,Z6860,(R u1 Z4 1)⟩,⟨Z767,Z3862,Z767,Z767⟩,⟨(R (R Z1355 u92 92) u94 94),Z4924,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2155,(R (R Z5355 u38 38) u102 102),Z2155,Z2155⟩⟩,⟨⟨Z174,Z3179,Z7110,Z174⟩,⟨Z986,(R Z4184 u78 78),Z986,Z986⟩,⟨(R Z1513 u94 94),Z5018,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5512,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z333,Z3337,(R Z7448 u92 92),Z333⟩,⟨Z1131,Z4730,Z1131,Z1131⟩,⟨Z1616,(R Z5124 u78 78),Z1616,Z1616⟩,⟨(R u49 Z2576 49),Z5669,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z483,Z3601,Z7723,Z483⟩,⟨(R u56 Z1211 56),Z4816,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1856,Z5232,Z1856,Z1856⟩,⟨Z2807,(R Z6549 u92 92),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u107 Z3035 107),(R Z6891 u92 92),(R u65 Z27 65)⟩,⟨(R (R u16 Z800 16) u48 48),Z3976,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨Z1401,Z4946,Z1401,Z1401⟩,⟨(R u43 Z2212 43),(R (R Z5391 u38 38) u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z191,Z3232,Z7191,Z191⟩,⟨Z1003,(R (R (R Z4340 u22 22) u38 38) u102 102),Z1003,Z1003⟩,⟨(R u30 (R Z1540 u22 22) 30),(R (R Z5058 u22 22) u78 78),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z5541,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z352,Z3432,Z7507,Z352⟩,⟨Z1153,(R Z4751 u78 78),Z1153,Z1153⟩,⟨(R u16 Z1633 16),(R (R (R Z5149 u38 38) u78 78) u102 102),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u56 Z2645 56),(R (R Z5725 u38 38) u102 102),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z512,Z3654,(R Z7762 u92 92),Z512⟩,⟨(R Z1250 u120 120),Z4838,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1879,Z5257,Z1879,Z1879⟩,⟨(R u56 Z2846 56),Z6742,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3077,Z6977,(R u65 Z62 65)⟩,⟨Z921,Z4060,Z921,Z921⟩,⟨Z1422,Z4967,Z1422,Z1422⟩,⟨Z2242,(R Z5437 u22 22),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z232 65),Z3264,Z7236,(R u65 Z232 65)⟩,⟨Z1034,Z4472,Z1034,Z1034⟩,⟨Z1583,(R Z5079 u78 78),Z1583,Z1583⟩,⟨(R u113 Z2510 113),Z5586,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z382,Z3498,Z7631,Z382⟩,⟨Z1172,Z4770,Z1172,Z1172⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5176 u78 78),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨Z2681,Z5778,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z576 16),Z3737,Z7834,(R u16 Z576 16)⟩,⟨Z1290,Z4866,Z1290,Z1290⟩,⟨Z2017,(R (R Z5286 u38 38) u102 102),Z2017,Z2017⟩,⟨(R u56 Z2866 56),Z6794,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3134 109),Z7031,(R u65 Z116 65)⟩,⟨Z958,(R Z4136 u78 78),Z958,Z958⟩,⟨Z1438,Z4992,Z1438,Z1438⟩,⟨(R u107 Z2278 107),(R Z5472 u22 22),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R u112 Z3300 112),Z7291,(R (R Z297 u78 78) u102 102)⟩,⟨Z1072,Z4584,Z1072,Z1072⟩,⟨Z1600,(R Z5103 u78 78),Z1600,Z1600⟩,⟨(R u49 Z2528 49),Z5616,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3547,Z7672,(R u1 Z414 1)⟩,⟨Z1189,Z4796,Z1189,Z1189⟩,⟨(R Z1782 u102 102),(R Z5209 u22 22),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2734,(R (R Z5837 u38 38) u102 102),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z657 109),Z3827,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1315,(R (R Z4906 u22 22) u78 78),Z1315,Z1315⟩,⟨(R Z2048 u111 111),Z5327,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2965,Z6828,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2994,Z6869,(R u1 Z11 1)⟩,⟨(R (R Z775 u80 80) u111 111),Z3868,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1360,(R (R Z4929 u38 38) u102 102),Z1360,Z1360⟩,⟨Z2178,Z5363,Z2178,Z2178⟩⟩,⟨⟨Z178,Z3195,Z7115,Z178⟩,⟨Z991,Z4248,Z991,Z991⟩,⟨(R Z1517 u94 94),Z5023,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2339 45),Z5518,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z340,Z3375,Z7463,Z340⟩,⟨Z1140,Z4735,Z1140,Z1140⟩,⟨Z1620,(R Z5128 u78 78),Z1620,Z1620⟩,⟨(R u113 Z2602 113),(R (R Z5681 u38 38) u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z489,Z3608,(R Z7741 u92 92),Z489⟩,⟨(R Z1222 u22 22),Z4823,(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1863,Z5237,Z1863,Z1863⟩,⟨Z2831,Z6685,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u107 Z3044 107),Z6916,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3997,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1408 u92 92),(R Z4952 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),Z5401,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3237,Z7203,(R u1 Z195 1)⟩,⟨Z1007,(R Z4368 u22 22),Z1007,Z1007⟩,⟨(R u30 (R Z1545 u22 22) 30),(R Z5062 u78 78),(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u49 Z2492 49),Z5550,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z356,Z3462,(R Z7526 u92 92),Z356⟩,⟨Z1157,(R Z4755 u78 78),Z1157,Z1157⟩,⟨(R u30 (R u16 Z1639 16) 30),(R Z5155 u78 78),(R u30 (R u16 Z1639 16) 30),(R u30 (R u16 Z1639 16) 30)⟩,⟨Z2652,(R (R Z5731 u38 38) u102 102),Z2652,Z2652⟩⟩,⟨⟨(R u107 Z542 107),Z3684,(R Z7768 u92 92),(R u107 Z542 107)⟩,⟨Z1254,Z4842,Z1254,Z1254⟩,⟨Z1885,Z5266,Z1885,Z1885⟩,⟨(R u56 Z2851 56),Z6759,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3089,(R Z6996 u92 92),(R u65 Z66 65)⟩,⟨Z926,Z4084,Z926,Z926⟩,⟨Z1426,(R (R Z4971 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u43 Z2250 43),(R Z5444 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z244,(R u56 Z3269 56),Z7247,Z244⟩,⟨(R Z1039 u92 92),Z4508,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1587,(R Z5086 u78 78),Z1587,Z1587⟩,⟨(R u113 Z2514 113),Z5595,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z389,Z3512,Z7639,Z389⟩,⟨Z1177,Z4774,Z1177,Z1177⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2688 49),(R (R Z5789 u38 38) u102 102),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z589,Z3769,Z7845,Z589⟩,⟨Z1302,Z4875,Z1302,Z1302⟩,⟨Z2025,Z5300,Z2025,Z2025⟩,⟨Z2916,Z6801,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z3143 109),Z7071,(R u65 Z126 65)⟩,⟨Z967,(R Z4148 u78 78),Z967,Z967⟩,⟨(R u30 Z1468 30),Z5000,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2307 45),(R (R (R Z5482 u22 22) u38 38) u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z303,(R Z3312 u120 120),Z7406,Z303⟩,⟨Z1083,Z4616,Z1083,Z1083⟩,⟨Z1604,(R (R (R Z5107 u38 38) u78 78) u102 102),Z1604,Z1604⟩,⟨(R u49 Z2532 49),(R (R Z5625 u38 38) u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3559,Z7678,(R u65 Z443 65)⟩,⟨Z1193,(R Z4800 u22 22),Z1193,Z1193⟩,⟨(R u107 Z1818 107),(R Z5213 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2769,(R Z5990 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u109 Z664 109),Z3831,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1320 30),(R Z4910 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u56 Z2059 56),Z5331,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2972,(R Z6840 u92 92),Z2972,Z2972⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2998,Z6873,(R u65 Z19 65)⟩,⟨(R u16 Z780 16),Z3878,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1371,Z4936,Z1371,Z1371⟩,⟨Z2200,Z5371,Z2200,Z2200⟩⟩,⟨⟨Z183,Z3205,(R Z7132 u92 92),Z183⟩,⟨Z995,Z4272,Z995,Z995⟩,⟨(R u30 Z1523 30),(R (R Z5030 u38 38) u102 102),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5522,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z344,Z3385,Z7476,Z344⟩,⟨(R Z1145 u94 94),Z4739,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1624,(R Z5137 u78 78),Z1624,Z1624⟩,⟨(R u113 Z2612 113),Z5707,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z3632,(R Z7747 u92 92),Z501⟩,⟨Z1232,Z4827,Z1232,Z1232⟩,⟨Z1869,Z5246,Z1869,Z1869⟩,⟨(R Z2836 u120 120),(R Z6721 u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3063,(R Z6949 u92 92),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4012,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1414,(R Z4956 u22 22),Z1414,Z1414⟩,⟨(R u107 Z2230 107),(R Z5420 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3246,(R Z7217 u92 92),(R u1 Z206 1)⟩,⟨Z1016,Z4386,Z1016,Z1016⟩,⟨Z1575,(R Z5070 u78 78),Z1575,Z1575⟩,⟨(R u49 Z2497 49),Z5557,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3467,Z7541,(R u16 Z362 16)⟩,⟨Z1161,(R Z4759 u78 78),Z1161,Z1161⟩,⟨Z1643,(R Z5163 u78 78),Z1643,Z1643⟩,⟨Z2669,(R (R Z5753 u38 38) u102 102),Z2669,Z2669⟩⟩,⟨⟨(R u107 Z551 107),Z3710,Z7808,(R u107 Z551 107)⟩,⟨Z1276,Z4849,Z1276,Z1276⟩,⟨Z1889,Z5271,Z1889,Z1889⟩,⟨(R u56 Z2855 56),Z6782,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3100 u92 92),Z7013,(R u65 Z70 65)⟩,⟨Z931,Z4100,Z931,Z931⟩,⟨Z1430,Z4978,Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R Z5454 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3277,(R Z7256 u92 92),(R (R Z271 u22 22) u38 38)⟩,⟨Z1062,Z4518,Z1062,Z1062⟩,⟨Z1591,(R (R Z5090 u22 22) u78 78),Z1591,Z1591⟩,⟨(R u113 Z2518 113),(R (R Z5600 u38 38) u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z398,Z3522,(R Z7647 u92 92),Z398⟩,⟨Z1181,Z4783,Z1181,Z1181⟩,⟨Z1755,Z5198,Z1755,Z1755⟩,⟨(R u113 Z2713 113),(R (R Z5817 u38 38) u102 102),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3797,Z7852,(R Z613 u80 80)⟩,⟨Z1307,(R (R Z4881 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2032,Z5312,Z2032,Z2032⟩,⟨(R u113 Z2934 113),Z6810,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z139,(R u109 Z3151 109),(R Z7085 u92 92),Z139⟩,⟨Z971,(R (R (R Z4157 u38 38) u78 78) u102 102),Z971,Z971⟩,⟨Z1477,Z5005,Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z5491 u22 22),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z320,Z3320,Z7428,Z320⟩,⟨Z1091,(R (R Z4628 u38 38) u102 102),Z1091,Z1091⟩,⟨Z1608,(R Z5113 u78 78),Z1608,Z1608⟩,⟨(R u113 Z2552 113),(R (R Z5631 u38 38) u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3578,Z7686,Z459⟩,⟨Z1197,(R (R (R Z4805 u22 22) u38 38) u102 102),Z1197,Z1197⟩,⟨Z1833,(R Z5219 u22 22),Z1833,Z1833⟩,⟨(R (R Z2783 u102 102) u120 120),Z6007,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),Z3845,(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨(R u30 Z1325 30),(R Z4914 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u112 Z2093 112),Z5343,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z2978,(R Z6844 u92 92),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z3018 43),Z6882,(R u65 Z23 65)⟩,⟨(R u16 Z788 16),Z3883,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1397,Z4941,Z1397,Z1397⟩,⟨Z2204,Z5381,Z2204,Z2204⟩⟩,⟨⟨Z187,(R Z3209 u94 94),Z7151,Z187⟩,⟨Z999,(R Z4328 u22 22),Z999,Z999⟩,⟨(R u30 Z1531 30),Z5054,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u112 Z2478 112),Z5531,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z348,Z3413,Z7483,Z348⟩,⟨Z1149,(R (R Z4743 u38 38) u102 102),Z1149,Z1149⟩,⟨(R u30 (R u16 Z1628 16) 30),(R Z5142 u78 78),(R u30 (R u16 Z1628 16) 30),(R u30 (R u16 Z1628 16) 30)⟩,⟨(R u113 Z2617 113),Z5716,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3639,(R Z7756 u92 92),(R Z508 u78 78)⟩,⟨Z1239,Z4831,Z1239,Z1239⟩,⟨Z1875,(R (R Z5250 u38 38) u102 102),Z1875,Z1875⟩,⟨(R u56 Z2842 56),Z6730,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3073,Z6966,(R u1 Z42 1)⟩,⟨(R Z906 u22 22),Z4042,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1418,(R Z4963 u22 22),Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R Z5431 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3260 u111 111),(R Z7228 u92 92),(R u65 Z225 65)⟩,⟨Z1022,Z4416,Z1022,Z1022⟩,⟨Z1579,(R Z5075 u78 78),Z1579,Z1579⟩,⟨(R u113 Z2506 113),(R (R Z5565 u38 38) u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z369,Z3491,Z7558,Z369⟩,⟨Z1165,(R Z4766 u78 78),Z1165,Z1165⟩,⟨(R (R Z1673 u92 92) u94 94),(R (R (R Z5169 u38 38) u78 78) u102 102),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2676 u120 120),(R (R Z5766 u38 38) u102 102),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),Z3718,Z7816,(R u107 Z558 107)⟩,⟨Z1283,Z4858,Z1283,Z1283⟩,⟨(R u109 Z1936 109),(R (R Z5277 u38 38) u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2860 56),Z6788,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3104 u92 92),Z7027,(R u1 Z89 1)⟩,⟨Z936,(R Z4124 u78 78),Z936,Z936⟩,⟨Z1434,(R (R Z4983 u38 38) u102 102),Z1434,Z1434⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z5463 u22 22),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z285,(R u112 Z3293 112),Z7283,Z285⟩,⟨(R Z1067 u22 22),Z4552,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1595,(R (R Z5099 u22 22) u78 78),Z1595,Z1595⟩,⟨(R u49 Z2523 49),(R (R Z5609 u38 38) u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3540,(R Z7651 u92 92),(R Z403 u80 80)⟩,⟨Z1185,Z4788,Z1185,Z1185⟩,⟨(R Z1778 u102 102),Z5205,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2720 113),(R (R Z5826 u38 38) u102 102),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3816,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1311,Z4902,Z1311,Z1311⟩,⟨(R Z2043 u111 111),(R Z5317 u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2953,Z6821,Z2953,Z2953⟩⟩⟩,⟨⟨⟨Z160,(R u30 Z3171 30),Z7092,Z160⟩,⟨Z982,(R Z4164 u78 78),Z982,Z982⟩,⟨Z1506,Z5011,Z1506,Z1506⟩,⟨(R u109 Z2324 109),(R Z5508 u22 22),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z329,Z3325,(R Z7434 u92 92),Z329⟩,⟨Z1124,(R (R Z4646 u38 38) u102 102),Z1124,Z1124⟩,⟨Z1612,(R Z5117 u78 78),Z1612,Z1612⟩,⟨(R u113 Z2556 113),Z5660,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3585,(R Z7695 u92 92),Z475⟩,⟨Z1207,(R Z4812 u22 22),Z1207,Z1207⟩,⟨Z1847,Z5223,Z1847,Z1847⟩,⟨(R u56 Z2795 56),Z6474,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z729 16),Z3858,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1342,(R Z4920 u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5349,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2985,Z6856,Z2985,Z2985⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2991,Z6862,(R u1 Z5 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z3863,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1356 u92 92) u94 94),Z4926,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2175,Z5360,Z2175,Z2175⟩⟩,⟨⟨Z175,Z3185,Z7112,Z175⟩,⟨Z988,(R Z4186 u78 78),Z988,Z988⟩,⟨(R Z1514 u94 94),Z5019,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R (R Z5513 u38 38) u102 102),Z2329,Z2329⟩⟩,⟨⟨Z334,Z3339,(R Z7450 u92 92),Z334⟩,⟨Z1133,Z4732,Z1133,Z1133⟩,⟨Z1617,(R Z5125 u78 78),Z1617,Z1617⟩,⟨(R u49 Z2579 49),Z5671,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z484,Z3602,Z7724,Z484⟩,⟨(R u56 Z1219 56),Z4817,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1858,Z5233,Z1858,Z1858⟩,⟨Z2827,Z6610,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z3037 107),Z6896,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z3980 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1403,Z4949,Z1403,Z1403⟩,⟨(R u43 Z2213 43),(R (R Z5394 u38 38) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z192,Z3234,(R Z7192 u92 92),Z192⟩,⟨Z1004,(R Z4358 u22 22),Z1004,Z1004⟩,⟨(R u30 (R Z1541 u22 22) 30),(R Z5059 u78 78),(R u30 (R Z1541 u22 22) 30),(R u30 (R Z1541 u22 22) 30)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (R Z5543 u38 38) u102 102),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z353,Z3437,Z7511,Z353⟩,⟨Z1154,(R Z4752 u78 78),Z1154,Z1154⟩,⟨(R u30 Z1636 30),(R Z5150 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u56 Z2646 56),(R (R Z5726 u38 38) u102 102),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u43 Z519 43),Z3656,(R Z7763 u92 92),(R u43 Z519 43)⟩,⟨(R Z1251 u120 120),Z4839,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1880,Z5258,Z1880,Z1880⟩,⟨(R u56 Z2847 56),Z6743,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3078,(R Z6982 u92 92),(R u65 Z63 65)⟩,⟨Z922,Z4076,Z922,Z922⟩,⟨Z1423,Z4968,Z1423,Z1423⟩,⟨(R u43 Z2244 43),(R Z5440 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3265,Z7237,(R u65 Z233 65)⟩,⟨(R Z1036 u92 92),Z4476,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1584,(R (R (R Z5080 u38 38) u78 78) u102 102),Z1584,Z1584⟩,⟨(R u113 Z2511 113),Z5587,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z383,Z3500,Z7632,Z383⟩,⟨Z1173,Z4771,Z1173,Z1173⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2682 49),Z5786,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3756,Z7835,(R u16 Z577 16)⟩,⟨Z1292,(R (R Z4868 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2018,(R (R Z5289 u38 38) u102 102),Z2018,Z2018⟩,⟨Z2893,(R Z6796 u92 92),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3137 109),Z7035,(R u65 Z117 65)⟩,⟨Z959,(R Z4142 u78 78),Z959,Z959⟩,⟨Z1439,(R (R Z4994 u38 38) u102 102),Z1439,Z1439⟩,⟨(R u45 Z2297 45),(R (R (R Z5473 u22 22) u38 38) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R u112 Z3302 112),Z7399,(R (R Z298 u78 78) u102 102)⟩,⟨Z1076,Z4586,Z1076,Z1076⟩,⟨Z1601,(R Z5104 u78 78),Z1601,Z1601⟩,⟨(R u49 Z2529 49),(R (R Z5617 u38 38) u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3553,Z7673,(R u65 Z434 65)⟩,⟨Z1190,Z4797,Z1190,Z1190⟩,⟨Z1784,(R Z5210 u22 22),Z1784,Z1784⟩,⟨(R u56 Z2736 56),Z5852,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u109 Z659 109),Z3828,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1316,(R Z4907 u78 78),Z1316,Z1316⟩,⟨Z2049,Z5328,Z2049,Z2049⟩,⟨Z2968,(R Z6829 u92 92),Z2968,Z2968⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2995,Z6870,(R u1 Z12 1)⟩,⟨(R Z776 u111 111),Z3873,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1361,Z4930,Z1361,Z1361⟩,⟨Z2179,Z5364,Z2179,Z2179⟩⟩,⟨⟨Z179,Z3196,Z7117,Z179⟩,⟨Z992,Z4258,Z992,Z992⟩,⟨Z1518,Z5026,Z1518,Z1518⟩,⟨(R u112 (R u109 Z2356 109) 112),Z5519,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z341,Z3378,Z7465,Z341⟩,⟨(R Z1142 u94 94),(R Z4736 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1621,(R (R (R Z5130 u38 38) u78 78) u102 102),Z1621,Z1621⟩,⟨(R u113 Z2603 113),(R (R Z5685 u38 38) u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z495,Z3610,(R Z7743 u92 92),Z495⟩,⟨Z1228,Z4824,Z1228,Z1228⟩,⟨Z1864,(R (R Z5239 u38 38) u102 102),Z1864,Z1864⟩,⟨Z2833,Z6705,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3045 107),Z6935,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3998,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1409 u92 92),(R Z4953 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),Z5417,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u1 Z199 1),Z3239,(R Z7205 u92 92),(R u1 Z199 1)⟩,⟨Z1008,Z4372,Z1008,Z1008⟩,⟨Z1572,(R Z5063 u78 78),Z1572,Z1572⟩,⟨(R u49 Z2494 49),(R (R Z5551 u38 38) u102 102),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z357,Z3463,(R Z7527 u92 92),Z357⟩,⟨Z1158,(R Z4756 u78 78),Z1158,Z1158⟩,⟨(R u30 Z1640 30),(R Z5156 u78 78),(R u30 Z1640 30),(R u30 Z1640 30)⟩,⟨Z2662,Z5736,Z2662,Z2662⟩⟩,⟨⟨(R u107 Z545 107),Z3686,Z7797,(R u107 Z545 107)⟩,⟨Z1255,Z4846,Z1255,Z1255⟩,⟨Z1886,Z5267,Z1886,Z1886⟩,⟨(R u56 Z2852 56),Z6763,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3092,(R Z6998 u92 92),(R u65 Z67 65)⟩,⟨Z927,Z4088,Z927,Z927⟩,⟨Z1427,Z4972,Z1427,Z1427⟩,⟨(R u43 Z2251 43),(R (R (R Z5446 u22 22) u38 38) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z247,Z3271,(R Z7252 u92 92),Z247⟩,⟨(R Z1040 u92 92),Z4512,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1588,(R Z5087 u78 78),Z1588,Z1588⟩,⟨(R u113 Z2515 113),Z5596,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z391,Z3517,Z7640,Z391⟩,⟨Z1178,(R (R Z4776 u38 38) u102 102),Z1178,Z1178⟩,⟨Z1731,Z5194,Z1731,Z1731⟩,⟨(R u49 Z2694 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z593,Z3774,Z7846,Z593⟩,⟨Z1304,(R (R Z4876 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2026,Z5301,Z2026,Z2026⟩,⟨(R u113 Z2921 113),Z6803,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 Z3145 109),Z7074,(R u65 Z127 65)⟩,⟨Z968,(R Z4150 u78 78),Z968,Z968⟩,⟨(R u30 Z1471 30),Z5001,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2309 45),(R (R (R Z5485 u22 22) u38 38) u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z308,Z3317,Z7410,Z308⟩,⟨Z1088,Z4620,Z1088,Z1088⟩,⟨Z1605,(R Z5108 u78 78),Z1605,Z1605⟩,⟨(R u113 Z2549 113),(R (R Z5626 u38 38) u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3572,Z7679,(R u65 Z446 65)⟩,⟨Z1194,(R Z4801 u22 22),Z1194,Z1194⟩,⟨(R u107 Z1819 107),(R (R (R Z5214 u22 22) u38 38) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2778,(R Z5991 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z665 u78 78),Z3835,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1321,(R Z4911 u78 78),Z1321,Z1321⟩,⟨(R u56 Z2068 56),Z5334,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2973,(R Z6841 u92 92),Z2973,Z2973⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2999,Z6875,(R u65 Z20 65)⟩,⟨(R u16 Z782 16),Z3880,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1383,Z4938,Z1383,Z1383⟩,⟨Z2201,Z5372,Z2201,Z2201⟩⟩,⟨⟨Z184,(R Z3206 u94 94),(R Z7134 u92 92),Z184⟩,⟨Z996,Z4280,Z996,Z996⟩,⟨(R u30 Z1525 30),(R (R Z5033 u38 38) u102 102),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5524 u38 38) u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z345,Z3393,Z7479,Z345⟩,⟨(R Z1146 u94 94),Z4740,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1625,(R Z5138 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2613 113),(R (R Z5709 u38 38) u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z505,Z3633,(R Z7753 u92 92),Z505⟩,⟨Z1233,Z4828,Z1233,Z1233⟩,⟨Z1870,Z5247,Z1870,Z1870⟩,⟨(R Z2837 u120 120),Z6723,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3065,Z6951,(R u1 Z39 1)⟩,⟨Z898,(R (R Z4020 u38 38) u102 102),Z898,Z898⟩,⟨Z1415,(R Z4957 u22 22),Z1415,Z1415⟩,⟨(R u107 Z2232 107),(R Z5421 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z211 1),Z3252,Z7225,(R u1 Z211 1)⟩,⟨Z1018,(R (R Z4392 u38 38) u102 102),Z1018,Z1018⟩,⟨Z1576,(R Z5071 u78 78),Z1576,Z1576⟩,⟨(R u49 Z2499 49),(R (R Z5560 u38 38) u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z363,Z3470,Z7552,Z363⟩,⟨Z1162,(R (R (R Z4760 u38 38) u78 78) u102 102),Z1162,Z1162⟩,⟨(R u16 Z1644 16),(R Z5164 u78 78),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2670,(R (R Z5761 u38 38) u102 102),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z554 107),Z3713,Z7809,(R u107 Z554 107)⟩,⟨Z1278,(R (R Z4851 u38 38) u102 102),Z1278,Z1278⟩,⟨Z1890,Z5274,Z1890,Z1890⟩,⟨(R u56 Z2856 56),(R Z6783 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3101 u92 92),Z7015,(R u65 Z71 65)⟩,⟨Z932,Z4112,Z932,Z932⟩,⟨Z1431,Z4979,Z1431,Z1431⟩,⟨(R u107 Z2271 107),(R (R (R Z5456 u22 22) u38 38) u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R u56 Z3279 56),Z7269,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1063 u22 22),(R (R Z4524 u38 38) u102 102),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1592,(R (R Z5091 u22 22) u78 78),Z1592,Z1592⟩,⟨(R u113 Z2519 113),Z5605,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3524,(R Z7648 u92 92),(R Z400 u80 80)⟩,⟨Z1182,Z4785,Z1182,Z1182⟩,⟨(R Z1756 u38 38),Z5199,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2714 113),(R (R Z5821 u38 38) u102 102),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3810,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u30 Z1308 30),(R (R Z4882 u38 38) u102 102),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2035,(R Z5313 u22 22),Z2035,Z2035⟩,⟨(R u113 Z2937 113),Z6811,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z141,Z3153,Z7087,Z141⟩,⟨Z979,(R (R (R Z4158 u38 38) u78 78) u102 102),Z979,Z979⟩,⟨Z1503,Z5006,Z1503,Z1503⟩,⟨(R u109 Z2315 109),(R Z5493 u22 22),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z321,Z3321,Z7429,Z321⟩,⟨Z1093,(R (R Z4640 u38 38) u102 102),Z1093,Z1093⟩,⟨Z1609,(R Z5114 u78 78),Z1609,Z1609⟩,⟨(R u113 Z2553 113),Z5650,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z469,Z3579,Z7687,Z469⟩,⟨Z1198,(R Z4806 u22 22),Z1198,Z1198⟩,⟨Z1837,(R Z5220 u22 22),Z1837,Z1837⟩,⟨(R (R Z2784 u102 102) u120 120),Z6302,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z688 30),Z3847,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1326 30),(R Z4915 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R (R Z2098 u102 102) u120 120),(R (R Z5344 u38 38) u102 102),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z2979,(R Z6845 u92 92),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u107 Z3028 107),Z6883,(R u65 Z24 65)⟩,⟨(R u16 Z789 16),Z3884,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1398,Z4942,Z1398,Z1398⟩,⟨Z2205,(R (R Z5382 u38 38) u102 102),Z2205,Z2205⟩⟩,⟨⟨Z188,(R Z3210 u94 94),Z7163,Z188⟩,⟨Z1000,(R Z4330 u22 22),Z1000,Z1000⟩,⟨(R u30 Z1532 30),Z5055,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u112 (R Z2482 u111 111) 112),Z5532,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z349,Z3415,Z7488,Z349⟩,⟨Z1150,Z4748,Z1150,Z1150⟩,⟨Z1630,(R Z5145 u78 78),Z1630,Z1630⟩,⟨Z2626,(R (R Z5717 u38 38) u102 102),Z2626,Z2626⟩⟩,⟨⟨Z509,Z3641,(R Z7759 u92 92),Z509⟩,⟨Z1241,Z4835,Z1241,Z1241⟩,⟨Z1876,Z5251,Z1876,Z1876⟩,⟨(R u56 Z2843 56),Z6734,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3074,Z6970,(R u1 Z43 1)⟩,⟨Z907,Z4044,Z907,Z907⟩,⟨Z1419,(R Z4964 u22 22),Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R Z5432 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3261 u111 111),Z7233,(R u65 Z226 65)⟩,⟨Z1025,Z4418,Z1025,Z1025⟩,⟨Z1580,(R Z5076 u78 78),Z1580,Z1580⟩,⟨(R u113 Z2507 113),Z5569,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3493,Z7565,(R u16 Z370 16)⟩,⟨Z1166,(R Z4767 u78 78),Z1166,Z1166⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z5170 u38 38) u78 78) u102 102),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R Z2677 u120 120),(R (R Z5767 u38 38) u102 102),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z559,Z3719,Z7817,Z559⟩,⟨Z1284,Z4859,Z1284,Z1284⟩,⟨(R Z1939 u102 102),Z5282,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2861 56),Z6790,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3108 45),Z7028,(R u1 Z91 1)⟩,⟨Z941,(R Z4128 u78 78),Z941,Z941⟩,⟨Z1435,Z4988,Z1435,Z1435⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z5464 u22 22),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R Z294 u78 78),Z3294,Z7284,(R Z294 u78 78)⟩,⟨Z1068,(R (R Z4558 u38 38) u102 102),Z1068,Z1068⟩,⟨Z1597,(R (R Z5100 u22 22) u78 78),Z1597,Z1597⟩,⟨(R u49 Z2524 49),Z5610,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3542,Z7662,(R Z404 u80 80)⟩,⟨Z1186,Z4789,Z1186,Z1186⟩,⟨(R Z1779 u102 102),Z5206,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2725 113),(R (R Z5827 u38 38) u102 102),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3817,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1312 30),Z4903,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2044 u111 111),(R (R (R Z5319 u22 22) u38 38) u102 102),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2958,Z6823,Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z161,(R u30 Z3173 30),Z7094,Z161⟩,⟨Z983,(R Z4166 u78 78),Z983,Z983⟩,⟨Z1507,(R (R Z5013 u38 38) u102 102),Z1507,Z1507⟩,⟨(R u109 Z2325 109),Z5509,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z330,Z3326,Z7442,Z330⟩,⟨Z1125,(R (R Z4648 u38 38) u102 102),Z1125,Z1125⟩,⟨Z1613,(R Z5118 u78 78),Z1613,Z1613⟩,⟨(R u113 Z2557 113),Z5661,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z477,Z3586,(R Z7696 u92 92),Z477⟩,⟨(R u56 Z1208 56),Z4813,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1849,Z5224,Z1849,Z1849⟩,⟨(R u56 Z2796 56),Z6490,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z732 16),Z3859,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1343,Z4921,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5350,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2987,Z6857,Z2987,Z2987⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2992,Z6863,(R u1 Z8 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z3864,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1358 u94 94),Z4927,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2176,Z5361,Z2176,Z2176⟩⟩,⟨⟨Z176,Z3186,Z7113,Z176⟩,⟨Z989,(R Z4188 u78 78),Z989,Z989⟩,⟨(R Z1515 u94 94),Z5020,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2335 45),Z5514,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z335,Z3372,(R Z7451 u92 92),Z335⟩,⟨Z1134,(R Z4733 u78 78),Z1134,Z1134⟩,⟨Z1618,(R Z5126 u78 78),Z1618,Z1618⟩,⟨(R u49 Z2588 49),(R (R Z5672 u38 38) u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z485,Z3604,Z7727,Z485⟩,⟨(R u56 Z1220 56),(R (R Z4818 u38 38) u102 102),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1860,Z5235,Z1860,Z1860⟩,⟨Z2828,Z6618,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z3041 107),Z6912,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z3990 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1404,Z4950,Z1404,Z1404⟩,⟨(R u43 Z2214 43),(R (R Z5395 u38 38) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z193,Z3235,Z7200,Z193⟩,⟨Z1005,(R Z4360 u22 22),Z1005,Z1005⟩,⟨(R u30 (R Z1543 u22 22) 30),(R Z5060 u78 78),(R u30 (R Z1543 u22 22) 30),(R u30 (R Z1543 u22 22) 30)⟩,⟨(R u49 Z2490 49),Z5544,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z354,Z3439,(R Z7512 u92 92),Z354⟩,⟨Z1155,(R (R Z4753 u22 22) u78 78),Z1155,Z1155⟩,⟨(R u30 (R u16 Z1637 16) 30),(R Z5151 u78 78),(R u30 (R u16 Z1637 16) 30),(R u30 (R u16 Z1637 16) 30)⟩,⟨(R u56 Z2647 56),(R (R Z5729 u38 38) u102 102),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u43 Z522 43),Z3680,(R Z7764 u92 92),(R u43 Z522 43)⟩,⟨(R Z1252 u120 120),Z4840,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1882,(R (R Z5260 u38 38) u102 102),Z1882,Z1882⟩,⟨(R u56 Z2849 56),(R Z6754 u92 92),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3080,Z6987,(R u65 Z64 65)⟩,⟨Z923,Z4080,Z923,Z923⟩,⟨Z1424,Z4969,Z1424,Z1424⟩,⟨(R u43 Z2245 43),(R Z5442 u22 22),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u65 Z237 65),(R u56 Z3266 56),(R Z7238 u92 92),(R u65 Z237 65)⟩,⟨(R Z1037 u92 92),(R (R Z4484 u38 38) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1585,(R Z5082 u78 78),Z1585,Z1585⟩,⟨(R u113 Z2512 113),Z5588,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z385,Z3501,(R Z7633 u92 92),Z385⟩,⟨Z1175,Z4772,Z1175,Z1175⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5190 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2686 49),Z5787,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3763,Z7837,(R u16 Z582 16)⟩,⟨Z1293,Z4873,Z1293,Z1293⟩,⟨Z2020,(R (R Z5290 u38 38) u102 102),Z2020,Z2020⟩,⟨(R u49 Z2902 49),Z6798,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 Z3139 109),Z7036,(R u65 Z118 65)⟩,⟨Z960,(R Z4144 u78 78),Z960,Z960⟩,⟨Z1466,Z4995,Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R Z5478 u22 22),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R u112 Z3306 112),(R Z7401 u92 92),(R (R Z299 u78 78) u102 102)⟩,⟨Z1077,Z4588,Z1077,Z1077⟩,⟨Z1602,(R Z5105 u78 78),Z1602,Z1602⟩,⟨(R u49 Z2530 49),Z5622,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3555,Z7674,(R u65 Z437 65)⟩,⟨Z1191,Z4798,Z1191,Z1191⟩,⟨(R u43 Z1789 43),(R Z5211 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2745 56),Z5872,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u109 Z660 109),Z3829,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1318 30),(R Z4908 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u56 Z2055 56),Z5329,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2970,Z6833,Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2996,Z6871,(R u1 Z14 1)⟩,⟨(R u16 Z778 16),Z3874,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1362,Z4934,Z1362,Z1362⟩,⟨Z2195,(R (R Z5365 u38 38) u102 102),Z2195,Z2195⟩⟩,⟨⟨Z181,Z3198,Z7125,Z181⟩,⟨Z993,Z4260,Z993,Z993⟩,⟨(R u30 Z1520 30),Z5028,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z5520,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨Z342,Z3380,Z7474,Z342⟩,⟨(R Z1143 u94 94),Z4737,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1622,(R Z5135 u78 78),Z1622,Z1622⟩,⟨(R u113 Z2604 113),(R (R Z5686 u38 38) u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z3613,(R Z7744 u92 92),Z499⟩,⟨Z1229,Z4825,Z1229,Z1229⟩,⟨Z1866,Z5244,Z1866,Z1866⟩,⟨(R Z2834 u120 120),Z6713,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3047,(R Z6936 u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4000,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1410 u92 92),(R Z4954 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2228 107),(R Z5418 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3241,Z7213,(R u1 Z200 1)⟩,⟨Z1009,Z4374,Z1009,Z1009⟩,⟨Z1573,(R (R (R Z5065 u38 38) u78 78) u102 102),Z1573,Z1573⟩,⟨(R u49 Z2495 49),Z5553,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3464,(R Z7528 u92 92),(R u16 Z358 16)⟩,⟨Z1159,(R Z4757 u78 78),Z1159,Z1159⟩,⟨(R u30 (R u16 Z1641 16) 30),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u30 (R u16 Z1641 16) 30),(R u30 (R u16 Z1641 16) 30)⟩,⟨Z2663,Z5750,Z2663,Z2663⟩⟩,⟨⟨(R u107 Z547 107),Z3707,Z7798,(R u107 Z547 107)⟩,⟨Z1258,Z4847,Z1258,Z1258⟩,⟨Z1887,(R (R Z5269 u38 38) u102 102),Z1887,Z1887⟩,⟨(R u56 Z2853 56),Z6779,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3095,(R Z7000 u92 92),(R u65 Z68 65)⟩,⟨Z929,(R (R Z4092 u38 38) u102 102),Z929,Z929⟩,⟨Z1428,Z4976,Z1428,Z1428⟩,⟨(R u43 Z2252 43),(R Z5451 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z258,(R u56 Z3273 56),(R Z7254 u92 92),Z258⟩,⟨(R Z1041 u92 92),Z4514,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1589,(R (R Z5088 u22 22) u78 78),Z1589,Z1589⟩,⟨(R u113 Z2516 113),Z5598,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z392,Z3519,(R Z7644 u92 92),Z392⟩,⟨Z1179,Z4781,Z1179,Z1179⟩,⟨(R Z1753 u38 38),Z5195,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2708 113),(R (R Z5794 u38 38) u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z606,Z3793,Z7847,Z606⟩,⟨Z1305,(R (R Z4877 u38 38) u102 102),Z1305,Z1305⟩,⟨Z2028,Z5310,Z2028,Z2028⟩,⟨(R u113 Z2924 113),Z6806,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 Z3147 109),Z7081,(R u65 Z128 65)⟩,⟨Z969,(R Z4152 u78 78),Z969,Z969⟩,⟨(R u30 Z1474 30),Z5002,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u45 Z2311 45),(R (R (R Z5486 u22 22) u38 38) u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z309,Z3318,Z7422,Z309⟩,⟨Z1089,(R (R Z4624 u38 38) u102 102),Z1089,Z1089⟩,⟨Z1606,(R Z5109 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z5629 u38 38) u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3575,Z7681,(R u65 Z449 65)⟩,⟨Z1195,(R Z4802 u22 22),Z1195,Z1195⟩,⟨(R u107 Z1827 107),(R Z5215 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6005,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z682 16),Z3842,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1322,(R Z4912 u78 78),Z1322,Z1322⟩,⟨(R u112 Z2080 112),Z5338,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2975,(R Z6842 u92 92),Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z3005 43),Z6876,(R u65 Z21 65)⟩,⟨(R u16 Z783 16),Z3881,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1384,Z4939,Z1384,Z1384⟩,⟨Z2202,(R (R Z5374 u38 38) u102 102),Z2202,Z2202⟩⟩,⟨⟨Z185,(R Z3207 u94 94),(R Z7135 u92 92),Z185⟩,⟨Z997,Z4286,Z997,Z997⟩,⟨(R u30 Z1526 30),(R (R Z5034 u38 38) u102 102),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5529,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z346,Z3394,Z7480,Z346⟩,⟨(R Z1147 u94 94),Z4741,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u30 Z1626 30),(R (R (R Z5140 u38 38) u78 78) u102 102),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2614 113),Z5710,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3635,(R Z7754 u92 92),(R Z506 u78 78)⟩,⟨Z1235,Z4829,Z1235,Z1235⟩,⟨Z1873,Z5248,Z1873,Z1873⟩,⟨(R Z2838 u120 120),Z6725,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3067,Z6954,(R u1 Z40 1)⟩,⟨(R Z904 u22 22),Z4038,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1416,(R (R (R Z4958 u22 22) u38 38) u102 102),Z1416,Z1416⟩,⟨(R u107 Z2233 107),(R (R (R Z5423 u22 22) u38 38) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3255,Z7226,(R u1 Z213 1)⟩,⟨Z1019,Z4410,Z1019,Z1019⟩,⟨Z1577,(R Z5072 u78 78),Z1577,Z1577⟩,⟨(R u49 Z2502 49),(R (R Z5563 u38 38) u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3488,Z7553,(R u16 Z364 16)⟩,⟨Z1163,(R Z4761 u78 78),Z1163,Z1163⟩,⟨Z1660,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1660,Z1660⟩,⟨Z2674,(R (R Z5762 u38 38) u102 102),Z2674,Z2674⟩⟩,⟨⟨(R u107 Z556 107),Z3715,Z7810,(R u107 Z556 107)⟩,⟨Z1279,Z4856,Z1279,Z1279⟩,⟨(R u109 Z1930 109),Z5275,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2858 56),Z6785,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨Z87,(R Z3102 u92 92),Z7017,Z87⟩,⟨Z933,Z4116,Z933,Z933⟩,⟨Z1432,Z4980,Z1432,Z1432⟩,⟨(R u107 Z2272 107),(R Z5457 u22 22),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R u56 Z3282 56),Z7276,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1064 u22 22),Z4532,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1593,(R (R (R (R Z5094 u22 22) u38 38) u78 78) u102 102),Z1593,Z1593⟩,⟨(R u113 Z2521 113),Z5606,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3525,(R Z7649 u92 92),(R Z401 u80 80)⟩,⟨Z1183,Z4786,Z1183,Z1183⟩,⟨Z1771,(R (R Z5200 u38 38) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2718 113),(R (R Z5822 u38 38) u102 102),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z615 u92 92),Z3813,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1309,Z4887,Z1309,Z1309⟩,⟨Z2038,(R Z5314 u22 22),Z2038,Z2038⟩,⟨Z2942,Z6812,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z158,Z3158,Z7088,Z158⟩,⟨Z980,(R (R (R Z4159 u38 38) u78 78) u102 102),Z980,Z980⟩,⟨Z1504,Z5009,Z1504,Z1504⟩,⟨(R u109 Z2316 109),(R Z5496 u22 22),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z326,Z3322,Z7430,Z326⟩,⟨Z1094,(R (R Z4642 u38 38) u102 102),Z1094,Z1094⟩,⟨Z1610,(R Z5115 u78 78),Z1610,Z1610⟩,⟨(R u113 Z2554 113),Z5652,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z471,Z3581,(R Z7692 u92 92),Z471⟩,⟨Z1200,(R Z4810 u22 22),Z1200,Z1200⟩,⟨Z1840,(R Z5221 u22 22),Z1840,Z1840⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6362 u92 92),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u30 Z691 30),Z3849,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1327,(R Z4918 u78 78),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5345,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2982,(R Z6846 u92 92),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u107 Z3031 107),Z6887,(R u65 Z25 65)⟩,⟨(R u16 Z791 16),Z3885,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1399,(R (R Z4944 u38 38) u102 102),Z1399,Z1399⟩,⟨Z2206,Z5388,Z2206,Z2206⟩⟩,⟨⟨Z189,Z3211,Z7165,Z189⟩,⟨Z1001,(R Z4332 u22 22),Z1001,Z1001⟩,⟨(R u30 Z1535 30),Z5056,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R Z5534 u38 38) u102 102),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z350,Z3417,(R Z7502 u92 92),Z350⟩,⟨Z1151,Z4749,Z1151,Z1151⟩,⟨(R u16 Z1631 16),(R Z5146 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2628,Z5722,Z2628,Z2628⟩⟩,⟨⟨(R Z510 u78 78),Z3652,(R Z7760 u92 92),(R Z510 u78 78)⟩,⟨Z1244,Z4836,Z1244,Z1244⟩,⟨Z1877,Z5255,Z1877,Z1877⟩,⟨(R u56 Z2844 56),Z6736,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3075,(R Z6972 u92 92),(R u1 Z44 1)⟩,⟨(R Z908 u22 22),Z4048,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1420,(R Z4965 u22 22),Z1420,Z1420⟩,⟨(R u107 Z2240 107),(R Z5433 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3262 u111 111),Z7234,(R u65 Z227 65)⟩,⟨Z1028,Z4420,Z1028,Z1028⟩,⟨Z1581,(R Z5077 u78 78),Z1581,Z1581⟩,⟨(R u113 Z2508 113),Z5570,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z376,Z3495,(R Z7594 u92 92),Z376⟩,⟨Z1167,Z4768,Z1167,Z1167⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z5171 u38 38) u78 78) u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R Z2679 u120 120),Z5772,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z565,Z3722,Z7831,Z565⟩,⟨Z1286,(R (R Z4860 u38 38) u102 102),Z1286,Z1286⟩,⟨Z1996,Z5283,Z1996,Z1996⟩,⟨(R u56 Z2864 56),Z6792,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u45 Z3115 45),Z7029,(R u1 Z100 1)⟩,⟨Z956,(R (R Z4130 u22 22) u78 78),Z956,Z956⟩,⟨Z1436,Z4989,Z1436,Z1436⟩,⟨(R u107 Z2276 107),(R (R (R Z5465 u22 22) u38 38) u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R u112 Z3296 112),Z7286,(R (R Z295 u78 78) u102 102)⟩,⟨Z1070,(R (R Z4560 u38 38) u102 102),Z1070,Z1070⟩,⟨Z1598,(R (R Z5101 u22 22) u78 78),Z1598,Z1598⟩,⟨(R u49 Z2526 49),Z5614,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3545,Z7663,(R Z405 u80 80)⟩,⟨Z1187,Z4790,Z1187,Z1187⟩,⟨(R Z1780 u102 102),Z5207,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2726 113),(R (R Z5835 u38 38) u102 102),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z628 45),Z3823,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1313 30),(R Z4904 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2046 u111 111),(R Z5321 u22 22),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2959,Z6824,Z2959,Z2959⟩⟩⟩,⟨⟨⟨Z172,(R u30 Z3176 30),Z7095,Z172⟩,⟨Z984,(R Z4168 u78 78),Z984,Z984⟩,⟨Z1509,Z5014,Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z5510,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z331,Z3328,Z7443,Z331⟩,⟨Z1127,Z4688,Z1127,Z1127⟩,⟨Z1614,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1614,Z1614⟩,⟨(R u113 Z2558 113),Z5662,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z3598,Z7707,Z478⟩,⟨Z1209,Z4814,Z1209,Z1209⟩,⟨Z1850,Z5225,Z1850,Z1850⟩,⟨(R u56 Z2797 56),(R Z6537 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z750,Z3860,Z750,Z750⟩,⟨Z1353,(R Z4922 u22 22),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5352,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2988,Z6858,Z2988,Z2988⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41016 ok41016)
