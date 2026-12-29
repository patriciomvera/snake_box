import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s26657 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210231) (lf 3589) (lf 3589)) (node (lf 25946305169) (lf 6766277536267288) (lf 25946305169) (lf 25946305169)) (node (lf 25684700831) (lf 6273006981097480) (lf 25684700831) (lf 25684700831)) (node (lf 113365) (lf 7331292567861298) (lf 113365) (lf 113365))) (node (node (lf 20573393541) (lf 215423) (lf 20573393541) (lf 20573393541)) (node (lf 31319216777) (lf 14044563013660) (lf 31319216777) (lf 31319216777)) (node (lf 29180138181) (lf 7328538688497676) (lf 29180138181) (lf 29180138181)) (lf 64868007)) (node (node (lf 10884489743) (lf 13425303909406) (lf 10884489743) (lf 10884489743)) (node (lf 16380783056014) (lf 7261197358891048) (lf 16380783056014) (lf 16380783056014)) (node (lf 13040393805) (lf 8317000722974740) (lf 13040393805) (lf 13040393805)) (lf 64349909)) (node (node (lf 41758355) (lf 17483252431956) (lf 41758355) (lf 41758355)) (node (lf 16930540702870) (lf 7473269960645704) (lf 16930540702870) (lf 16930540702870)) (node (lf 111303) (lf 8316453114640420) (lf 111303) (lf 111303)) (lf 201607))) (node (node (node (lf 99987) (lf 200005) (lf 99987) (lf 99987)) (node (lf 84517) (lf 7893826718952472) (lf 84517) (lf 84517)) (node (lf 17071665) (lf 6696318960945160) (lf 17071665) (lf 17071665)) (node (lf 15491736379552) (lf 7331843665856572) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 37558923) (lf 13216054804496) (lf 37558923) (lf 37558923)) (node (lf 61699755) (lf 15421642156060) (lf 61699755) (lf 61699755)) (node (lf 54368971) (lf 6626775655276558) (lf 54368971) (lf 54368971)) (lf 62248619)) (node (node (lf 21647137417) (lf 17477338463272) (lf 21647137417) (lf 21647137417)) (node (lf 50684561) (lf 8949636793922614) (lf 50684561) (lf 50684561)) (node (lf 25469457) (lf 16241460828208) (lf 25469457) (lf 25469457)) (lf 64875241)) (node (node (lf 21649239689) (lf 6766276462525456) (lf 21649239689) (lf 21649239689)) (node (lf 8202774059) (lf 15352396292104) (lf 8202774059) (lf 8202774059)) (node (lf 25473561) (lf 15965226037286) (lf 25473561) (lf 25473561)) (lf 211217))) (node (node (node (lf 51714693) (lf 211285) (lf 51714693) (lf 51714693)) (node (lf 8104935117636742) (lf 8950869717981208) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 100933) (lf 6626774849970184) (lf 100933) (lf 100933)) (lf 124611)) (node (node (lf 9434638162336260) (lf 13216056901656) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 62225061) (lf 7049677465744414) (lf 62225061) (lf 62225061)) (node (lf 5984586550283110412) (lf 16789066016788) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 66969319)) (node (node (lf 75283) (lf 15419384053818) (lf 75283) (lf 75283)) (node (lf 30700083) (lf 7190831030108218) (lf 30700083) (lf 30700083)) (node (lf 43603) (lf 16792827258940) (lf 43603) (lf 43603)) (lf 66975419)) (node (node (lf 49102491) (lf 6768200607888400) (lf 49102491) (lf 49102491)) (node (lf 8809037429298330) (lf 28366684210) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 42571) (lf 12255703884848) (lf 42571) (lf 42571)) (lf 218397))) (node (node (node (lf 52252295) (lf 215393) (lf 52252295) (lf 52252295)) (node (lf 14107824677) (lf 13216704909340) (lf 14107824677) (lf 14107824677)) (node (lf 52792967) (lf 8316449356544008) (lf 52792967) (lf 52792967)) (lf 62245573)) (node (node (lf 21378702983) (lf 25812566044) (lf 21378702983) (lf 21378702983)) (node (lf 50160271) (lf 7895339352758302) (lf 50160271) (lf 50160271)) (node (lf 6020685853485732934) (lf 6697282644239380) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 28627505)) (node (node (lf 20440228996) (lf 14183106911304) (lf 20440228996) (lf 20440228996)) (node (lf 30689813) (lf 7472856570040384) (lf 30689813) (lf 30689813)) (node (lf 32939281045) (lf 8174890991509540) (lf 32939281045) (lf 32939281045)) (lf 33355375)) (node (node (lf 5155429569463331854) (lf 7895337473710096) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062723103) (lf 16246166313022) (lf 17062723103) (lf 17062723103)) (node (lf 108187) (lf 8175854674803760) (lf 108187) (lf 108187)) (lf 207143)))) (node (node (node (node (lf 71301) (lf 198969) (lf 71301) (lf 71301)) (node (lf 13215790084240) (lf 7469964983286808) (lf 13215790084240) (lf 13215790084240)) (node (lf 34275686047) (lf 7328538151626760) (lf 34275686047) (lf 34275686047)) (node (lf 65119) (lf 8316592432643122) (lf 65119) (lf 65119))) (node (node (lf 27017945737) (lf 205185) (lf 27017945737) (lf 27017945737)) (node (lf 15966585310344) (lf 17480549957660) (lf 15966585310344) (lf 15966585310344)) (node (lf 31325522569) (lf 6626775386841100) (lf 31325522569) (lf 31325522569)) (lf 27562537)) (node (node (lf 10884489737) (lf 14044987168798) (lf 10884489737) (lf 10884489737)) (node (lf 17064489) (lf 7472853348814888) (lf 17064489) (lf 17064489)) (node (lf 10892382737) (lf 12941315307556) (lf 10892382737) (lf 10892382737)) (lf 64342741)) (node (node (lf 48049799) (lf 6765864145661968) (lf 48049799) (lf 48049799)) (node (lf 14970393) (lf 8952250549977160) (lf 14970393) (lf 14970393)) (node (lf 126675) (lf 8316590553594916) (lf 126675) (lf 126675)) (lf 222127))) (node (node (node (lf 9703941) (lf 213321) (lf 9703941) (lf 9703941)) (node (lf 15690632610948) (lf 7894101596861464) (lf 15690632610948) (lf 15690632610948)) (node (lf 17068593) (lf 6203875186985992) (lf 17068593) (lf 17068593)) (node (lf 52803) (lf 8388199470112828) (lf 52803) (lf 52803))) (node (node (lf 44899979) (lf 14044983498768) (lf 44899979) (lf 44899979)) (node (lf 49632933) (lf 7470652983365662) (lf 49632933) (lf 49632933)) (node (lf 8247326714725514) (lf 7331287736023054) (lf 8247326714725514) (lf 8247326714725514)) (lf 8812479994762410)) (node (node (lf 28093784717) (lf 13426115510326) (lf 28093784717) (lf 28093784717)) (node (lf 25146779283) (lf 7472305472045110) (lf 25146779283) (lf 25146779283)) (node (lf 30253883081) (lf 13080633310258) (lf 30253883081) (lf 30253883081)) (lf 64612568)) (node (node (lf 11015690987656) (lf 7892176377756688) (lf 11015690987656) (lf 11015690987656)) (node (lf 5660817894048293930) (lf 28357193742) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 111317) (lf 8316453383075878) (lf 111317) (lf 111317)) (lf 220433))) (node (node (node (lf 6907426824589445) (lf 218453) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 5513169417) (lf 8951419473799192) (lf 5513169417) (lf 5513169417)) (node (lf 28642218693) (lf 6626912288924680) (lf 28642218693) (lf 28642218693)) (lf 27576901)) (node (node (lf 53813901) (lf 14182424550424) (lf 53813901) (lf 53813901)) (node (lf 16243075667108) (lf 8949633572697118) (lf 16243075667108) (lf 16243075667108)) (node (lf 28105345677) (lf 6696320571557908) (lf 28105345677) (lf 28105345677)) (lf 29153897)) (node (node (lf 47000211) (lf 14044585826368) (lf 47000211) (lf 47000211)) (node (lf 13388309) (lf 8950049647657018) (lf 13388309) (lf 13388309)) (node (lf 124627) (lf 16386952846444) (lf 124627) (lf 124627)) (lf 65923773)) (node (node (lf 8194894349) (lf 7050087903559696) (lf 8194894349) (lf 8194894349)) (node (lf 16021021) (lf 14527769911332) (lf 16021021) (lf 16021021)) (node (lf 63003) (lf 8315767530480688) (lf 63003) (lf 63003)) (lf 215327))) (node (node (node (lf 9804456457) (lf 207213) (lf 9804456457) (lf 9804456457)) (node (lf 14105727497) (lf 17477328719900) (lf 14105727497) (lf 14105727497)) (node (lf 8106588688450694) (lf 8176261622958088) (lf 8106588688450694) (lf 8106588688450694)) (lf 60132005)) (node (node (lf 27824824975) (lf 27431573532) (lf 27824824975) (lf 27824824975)) (node (lf 44912271) (lf 8951007962242078) (lf 44912271) (lf 44912271)) (node (lf 6020685853350202382) (lf 12939141607444) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 53809)) (node (node (lf 28493292676) (lf 14595952257100) (lf 28493292676) (lf 28493292676)) (node (lf 7664854567) (lf 7473131447949376) (lf 7664854567) (lf 7664854567)) (node (lf 45651) (lf 6697284791723044) (lf 45651) (lf 45651)) (lf 6885977045520137278)) (node (node (lf 25677346447) (lf 8952243033784336) (lf 25677346447) (lf 25677346447)) (node (lf 17062194719) (lf 5216926054750216) (lf 17062194719) (lf 17062194719)) (node (lf 8811378329097370) (lf 8599304093605936) (lf 8811378329097370) (lf 8811378329097370)) (lf 199979)))) (node (node (node (node (lf 71303) (lf 219451) (lf 71303) (lf 71303)) (node (lf 15418974875792) (lf 6766964731039768) (lf 15418974875792) (lf 15418974875792)) (node (lf 66944671) (lf 12253577372680) (lf 66944671) (lf 66944671)) (node (lf 130783) (lf 14318905096248) (lf 130783) (lf 130783))) (node (node (lf 7047339141565572) (lf 19344930832) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 20492646372898) (lf 17481623703580) (lf 20492646372898) (lf 20492646372898)) (node (lf 8177645701663940) (lf 8316449893414924) (lf 8177645701663940) (lf 8177645701663940)) (lf 61196969)) (node (node (lf 19499129481) (lf 15415081746462) (lf 19499129481) (lf 19499129481)) (node (lf 90793) (lf 7473265665678376) (lf 90793) (lf 90793)) (node (lf 21273161) (lf 12116950016038) (lf 21273161) (lf 21273161)) (lf 130807)) (node (node (lf 9855475836790792) (lf 11564209944592) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17068569) (lf 8951426453121100) (lf 17068569) (lf 17068569)) (node (lf 126663) (lf 8389845516341284) (lf 126663) (lf 126663)) (lf 206089))) (node (node (node (lf 18094597) (lf 211277) (lf 18094597) (lf 18094597)) (node (lf 10351220159693830) (lf 7261195211407384) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 25953925296) (lf 7329775102217224) (lf 25953925296) (lf 25953925296)) (node (lf 117443) (lf 8601229849581628) (lf 117443) (lf 117443))) (node (node (lf 3896777221) (lf 15415078076432) (lf 3896777221) (lf 3896777221)) (node (lf 62215821) (lf 6767927609027614) (lf 62215821) (lf 62215821)) (node (lf 14649955853) (lf 12116141563924) (lf 14649955853) (lf 14649955853)) (lf 121579)) (node (node (lf 28097979017) (lf 17479217511478) (lf 28097979017) (lf 28097979017)) (node (lf 12806297306258) (lf 7473130105772086) (lf 12806297306258) (lf 12806297306258)) (node (lf 28105347729) (lf 27959271480) (lf 28105347729) (lf 28105347729)) (lf 128635)) (node (node (lf 14864921996424) (lf 7259544870211600) (lf 14864921996424) (lf 14864921996424)) (node (lf 25416263323) (lf 15346493835284) (lf 25416263323) (lf 25416263323)) (node (lf 59093657) (lf 8319477040074790) (lf 59093657) (lf 59093657)) (lf 214297))) (node (node (node (lf 10231303) (lf 221527) (lf 10231303) (lf 10231303)) (node (lf 14105727527) (lf 13765120637980) (lf 14105727527) (lf 14105727527)) (node (lf 7473132551373956) (lf 13487288905736) (lf 7473132551373956) (lf 7473132551373956)) (lf 30722629)) (node (node (lf 10607664651) (lf 17480959458328) (lf 10607664651) (lf 10607664651)) (node (lf 16243075664012) (lf 7472302250819614) (lf 16243075664012) (lf 16243075664012)) (node (lf 31867640461) (lf 6274932737073172) (lf 31867640461) (lf 31867640461)) (lf 56937)) (node (node (lf 76309) (lf 14594341644352) (lf 76309) (lf 76309)) (node (lf 16019989) (lf 7895343110854714) (lf 16019989) (lf 16019989)) (node (lf 6128983214411523140) (lf 6626091413294116) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 62241469)) (node (node (lf 9998691925767180) (lf 7894512839983120) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 96955) (lf 15349990849584) (lf 96955) (lf 96955)) (node (lf 113355) (lf 15966568214576) (lf 113355) (lf 113355)) (lf 198949))) (node (node (node (lf 4758336132710927364) (lf 221553) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 22726658697) (lf 17479207775260) (lf 22726658697) (lf 22726658697)) (node (lf 5911824443228325896) (lf 8319473013542920) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 27037223)) (node (node (lf 54345359) (lf 28505319452) (lf 54345359) (lf 54345359)) (node (lf 62740111) (lf 6767928951204904) (lf 62740111) (lf 62740111)) (node (lf 32132404879) (lf 6697969839011860) (lf 32132404879) (lf 32132404879)) (lf 64875251)) (node (node (lf 8139287) (lf 17482178690124) (lf 8139287) (lf 8139287)) (node (lf 5588619561984091174) (lf 7895481355115584) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 45591) (lf 12941289091108) (lf 45591) (lf 45591)) (lf 17556546632894)) (node (node (lf 7824008820894862) (lf 12802238986264) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 34276212411) (lf 7327988395808776) (lf 34276212411) (lf 34276212411)) (node (lf 25475613) (lf 12943168139314) (lf 25475613) (lf 25475613)) (lf 201009)))) (node (node (node (node (lf 75403) (lf 213313) (lf 75403) (lf 75403)) (node (lf 84643) (lf 6767926803721240) (lf 84643) (lf 84643)) (node (lf 8740698673) (lf 5992631513925640) (lf 8740698673) (lf 8740698673)) (node (lf 30257029793) (lf 16792815695928) (lf 30257029793) (lf 30257029793))) (node (node (lf 7048439728771716) (lf 13422884311056) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 87691) (lf 17482160576540) (lf 87691) (lf 87691)) (node (lf 8177645701663880) (lf 12116139991054) (lf 8177645701663880) (lf 8177645701663880)) (lf 29152811)) (node (node (lf 28089589385) (lf 13216730873896) (lf 28089589385) (lf 28089589385)) (node (lf 46486161) (lf 6768205708162102) (lf 46486161) (lf 46486161)) (node (lf 21273105) (lf 12942925920304) (lf 21273105) (lf 21273105)) (lf 64874167)) (node (node (lf 9857679021583368) (lf 13763241588752) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 95803) (lf 8952252160589908) (lf 95803) (lf 95803)) (node (lf 25473621) (lf 12116922753062) (lf 25473621) (lf 25473621)) (lf 206093))) (node (node (node (lf 43324037) (lf 213327) (lf 43324037) (lf 43324037)) (node (lf 60641959) (lf 7472851201331224) (lf 60641959) (lf 60641959)) (node (lf 35395) (lf 6626362533106696) (lf 35395) (lf 35395)) (node (lf 118467) (lf 8390129521055848) (lf 118467) (lf 118467))) (node (node (lf 4830534739116168196) (lf 26212317208) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 49635981) (lf 7471615056047134) (lf 49635981) (lf 49635981)) (node (lf 5984586550283113540) (lf 13490531108884) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 122479)) (node (node (lf 7330463521249416) (lf 13770116599866) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8527424342803602) (lf 7895892329801782) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 14390073069712) (lf 14318926078012) (lf 14390073069712) (lf 14390073069712)) (lf 128747)) (node (node (lf 15481371) (lf 6767925729979408) (lf 15481371) (lf 15481371)) (node (lf 6697975103968410) (lf 14525081352212) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 48733) (lf 7331291494119466) (lf 48733) (lf 48733)) (lf 211229))) (node (node (node (lf 43848327) (lf 218459) (lf 43848327) (lf 43848327)) (node (lf 7663276581) (lf 15414394371100) (lf 7663276581) (lf 7663276581)) (node (lf 101959) (lf 16373517938696) (lf 101959) (lf 101959)) (lf 64344805)) (node (node (lf 9505142734590982) (lf 24470383644) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62743211) (lf 7472852006637598) (lf 62743211) (lf 62743211)) (node (lf 8318657665534092) (lf 6908251439390740) (lf 8318657665534092) (lf 8318657665534092)) (lf 56881)) (node (node (lf 22295061) (lf 17480549957667) (lf 22295061) (lf 22295061)) (node (lf 30700053) (lf 8951424037201978) (lf 30700053) (lf 30700053)) (node (lf 6128983214008076308) (lf 8174478674646052) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 33616410812)) (node (node (lf 10069194215795726) (lf 7472850127589392) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8740697631) (lf 16246163167282) (lf 8740697631) (lf 8740697631)) (node (lf 114379) (lf 8175717235849264) (lf 114379) (lf 114379)) (lf 208165))) (node (node (node (lf 22720877191) (lf 201607) (lf 22720877191) (lf 22720877191)) (node (lf 31317118601) (lf 14593515615260) (lf 31317118601) (lf 31317118601)) (node (lf 31325523653) (lf 6624438924614668) (lf 31325523653) (lf 31325523653)) (lf 61197991)) (node (node (lf 6581132813) (lf 34142485532) (lf 6581132813) (lf 6581132813)) (node (lf 62750351) (lf 7894103744345128) (lf 62750351) (lf 62750351)) (node (lf 8389164252630158) (lf 8597925945964564) (lf 8389164252630158) (lf 8389164252630158)) (lf 65922739)) (node (node (lf 40185491) (lf 17482447125582) (lf 40185491) (lf 40185491)) (node (lf 13081309170838) (lf 8952249476235328) (lf 13081309170838) (lf 13081309170838)) (node (lf 60951) (lf 16789594468388) (lf 60951) (lf 60951)) (lf 49729)) (node (node (lf 30241275545) (lf 14176633763864) (lf 30241275545) (lf 30241275545)) (node (lf 50691743) (lf 6624438387743752) (lf 50691743) (lf 50691743)) (node (lf 59095765) (lf 16379155083314) (lf 59095765) (lf 59095765)) (lf 211253))))) (node (node (node (node (node (lf 5637) (lf 213303) (lf 5637) (lf 5637)) (node (lf 30241272465) (lf 7047752515075096) (lf 30241272465) (lf 30241272465)) (node (lf 34275686071) (lf 10188750858248) (lf 34275686071) (lf 34275686071)) (node (lf 113357) (lf 8316454993688626) (lf 113357) (lf 113357))) (node (node (lf 22720877189) (lf 217471) (lf 22720877189) (lf 22720877189)) (node (lf 12117354301576) (lf 14182002491420) (lf 12117354301576) (lf 12117354301576)) (node (lf 31327621829) (lf 12116139466764) (lf 31327621829) (lf 31327621829)) (lf 60657319)) (node (node (lf 6581131785) (lf 13216058474526) (lf 6581131785) (lf 6581131785)) (node (lf 16380781481102) (lf 7472303592996904) (lf 16380781481102) (lf 16380781481102)) (node (lf 21274189) (lf 8317825356701716) (lf 21274189) (lf 21274189)) (lf 125669)) (node (node (lf 48049811) (lf 17484854656096) (lf 48049811) (lf 48049811)) (node (lf 8668436843023510) (lf 7895482428857416) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126681) (lf 8386821859342372) (lf 126681) (lf 126681)) (lf 201987))) (node (node (node (lf 6836920372497540) (lf 202053) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10280713976038404) (lf 8949357889481752) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740172337) (lf 8174062599686152) (lf 8740172337) (lf 8740172337)) (node (lf 15491735330976) (lf 8317006091683900) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 44898955) (lf 13213484482576) (lf 44898955) (lf 44898955)) (node (lf 46487205) (lf 17483234322460) (lf 46487205) (lf 46487205)) (node (lf 61709003) (lf 6697144399978510) (lf 61709003) (lf 61709003)) (lf 65920747)) (node (node (lf 23794621065) (lf 17480963652648) (lf 23794621065) (lf 23794621065)) (node (lf 91699) (lf 7050093003833398) (lf 91699) (lf 91699)) (node (lf 28105874121) (lf 16378899782704) (lf 28105874121) (lf 28105874121)) (lf 64344793)) (node (node (lf 21649238665) (lf 7047751441333264) (lf 21649238665) (lf 21649238665)) (node (lf 8471209515) (lf 14521858017292) (lf 8471209515) (lf 8471209515)) (node (lf 23368217) (lf 6909078489036838) (lf 23368217) (lf 23368217)) (lf 213265))) (node (node (node (lf 43330181) (lf 212309) (lf 43330181) (lf 43330181)) (node (lf 86569) (lf 7473263518194712) (lf 86569) (lf 86569)) (node (lf 11428729413) (lf 7330462296989704) (lf 11428729413) (lf 11428729413)) (lf 124579)) (node (node (lf 38083211) (lf 13426107645976) (lf 38083211) (lf 38083211)) (node (lf 62212749) (lf 7190414955148318) (lf 62212749) (lf 62212749)) (node (lf 31864494795) (lf 6274108103346196) (lf 31864494795) (lf 31864494795)) (lf 62770895)) (node (node (lf 4938833749578622995) (lf 17480968371258) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16016933) (lf 7261199774810170) (lf 16016933) (lf 16016933)) (node (lf 42515) (lf 16793095694398) (lf 42515) (lf 42515)) (lf 65922747)) (node (node (lf 49100435) (lf 7471888054907920) (lf 49100435) (lf 49100435)) (node (lf 96829) (lf 55394360) (lf 96829) (lf 96829)) (node (lf 42523) (lf 6626917657633840) (lf 42523) (lf 42523)) (lf 220445))) (node (node (node (lf 6977933276680327) (lf 220075) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14103628297) (lf 13766462820380) (lf 14103628297) (lf 14103628297)) (node (lf 60661447) (lf 8386818101245960) (lf 60661447) (lf 60661447)) (lf 62245541)) (node (node (lf 38084231) (lf 26222821404) (lf 38084231) (lf 38084231)) (node (lf 62750385) (lf 8950870523287582) (lf 62750385) (lf 62750385)) (node (lf 6020121941324106766) (lf 8315763772384276) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 55889)) (node (node (lf 14588969297028) (lf 14595423774792) (lf 14588969297028) (lf 14588969297028)) (node (lf 10844766130430996) (lf 7895069038252096) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 8600134121530564) (lf 8385997225615396) (lf 8600134121530564) (lf 8600134121530564)) (lf 33355327)) (node (node (lf 21650814607) (lf 7895474912664592) (lf 21650814607) (lf 21650814607)) (node (lf 8471211551) (lf 16247776925758) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 8316592164207664) (lf 128715) (lf 128715)) (lf 216361)))) (node (node (node (node (lf 75397) (lf 210235) (lf 75397) (lf 75397)) (node (lf 15414813339792) (lf 7892177451498520) (lf 15414813339792) (lf 15414813339792)) (node (lf 50163359) (lf 8172963088050184) (lf 50163359) (lf 50163359)) (node (lf 48671) (lf 8598067411450930) (lf 48671) (lf 48671))) (node (node (lf 27022140041) (lf 209281) (lf 27022140041) (lf 27022140041)) (node (lf 15966585309320) (lf 14045636759580) (lf 15966585309320) (lf 15966585309320)) (node (lf 31329723081) (lf 7330600272815116) (lf 31329723081) (lf 31329723081)) (lf 61198025)) (node (node (lf 9575653213215756) (lf 14182426123294) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 12866065) (lf 7895065817026600) (lf 12866065) (lf 12866065)) (node (lf 25469519) (lf 13078754262052) (lf 25469519) (lf 25469519)) (lf 126583)) (node (node (lf 6414433838244998) (lf 7469551592681488) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8739122713) (lf 7473270497516620) (lf 8739122713) (lf 8739122713)) (node (lf 108183) (lf 8386959298296868) (lf 108183) (lf 108183)) (lf 198921))) (node (node (node (lf 18092549) (lf 214345) (lf 18092549) (lf 18092549)) (node (lf 85543) (lf 8949632767390744) (lf 85543) (lf 85543)) (node (lf 11263474171670576) (lf 11425701448712) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 118501) (lf 8319479992864828) (lf 118501) (lf 118501))) (node (node (lf 53288587) (lf 14182422453264) (lf 53288587) (lf 53288587)) (node (lf 44911245) (lf 7892865451577374) (lf 44911245) (lf 44911245)) (node (lf 105037) (lf 8316450161850382) (lf 105037) (lf 105037)) (lf 121453)) (node (node (lf 28097979021) (lf 14182432414774) (lf 28097979021) (lf 28097979021)) (node (lf 32664022707) (lf 7894517940256822) (lf 32664022707) (lf 32664022707)) (node (lf 28105872017) (lf 14317583900722) (lf 28105872017) (lf 28105872017)) (lf 33081643224)) (node (node (lf 7610840062175368) (lf 8947707548285968) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 5660817894048293914) (lf 29967806478) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994457) (lf 8386822127777830) (lf 56994457) (lf 56994457)) (lf 212243))) (node (node (node (lf 69127) (lf 221525) (lf 69127) (lf 69127)) (node (lf 14103629349) (lf 8952244107526168) (lf 14103629349) (lf 14103629349)) (node (lf 30791799493) (lf 7330599735944200) (lf 30791799493) (lf 30791799493)) (lf 27576869)) (node (node (lf 53811845) (lf 14590446446616) (lf 53811845) (lf 53811845)) (node (lf 16241463478412) (lf 7050089782607902) (lf 16241463478412) (lf 16241463478412)) (node (lf 29717011085) (lf 8596276678510612) (lf 29717011085) (lf 29717011085)) (lf 56941)) (node (node (lf 47001235) (lf 14044996081728) (lf 47001235) (lf 47001235)) (node (lf 30696997) (lf 7472855764734010) (lf 30696997) (lf 30696997)) (node (lf 108179) (lf 5992772710976548) (lf 108179) (lf 108179)) (lf 65919677)) (node (node (lf 9996488740972556) (lf 7190825392963600) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17070621) (lf 15352403632164) (lf 17070621) (lf 17070621)) (node (lf 6237280849675981850) (lf 8386136275182640) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 217375))) (node (node (node (lf 9808650761) (lf 205711) (lf 9808650761) (lf 9808650761)) (node (lf 14107824649) (lf 12806265531420) (lf 14107824649) (lf 14107824649)) (node (lf 102985) (lf 8177086256685064) (lf 102985) (lf 102985)) (lf 8601235784829092)) (node (node (lf 54338191) (lf 27691621404) (lf 54338191) (lf 54338191)) (node (lf 62740135) (lf 7895889108576286) (lf 62740135) (lf 62740135)) (node (lf 32132931275) (lf 13076581085204) (lf 32132931275) (lf 32132931275)) (lf 27566641)) (node (node (lf 28494080644) (lf 14595960645708) (lf 28494080644) (lf 28494080644)) (node (lf 8470687271) (lf 7895343916161088) (lf 8470687271) (lf 8470687271)) (node (lf 48729) (lf 8315765919867940) (lf 48729) (lf 48729)) (lf 17557085609182)) (node (node (lf 7821947101064334) (lf 10878086297624) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 25954186935) (lf 11013942417416) (lf 25954186935) (lf 25954186935)) (node (lf 113245) (lf 8319478382252080) (lf 113245) (lf 113245)) (lf 203051)))) (node (node (node (node (lf 75399) (lf 198973) (lf 75399) (lf 75399)) (node (lf 18979) (lf 7470652178059288) (lf 18979) (lf 18979)) (node (lf 8950050334534814) (lf 21510516744) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 114335) (lf 15968178829368) (lf 114335) (lf 114335))) (node (node (lf 7048438653193348) (lf 26210220048) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 20492642436106) (lf 14183613110300) (lf 20492642436106) (lf 20492642436106)) (node (lf 7614145052117128) (lf 8597924872222732) (lf 7614145052117128) (lf 7614145052117128)) (lf 61182633)) (node (node (lf 21647138445) (lf 15419376713758) (lf 21647138445) (lf 21647138445)) (node (lf 98993) (lf 7895890450753576) (lf 98993) (lf 98993)) (node (lf 10891858449) (lf 12941583743014) (lf 10891858449) (lf 10891858449)) (lf 126695)) (node (node (lf 9857674860046344) (lf 12526286288912) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 14963225) (lf 8952251086848076) (lf 14963225) (lf 14963225)) (node (lf 102039) (lf 8390120394250276) (lf 102039) (lf 102039)) (lf 198925))) (node (node (node (lf 18106885) (lf 212301) (lf 18106885) (lf 18106885)) (node (lf 5299825683971458054) (lf 7472301445513240) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25953925280) (lf 8174200038640648) (lf 25953925280) (lf 25953925280)) (node (lf 117411) (lf 8319480261300286) (lf 117411) (lf 117411))) (node (node (lf 10339228165) (lf 15419373043728) (lf 10339228165) (lf 10339228165)) (node (lf 49636005) (lf 7049402587835422) (lf 49636005) (lf 49636005)) (node (lf 10891856397) (lf 12253580518420) (lf 10891856397) (lf 10891856397)) (lf 62245581)) (node (node (lf 28097987217) (lf 17480967322678) (lf 28097987217) (lf 28097987217)) (node (lf 16655125669538) (lf 8950873744513078) (lf 16655125669538) (lf 16655125669538)) (node (lf 30253882001) (lf 32791128120) (lf 30253882001) (lf 30253882001)) (lf 33355323)) (node (node (lf 14864921995400) (lf 7470651104317456) (lf 14864921995400) (lf 14864921995400)) (node (lf 25684698795) (lf 14523470733332) (lf 25684698795) (lf 25684698795)) (node (lf 111305) (lf 8389845784776742) (lf 111305) (lf 111305)) (lf 217369))) (node (node (node (lf 18632199) (lf 210267) (lf 18632199) (lf 18632199)) (node (lf 7661178377) (lf 14039999593500) (lf 7661178377) (lf 7661178377)) (node (lf 8036082504795268) (lf 14311925772296) (lf 8036082504795268) (lf 8036082504795268)) (lf 30722597)) (node (node (lf 10607664647) (lf 21918923804) (lf 10607664647) (lf 10607664647)) (node (lf 46487207) (lf 7894514719031326) (lf 46487207) (lf 46487207)) (node (lf 8318658068976836) (lf 12114506833940) (lf 8318658068976836) (lf 8318658068976836)) (lf 29151825)) (node (node (lf 11416119827) (lf 14594751899712) (lf 11416119827) (lf 11416119827)) (node (lf 30702137) (lf 8950874281383994) (lf 30702137) (lf 30702137)) (node (lf 6128138514200037396) (lf 6696460157996068) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33618516188)) (node (node (lf 5119330265992800268) (lf 8950044010512400) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 99005) (lf 15352406777904) (lf 99005) (lf 99005)) (node (lf 128733) (lf 16378886647856) (lf 128733) (lf 128733)) (lf 199973))) (node (node (node (lf 4758337232222555140) (lf 203659) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31317118629) (lf 13219120837660) (lf 31317118629) (lf 31317118629)) (node (lf 5912387943877872648) (lf 8389841758244872) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 62771943)) (node (node (lf 7258857692533894) (lf 30107549724) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 50155151) (lf 7893828866436136) (lf 50155151) (lf 50155151)) (node (lf 8389164252632262) (lf 7331288541329428) (lf 8389164252632262) (lf 8389164252632262)) (lf 65923827)) (node (node (lf 6565383) (lf 14596220692558) (lf 6565383) (lf 6565383)) (node (lf 5588619561984091158) (lf 8951012525644864) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 42567) (lf 15964957601828) (lf 42567) (lf 42567)) (lf 65121)) (node (node (lf 7824008685366414) (lf 13214557419544) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50691767) (lf 8172413332232200) (lf 50691767) (lf 50691767)) (node (lf 24422989) (lf 13080607617074) (lf 24422989) (lf 24422989)) (lf 203057)))) (node (node (node (node (lf 83595) (lf 215361) (lf 83595) (lf 83595)) (node (lf 85667) (lf 7049401782529048) (lf 85667) (lf 85667)) (node (lf 17071677) (lf 6203737748031496) (lf 17071677) (lf 17071677)) (node (lf 15491736383696) (lf 16799258171448) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 3938827) (lf 12528860032016) (lf 3938827) (lf 3938827)) (node (lf 120491) (lf 14596199980060) (lf 120491) (lf 120491)) (node (lf 8177645701662856) (lf 12940773718030) (lf 8177645701662856) (lf 8177645701662856)) (lf 62773995)) (node (node (lf 23798817423) (lf 13426111840296) (lf 23798817423) (lf 23798817423)) (node (lf 50684561) (lf 7190418176373814) (lf 50684561) (lf 50684561)) (node (lf 25469513) (lf 13080364874800) (lf 25469513) (lf 25469513)) (lf 66973415)) (node (node (lf 9857679021582344) (lf 14587878455312) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8471737907) (lf 28355620872) (lf 8471737907) (lf 8471737907)) (node (lf 23374409) (lf 6626778876502054) (lf 23374409) (lf 23374409)) (lf 200975))) (node (node (node (lf 51712645) (lf 215375) (lf 51712645) (lf 51712645)) (node (lf 48057991) (lf 7895063669542936) (lf 48057991) (lf 48057991)) (node (lf 101059) (lf 7330049980126216) (lf 101059) (lf 101059)) (lf 124651)) (node (node (lf 9434636550935556) (lf 13421544225816) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 62225073) (lf 7893827524258846) (lf 62225073) (lf 62225073)) (node (lf 5984022775292528652) (lf 15964432289812) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 33349199)) (node (node (lf 7330465535302796) (lf 14044994508858) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 16020019) (lf 8951423500331062) (lf 16020019) (lf 16020019)) (node (lf 15421268400272) (lf 15968193531964) (lf 15421268400272) (lf 15421268400272)) (lf 128699)) (node (node (lf 15482395) (lf 7471613176998928) (lf 15482395) (lf 15482395)) (node (lf 8809175004832938) (lf 15349715073044) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 47691) (lf 8316453919946794) (lf 47691) (lf 47691)) (lf 212253))) (node (node (node (lf 52236935) (lf 207763) (lf 52236935) (lf 52236935)) (node (lf 6587435529) (lf 17475986537500) (lf 6587435529) (lf 6587435529)) (node (lf 20746823) (lf 16785836371976) (lf 20746823) (lf 20746823)) (lf 61196997)) (node (node (lf 9505144613639174) (lf 26220194844) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 50160295) (lf 7895064474849310) (lf 50160295) (lf 50160295)) (node (lf 8318658068973708) (lf 8174888844025876) (lf 8318658068973708) (lf 8318658068973708)) (lf 29139505)) (node (node (lf 22297109) (lf 17480559688768) (lf 22297109) (lf 22297109)) (node (lf 16009749) (lf 8952248670928954) (lf 16009749) (lf 16009749)) (node (lf 32940337861) (lf 12116654317604) (lf 32940337861) (lf 32940337861)) (lf 17212680288444)) (node (node (lf 10069198377858070) (lf 7895062595801104) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17062723131) (lf 28369254456) (lf 17062723131) (lf 17062723131)) (node (lf 128735) (lf 8316454725253168) (lf 128735) (lf 128735)) (lf 197927))) (node (node (node (lf 27015844487) (lf 213919) (lf 27015844487) (lf 27015844487)) (node (lf 23800924809) (lf 15418152481820) (lf 23800924809) (lf 23800924809)) (node (lf 31327621831) (lf 5780426305054732) (lf 31327621831) (lf 31327621831)) (lf 64872167)) (node (node (lf 10876100109) (lf 12528863702046) (lf 10876100109) (lf 10876100109)) (node (lf 13080367549582) (lf 8949634914874408) (lf 13080367549582) (lf 13080367549582)) (node (lf 8389164117101710) (lf 7331425980283924) (lf 8389164117101710) (lf 8389164117101710)) (lf 8813030826419378)) (node (node (lf 41759383) (lf 15421659725908) (lf 41759383) (lf 41759383)) (node (lf 16930540709030) (lf 7262026287585352) (lf 16930540709030) (lf 16930540709030)) (node (lf 6165082517612825622) (lf 6697971986495524) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 51572686912)) (node (node (lf 25946308241) (lf 14588952197144) (lf 25946308241) (lf 25946308241)) (node (lf 66945727) (lf 7328125834763272) (lf 66945727) (lf 66945727)) (node (lf 59095757) (lf 16791473516594) (lf 59095757) (lf 59095757)) (lf 214325))))) (node (node (node (node (node (lf 4650039322884967428) (lf 214327) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30249665177) (lf 7188490004479000) (lf 30249665177) (lf 30249665177)) (node (lf 50165407) (lf 6624850704607240) (lf 50165407) (lf 50165407)) (node (lf 49759) (lf 8386823738390578) (lf 49759) (lf 49759))) (node (node (lf 27015844485) (lf 219519) (lf 27015844485) (lf 27015844485)) (node (lf 15966585310372) (lf 14594320924700) (lf 15966585310372) (lf 15966585310372)) (node (lf 28104297097) (lf 6625950753114124) (lf 28104297097) (lf 28104297097)) (lf 8671741968485542)) (node (node (lf 10876099081) (lf 13426109218846) (lf 10876099081) (lf 10876099081)) (node (lf 90673) (lf 7894516061208616) (lf 90673) (lf 90673)) (node (lf 10892384785) (lf 12254120535076) (lf 10892384785) (lf 10892384785)) (lf 125653)) (node (node (lf 41758343) (lf 17484863044704) (lf 41758343) (lf 41758343)) (node (lf 17068599) (lf 7895894745720904) (lf 17068599) (lf 17068599)) (node (lf 111255) (lf 8597928093448228) (lf 111255) (lf 111255)) (lf 203659))) (node (node (node (lf 68101) (lf 209221) (lf 68101) (lf 68101)) (node (lf 44386949) (lf 6768201681630232) (lf 44386949) (lf 44386949)) (node (lf 17070649) (lf 8385168833792008) (lf 17070649) (lf 17070649)) (node (lf 54885) (lf 8177093236006972) (lf 54885) (lf 54885))) (node (node (lf 53287563) (lf 13426105548816) (lf 53287563) (lf 53287563)) (node (lf 46487181) (lf 17484844941340) (lf 46487181) (lf 46487181)) (node (lf 61710027) (lf 7330600541250574) (lf 61710027) (lf 61710027)) (lf 62772939)) (node (node (lf 28089588361) (lf 13425310200886) (lf 28089588361) (lf 28089588361)) (node (lf 15494707) (lf 7190830493237302) (lf 15494707) (lf 15494707)) (node (lf 30253883085) (lf 23932727346) (lf 30253883085) (lf 30253883085)) (lf 33081643224)) (node (node (lf 29165431433) (lf 7188488930737168) (lf 29165431433) (lf 29165431433)) (node (lf 16525325875) (lf 14523737072652) (lf 16525325875) (lf 16525325875)) (node (lf 59093717) (lf 7331290957248550) (lf 59093717) (lf 59093717)) (lf 215313))) (node (node (node (lf 51718789) (lf 214357) (lf 51718789) (lf 51718789)) (node (lf 6587436581) (lf 8951007156935704) (lf 6587436581) (lf 6587436581)) (node (lf 5840188786643076100) (lf 8174887233413128) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 100003)) (node (node (lf 53811851) (lf 13770107686936) (lf 53811851) (lf 53811851)) (node (lf 62225037) (lf 7471889933956126) (lf 62225037) (lf 62225037)) (node (lf 31863445189) (lf 11289873106964) (lf 31863445189) (lf 31863445189)) (lf 66969295)) (node (node (lf 39660179) (lf 13769707917376) (lf 39660179) (lf 39660179)) (node (lf 16016917) (lf 7472306008916026) (lf 16016917) (lf 16016917)) (node (lf 109267) (lf 16248977021032) (lf 109267) (lf 109267)) (lf 65918651)) (node (node (lf 49100427) (lf 7894100523119632) (lf 49100427) (lf 49100427)) (node (lf 17070651) (lf 14523743364132) (lf 17070651) (lf 17070651)) (node (lf 63051) (lf 7330605104653360) (lf 63051) (lf 63051)) (lf 210207))) (node (node (node (lf 70153) (lf 199021) (lf 70153) (lf 70153)) (node (lf 7663276553) (lf 14591099686940) (lf 7663276553) (lf 7663276553)) (node (lf 54365831) (lf 8175849306094600) (lf 54365831) (lf 54365831)) (lf 64342725)) (node (node (lf 27821153927) (lf 26894700572) (lf 27821153927) (lf 27821153927)) (node (lf 62743183) (lf 7473264323501086) (lf 62743183) (lf 62743183)) (node (lf 6020685853485732878) (lf 8386132517086228) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 55857)) (node (node (lf 28494080658) (lf 17481641819208) (lf 28494080658) (lf 28494080658)) (node (lf 10844765591980052) (lf 8950600208781376) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 7755433910044820) (lf 12254093272100) (lf 7755433910044820) (lf 7755433910044820)) (lf 33353279)) (node (node (lf 25677872791) (lf 7895887229528080) (lf 25677872791) (lf 25677872791)) (node (lf 17062196791) (lf 16247781644368) (lf 17062196791) (lf 17062196791)) (node (lf 104091) (lf 8386960908909616) (lf 104091) (lf 104091)) (lf 220457)))) (node (node (node (node (lf 83589) (lf 212283) (lf 83589) (lf 83589)) (node (lf 15418974878872) (lf 8947708622027800) (lf 15418974878872) (lf 15418974878872)) (node (lf 66944695) (lf 8384069322156040) (lf 66944695) (lf 66944695)) (node (lf 115423) (lf 8319478650687538) (lf 115423) (lf 115423))) (node (node (lf 27022144137) (lf 13420736819216) (lf 27022144137) (lf 27022144137)) (node (lf 87595) (lf 14595394670620) (lf 87595) (lf 87595)) (node (lf 31327621769) (lf 6909074999375884) (lf 31327621769) (lf 31327621769)) (lf 61197993)) (node (node (lf 9575653213215752) (lf 14590448019486) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 17064465) (lf 7473128226723880) (lf 17064465) (lf 17064465)) (node (lf 21274129) (lf 14315704852516) (lf 21274129) (lf 21274129)) (lf 33353271)) (node (node (lf 78361) (lf 8947295231422480) (lf 78361) (lf 78361)) (node (lf 7664849433) (lf 7895482965728332) (lf 7664849433) (lf 7664849433)) (node (lf 114375) (lf 8598065532402724) (lf 114375) (lf 114375)) (lf 200969))) (node (node (node (lf 5511685) (lf 216393) (lf 5511685) (lf 5511685)) (node (lf 10347921624810502) (lf 7050088977301528) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 25954187937) (lf 6626087655197704) (lf 25954187937) (lf 25954187937)) (node (lf 120549) (lf 8389848737566780) (lf 120549) (lf 120549))) (node (node (lf 72205) (lf 14590444349456) (lf 72205) (lf 72205)) (node (lf 62215845) (lf 8948396622106654) (lf 62215845) (lf 62215845)) (node (lf 14649955909) (lf 11291507836948) (lf 14649955909) (lf 14649955909)) (lf 25028547102796)) (node (node (lf 23798817417) (lf 14592999467062) (lf 23798817417) (lf 23798817417)) (node (lf 32662972051) (lf 8950049110786102) (lf 32662972051) (lf 32662972051)) (node (lf 30253883025) (lf 25274906680) (lf 30253883025) (lf 30253883025)) (lf 64606424)) (node (node (lf 14864921996436) (lf 6766963657297936) (lf 14864921996436) (lf 14864921996436)) (node (lf 25685227187) (lf 28361959444) (lf 25685227187) (lf 25685227187)) (node (lf 59093705) (lf 8597928361883686) (lf 59093705) (lf 59093705)) (lf 211225))) (node (node (node (lf 3936775) (lf 210263) (lf 3936775) (lf 3936775)) (node (lf 7663276583) (lf 11566088993820) (lf 7663276583) (lf 7663276583)) (node (lf 30791801541) (lf 12937530994696) (lf 30791801541) (lf 30791801541)) (lf 30726757)) (node (node (lf 14038137640068) (lf 14594741413912) (lf 14038137640068) (lf 14038137640068)) (node (lf 16243075667084) (lf 7190827272011806) (lf 16243075667084) (lf 16243075667084)) (node (lf 31864494733) (lf 6626089265810452) (lf 31864494733) (lf 31864494733)) (lf 29153873)) (node (node (lf 47003283) (lf 14182024780864) (lf 47003283) (lf 47003283)) (node (lf 30696981) (lf 7895068232945722) (lf 30696981) (lf 30696981)) (node (lf 109141) (lf 6203878945082404) (lf 109141) (lf 109141)) (lf 64346813)) (node (node (lf 9998687764228108) (lf 7261194137665552) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 21723960603676) (lf 14525086070822) (lf 21723960603676) (lf 21723960603676)) (node (lf 114397) (lf 12942899703856) (lf 114397) (lf 114397)) (lf 218399))) (node (node (node (lf 9808654857) (lf 216433) (lf 9808654857) (lf 9808654857)) (node (lf 5335924988247820296) (lf 13218583964700) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 14112033289) (lf 8317823746088968) (lf 14112033289) (lf 14112033289)) (lf 27577895)) (node (node (lf 41754251) (lf 27700010012) (lf 41754251) (lf 41754251)) (node (lf 50157199) (lf 8951420279105566) (lf 50157199) (lf 50157199)) (node (lf 32132931271) (lf 16375128551444) (lf 32132931271) (lf 32132931271)) (lf 41521)) (node (node (lf 77335) (lf 15420585984076) (lf 77335) (lf 77335)) (node (lf 8470160935) (lf 8950875086690368) (lf 8470160935) (lf 8470160935)) (node (lf 45639) (lf 8386134664569892) (lf 45639) (lf 45639)) (lf 17557085600958)) (node (node (lf 7824008820896918) (lf 11565283686424) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 50691771) (lf 9638995040264) (lf 50691771) (lf 50691771)) (node (lf 25475669) (lf 8389847126954032) (lf 25475669) (lf 25475669)) (lf 207147)))) (node (node (node (node (lf 83591) (lf 209815) (lf 83591) (lf 83591)) (node (lf 20003) (lf 7892864646271000) (lf 20003) (lf 20003)) (node (lf 98881) (lf 12940772145160) (lf 98881) (lf 98881)) (node (lf 115297) (lf 16243057784888) (lf 115297) (lf 115297))) (node (node (lf 7048439726935172) (lf 11222518873104) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 10492234942923786) (lf 14595931543580) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8177095005538440) (lf 6624851509913614) (lf 8177095005538440) (lf 8177095005538440)) (lf 16042568028328)) (node (node (lf 28089589389) (lf 17476666063902) (lf 28089589389) (lf 28089589389)) (node (lf 90769) (lf 8951421621282856) (lf 90769) (lf 90769)) (node (lf 25469517) (lf 12255731147824) (lf 25469517) (lf 25469517)) (lf 126647)) (node (node (lf 9857679021583380) (lf 12801165244432) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8739115545) (lf 7895895551027278) (lf 8739115545) (lf 8739115545)) (node (lf 126615) (lf 8601226628356132) (lf 126615) (lf 126615)) (lf 199949))) (node (node (node (lf 37032581) (lf 216397) (lf 37032581) (lf 37032581)) (node (lf 48059047) (lf 7894513913724952) (lf 48059047) (lf 48059047)) (node (lf 25953919136) (lf 8385306272746504) (lf 25953919136) (lf 25953919136)) (node (lf 120551) (lf 8389849006002238) (lf 120551) (lf 120551))) (node (node (lf 10342375949) (lf 17480957361168) (lf 10342375949) (lf 10342375949)) (node (lf 46484109) (lf 7190140077239326) (lf 46484109) (lf 46484109)) (node (lf 14651005453) (lf 21513662484) (lf 14651005453) (lf 14651005453)) (lf 121573)) (node (node (lf 6203464102779016) (lf 13219146793018) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 16654588003474) (lf 7895480012938294) (lf 16654588003474) (lf 16654588003474)) (node (lf 30253879953) (lf 13081975487548) (lf 30253879953) (lf 30253879953)) (lf 130811)) (node (node (lf 79387) (lf 7892863572529168) (lf 79387) (lf 79387)) (node (lf 25145726619) (lf 14523739169812) (lf 25145726619) (lf 25145726619)) (node (lf 56988313) (lf 6626779413372970) (lf 56988313) (lf 56988313)) (lf 218393))) (node (node (node (lf 37556871) (lf 212315) (lf 37556871) (lf 37556871)) (node (lf 14107824679) (lf 14177439071260) (lf 14107824679) (lf 14107824679)) (node (lf 8036632260609156) (lf 15961199505416) (lf 8036632260609156) (lf 8036632260609156)) (lf 26511909)) (node (node (lf 10611335695) (lf 26213891100) (lf 10611335695) (lf 10611335695)) (node (lf 50160299) (lf 8950045889560606) (lf 50160299) (lf 50160299)) (node (lf 7754883078391948) (lf 6626776460582932) (lf 7754883078391948) (lf 7754883078391948)) (lf 29151793)) (node (node (lf 7614997) (lf 15418975371328) (lf 7614997) (lf 7614997)) (node (lf 14961173) (lf 7473268081597498) (lf 14961173) (lf 14961173)) (node (lf 6128983214411523092) (lf 8174203796737060) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33618516156)) (node (node (lf 9998691925764108) (lf 7191375148781584) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 97855) (lf 14525089216562) (lf 97855) (lf 97855)) (node (lf 113307) (lf 6909079831214128) (lf 113307) (lf 113307)) (lf 202021))) (node (node (node (lf 4758337233296296964) (lf 215971) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 23800925833) (lf 13768878748700) (lf 23800925833) (lf 23800925833)) (node (lf 5912387943877871624) (lf 8390116636153864) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 64869095)) (node (node (lf 74257) (lf 30115938332) (lf 74257) (lf 74257)) (node (lf 62750375) (lf 8949360036965416) (lf 62750375) (lf 62750375)) (node (lf 7825252091006094) (lf 8316450967156756) (lf 7825252091006094) (lf 7825252091006094)) (lf 64349875)) (node (node (lf 14430743) (lf 14596229081166) (lf 14430743) (lf 14430743)) (node (lf 5588619561984085014) (lf 7895893671979072) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 60999) (lf 16239836557348) (lf 60999) (lf 60999)) (lf 65089)) (node (node (lf 21650813585) (lf 13764315330584) (lf 21650813585) (lf 21650813585)) (node (lf 25954184863) (lf 11014210853896) (lf 25954184863) (lf 25954184863)) (node (lf 24422941) (lf 14317562916914) (lf 24422941) (lf 24422941)) (lf 204081)))) (node (node (node (node (lf 99979) (lf 219457) (lf 99979) (lf 99979)) (node (lf 87715) (lf 7190139271932952) (lf 87715) (lf 87715)) (node (lf 8740696625) (lf 11288262494216) (lf 8740696625) (lf 8740696625)) (node (lf 7931769028452512) (lf 8316593774820412) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 11278859) (lf 13424763366416) (lf 11278859) (lf 11278859)) (node (lf 49108619) (lf 15420836846620) (lf 49108619) (lf 49108619)) (node (lf 104011) (lf 6625951021549582) (lf 104011) (lf 104011)) (lf 65919723)) (node (node (lf 28093784719) (lf 15415754145832) (lf 28093784719) (lf 28093784719)) (node (lf 50684585) (lf 7471893155181622) (lf 50684585) (lf 50684585)) (node (lf 13040390673) (lf 14317315465264) (lf 13040390673) (lf 13040390673)) (lf 66973367)) (node (node (lf 21649239701) (lf 15412515321872) (lf 21649239701) (lf 21649239701)) (node (lf 8471737899) (lf 29966233608) (lf 8471737899) (lf 8471737899)) (node (lf 23374361) (lf 8174891259944998) (lf 23374361) (lf 23374361)) (lf 203023))) (node (node (node (lf 39131781) (lf 216399) (lf 39131781) (lf 39131781)) (node (lf 60649127) (lf 8950594840072216) (lf 60649127) (lf 60649127)) (node (lf 102083) (lf 8174474916549640) (lf 102083) (lf 102083)) (lf 120515)) (node (node (lf 9434638162336266) (lf 13424765463576) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 62218893) (lf 8949358694788126) (lf 62218893) (lf 62218893)) (node (lf 5984585725245949964) (lf 16239310198804) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 66969323)) (node (node (lf 7330465535302792) (lf 14182433463354) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 14968357) (lf 8952248134058038) (lf 14968357) (lf 14968357)) (node (lf 15421268398224) (lf 16243071440956) (lf 15421268398224) (lf 15421268398224)) (lf 66975475)) (node (node (lf 41760403) (lf 7893825645210640) (lf 41760403) (lf 41760403)) (node (lf 8809175004832922) (lf 15349983509524) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 63069) (lf 8316591358901290) (lf 63069) (lf 63069)) (lf 215325))) (node (node (node (lf 43851399) (lf 211297) (lf 43851399) (lf 43851399)) (node (lf 14105727525) (lf 12529507520540) (lf 14105727525) (lf 14105727525)) (node (lf 54366919) (lf 7331286930716680) (lf 54366919) (lf 54366919)) (lf 61196965)) (node (node (lf 21378702987) (lf 25007256604) (lf 21378702987) (lf 21378702987)) (node (lf 46485135) (lf 8950595645378590) (lf 46485135) (lf 46485135)) (node (lf 106063) (lf 12251945788436) (lf 106063) (lf 106063)) (lf 55913)) (node (node (lf 28628560531) (lf 17480549959232) (lf 28628560531) (lf 28628560531)) (node (lf 30702117) (lf 7191381591232576) (lf 30702117) (lf 30702117)) (node (lf 32940337813) (lf 6626778608066596) (lf 32940337813) (lf 32940337813)) (lf 32811104444)) (node (node (lf 10069198377858062) (lf 8950593766330384) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8740695583) (lf 16246165788732) (lf 8740695583) (lf 8740695583)) (node (lf 108235) (lf 8386823469955120) (lf 108235) (lf 108235)) (lf 200999))) (node (node (node (lf 22722974343) (lf 211867) (lf 22722974343) (lf 22722974343)) (node (lf 31319216805) (lf 17479744648220) (lf 31319216805) (lf 31319216805)) (node (lf 28104298121) (lf 6273007517968396) (lf 28104298121) (lf 28104298121)) (lf 62770887)) (node (node (lf 6581132809) (lf 13424767036446) (lf 6581132809) (lf 6581132809)) (node (lf 16380783056038) (lf 7050091124785192) (lf 16380783056038) (lf 16380783056038)) (node (lf 107089) (lf 8386957150813204) (lf 107089) (lf 107089)) (lf 125557)) (node (node (lf 40185479) (lf 15421668114516) (lf 40185479) (lf 40185479)) (node (lf 16930540709014) (lf 7473132521691208) (lf 16930540709014) (lf 16930540709014)) (node (lf 111315) (lf 7331290688813092) (lf 111315) (lf 111315)) (lf 197891)) (node (node (lf 30241275537) (lf 15413589063704) (lf 30241275537) (lf 30241275537)) (node (lf 34276212383) (lf 8383657005292552) (lf 34276212383) (lf 34276212383)) (node (lf 115421) (lf 6697973865543730) (lf 115421) (lf 115421)) (lf 219445))))) (node (node (node (node (node (lf 69253) (lf 219447) (lf 69253) (lf 69253)) (node (lf 30249665169) (lf 7258858749180952) (lf 30249665169) (lf 30249665169)) (node (lf 66944699) (lf 6906325683415048) (lf 66944699) (lf 66944699)) (node (lf 48719) (lf 8597929972496434) (lf 48719) (lf 48719))) (node (node (lf 22722978441) (lf 221567) (lf 22722978441) (lf 22722978441)) (node (lf 8174891678910600) (lf 15418957791260) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31329718981) (lf 6626088192068620) (lf 31329718981) (lf 31329718981)) (lf 119401)) (node (node (lf 10884489741) (lf 13770109259806) (lf 10884489741) (lf 10884489741)) (node (lf 8737018385) (lf 8950047231737896) (lf 8737018385) (lf 8737018385)) (node (lf 21274185) (lf 22053679140) (lf 21274185) (lf 21274185)) (lf 64342741)) (node (node (lf 48053911) (lf 10464695169040) (lf 48053911) (lf 48053911)) (node (lf 14970409) (lf 8951425916250184) (lf 14970409) (lf 14970409)) (node (lf 108231) (lf 8175853064191012) (lf 108231) (lf 108231)) (lf 208131))) (node (node (node (lf 3412485) (lf 211273) (lf 3412485) (lf 3412485)) (node (lf 60117669) (lf 7471889128649752) (lf 60117669) (lf 60117669)) (node (lf 17070641) (lf 5992768952880136) (lf 17070641) (lf 17070641)) (node (lf 54887) (lf 8317830725410876) (lf 54887) (lf 54887))) (node (node (lf 40705675) (lf 13770105589776) (lf 40705675) (lf 40705675)) (node (lf 62218923) (lf 6766965536346142) (lf 62218923) (lf 62218923)) (node (lf 54367883) (lf 12938336301070) (lf 54367883) (lf 54367883)) (lf 62772907)) (node (node (lf 23798817421) (lf 13218609922102) (lf 23798817421) (lf 23798817421)) (node (lf 15492627) (lf 7261199237939254) (lf 15492627) (lf 15492627)) (node (lf 28105874065) (lf 12943194355762) (lf 28105874065) (lf 28105874065)) (lf 64612584)) (node (node (lf 29167530633) (lf 7469963909544976) (lf 29167530633) (lf 29167530633)) (node (lf 5658706694147429402) (lf 28356669452) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 56994505) (lf 8175715893671974) (lf 56994505) (lf 56994505)) (lf 216337))) (node (node (node (lf 51726981) (lf 217429) (lf 51726981) (lf 51726981)) (node (lf 7661178405) (lf 7895888303269912) (lf 7661178405) (lf 7661178405)) (node (lf 5840189336935760900) (lf 12250335175688) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 8530729332999330)) (node (node (lf 38083205) (lf 14044985595928) (lf 38083205) (lf 38083205)) (node (lf 12942928595084) (lf 7894102402167838) (lf 12942928595084) (lf 12942928595084)) (node (lf 31864494789) (lf 6625951826855956) (lf 31864494789) (lf 31864494789)) (lf 17486886587598)) (node (node (lf 40708755) (lf 13770118172736) (lf 40708755) (lf 40708755)) (node (lf 30702131) (lf 7894518477127738) (lf 30702131) (lf 30702131)) (node (lf 108227) (lf 16386415975528) (lf 108227) (lf 108227)) (lf 65923821)) (node (node (lf 12803069781130) (lf 8949631693648912) (lf 12803069781130) (lf 12803069781130)) (node (lf 8740173341) (lf 14525085546532) (lf 8740173341) (lf 8740173341)) (node (lf 38427) (lf 8175030041076784) (lf 38427) (lf 38427)) (lf 213279))) (node (node (node (lf 5509489161) (lf 203117) (lf 5509489161) (lf 5509489161)) (node (lf 14107828777) (lf 15415736553500) (lf 14107828777) (lf 14107828777)) (node (lf 60657287) (lf 7331836686534664) (lf 60657287) (lf 60657287)) (lf 64342693)) (node (node (lf 41755279) (lf 27423184924) (lf 41755279) (lf 41755279)) (node (lf 50157223) (lf 7895476791712798) (lf 50157223) (lf 50157223)) (node (lf 6020685853485730830) (lf 8597238751192084) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 53841)) (node (node (lf 14588969297028) (lf 14183643782220) (lf 14588969297028) (lf 14588969297028)) (node (lf 93751) (lf 7262025213843520) (lf 93751) (lf 93751)) (node (lf 8600134121530516) (lf 6626916047021092) (lf 8600134121530516) (lf 8600134121530516)) (lf 33349183)) (node (node (lf 21381328527) (lf 8951418400057360) (lf 21381328527) (lf 21381328527)) (node (lf 17062196767) (lf 16795926849616) (lf 17062196767) (lf 17062196767)) (node (lf 128667) (lf 8317829114798128) (lf 128667) (lf 128667)) (lf 197931)))) (node (node (node (node (lf 99973) (lf 215355) (lf 99973) (lf 99973)) (node (lf 15418974878864) (lf 6415121007530008) (lf 15418974878864) (lf 15418974878864)) (node (lf 34275683999) (lf 12116138418184) (lf 34275683999) (lf 34275683999)) (node (lf 114383) (lf 13081949796408) (lf 114383) (lf 114383))) (node (node (lf 5921439234722948) (lf 21915252752) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 20486199985162) (lf 15420031537180) (lf 20486199985162) (lf 20486199985162)) (node (lf 31329718921) (lf 7331287467587596) (lf 31329718921) (lf 31329718921)) (lf 61197001)) (node (node (lf 9575653213214728) (lf 14594742986782) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 20899323727888) (lf 7895340694935592) (lf 20899323727888) (lf 20899323727888)) (node (lf 13040392777) (lf 16789606033444) (lf 13040392777) (lf 13040392777)) (lf 126707)) (node (node (lf 7656974857) (lf 10877012555792) (lf 7656974857) (lf 7656974857)) (node (lf 17068585) (lf 7895895282591820) (lf 17068585) (lf 17068585)) (node (lf 126687) (lf 8319476771639332) (lf 126687) (lf 126687)) (lf 201993))) (node (node (node (lf 9705989) (lf 221513) (lf 9705989) (lf 9705989)) (node (lf 10351222039006754) (lf 7190826466705432) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 13288409751712) (lf 6696456399899656) (lf 13288409751712) (lf 13288409751712)) (node (lf 124645) (lf 8390123615475772) (lf 124645) (lf 124645))) (node (node (lf 3896777227) (lf 14594739316752) (lf 3896777227) (lf 3896777227)) (node (lf 62225067) (lf 6556821374921758) (lf 62225067) (lf 62225067)) (node (lf 10354461197) (lf 11428946791444) (lf 10354461197) (lf 10354461197)) (lf 62248653)) (node (node (lf 28093784713) (lf 15419383005238) (lf 28093784713) (lf 28093784713)) (node (lf 32664020627) (lf 8950598866604086) (lf 32664020627) (lf 32664020627)) (node (lf 30253882057) (lf 25543343160) (lf 30253882057) (lf 30253882057)) (lf 64082136)) (node (node (lf 14863981684872) (lf 7189176125509648) (lf 14863981684872) (lf 14863981684872)) (node (lf 25416263339) (lf 14521860114452) (lf 25416263339) (lf 25416263339)) (node (lf 115417) (lf 8175853332626470) (lf 115417) (lf 115417)) (lf 213273))) (node (node (node (lf 10228231) (lf 214359) (lf 10228231) (lf 10228231)) (node (lf 6587436553) (lf 13215362726940) (lf 6587436553) (lf 6587436553)) (node (lf 8036632798268098) (lf 13074970472456) (lf 8036632798268098) (lf 8036632798268098)) (lf 28625477)) (node (node (lf 73231) (lf 15419375140888) (lf 73231) (lf 73231)) (node (lf 16243074091148) (lf 7261196016713758) (lf 16243074091148) (lf 16243074091148)) (node (lf 31867640517) (lf 6626364143719444) (lf 31867640517) (lf 31867640517)) (lf 29153841)) (node (node (lf 7400970914441363) (lf 14182435036224) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16020005) (lf 7473130642643002) (lf 16020005) (lf 16020005)) (node (lf 15725791765) (lf 11429459545124) (lf 15725791765) (lf 15725791765)) (lf 64338621)) (node (node (lf 9998691925767188) (lf 7472300371771408) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 50690747) (lf 14525357128752) (lf 50690747) (lf 50690747)) (node (lf 113363) (lf 14317294481456) (lf 113363) (lf 113363)) (lf 220447))) (node (node (node (lf 4757210232804084740) (lf 218023) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 23800925861) (lf 15417615608860) (lf 23800925861) (lf 23800925861)) (node (lf 5912387943877872708) (lf 8599298724896776) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 29150759)) (node (node (lf 41754247) (lf 28496930844) (lf 41754247) (lf 41754247)) (node (lf 62750379) (lf 8952244912832542) (lf 62750379) (lf 62750379)) (node (lf 32132931215) (lf 16787446984724) (lf 32132931215) (lf 32132931215)) (lf 12955422593949744)) (node (node (lf 6565395) (lf 15420594372684) (lf 6565395) (lf 6565395)) (node (lf 5586648824694721558) (lf 7473268886903872) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 61017) (lf 8597240898675748) (lf 61017) (lf 61017)) (lf 17557083503806)) (node (node (lf 7824008820896910) (lf 12527360030744) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 25954186911) (lf 6624300948789256) (lf 25954186911) (lf 25954186911)) (node (lf 25475661) (lf 8390122004863024) (lf 25475661) (lf 25475661)) (lf 198961)))) (node (node (node (node (lf 99975) (lf 211265) (lf 99975) (lf 99975)) (node (lf 22051) (lf 8948395816800280) (lf 22051) (lf 22051)) (node (lf 8740698681) (lf 5851894024521736) (lf 8740698681) (lf 8740698681)) (node (lf 12391577405141072) (lf 16380497262648) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 7048439728771718) (lf 13421542128656) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 95915) (lf 15420568410140) (lf 95915) (lf 95915)) (node (lf 8177644761352328) (lf 8384070127462414) (lf 8177644761352328) (lf 8177644761352328)) (lf 28628523)) (node (node (lf 23794622089) (lf 17480961031198) (lf 23794622089) (lf 23794622089)) (node (lf 50684585) (lf 8952246255009832) (lf 50684585) (lf 50684585)) (node (lf 13040392721) (lf 23664291888) (lf 13040392721) (lf 13040392721)) (lf 66973427)) (node (node (lf 5047131659050690568) (lf 13213483677712) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 10981929802813464) (lf 8951426721556558) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 8670640303869078) (lf 8174478943081510) (lf 8670640303869078) (lf 8670640303869078)) (lf 203021))) (node (node (node (lf 39129733) (lf 210255) (lf 39129733) (lf 39129733)) (node (lf 44387975) (lf 8950045084254232) (lf 44387975) (lf 44387975)) (node (lf 25953394848) (lf 11700579357704) (lf 25953394848) (lf 25953394848)) (node (lf 124647) (lf 8390126299830352) (lf 124647) (lf 124647))) (node (node (lf 9431338016052228) (lf 21917349912) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 62218917) (lf 7260508821941278) (lf 62218917) (lf 62218917)) (node (lf 14649952781) (lf 12940775290900) (lf 14649952781) (lf 14649952781)) (lf 121549)) (node (node (lf 7329364009621640) (lf 13426116558906) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 16655124874386) (lf 8951011183467574) (lf 16655124874386) (lf 16655124874386)) (node (lf 15421268400328) (lf 13494292351036) (lf 15421268400328) (lf 15421268400328)) (lf 128755)) (node (node (lf 8141339) (lf 8948394743058448) (lf 8141339) (lf 8141339)) (node (lf 33737762475) (lf 29969379348) (lf 33737762475) (lf 33737762475)) (node (lf 111257) (lf 8315766725174314) (lf 111257) (lf 111257)) (lf 220441))) (node (node (node (lf 39654023) (lf 215387) (lf 39654023) (lf 39654023)) (node (lf 14103629321) (lf 14589757504540) (lf 14103629321) (lf 14103629321)) (node (lf 8036632797480068) (lf 16236078460936) (lf 8036632797480068) (lf 8036632797480068)) (lf 62247653)) (node (node (lf 9501844199707654) (lf 26216517660) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 46487183) (lf 7261745772531742) (lf 46487183) (lf 46487183)) (node (lf 8318658068976780) (lf 6697145205284884) (lf 8318658068976780) (lf 8318658068976780)) (lf 56913)) (node (node (lf 11416121877) (lf 15419385626688) (lf 11416121877) (lf 11416121877)) (node (lf 30700069) (lf 7895892866672698) (lf 30700069) (lf 30700069)) (node (lf 6128982939130169364) (lf 8385310030842916) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 33618507964)) (node (node (lf 81439) (lf 7261743893483536) (lf 81439) (lf 81439)) (node (lf 8740697655) (lf 14527773581362) (lf 8740697655) (lf 8740697655)) (node (lf 114387) (lf 7331292299425840) (lf 114387) (lf 114387)) (lf 207141))) (node (node (node (lf 20573393543) (lf 199555) (lf 20573393543) (lf 20573393543)) (node (lf 31319216807) (lf 14043757704220) (lf 31319216807) (lf 31319216807)) (node (lf 28104298181) (lf 11014211902476) (lf 28104298181) (lf 28104298181)) (lf 61198023)) (node (node (lf 2285640201) (lf 34134096924) (lf 2285640201) (lf 2285640201)) (node (lf 62738063) (lf 6768203829113896) (lf 62738063) (lf 62738063)) (node (lf 8389164252632206) (lf 8386819711858708) (lf 8389164252632206) (lf 8389164252632206)) (lf 64874163)) (node (node (lf 14433815) (lf 15420862808142) (lf 14433815) (lf 14433815)) (node (lf 25683650199) (lf 8951424842508352) (lf 25683650199) (lf 25683650199)) (node (lf 36375) (lf 16377276035108) (lf 36375) (lf 36375)) (lf 33342017)) (node (node (lf 25946308249) (lf 14039194286104) (lf 25946308249) (lf 25946308249)) (node (lf 34276212407) (lf 9776433994760) (lf 34276212407) (lf 34276212407)) (node (lf 24418845) (lf 16241715605554) (lf 24418845) (lf 24418845)) (lf 207153)))) (node (node (node (node (lf 83603) (lf 222127) (lf 83603) (lf 83603)) (node (lf 91811) (lf 7471614250740760) (lf 91811) (lf 91811)) (node (lf 17071673) (lf 6625950216243208) (lf 17071673) (lf 17071673)) (node (lf 15491736383648) (lf 8598068753628220) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 11279883) (lf 13425300239376) (lf 11279883) (lf 11279883)) (node (lf 61699755) (lf 17482429013020) (lf 61699755) (lf 61699755)) (node (lf 20748875) (lf 6626088460504078) (lf 20748875) (lf 20748875)) (lf 62248651)) (node (node (lf 28097979023) (lf 15419379335208) (lf 28097979023) (lf 28097979023)) (node (lf 46486161) (lf 7894105623393334) (lf 46486161) (lf 46486161)) (node (lf 21271057) (lf 15966582919216) (lf 21271057) (lf 21271057)) (lf 64868023)) (node (node (lf 20574972553) (lf 17474107488272) (lf 20574972553) (lf 20574972553)) (node (lf 16525326907) (lf 14527762571272) (lf 16525326907) (lf 16525326907)) (node (lf 25473609) (lf 12941557526566) (lf 25473609) (lf 25473609)) (lf 206095))) (node (node (node (lf 43326085) (lf 221519) (lf 43326085) (lf 43326085)) (node (lf 31052353159) (lf 7473126079240216) (lf 31052353159) (lf 31052353159)) (node (lf 104131) (lf 12112896221192) (lf 104131) (lf 104131)) (lf 120483)) (node (node (lf 9434638161548292) (lf 13425302336536) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 49629837) (lf 6768202486936606) (lf 49629837) (lf 49629837)) (node (lf 5984586550283113484) (lf 16376749153300) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 62772943)) (node (node (lf 7330465535301768) (lf 14594750326842) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 14968341) (lf 7050093540704314) (lf 14968341) (lf 14968341)) (node (lf 15421267873936) (lf 16380510395452) (lf 15421267873936) (lf 15421267873936)) (lf 66975467)) (node (node (lf 41760395) (lf 8949356815739920) (lf 41760395) (lf 41760395)) (node (lf 8809175004828826) (lf 16246155302932) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 47643) (lf 8319477576945706) (lf 47643) (lf 47643)) (lf 217373))) (node (node (node (lf 43855495) (lf 213345) (lf 43855495) (lf 43855495)) (node (lf 7661177353) (lf 12804386476060) (lf 7661177353) (lf 7661177353)) (node (lf 60658375) (lf 8175711867140104) (lf 60658375) (lf 60658375)) (lf 64346853)) (node (node (lf 27821153931) (lf 26221245468) (lf 27821153931) (lf 27821153931)) (node (lf 62743207) (lf 7473126884546590) (lf 62743207) (lf 62743207)) (node (lf 14919441935) (lf 6626913899537428) (lf 14919441935) (lf 14919441935)) (lf 28627537)) (node (node (lf 28628560517) (lf 17480969944128) (lf 28628560517) (lf 28628560517)) (node (lf 30702101) (lf 7261750335934528) (lf 30702101) (lf 30702101)) (node (lf 32941386389) (lf 7330466055086116) (lf 32941386389) (lf 32941386389)) (lf 130687)) (node (node (lf 10069198377856014) (lf 7262018771392528) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17062723127) (lf 16247776401468) (lf 17062723127) (lf 17062723127)) (node (lf 128723) (lf 8597929704060976) (lf 128723) (lf 128723)) (lf 202023))) (node (node (node (lf 27017941639) (lf 213375) (lf 27017941639) (lf 27017941639)) (node (lf 31317117577) (lf 13769684058140) (lf 31317117577) (lf 31317117577)) (node (lf 31325523593) (lf 6624851241478156) (lf 31325523593) (lf 31325523593)) (lf 62770855)) (node (node (lf 10876100105) (lf 12803741611038) (lf 10876100105) (lf 10876100105)) (node (lf 16378902432910) (lf 7190828614189096) (lf 16378902432910) (lf 16378902432910)) (node (lf 10892384841) (lf 8598063384919060) (lf 10892384841) (lf 10892384841)) (lf 125683)) (node (node (lf 48050839) (lf 17483244043348) (lf 48050839) (lf 48050839)) (node (lf 16929599868054) (lf 7895344989902920) (lf 16929599868054) (lf 16929599868054)) (node (lf 114393) (lf 8175715625236516) (lf 114393) (lf 114393)) (lf 199555)) (node (node (lf 30249665183) (lf 17475181230104) (lf 30249665183) (lf 30249665183)) (node (lf 50165431) (lf 5780425768183816) (lf 50165431) (lf 50165431)) (node (lf 58043085) (lf 6909080099649586) (lf 58043085) (lf 58043085)) (lf 220469))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72f5e2f1ff877a1df86561505e2b38a8e5177cc79e77c5e2718d8861788c0d20c95e1b3099e19787cb3e28e8c2d786c7de7245e170759cbd784c6461be573f2a2973d3e7d03e3e75e0f2fd8a6630e5e0b0448d29781cbce3ab5e033e486e6402d0ea4025dff4309dfb43a8f6177dce263878c8d77cce763ab5d9f30887fa0f68bce3b64f8b7678f8977bcb42302837604c83b577ace7e39e8c8d779ca9239e8df5778c1d227a5a372a28acd224c8922b14847697884668d5ddf2a28ac5776c2921985dd70dc878e0e75dd30ca9dcf0e79cef7518f5d729c36e0b89cee0ed4133729832904bc12e0038131772cbfa3ab5dc73399dc332b8d2976fcd7a3608c8d76ec2b67595db70ab9d672a09d6576cce2276bcc2239a8ed976acb6e0d65da72cc8a820b882b20ed9d6e2aa5da31c486e5767d0fa42e5d9b2db9d590dfc37e06e83d575dcb3a2a09d7540ed0c640e5d9707b8399764c3321a88325150c5423235d8f200830e724589711e8705201c8066255d6b3069d69762cc161ec83760ed5d8718d8869760c8ea421d08643d905175fc64a1d55d632db9d6175ec2b60e7508b43a908943fd0f643f5d772aa832a75cd08643d8f5d1f8ce823888c221f88ed975bd08643d8f8d75acb5e7505d672aa908a43a8f7a0e75d630fb82f60d65d5f3398ed5756c2fe0d65d5706a8219754ce52753cdfe3818c8d752d0c63e65d4743d8f75750cbfa30f5d3f0bf8e3a1be5d3b0db9c9a73bc39e637cf8a43e8f71636c2f672458d72d48e51111c0661114fb70398fb643b8f15341cd063408b2d625ce82621ce3a3b6587731d8c7e0a6866d3dad0c63da58632db835d5fdcdee3944f0310f8f015f8cd325d0c13e149573f2fc8acd433cefe3e8501301e82c13f4c13607c816d3f3ccb234a4fbf0a48f6f0228ac20b44e5f0229ced393ce4e2c18e5d0e2c38a0e180453cad0f23ca4f133f5853e7444efb3be80093c2c3861de499f3f7861d262c99e2628bd13aec3323aacf123db48af3aa8ba63ae476f21d88ad1dac0c22cb45533398d29148d8a615498961db85221cc84321da98da16098ba1a886a660498de3c0c2927464eff43b8fb51dbc42e61d855a1db452314884321db8cc6114858202198ba75098111cbc4320238cd211445231489896154d8a619d98ba160876d14fcf0a3ef4523629855274f981210c852271f8dea63786a61e898b9148c53e61d9d3e6048292021848643398861b385223f38efe404876e16098ba211872e0c682c134fcd3a34f8bd11dbd8da1dad0ce74e455314f987674f98120a4843274698de62986a662e857e16097e2636813a34b852a3f48f023ee829210c866e37c8c82198808612190ce62185521398dc263545531b3973e5d09862116809602880465fd81560538bd230082d114fdd3e604829210c855262e853e7469d4914fc55262e844e1d9876e1da853a14f9d4637a9d49751d8ba7519d4b63786a66295d4710c9c7e0a480865cf974211f887e2f48abe0b4447f323804611f8c8e0118e3e0c48701750c6a26295d3f74f98a5148dd3614897e234b85866365d3f43386a262e85826369d3b372988574dc13a1475d333ee9d2f43c8fd174ac8760238cd22295d1f21d808e33488a9633d0ee3f349b730189b5433c43215b856615a854663698ba5f8987674790ce6338cd21888451749cd5a05f90d34348f3342d8f31745cc022b350474399045433c56a5f8806215b98da25b8c9e21c856662e854661d9d1e04e8d2e10b843218884523178cce6378d5a43290ce3bf8f0a3f3904614a888e1cc87422a798967459811748d0ca3565d1f04e8d2e10b8432005804a0238086633981221c8c9e25b839205f8f263cb8efe3c28fce411852a22387321d08a9e62598de746cdea19b4fab4398fa91d7c29237a875e19b5d170a4866d744c42e0288461743cf42742d0fa3e25d073308ea5634caf63e490ea42753af4eb8a3e2889d054ebd8d27418a064eb58d328c8a1a5bd57e763498e225b97e5741d3be28393a9740c09e3368461416d0de4165cff128848a6115cfb3068b5e30f490f3079cb523cc90e23c8b2d73dcd4a3634e8b1e08e873a28e863235cf372883e624dc37e011492b24d8b0224a5cef21d8ac233288ad352cd4a3518bd173acb6a0d75ce72da8361738d0f64215cdf2fa8aa60e69cdb4229cd743a8f79734cbe20e68c2e3dd90f642f5ccf24f8975732c94e27d5cc73898e1e39c8c8d730c40a5275cbf30788ba2508a4627a5cbb39d852e1e8877d72dc8ba27c5cb322e8c1a29489e972bcc1a2978bf630d5cab614987e12a9889729cf8a43e8f59442cb6e0d847773e690c644243670dc87921d543530d98b0a0d447731dd8bce1dc5ca30c0837a0f95c9f3578d663235c9b305836e3695c973588d6a3235c930e083d9723c70a1eb864a1b95c8b2c88b06046892d721c64a1e286c5369c7ba7204b733698d9a7154ad72a08ad62dc8aa9720c2ee0ed5c7f0a4866971ec4261115c7701e8199) (ReplayFast.packedGroup 6 0x2219eee25c9fd341a908d070cbe622181c27bb5fcf2d29e397f2c3020115fc72089db17f0c88665c5fbf3438e557eec8b62735fb72fe8c417eccb8e2715faf3259c790a7c3020a75fab42188e17e9c64a6955fa335588ad7e7ce6a3b75f9b2fb82ae78f888673f5f972d68c357e4ccb62295f8f36489c17e2dd720c95f8711a87017e0cbc63a95f6739a8ed57d5c93e2705e1f2f89f7576ecf622705db72d48e4e7779a363489d35769cb223965d3702288a5740cc027775cff75c9eed73ccb223955cdf2fd8c35734ccb622757432d49741730c06e01d8ac9729c31202dc0b62cb5c872269ddd5d0cbf230d51170c18045444c9722708f6241850fb3039f6543dcbda76950f32fa9db943bcc1672950eb2fa9db5439cc2673c50df2a09cdd435cc0a73450c71c29c8542dc6be7d550b33029e1d111ccaa11150af10a974142ac49e73f503f12b9d0110bc42e74d488b0fc9cc10eecc160ee445b10a8459118c42a118445f10a845d149c42e149451f10b851d14ac42e14a487321c8889223c8722234aaf2a08aad271cc0e2714aab2a08aa92a8ca822a84ab32a08ab10f0cc160f043b330583b10efcc160ef4ed33048ed1274cc0e27449cf30389cd270cc0e27049cb30389c93f2d03e3f24fff40f8ffd428d0c64284f834318f813c1d0e63c14f1f4398f1d410d0f24104fa743c8fa541ad0de41a4f4f4378f4d3f1d0de3f14f0f43a8f0d3fdd0ea3fd4f5743d8f550a1d0f60a1506743d9065427d0fa427501743e901540ad02a445504b40a90493cfd0b63cf4f2342d8f21429d0d64444efb43b8ef92e5d0ae2e550a342c8b95427d0a62e54f5742a8b952bdd0a22bd4f0f4278af50a1cf560a1400b3c380093c1cf060025f7f336846710a84657dec2ee0edcc160ed5f772d08c2f3028c2d224cb4e2ff88917dcc2f60f64da73058da5225cc022254e373088e35783cc1a7835efb2db9ef9776c43e7765d433089d415f8c42e5f85d1b10f9d19732cc1e732445310c8451227c87622748ab21d88a937dca9237d429f2a5829d120c4361204c433068c4130fcc1a30f4c3b3068c3930dcc1a30d4acb2a28ac9254c87e25448a321d88a1229c87622949eb30789e9311cc1a31148d321e88d127bcc1e27b49e730789e527ccc1e27c49f730789f53b5cc223b54edf3088edd19bc43e19b467310f867119ac43e19a466310f8661199c43e1995c7f10f9c7d79ec2fe44243e330983e10f5cc260f55c933099c910f6cc260f643df30983dd3b6cc223b64ee33088ee1779c80279e4e2f38b9de572bcb5a72b5ca33099ca17dbc30e20583e730983e57dac8be2cb5f670ec8b8e2715f6322e8a5624c5def0b89ded757c25e04b48972a28e122254e3738d9d5d7d7cc1e22e8b2d7d6cd122395f571ac86c26b85f537968f8d0dfcc260df5f4f23f8b2d7d2ce223965f4737e8e4d7d0ccba34a5f3f0bf835d7b8cc223a09ee17cecdfa39441c342188dd06ec1ba07080457cdddce0c85f332509f2f2fd8a4a26958db30683f26365f2b29984117c9ce4a3a98d0e3558ddd7c8cc160b883b57c7cbea0ab9dd543fce6a3088e2243f8ed57c6c8fa04b5f1739c8e6e3235f132ea8bce3ad505743a90552a9ca820ab9dd67368aa57c3c0da1ca9f0540ecc8e7538e1e3924f9b3e6903a2155f0b7b688553e1d03e3e15f072fa82ae0c89cee7755f033de9dfa0c85eff3dd90bd43fcd8235e9d51406d0fe4065efb38a8e597bdce661f29e353ddd0f63dd9e75778cc2622e8a567785ef33558eb1621cc26207988572dcc260789cb57bbca822a95eeb05a83a17b9c93e25f5dd32d19dd17b8c80e3b65edf2fa9e917b6dd4640c5ed722d88e51bdcbee1bd5d172d49d15759cbea7595ed32db8e517b3ce5a33b8b2d7b2ce223945ec722188dd7b0c69a1a3839d7afc2e20ca4acf2a28c022b35c8330587d2720480730888057aec15a0e65eb72c983557acdd463d15eaf4168f657a7cbee7a7509343190913d4d03e3d4586b77e8f49612d8e6612849661a506f3d68f6343e906d0cdcf6206790ea3d282190c8c3362b883217aacbfa794cc1a0fc9e517a9ddfa40d5d172a29d15224ca8a2245ea305a8a0a0855e9739d88127a550db43790d97a7c16a0ea5e9b2c28b2a3944ac73018ea5225c8962b15e973088e223b65e8f200830e7a35e930aa9d75745ce0a7455e8f0e08c2672483e67a2c1ce1085e3f2ce9e3d72adb3a1359ca97a1cc063ac5e830ab839d79fdcee0ca5cd70c98bee05a8f62735839979ecc260c383820f95e770dc87920aa839d1bdc16a0e646f31bc8b2a1bd5e732e98baa1de5d8f3099d8d79bcc1a7945e6b0449ce503bc10203b8045799cc2239a8e3a1fb8ed9798c376797c6e61d590074019e5b43d9019795ca822218aa1400d0fa4005e532d88c3d793cd7a792509b43e909a2bd5e4b38b8e363234acf2d58acd791d10641ed0de41e5e43034833178fc2ae0ca5e3b3069d4178dc64a0d95e3330988127245e2f3a19e2d074c1d2)) (q (ReplayFast.packedGroup 6 0x301a00989fc91232d807622a627b2aa9cda1bd4aa32cd8aa1395ccae39562770a3814e0114f8b2b68aee30b8f8a0ed5a932d581020af83556a3da926918dc26a36273090825e26a626f89b9ae66aa84a6611626f89b848e12f986589bd8aa1249b4189ad25e46791ea7a492f96a6ccc233288ad614d85212e84a2134982d614da9a13184966145a9b6a6983576bc29219c4edf76b8e6a3b7626712584a26ae60872cca085860cb3286062631e490f1897c16a087625b2928c35895c40a78e62537518a4242f9e1d741cc023849d067775a9b12b9a99697da5e19e9a15893c2ea892cb4287c4b7f00c82d10eac07a0b443970e58b7e0ea6247020a243050819988fc146066623b10d84321436237021808e2b2619786590bd2e0cb8227062333e5907a3e48c1606a88b63c38b82271622f3e3a06b05a8bee81a621f777a21e68d622b7258eb1889c382105622368d9dde0a4a21f02282c1886cba62ea877d885c94e01149372f283e50c2c07a0208ac906ee20606ea2060f883de0c28935884c10603c804577fddfe78f620f77a9e4f3b68edf7938edd269cbc6269620b0e083dd86fcb0a2c9892d693da4e86f86921a29a11693d96669386b668262070de83020f64fb33ec88710a7c37a0a762031998df237a8ead87fcb322f88f8e7429d4673890ba0e69eee2598c2d87edec21b961f73019fa335b8eb1435cb322fa8a2e05a8c2e43590be2e39066738897e7e88aa987cc2aa2f89e7f79f9e7587bc9de29d61eb01a8199879c93e27261e314b87711dece761de5fcb2f18edd7e3c30a7f24973288893e7e38971870cbf687061df0ab8b3a0db8131876e17e42061d72968c41874c7f2873c1ce0f861cb1fe8ed97a4cbea0ba9e91871c36e7c861c32998c412a8cbe62218aa186fd96e1a1995904cc2ee04c9f79811c8b68114ffb2aa8ffa1b161bb2c28c3d86dc2e204c9f2186cc08a1db427b075827986bcbe624f81c236e8971811c0d281161ab2f98aa9869c91623d8b2d868ccee33a8b2d866e19a27a619f2889d8151dcb322ce8b3651d619b17c89e5865d06625f616732ca165864c2ea0ca618f2219eed147c13e147618b1f6909314b877d3fed0923fe5bff66f8a9e6ff50070ba864a1f28e1a7bd90061b958ef74b8fe15fad8ee5fa820664c616b1e7a169853c2aa85361870e78f8240861833e2a1350b5c0ce0c842cb0b580160b2617f742a0f985ec7e621861772d79e29765c2e20db8b3a0ab8bea7e28aaa42090967428f8676583b185cc93e85bd09e3dc5fa337e9fa184bcbfa84b5d6f0ed9d6e2aa612f2d7a12d054c152011616b1f58861859ccae22b61631fe9db1857cd2629f615b80489cd75dc2b21c49d75855de5a77e9d930c99d920cc867e1d561530aca14f1c48329852d0023d6614721f8bd1850c0d6086613f0b686f984ec7da21861372f68c2d84ccdfa77c612f39a8e2276c8ed62169eca3968eb23818dfe339a11984ac7f676c4e7f3399de939eceda3b89eca3968e7e39e8ce632c8c8d849dd0a7de61233459d4d720c2e20ac87120ca9d763d68b7e7429c81847c46e141611b34d8c8d845c62e218607306aa07227261133498e59843c1aa0ec47ef1fb9dea3b660530dda051412cd767d54fb34128fb1842da367778ea60afa10733088a5840c8860ad90dd83fca3224f81aa0ec8f8e3e5906641e897e36589c983cced63b68d721eaa0f227360fb0db9c8183dc36e0ed48d32348b2d2a8caa27f4898183cd07e3e783b983bc88226c60eb3dc9d0a3d8a08382083b17a8dea2367897d839dd0a0ee60e3332889d837c2fe0d860db22e89e5835dc9e834df163a960cf03e82fa0d560cb2e2897d831c36e0e760c324f909d82fcb2a0d660bb0208cca22a60b706a83b982cc8b67d541cb0728045077c1da077804582bcf8a30b60ab0438351829ce6a828ce223b5609f0438361826cb022c9835d825cd223236093334876d823c2f60d860878218aa9822deee821dce242f8c2d820caee271607f2809f557bcdef225f607b1f1a0770dd9f7981ccb8e0ec606f22e8a7535ecd8235e9d4d81add460e660672fd9cf9818ce763ac5dff77f9e1d817cb2227d605b39a8e3a2068ed9815c81e0f65d832218be67609eed814c7ce7c8604f37e8aa9812c08222960470b881aa0c99dfa43e604322d81aa81090f97e2df8a2aa604341588e580fcb5a30f603b37e8aa180dcbc626c603325f906a3df602f39a88223b6602b3498d22229602702a8121808c812806601f00982c1806ce823b660173b68ed61ea8d720ef89ca804d07a3e5600f0ac9d75802df162f46007769892d800cbfa7f75fff75c83217e1c8167e15ffb0e083e57fdc0320b05ff323a90874218aa143ecf9241d90f9238cb527458e0a0a89dde0c988822bb88e1278cd4a27889517fbc8ba27a5feb7c58ead7f9c2ea1c483317f8c8b627148a301d88a1395ccbe39551170c491157f7cb5e30d5fdb0b8836e0ec5fd73a58bd17d8c1162d98d267d84973) (ReplayFast.packedGroup 6 0x2a18285211cc222114753332875186fcbf689661970fda1d184bcb5e7b260570c3a055111c426111475f10f875d822c2b22d08bda2aa90827429f217cbcb322f6a08970dcb4a8c74b4f2d8a255225cb4e2255b670bfa28d27ce12e75a49e327c89ee232a215055cbd205589e1444c93e4445b2b0e08c2639d8c062f45b230fa82f60d8837e03b48472a3887a2db8e222cb4833211882e20c9a2d6abdaae6c886a61ae9ae96c8dc2a71886ae6c05aaf70d9b2a1a79c616aac87621f9f2d612cb4a2fc9ddd459c87e21e8a5a07589e942ad0aa61284ae1319aad298ca62459433f0cf8b2d614cbce3ac50ab6399b661249b21207d85220790aa6aa84b6619618b86f9ce585ec62685e61831e9864221b60b72cd90f143dcbea43d5d6f38e9d6d7bfce762f45b3b1f3a0b56bbcbde280893e865a135459c87621e81122da8925207d8526229ac21249b391f7c7de3b98ef2323881e4599aed7b0cb6e2a3887a38a9d6f0bf8b2d6bbe12a3b98876007804247ca2822f893020b482b66bb916a75ba08637686366585d6f75b879e65b86a665a5d6f4a187921e9996d6bbc2b62f88042290a13682190be37e9d4675b866e4a199660dc9ec1459cc8e207887684a91f28a08be24c082b6459a13682190be37e9d466bb916a75b928677fc7920dc839d75bc79e77c90d630192e16bbe13642f9d462f882b682183f6100922e46882e283186a677f516721d887e21e89fa28d8a4228a92ca45a91664b857777bf9e1d4b7c6a61a09bfd207c8762a3887a4af8c223889db28a087aa4a98b322f6881e2db8b2e0b682f64829eca37e90f6471525f86083b543dc2b60db9d6d207c8768a092a676c87aa39a8c0a007804246182ce0ac881e4979252201988619b926e4829dee0dd99661a090f5497cb321ea82ea1c491c687ca1de49b8812482481f21da2824a991860ac8b3239a887e21e881e49482ea1c4832a77e90c284d89fa28d8a4228a928e4529296459cb662498c0689c481f62184191f7cc8e21d9aee1f792ae3ba930a3088e2276ca2824be91664678722207516721da2824be8a8e21e8b6e2cb83ca0bf922649791ea43ac7968cc481f4ab919e20790ea4a0881210650eb2ce82b20ca8f5e7519f1e47a481f0b882ea20792251f7cc8e6bb8042459919e1f7928219b90ea497864a1c492de5dbc8768a052df467801e01092fa0b382b266e50eb3239aee01087de19b92824598e2a467887600780428a092fa0b38b3a47a87920dc92de43a885a37e86fa2c28e514b7c2b21e4837266f99d21a0a3191f7cc8e6bb91664678876007887e2a380421f8930a8a08e761e792fa0b382b21f7a16a8ca97624b78baa86252df39d8bd2190a2251f7d19e4be82b22ce8042497866a0ba87120ca8f5a742925e1e791ea89aa0fa37e922677c87de79c516721d801e2a3804221e84020fb916647a92260dba32e4a087e24c2a28239d879e4be82d20ad976e497a0fa3e39d461bda1f64b7576f1e78b6e38aa16a0bfa32a2cb97635d897761a7976d8cbc3ee48991ea0db8b6e21d801e2a3804221e87321e4866e8a092fa0b482b62fa839e3dc9d0a81e925e38a82fe2cb86fa2169775702cb668445aef3239aee4ab8eea4c29c0a21da2824ab92fa007804247a82d20ad879665b5c0b21da2824be9db24ab8786702a32e20188128cd632f1e188768a092fa76c8e2230892ae2a3887a4a0a32e2db8b2e0bf82f68cdd25e48991ea8ccc2b62fa9d398cbc7864be801e010919e0b391ea0ac87aa2fa90ee6599226192881f207925d8c9cb6e7b25c0b76c80421d6881a19c5aef189a3256b6dada7029aee1a19c2d702c67a19d9b056fcc7da2195adb6b69bf21a79c098cac63a11463271e9886d8c8d29622192a5253c1be25389e925cc8b62fb8b4622182ae7bb81c24208f6225c631f2fc8ac92b0c46a1ff87011d4cac222a474f1d48b921d36097346a0958c6cb3a43a63173398d4632363132d78e2239e630f2d89d418c2c46a1bf503f10a903d8c1ceee4bc63030dd9f213ebcf223eb62ff17d8cfe36362fb33f84818bdcc1e306891a08c8a798bcc91a04962ef33c84818bac0b202a85fd8b3e2ce56a62e71f396318b8c06e04962df07b809a03747771dd8ed176bc43e11a846e76b8c82011555f1f087be1ed955d8b6d4ce3bb94d18b5c7ce58362d31f487ca55f62af027a2ad8b3c7c65a462cb1b5845d119c09e11962c33078c26050a2c18b1cd3214962c3088a2a18afc1ea06662bb028a2ad116c0a211662b702884618accce63078c2234d8d8d8abccde11862ab05081e58a9c0a2336846184dcb3284d62a302a81e563bc13e63b861d8a7cb6e39646e31a886aa6c246df1b88af21b7629b12e84c661f412b2d98b6e04a58ef63b85258a5e29666e86b66b262971a2868666250071c490058a4d2d64b480458a3cb6210283598a2cdea19a624301a822289046ef0a586ee19a56f728a96f58a1ca0628396fd5bdca1628d96f58a0cb523008e0a777600b))) (q (q (ReplayFast.packedGroup 6 0x29a9f9592dc40679b5e432d19e4192ccbde28b9f7592bc23292ac37a0f564a71029e6d7ffdffe86363f33d89d0a0dba3f124ae49e24a8a7d928c8be24b649f2d98b5e29f649b0a3838d925c43210d85053ebcfae1116493100a181923e3461665d9f0fb82f63889d9d89dcb6e0d8835a02a806e89d648b01ca48732e8451920c3ee21a647f2a58a8a0b45fd73a89fd590bcdea19950430dd82ee1f183c140fc09a01381ee0394c93324903e21c90423ee5c332b88aee2395bf7126a2c96bcdaf26b79c0e1a79bf56bcdaf26c2867a70c5af319d86866bc632b10ca42e8ca647b38a8ac134ecd4234e877d0e4c05a0e4816d05dc13605d48d334188d1791c2aa43b4b933008e6a3a94af30a382c1274c3be0ee8aee2bc8b8e2e489d27918ed17a8c93e28281aa2fb816a0db83b22728f8e3e590663d39ea1677c1ea9058a3e5b1598b67499de1ae998991dcc023829df1898c37289864730aba1b591bc2ae43b646b0dd87b20ee64673b996ed918cee6596645f493a45b0bf8e2a89c64571c288558ffc71e215614335d969181ccf62742a3fd183c60e8505c8706a9d0a3d8a41a1ea8ee235ca071704ce0e2d49c85557dc12557618f2cda18d5d5c2225d548e330088e189ecbea89e61af283a1ad842cc028425daf0a49dad88cca1288c5ff32cd9ff17e6cb3a7e65c832ce9c81840cb3684047ef38e87ed7e2cb3a7e249732818971764c0d2764605f8178ee1914cd16392644f2ba8ed1912c94635448933828891910cb529106447349892d910ce0a78a5da72c09da590fcef23b993a58efc7ba1f09675272c1aa8ef89c990ec2b282164373898e5990cce767e8642f0078c8d90ad3660349611909c47214464233458e59907c75a1c0465319486f98fbdcbe172a0d9232c942232471b28da3ed0ccc0ce1c68331906cf6274281aa7ecc3be0ee8aee7ec494f295894d851ca8e851641728d8a424e4641326c89b62508a79903c2fe8c2640b0758a4e901c94227b640335b8eb58ffc1aa81ce0722bb89cd8fec0d623960db2508a4683663f71f9a1158fcc93e820c1aa8204ed739a8ed58fbca165af63eb35d95058f9c2ae2aa63e3006803e0b0495f257a2591dbccc21db63df0a480860b461e31e8a1e11d4c08a1d463a7301819235ba3a58f6c7ba1f094e18f5c62a14b85f58ebc62a8eb49c709a827e06789fa2715c131f09c1120bc82e20e9a310c4dd0a76240f720c9a69031c0f60c480c58f4c2b255163cf10f843a1dc63cb6a6876d8f1c15a0e963c302e84817abc32e7ab9ed58efd07e3e783b18eec72e26c63b702a80458ecdeda0e863af14b858d8eac16a22190dd743dd0e0ee63a72508a4e26b5b3b0dd9b3982cc9fe82c4c3b2928c39839e0e640b63a31918ff61b160eb06a893e83a83a180cc16a80c9ee98b9c7d28b9639f3d490958e5c93e8e5639b38f9f6959ac1aa59a626b22e8a5689a5ec72889ec58e1cb5a8e15ccf2829ccd8e5ca0a271573f2d2973d8e4cb5a22e8a52249638f3d082198dddf168dd5d0f74382158e2cc168e24ed738e8ed58e2c93e06a8a0a6de83b22b98f563e363872948c358e0c7c21ee96793edd03e0278fb504cc2e204c9f7a1a29e018dfc46a18c85f58deca5624363773ac8eae3809c958dcc93e3d8909e2b99f558dbe36e5a387c25ad636f1ec87ce5bc636b09f89de09a636701fa32d8d8dc321ad9af18a5e2966b89be21a499d18b4c4328b4635f34184818d6c2fe1c063571c086f238c866d824d426035931518ec63a21b408f023a0918d4da9a2274983021845109eca5609e453b1958d4235a853a260634f0a4866d8d2ce3e38c9c95730c90a73088a52ddc43210e858d260c43e194847d25ec97a2dd89816e0db9a1a29b817e4c9067e4634733184518d0c1aa271633f02a811d0c1c6f21c0830619b633b33280821db63370b8a10d8ccce3a3b841cb075890d06fc1be0724b974228b958cbccce11448cb23289f58c7ce6a3ac62d310e859181bc7aa76c492b24ba06e24a629b330a1b1253c8ba253628f13aa21702c8125832c9ee27d88ba29f485f18d885d704c7ba1ec9641557d55e88595916dec93e06a83b280489c56dbcb7a83247371cd9b7a704874270e47378a39b761cd9b6d8a3c7461ce9c058a1c87a2a38b2d071c1860638045031c1c611d80c582fc5aa16987012c1cb0682f627310f84361bf5eb72c48a9219b86fd6efdbaa6ef8a9e66a48c32c09eb5031c8c203162171eca21589ac9322498cb61db575702a806a04957535d597522cb53c728c8a2a28193c5896ca822f98f55477d1de4788045421d086237609f0bfa09d47ed1f647e8045882c80a8825c932029c9186ec3de0f88baa86e5fef2959fed793ce6a3b69e4e2c19d05895c7b61eb94e1889c30e20583e1070c2b2070618f2f9a18d885c7ae1ed95797bacbee7ba614f0baa14d867cb368675d832cd9d81070cb3607061f31efa2d1874ca168a160c7130a299821cbda82146e31ac86e12a1cbe28314287) (ReplayFast.packedGroup 6 0x963ca42821658b31ea565961c2b682165830db8a8663783b595fc91a29f501b3868e667bd901a3b45c8b3c086fd71fcdea71f4e5f2ca9c8a0468e5e73a41331c48131950d002723624f3008a8a8a08e0a7458e4e635887632d808a8f88b1e3898e1e2bc8c8e7c5a54121ac71289347d71f5a20621a83e216ea35595ec7ce79147d71e787d62194e7f32c8e7d95dc7160baa5737c79cee78f656f3889ee12b2c2c22b2431700b80420c5a28595ac2ea1c59ea77a99e413b6d39e6164e7f3889f9e39f8ed939ece2239e656732087dd7ffc2b27ff64730db8b3a91c41331f48e1a0ba8e661928131958cb4285343330ba8331872dd4a81e43df0f883de2ca8bce872655f00e80420e3a1453e0def60dc87924088f824575d8303682ae760655b03593172f99315955c0ce7cd60e78398855875c40e875655306aa0728e3432f75c832d91bcbea91b60eb2fba0e9662c0d2662620b2cea209798c64a79841330dd8131953c36e86d5e5f2b79e5d952ca0278765470aca50d2f7cbde30b654334f8ea504cc1327975d130289d1206b8f3e3f0653f2649f9194ecbd239a9cf5812ccb68125a1f1ac9a1d3c5cb567774b072c1a29d03acf1603a653701da10594cc10e44241df07790e52b0c2fe2b05ea77a98855882c7b20dda2097ecd0723e39fb1801cb6680161132d98e2a844650f943a18d815e0562f3988594bc1ce88961df1ee8716877652b2fa82ae1ec878e43b65277e38b2d3f3ce2a2db8fce7be43c30bb8e1a1f483c1948c8b628489cd636c80a636651f301a51b35ba4c9945c2ae7bb498b3008a8a7458e0a8a08ea6022898a84165133828b527b2650f4208f6282c650b1eaa01b388a019941c40e73e605f2faa3e57c0c2aa7c083957f2dfca81765030ab8b3a89e5e1b0ff9e1a2c2a4f5008c06a048802206649ab2fd8a4a26a64ff2fa82ae0e64933349893193ecb667b250d705a83961e190d593dc3fe78e5ccf2fb816a73360d32d88bfa30d8e0a8a09d160af9ed23938e267e48cb6263a0d193bdc9683464df742a0f5933c40675a64af3898e1e7254fcf3f38e518d8c3868a2632735b85998c3c2f60fa837e92b80ed89dc3f28c360eb0db816a282a0e939ec7f62db8e79891dd4e7b2620b1c89ff30aca1b57efc1ce8825e7b2d98e5975ecb667d75d6f0bc9da9739c94272f88ba26a822224949332d989316f2c9928914983333898142bc43e10d86f12c9cefe6339d1231390ad2c6cb1a2c08b262c3a1a214088fe34a5bc70469ce56f0ca9219b43c388c83c1641c6164e5581f64181ee6075b676f09bca3649bc56b2cc2275b40b70be80b5275cd4a275895169acbfa30d598b22d8c0e2d18a820ab8bea7e2832637e8f5a3d9909a4168e167ef9ed52bdcf862bd48432109a692dcd98a2dc9c4a3649c4d662dc527168dbe71753cf2ce82e20db82b6791a1b61a990f54f2cb52300a4d54ece0fa637915d4e7c4be1299aa14e1cce634d87dd4dddb4a1239af942dd98a42da3614d9c68e1a9934f1ae9ac94cdc68e6bc46834cd86821ab9acd4cddae21a59be14c5ca262219ff10c4cae20c48f71457cbea75e50cf2dba111119c05211990ce71e515b38a86f930ecbf630e430710293ca937939e0c187e23b993cd1fbdd9a79e806e0b4440b937939e0c1915e4568b5e4cd9d6a10293160b282aa2fe879e39d9df23ac8dfe3589c963898e5a8258d1693b4307937939e4dd83068c993ce1fba4cd311e2760f847ef2db82fe38a8c1a85d840a6d9a4a6311a29e79e8f022e7a1a632ca1a21bf84f234a43074dd8e2a937939e4e187e61fb846a1c083061bc8b0a37a9e291fbe4de4e787e64c593661c993b24c593360b282aa6758b6638aa4de4e7915e4569e2a3968cb234587ee4f38ee61f393ca4d3a4f30ff9d694ecd3164d987264ec812e4cd82ca0aa980593bd3664eca4eb04b8726601624b0b4835d4dde24a4dd934e0bda4de4e783ee2db9daa0d8806e0b487f288153774dd93861f182ee0dda24a4cd83b63e3a3267969ef64f3624b4dd9386937939e457915a4c587120ba933689290064f289f24f364e728a8c2d938c38293864df9378ef24f264df937882a3ba93ce75aa32610464e32029cb9937dfc63ba93cd35edf6635e9ec98c9e326457915a936ce2235e9f65935ceae934ce4e3948cea7c564cf3b993c9932ce761e88eb179fc2aa1c89e7d3e6c70a3e69f79931ccae3935e8b062819601148330c3882f0f69e8a0f940f703d883220b9a593c4cf1242b642b90a996e6a086b2696642b90a996a1a9998190ac6a21af9a65824e0924ece42a03680ce4ec6093824947171bc9062274c472d88c4514ac13a34b8529703cdb23768dca71b5b0b00880120495adf68c848a68959cf6b79c0e93186ba1a199cd6b7e4ca6b79b0a1a69acd6b7c68a1af9add932d986663868e66564c770399be1a599f1703c6c21ad86927034faf0158fae03964c304f97e206c8f3e3f664bf891a24224961931c5a1910efc2ee0ef64bb)) (q (ReplayFast.packedGroup 6 0x35d981965fcb5e93d92115d8cb5e482918697b8afe47192524a997624a5997e45283fa783597f0ba8a1a2d7a0022979947662928d5d8c7322bf92a646191c60ab8b5e97b92520108c8219c801e0b1803a25592f2452819a05a864a63e52f30fe9d692f7c60e0b388762f7a2822fea00227e92f246192a65d8914a92e91c625c928d5d8c8768a092a62f982e224f83764b389ca3988e6635ca0a24af52f375a8bfa21da2820dd83ae3068732103a55e3988e6a4bc9762495840a2fb92cd5d8c93e0dd8c0e2f9a25a4b38f8e81491694bcc93e0dd8c0e466911a468a25a3e39b394b2d1f24c089724b252cf0b8a3892f7c3ae306860e1cc88768a09d6a2fea0022f79152299911a0c1a55e4498e6a2fa916a1f393cd454d29610391512f7c8768a083760b3801e010803a00b8bde463a2920b8a10e4748f8e2fa8f752f7dcae2f7a00227e8bfa30683760b8a10e3e49dfa06a83ae1cca55e3988e6a46791f24b79da24b2519f3e7910e3e5907a35d87ce91389cd2f7dcae06aa00227e8bfa0eb8c1a1cc918a22da55e39a91a235da15a6ce460f21d8bde46792ce0dda5e618392f245ea282216919a0b69d8a1e28f8e751915e45c52f3183a5e6306919e1cc9ec22fea55e39a8da73ba9265183c2ce2f7919e4b3a5e64bc86ce306837620a87325d88bfa800a4ce95789fa3698e6a3e588263d38c1a1cc8bfa9578e6a00b803a07987b20b38eea4b8916a72b81aa18692ca183994618892455d8c3761cc8eea24f8c0e3698f8e3068bfa9578e6239aa25a4b752f31b38b5e30683163888eea46852ef2fd9e6d467cef22f792ee4678eea46491a14bbcc7a3208c8a31c8c627aa87dd4bac3ea94c52cf3bc87324898c1a2fea55e39a92c33ba922d485e2824874bdf3208c8a3188c7a31c8bde1f7831a2bf92ea4b38c2a3ba919247c92164b052cf3ba9302464ce2246492cd4bacc2a0b682ea4b38e223ba92c12f7ceea1cc92ea9798c1a2fea55e39a92de94a91f1280ca022f752eb0b38eea21d922e39aa282308921e1cc91aa9579f1e2fe8c06751922648490be95252df21da2824c0527b21d92794b0d30a499830e216529f35d997d49ee2824be525721d801e010803a00ba28247752171c5a571476cdfa84b519376c83ca75a515719287ae6f94aff21d801e01082c270d4a3b0db9dce7af485b38a92cd211ce7621642cf21182ce4a78c7a3208c8a31c8c621f78eea30692f22d79d6a39a8e2276c8bfa8a18a3a0f2a55d28ec8068088315211c2ce4a7887621192ee3068a3a48591da7b0a28249590ea4ba4a3b2119eaa4bb48470b3929e21d91da28e92563bb92f2211a2820bd92ea43a921528ecb6e0b3929e2a3887a6b2a305216cc260e0a1450b3d76e4ba82ce495885a0bf9e9a4648dfa2ce8a3a4b7927928ec2ce495885a7a68dfa0bf919228e92165db92ea85a91da7658636455485b28e9d9e66e82ce4958e2a5db92ea31e8c8231c8c624b392ee216927a1e7a16a8ca86364b0485b0b392562168afe78a8dfa5db92ea38a92ce4bb8b324b7e262476485b5db92ea0b3925638a92ce4bb8b3228e921676799ba79992f221d8c820109ec246482b25d8927a19b83761f3915a86da08a21692dd5d8e16a18d84154b3cc1a2d7a2854b0cc2a47684160ad97627b04a3b76782ce4958e2a5db92ea21f8c822a380421faa5ea0ff830e97d91da2d992ee45691560ad92c219b8a3a7cb88866ca92cd767dd6a4bb82ce4959e663b992f166ed76e007a5bd298c4fe92242cf0b392ee2988b4e4644a635db92ea0b392ee4768bea2d786ce2cea14e3d6a4f67429216976a5d64f342cf0108c821b3866a5db92ea0078ee64bc87e249e864a29891920b382b21c499b9298cee64bc87e249e976e4ba9d9e21192160b683761f1925e28a8a3629092ce4b08a6245565f70fda52d97cc36e87fa0f997bce2a97acc260c3a285979cc82978cc8a3188c7a977cc721f765db1f89e6649ea07a495622f0dba22e83d65d74bc87d249565d32ef8bb62cb65cf2e68b9e86858532ea98515ddcbe25dd5bcf36b8db23659bcd7a0c2e27a065cb17688610cbcb360cba18d5f5c1f25f5497741a8975971c712970c2aa65a65bf01082d196ed83e1279aa194cc2f694c65b73828ead968c0d29685da30ab9e21724c2ea1929da1697c2f60fa9c91694da5e69465b3418897d96bc2f607383d596ac2f672462330b89ea1810c2aa1bd9cee7885fab2fa8b467eaa51576dce0a8a08e4e2419db57e1c30e38a9f8543ec8b635d81aa856a10d2e1c0d206aa04243e8d0e3968e1688c8f0e2e1a10d969cbfa94165a31c89ffd6dec7220ac9ebd2b9cbee0db8c1224f8a0a6dea10e2728ae63e38ec23d55e232d19e21967c2e27e664732fda4a57a0cb46034a04176ec43610c8509421cbea7a0484b91c884a91b48d32e39db91dac76a23449ff2cd888627f88b6421659b1c59e918e7c2ae034a18e8e7a25d965c36e8c665935d0984a32d890634a61871e483728619ef5) (ReplayFast.packedGroup 6 0x2a581428ed52e326f92cf8ae8fc23cf81b14b2cb3679550b742d8a3228a93b542dd3aa29096fd1b8d0b64b286e266386ae67c46834b386826bc460f183841d4b3d3364d352cb42d86e21a786a666552c734ca2ae74c85254b0d2c26f68dba6f752c33658da26f552bf2fa93cd324c056324521722d92153ecc0663ec5287013a2dd27fcbe627f501b1f29019213cb3a94548432138841483cc0648351e32a591e1223ccaa223527f08a9bc949ccb3a817516745982cd49bcbfe70447676aa82cd14ec76614e48e32d188e111fd0ae11f524b2d19ead48bcc0e8dc52172cda1ad484cb56842520f1e7a431478cb167ad519b1f0a2e5223c066223518f6379ee9462ce2633ca29d45dcbe25d8516b35f8d51454dc968d2914f11e870106ec2f66a481b944fc2ee9604fb332a8fb211147631d8829a746513b6b984ae6a7513344c913a72a84ce132986544ed1326159b321349b4144cd13244e849e12898a944ed13261f84ae6e8513312684aa1299889446d8ae36598b1418da8e4188d9e36a9a89418da423649a3d3b0c6924854da70439861310c82236281e27f24ae72db83ee823485b1e4864a1f183760bb8712791a54e2de9e5d211c7da217460f2fe8c4269a8b62104440b2caa0210f0c2f676142cf0f08846979840a46a860e48087e248b82ce0078c7a0108c7200b8d8e35d885a2fd9cae941a4a6483812244b91762bf82c6034921e0ab9819216d21246a9d6a2d38bfa4929df2410840e45d836a37ea50244b440b211860e0f09202482a56e4b043c3369913e0f0840a95b92bd102c3c244fa5e61f891f275a8b4e2fe9df24b7840e4688dfa76591690f0e5e62fe83c2369a5e62d782ce30d976e4a9840a92d8a6a2999186471928e25c9295102cda60f0a5e62d78c3627e976e4a9913e30688460b3914a06a924a640836a7b092520bb885a94792950f0e5e62d782ce941a4a630d8afe27e83c2478840a466836e0b88ae672b90fa4b14ae74788ae64b543c39798b5e30d89fa929a5060b383c245c912606a8ec24748d760b3893e0b8a5e644f89ca0da92493b0d12645c802e211803a0798ebe97982ce0078c7a31c9cae36391ca0488d7603497f90f0c01e979a4a60108afe0b1802e9419cfa3af913e36982ce31e8c720f0911a0ab8ec24549cae35d8d8e048914e60680da44c862e80c4ec3941a4a644682ae2ce82e22fa836e2a08c0e24f8ec23e3a0fa83d913a85d8dfa8f990823b1909d3b0dce284c8aa9216c93e30383b23e38f96896907a3b0a1e50f0cbea007a5e692980422bf82c62d78c3627e802e211803a94181e644f82ce0f0885a24fa3f205a906225f8d56932485b463a13276543c30b381aa0db8ebe9798c7a31c9cae363926e46290fa2cd83c20b6885a45e526f06a82ae35d992d44fcda69798b5e306884618382ce49b91be0db8b4e45f8afe49f8b3a2fa82ae2fea5069578c3644f8e6227e92ce811927672b9271369c60e3698eea4b2a05a4a152cb3baa5e63068da67b0882a21182ce95b99024b292e2692ca6680052cb468a00229a8afe4b259031049d69492cc1a21f8a8e2fe9efd369c60e640924a95b8da5651c36e0ee5903979884664099461838eea4a159472d78c1a3889a4a0c5590395b929e3ba90ea4b7529f3ba91f11ddc7d2386877683e4847782860e211a4e24a048474a7860e4648eea4a18bfa211529f7efa5e62d7a4f6183926e640a5aa46182ce0078c7a0108c724718afe4a982c60ab880a80692be363929d640d14a0b38a1a2d7a5ee494860e49b801e010803a0fc91862bf82c647182ea4a982ae6519cae066929605a9e0e6405947461914a2d799457efe13a75aa13a1839e0a7ef928184ec3fa97960af0449ce960dc4ce1309835280cb3e82c8f6228060331e7a1397b5cd127b55f1f0aba191783cc322115e0b30aa5e5768cb0a8655d9f0fa82f67674acb21d801e0108c022b25d9f208a1cd762c3ea94b5d870faa1cd6f9c3fa8705b2b24f9acb2fba031692cc222fe8e6a7aaa55d66ec0d266e8b664a359bb21d887a03280d2911928d467c1aa3998a1a46747fb0dda3350f7c7fa0fd81ce0f74a0342e8a01662c3f61fc9d8565fe2820b4534f6bc997e4d3868165fdaf21a986815d8e0ae83d52171aa9a49410c8764854bdf0439e092f6cbda47a8bea49e460f183a5e52f6cbe22f69255183c60e0b38bde5d890429339149410d0427aa9209410cc1a7b092521cc83ae06a90422fea00295789fa3988e6a46792bd5d8cb4e2f7cb5e18382ce2f797622bf997e93d921d65fc2ce2f7860e5d8997e662893e255801e2bf80420b18c1a1cc8c0e00e8a822f99d6a0ff840e46a819a44b83720ab8a0a05a86f66408f7230c909e398a55d662cb5e93d917565fc2ce1838bde5d88afe66e997e463998a45d59bb48792d6662c3fe819597f0b38bde18397622bfa5a600780420b18c1a1cc887e2a3803a31c802e65f8bf672b9cfa04883fe0e391aa44ba55e48382ae39a80d294e922e)))) (q (q (q (ReplayFast.packedGroup 6 0x8558f912e1c2e22d18c1622d8b85465c2ce103830627c92e646560f306a88b6284a0f1674c7a6255947e84395d60fd895651f96ae8589732550948e8a999d252383065c280d255082ca1e490060aa96726029f8604b62a738aa2934019671674c95651f95421e4895651f948e5509c0a58982ca1c999d1843c95651f95425ab83ae105a12a5cc8e6681b972a7a0de82902967235c877581bce6635d877659c9e8318d9a614b9c2ce3888b5e3968d0e7a092e627c50770dc90066f896727e19625239ca3e22da52241d907e4158f522398dd20865eb354d8d769545e378fd962978ac3967ac821d217c7e62175df352383fe50456fb55083fe52b547f0e89df24b4e12a5be515b84a95450e8c3a24569fc63bb515b27292d20e88eee30887323018e6a9578c0635b8e6a3a9a4da3bc92a10e8d47e4b483a227243e31899a610e8e12a0e897160fb83e10e8cb6e1cc83a20bf87e69168e2a698915a78a9a921c0a0be7468dea11e85be0109c9e3239f1691243a31e483722f8a10e1f1a07a1928f8e7519e5a0e8874e056851a18987a68c957234059e3551fd2d28a4a06e51f886a5c862934b4a292799969e5dd9a6218d8a420c15a631f99a618a4e12a5a7886a843cee659d606f51f8eee39a98863bb9db21ea8be21e49e463bc95a178ccc061e98d6e8c75df33bc9509698c7a6218552b1e89a613bbceee54a57233bc96515c7c9f60b357173b995d95becee655156d33b996b15a7cee652452d34b489c9598c992168561b81b96b13bbceee91955bf2908c2e4309dfa958552b3bc96ed4b4d2d23018ef2946968951fcef251952d33b9a51e84a96b11fad4921f8944d1f5c30e1fa87d5272d2d25c889ca3b9971d4b5c52e1f6a21a1dc8e763aba36272e52d38b7a2e5102c40a78c49cb8a996d22fe89ca2d6e5060c149cb8c195be8a996d28b8947e0b8a2925c881ea27296fa03487a654a82ca0aa9e223d69d0a83e96628fda4ea58649cb8b8947e8c195be8a996d20b8a2925c88bfa4b592d22d6a38669a952a5c589fa0dba10e35d919e272969e2e2a06277c877637f96628d2a42272563078a497222d7a4f63ba96d18b8cb4e8b862e784a96d18b8e2de5b460bf0bfa0bd8b7e2a63bc971d8a9ceea5c8a2934b592d28a1e4da84b625b06aa41a8e3465319487ed892c4966155ed72d180da7b562132d9812170ddc362649741883c586883827201ca48d883c432161a21209c620701ca345873c07e9215bdb1c8a295673c43e10c99cd6f2dbda6f293e5872dd4e22b541f87287221c2941d872d5e21c49421870ce761e061b708e85fd86bc4e633ca3c1279c87a21f89e60b35cf32c09cf1818c79e818619785395716e0c5de21852cb2f992c9669cc0239b8e023ab4e336e08e326695b836e08e3338c86a219f9b8538cd9aa19d99a1196cc8638c80461968df5864c2aa2166177006803e0b4434b1f9a1750cfc34a91f833d85dcb6e78a82fe7668f02456615b0ad82aa51361472dfa499758cb6e2b9ddf6394497b288888625e43e31fc9d622b9806e0bda2060f8a4820b480aa08ba2823828e4e14089128b8614326c8a6d311c7f2311613b75190be290a13584cca2a5dd611b0ad82aa5245f7338a9f71842c9de72a605f37e9e292dfc0122df5e7b64b9e797e8c2fe4565f2f4438db23b44a1f2218a1e7cb5f737a6870179ec7622f45d333889e7970fc2e22d09175707d36e3b993696fecb3a8985ba32f38baa7e85af71479d321165a6339d9a57301a4014d7ca4228a935d686da1a698867a6955ae7021a34e3178451678dc1e6bd9ae61ab86aa70f8f026785ae77079af619e9bf96b0cd6e301a411463d18e12f84ca6b0518f6e884b66b950d7463a0f9311c3ee0bd8c467dc4def199a42e37b9ed128bca2e84d82b642f9d4643560470d783520bd841d80ccb5e86f601f8ec8855455c70a4555ff787496e17f2cd6626c5fbf2c48d4a77d5eff6129d365cf5eb71e59eaf0ad9e5f4579cdb736a18d795cc961319c79784ca2a4fe4fb712b8fb5783cdfe37d49af30189ad3edc04e3ed5e0b2d48b2d761cb662495cfb3ac8c060665cab0b3a20e3635a473728d966915c6f3dc8ae2937400f003a01d704de121b15be30aa8726955599766598596f7c2967b35bdb0ad82aa5195bd70049ff5383cb526f08e0e39257631c497616f2c2b25425a936a49e296f0ccb632c9ddd6d0c3722fb922e3dc9e756ccc0160495af310082fe79a50b32f890b16aacb0a3965a9f07b98596a4ccb23965a8f579864a57c59976659b4d1d1c2aa66f874666743db0bd83f20f659d30aa99d16a2e4ba1045a438538ade7245a3f1d5a1ca40859f362084ae6ec59971319aa164bca966f05867043863214557fb2db9e295d8c64a6f84efb32d9c6d228c90a2284c53128a2a510ac0a210a8efe3be8c528ad56ff2a28a962c58afa892476f01d876d4f3cce64f34c932368c914f3ca922a38cae846534f8509685039c09a07e80e501ec07a91f533701a8a8e) (ReplayFast.packedGroup 6 0xdb8bea0e783127594ad32808ad23bc879676c8e6a82885c61ea8c4639e836e43a915e7518d7a40ca3fe5794e7b7679db21ea8c4695b958e55d8ddf0dc8c092b4ca023bc8c462b486121828d7a43a95e535ee0a636282ce76c85ea2db8e220438e5214184329364c473089efa9169ec22068e7e5fe4ad33bc9d9e2db8e22488922635e4a032808ad22d7882a7f184127504ad37f18ad1302d15e7b6a455280dfc62804b872d98e492b1cd6e2b14a032808ad22d78a0a2cf8b86502956a0ba871695ca56e5614b872d78a0a2e190ea50e4b8794aa1de212a50a58d4ad38168ad22e18c092b4cef276c87aa2128ad1302cef25054a0b2999cdd280e0a635c8a0a2808ef2505a00229a8a5a501940e0ada50d280ca0a0db8c0a8008a6a43aa05a2804c0b76c8ef22068ad343a9441282ddb21ea884a2e1a00229a8a5a95b8ad28168a092e1ddb21ea884a3888ef27b8881a563a57655d4b3f388881a3b88d8a0b390ae8c44ad30ba87167e6a5725604a0b55b89725594a037ad9435271c0d2284821924de1be272485f6a2a03d216c1e224d9cb1211ddfa85347eb281a1e51f5c48a6be479f7b580da3ae905d0ffc94a354427b09e83fe2d38e7909ec27a18dc79e0f892d5103e23e164434b0be836109ec3fe09e8b4e858834a3b992f64be8c450d2d3024bf8c4509ec27a0ff834a2d387d50d2c27a3af83fe0d28b4e18d434b0d289ca103830609e8f760ff8ee62d383e259c879243547d73b996ad18dd716575440f92483fd09ec7a60ffa12a0d289ca3dd96b209e830685e90763e39d461e49ee909ecb4e84a97322728a2a2fb840218d840e09e970e2cf8c2e42e9d0a41d87a6217440f18d84022d3a12a5cc95da2728a2a3028bee5cb893e1039af2044967641d82ee1f18f8e3e58f8a45d906641ea07e2b489c635c8f560568a09103e12a5cb89ca5cc8a2a29b970e68e8db2280427b04482790ffc7d693c87d62fe83fe10394f21f895461e7834a27295720c18a3252b93f61f6a11672e94ca0da80ce18587ea8e19eb11fad5720c186160ff93f61f58bfa10394f28188d561f895460d289ca28c94ae0b8951a34487267908f5a3d99d0a4369f223b38ddd103c3fe45683fe52b837655c83061f58bfa4fd82e239987ce8148f8e3e4919e7969dfa54da3865468b4676443ff0ff87d6786840e1f58bfa0d289ca0ff8e761e78eb235594121cc87ea941830628c8846521a38651c87da8459426185a092344a25e3d08f4a3d49d0a41590e270c8dde3b3a0f5211c16a2fb893e8fca5b1103c3fe1e787d61f6a1160d29cba0da89ca103830628c88462169551211c34a272830628c83fe1e787d61f6a1162fe9cba0da816a2fb82e283f8b868e1a092211a0425844b8728c9622216c0ce211c61689782aa81a8f45103c79e10388450ffc7d621683fe2fea03e7ed834a2e1947e29c4b87768a4f5282da466db485b3dd87d62fe834a2728a0a216944e56296aa96982e28e183065a58b46034a15a735485b2828f761f58bfa0d289ca2169412521a1d60c1a12a52487920f890d650f485b2828f761f58bfa0d289ca2fba5a60c1816a84a92d21e9a38621695b203482ca1e482aa2d6d80a00898fd216c2e22fb8b5a1e987920aa9be22168b852d6c7ce0aaa22d282c7d62fe834a2728a0a513958a0b89ea22d64a0b1f58bfa282941284a949294192e60c14a0b3dd834a27295720c1a12a4658e661e48a0955ce5a61f5547f0ff87f2078a1b94b4d5ca84a972e48bc79295e519788c95d9282deea3dc8bee24f8a0a48b8d966b25077576a07a59d4f770db837256242d71c982d51f5c7d693887d61e78f761059bf13ddc79e1f69e251f5c7d639ed2d255047d71f58e7a3dda1625b44f771f58e7a513834a272958a28a8ee65869c3d39ec7d639ea12a5a74e7b1f5834a84c89c91f5c34a2728bee52396ae39ea1625cca2925aba1625cc87d60fd83061e4907539ed48e0d289ca2fb95d60f8967281e8f763e349f327d87fb2e88bc63ab434b947895651f87fa91c954291c89f20d296725ab92f64be8e7a5cc9ef64089d4a83e8c465754e7b91c92fa4bd8e7927ce4725ab87a60fb95d684a973227c967281e9f527bd49f391c92f64be8b6e30182fe38a9a9235b8eb22ef8bb67b39f151fec7fa819a51e255947e5ab948e55087fa55c95d646589f25cc970a8a99c0a58982ca1c9a5c155cd6ae1f5a16259c90065cc49f32d196ae0dc82e227c972a465973239987ce8148f8e3e49e5a77e9572764830555cd1965cc8e667a05197799a19259c49f30b88372283a12a5cc90fa81b83051fee51e6749cae10383fe0c189f25a5947256c87fa80c97011fec7fa4679e325c349f3674a03227c4b8778d967527cd9d210383061e983fe72b8c06255947e0b39fde27e8b8656296fa77c921a03489f257682ca1e490060aa9572602a3f604b4b8710383064658b86513949252192e74679b392e1cb5e2d180d20b88b8654d96aa5cb836e39987ce8148f8e)) (q (ReplayFast.packedGroup 6 0x40c90367519dfa7ba9e422728a5e5c346133ba80ee031a4e23bc874a944a24e1e59d160a88e0a5ad93d25fe967a186870a1eba456184902e2de97211d2c82a7f18eee5cc43a30dc9be10dfce2e2b440ef3ba80ed06ecd261da40ef4bc83a20319fc603b81ba3008e0a89383ea073a5ae2f392123ab8ea60448576162826906ec82a3bb40ef4b78c265cc93065c98e0a7458bee0a88f525ad878e7758f72751900240c88f20bd92ea0fa82ba5fe962e0df81ba03b967a1d29dda1ea864a21586de127982123cd7262fb9d160a89dd63de9dfa3dc90028a0808a3828c022d48a8a525a21e302828a59e8e2a3928e0e23c88a53d4ce0a3008e7b39d87a23ab4c0b1eb9a412ffc9ea0b343a30319be62558c267f183a249b8bfe38292de2b18bce3028c470faa5ad302ce727458e0a2d48a8a887a3e20a29f1677da1a2392498b309838239d89890e8c3a25cc4ad705aa1012a9c93a85b4a27289a39d2a8cc0e830485b2ea9e0520fc10e7cf465305a86511d2c70a1c795e51b4cbc20f946c728980d689746537368395184c78e7c29dfd0dacc0683543373069efa0bf8e2a80087fe2b0870211e8fce8698bc272e431333e9cf5031c6d203187961868eea0c483367aaa002306836a18497fa2128dfa1ea82b63d48bea5649dd68989d462cd903256e8856844871e55646133ba861a0ad955e27e8bea184957a20f8f723de9d0a906908a83d966e2b88a4a2949eee599888659746132fa9d3a30295910dadeaa2fea0023068e761e8a51e9328eae3558dfa37f836a0bfa45a1ff9ec2454436b0ad8bea0da836e74e9d665998b3683a965e294966d0dac9fa2fa95c605a8aa20e595ba3df8a5241a9ee657443371e58eea0c482b607a882a75a841280089fa2fe861a2fa8a821948aa61848e2a205830e7e183360dc9dd63dc8f7a7518ff642290320da8dfa8c69d662b5942e2cd871e51e88561b1885a297874a522a0c2520436b2d78e510cdd45657d87226f880ce0da83220cd83e5184ceea0ad8a9a0b289fa1868bea184883e5908b3a75187220dc9e7e7c190326f882da034885657a965e1ea86222168a5e34999b659b966636e9b292a9c2b61b3861244a871696682ea3d7906637ea57275188820e5815a05a96a635ba0362b1465307a882a43c9d690c4cef23ba861a2a986525ad83721e382b64578f7a3fd8c0a59e97fa37e8c460c495dd311ce2a0bd88167e186fa39e962d302c78e302465307a8a9a20aa4e2107865245d4aa718681ea2fa8a9a20a949610882ae2a996b60dc878e0b29be2658862258b4aa752582ae07a882a1088a9a0b287961e8996d212defa0bf8e2a1be870264b846a11ea1a63f3483f590837245746131e594463029455031c6d23ba8ef203186129339eaa4d590ea0ad87960db8e2a0bf97fa4578dfa3de8f523fd87aa20f9c11184cbea4f482b61e586125ad884a5778c4645d484b5ad930a4c18b6e2a682f676283ea073967a0f5837e1c28bce0de80ee35e835637e83aa43846131e582b669795de45d836e38a82fe1ff8ac25fe915e58b86fa37e8f7a1c7a3a1031ceea3bc8bea2a6882a0ad82ca42b80c63068b5e75aa00221284124c6938e2ce9e7e89882da0ba8dfa4df8e2a2059f86392936e1849f0e4eea1a62f0992e5d983e616e8705031ca9a0b282b62fa882a5ad93d24c1930a52587960dc8b3a424872279f9d667cd8aa607382da0ba8dfa032888259e881620c9f862ea8bce44d8eae3a980c6162858202490e542bc82a42b9d6a43c884b8008b5e3ba82b628292f229a8a5a465836e47f884a20d91f547fd4827ad947947dc36e2fa839e3de9dfa2ce90ee20f9ebd465d41a57195ba25c95d143ce4e210450af3ba8ef22fa882a525872242b95de43c82da8038dfa7a650eb4df90ea4d5517757790ea59e46531ff8651424d5de94a96b52b0ce2a2b0480b0e0880a424515b343a19d20cc81620c51375ad94965c49f0e58b50af0db8b3a1e590ad194c2fe38a865144bce1a304a0fa0bb98d144acb3a7c750f30e0880a20b50e30bd83ea0df83d62ea837a3ab8ea603b857609a48eb34488e9431cb368ea50af6de9cee4575077108a055419cbea78f9d722134ff365b9a6e2a79a813dddf663589e49377cba2354481380888122ca9ff9280ca026964b3f164a3661664a032149a311b4ca021b4a56e3dda2763088e6a2fea55e1869db21ea8b3e8a18dde1e59db21eaa12e37e8f51377d1fe47d87963774f8b3719bad3ddca021b4a56e39aa2763088f762fea55e3e24f530db8f513e2e4ce2cfa28643a91353dde276933912e44aa2853d4d15e71b90f13aece562fe8e063a94ad336282ce76f47ef77aa0a11b4cef22b48a0220a8a9a7f1841e1b4881a74f87ee0a49d991b4e56e20a841e3ae861a76ca0a636285f217a85c664c9a221b4966a55d46d337b9a2e1b49a293aed35243a9379302c3721eb8c0939fc61a184936939ec6461c786c535ec64a4318ffa3fc8ae22b7a541311d7fa37e8313) (ReplayFast.packedGroup 6 0x22b8dfe2b48ce657e9612164859a57295825778852576886e0949571560ceb23019581584cd4639b87dd57ec8ae37fa166339843a35387dd577cdca70a55db54395d33b99511572cce6873a486166801e56cc43a353a1c9562d58a06645235428521562c06a14143178258e46390a3f60c544bb12e848a1289afd12edaa212e9b4d561cce633d8e59560cdca376956a8579c4d55ddc026be86926795573372956f3769c4d55acdca559cdd27155553309a525542c212081991d51cccf62cb542750998ba08097f125ad47264d418325b896a6ea93ba6eb417b30188ae3ac8bc68d9a3b9001c17a001818141bc2ee41b40af02b811e0d0886d535db5a6d18a9e66645235f7820e14854c753197de07c97f1532cb0227d54c707e820663c54977539df63968b0234240b7049812e2db80b5524cb5e396548f134849e6d3548b1269899521c4ca6cf547f0849a7151ed5fa27f960151cc1fa60a544f51398be1329c25513c4d21339899511d44660f84d26bf544712e84b662f543f96e84b6122985950ec8d629c54371749b5150bc8d6229542708481fa6544227089886d506d41a6ed8d966ee541b3728db271754137c59cf905fc13a05f540f02681fe06c537b02a9379502c91a4da540702c84f24ea53cb17a9ca94eec90674a535724693554eac06a092a2f14d4ca424d453872c98fa2111537b08c81254dacce613f9f414d4ca2a4d453570988a7d4d4ca364ea530b4c893da03494c5338c13607b816d116c6d611640a733880a611853075b596ea22196c539fce7e18686165824e7f39f93a14c0e3825bc87d259552ff01aa33d4bde3ea54447bf4bda25653e87be53552fb34c8f3674b85254bdd4e654487ca53652eb2fea31d4b7e1d25c18a225c652d328893c149ed6d6499ca324e852633c0835d496d31251680d6508522b0ac8b3a86a52272b485c62dd522361d8bd11ecc7b253987ce54447c34cb81aa54147b31f087b253e521f64195fd3d5c93e3d5521b48696da1ec96a5486c7c21f3968147dc2ae2fa9d468f191f53d5cc163d58f8e41ca0813f3d18a3f352136c0867a701465718a852e1ffa3d68df847a19551ff2b883b545ad76e834494b25291691b1c6161b147eb35d87e947dcbea2a09ce23d5884e24ea0ed465c372797434738a8e0a0d1517745d935a036939145dc0d203395f9455d3a6033960d3a1ce0a0b245433a18541454c7261c495e5453cc667bf4e3f38f914d195c7fe1e8852e8789cba1959c962cf9f11216c7a22169cb944dd88207b994144acbea2fb89c9150c5421df50ff41e9f552fccb4a2fc9dde7bf9d2a32d850d119c49211949d72ee89d5278c9e627850fb38aa0bd43ccc067f240530149e5543ace1e783484f2fa884d42bc27a5425093020a53d41bc7c6798504328690f940cce0a4f24ff73009db53e6cb3a7fc4e2f32b9385275cba22754c0b04f9d112f5ca5673947bb5fa981e07e97d511dc8223b742bf1c88321077c8160bd82be0ae81de11da3550c2c30a88d85951e3c87a21f971d0cdc82279340ef1ee8f99031c0ee30283361e380c50d1d73e612808a2d783451e5ce0a5fe478f38297fa3828e2a2d7882a5cf984a02283477f3974239284122999f91031cc0a0cd80ee031878e1e583469448eea499926283443470db87ba75aa0023829d168a098d639382be0d188763899f92964a0d2263a49622b860a1e18f991e5e512410a0d23ba92291e3e24e0cd474b6d98dd236c9c690cdcc0a03b80c61d287962d7a00238a8bd61e3a4ce0c1861a8168e2e5fe89fa0cd8eea0db8ff65cba1be2728bee05a9eea8078f7e1c78f4e58aa25e90380ca3c09f3d3fde41a06a8f42839821a1c780ca58a9f3e3c0a40d38bc7b21f083365ac4bd72fe882a2f5885e1e3a05a1e58eea0db94925c382e20aa8722774478f81690311d2cc0a03b80c61d2878e933830638b87968ef861a0db8eea3e6967538be4ce0c1861a0db8bfa3068e6a38ba56e95787968a18f9a496478f40c921a487a2851d2cc0a8008bfa75a8b5e03b80c620a8bd6104885e2828a5a2728ff63ba874a41ba3be52496b21e39e4541be0a638b8d721e59e4650f94725219c9a419e01282c474b95ba3be1d294913fdcb5e20a9d6a1048a0a272a0022968bfa21794125728ff640cceea5764ff756c8b468298d72865906e82c4bd72f58bee30f8c367ca89c938bc7aa1ec87ba8069639302c0c6302a44220a8e2e8168eed38bceea8169731302c0c603b8c0a3bc8e2d06fc1be8de4e2f9449d1620a8f522098eea776967a45596b51d6c75a7764c0b20a8e2e3bb8c0938bcef238b8b6e49e92f643f4e2f3bc82ca20a841a59ca5c65234c0b3ba97312dee34e90348f313985f51d2c796791461322e9d8503bc0c603b86121d29eaa893474b9389fc60c19eaa800874a7e18eea1e589fa52496b258a837284687220339be20c88bee3d989ca4168a4a297972e7b5970d1d2c3068008eea59d94925ac861a1eb87160ba83721e38856))) (q (q (ReplayFast.packedGroup 6 0x4588ef23ba8a325c9527b7539fe93e2d70e07f822e5c387665c3805635b8f8a4dd935629d81e25c14f8b27e89e63e28a4249e41ff5c381fe64f993a123994d458cd6a45841ff4be81fd249ccae2c689254bec0c63bc8eea5c29549458cef23ba91623dd93d107fc1fe1d94f8b35a8f8907fc1fe261db566c1848e70b41ff015941a07a8cae36b81fe2c689264dd41ff015857a55c81fe12481ee64241ff015857a55c80a207f81ea61c813e4be898626e81b60eb9705261c1ea52249274d5891a261892555cda9e643548b35b8a75506c0561e38cae18a8f8b45093a23dda43d03ac91a757405701580ea55c941a52284e68738f8955cc05603a9136506544f5139bb26e684d662054475119aba62084c66ec54c71798861509dbaa2369bb14c8cdc601f845144dc5d61644f8b1758599377d4265899881353c4e6246807288540eb01585a603a41ff07f9679276c41a69e499f7158da2717496b1309c29060d4125fe40eb01585be03a414b031932103ad6b603a85be01540eb01585ba1e38cf210da1667c5a1ca3778eb1015d5720159b523729b35015d57201589d9027d4c644d405755c814a0158d4e25a957221885921779419015c96a55c814a21b8182031848614185123498056255941a3e290920948a7a15589de0279bb66da99426ea8d2e2c98c9e748405725a814a55c850601f8512218886e06080c6121855680a8f8a094819a29f814223587f2105831a015809f3729b76630995607e8b262674057620809e6da9baa65080562c980e9353c4fe522496b25a9572276c59a8b4814a506948a3538ce634889d925ad5728b4814a25a941a52284fe3468d221648d4e1f78c8256c496b25a819205295725228d26348941a3398f8a8b48a6e35f89db1f78c82872496b55c8182031814a506948a3e28d2629f8a7a2658c1e27689de141807e58d896a108841e2db82f658e96fe2cb563b39088ad58dd3a28c7a43d324dc563249c45589d6266eb56236e196226ae496b25a9a31584d8622caa29d577ce6a87d5573188814908dc23669e556b1709c3907fc1fe64781ee65441ff08281fe63c4f8b55c8f8a6ed548701ca32d052c14a521948b55a96366ed548705295de50654133908e46504448b1229ab9504df4e02d539f67c84a212798bd4dedb365219859129c4a61279489129d8821299b99122c48e1229b993ebd43e58e9ab9371ccce22b48cb01c940a2468a7a049937a2324d0b1299c2926bceda4d58765052c626052494b05e8eb1249c9f629e48fb6849a261239a59091c3ca106417b2e9a035052c14a10c88ae333898205e872e1148546007807218a824629d969e7539f1625242475a58e465848552249a09a1089a723719a79052c8ae37e814a3828246586a31e3018262031960a57f960628aa585098d4c23bc94cd091ceda09896a9052c8ae052859e10e971214d85ae16c878e23e8e068729df609148fb301a1f62f189ae26c890a01d970204942475848a7e4d588fa342422f08b8ed9052c54a05286420528246093825615a81924e7961a39a88ae3ac8c025a5a33a586824609381ea859a0a615488d660a9a266849a6e0278fad052c62615a970e5c4814a05085ca5d5a24283682ce01a88ae73e8e721d99412848414b15a970e1d988ae381856a5c4970e504814a154891a5aa414b1e38149504c02a4ea96a9052c8ae3908e0601a814a73e94122ef8bb634580b5052c8ae381814a6c28d168729f1635457133b6970f586970b82985c676c561b58680c65828ee65835707107939d5c0ca7a2328a7d5bed18a3968b6604b56d332e85515add6ae5acdc563659c595abcda236e9c5d5aad3763719b026d496a71239c294ddd376708569f29f8d1624a539f689982a1249a1142dca3e42d4edb4e78eda6cf539f5a784924e79ae15a7d83e12398995a5d6967138dba71256973718dce71556135849c523659c4d584cdae3719c5d24cdda624c47671d99612709848e6bf567b62e97de07d97f159dd6726b3867e663567319e86aa66f566f38a8bb62ef811e04b8b667295613584876559ad66a6bf983e1359ae159ad66a12f84c262f566b70984c6626561312a84966b855fb66595fa12584ae60f55fb6bf98be1249b4d560ca8a78247676d39aa21309b3d060d41a8b495826ed95fa2fe8eb2060876659a4183506958257e8bfa3ac8e6e22b9bb68b4966e33396368c5803a4749612060991159bd41a56095fa2fe8eb26eda2d216485a2051961259ad636599ce6e859a315584c01e459819957ed5826ed96365069612577d5fa57756135068ce65609bb68b48d2634888ae37f96123ac8c065998d7e1f7566729b8f89597c41a68c563b124988158dcdba6ec513744d9911589c1fe65056231a499a9560d58255a561b8b694c1577cb3e22b55db4ff80d254855cb0d383422cb558322b98528b4941a339a16637f8ad25608c1a8008bfa3ac8bbe7c59cf600e801e1d99166277819a44985a229894c5560d41a859a2d2) (ReplayFast.packedGroup 6 0x4448b18b80ae01581e634d848a027820a35a8d6e2dda57e927898629d448b02b801201581e634d892607f8ce63498d6e1618a7e1418232008c0222dba1ea00d827f7538ae507fc58614240af1888011005cee64ad4013005801209f892a0794017004827e079805658680161fd80561618d363398d8e07589de18b8a6207f40175868f7602a85e21f5858d004c27e01581e634d80ae12289ae10ca3461cb855a35b8012005801e01ca20e393a0067538a9f3618a6d26bc9ae586827e2a7858e6e081e52a7c48a02b827e17f825269d8dd268c45ff17f8dda3739bb126bc48a09f89ae01549eb7c58df672547670b38a6e77d8b8517fdbae3749c49129d6f64b7448b02b827e01581e634d8cae3399dc63638b667858a567fb82322e88bc63ab927a382801a10c8b7689a824221b848a58640af09f8056129858602b9c1e881809d02bc0561298cc602b827e17f44a702b827e01581e634d84ba1298d6a35b8a7692787662dd8987361924239287db37f87dd1d9c0ae09f84ba1298056079876635b8a7635a8d361589a6217d8d864b587aa1fc8e4e2618dfe48e87dd129c27e0159c1e082876602b856235b8d6a69885f64b587aa1fc9c1e393898690b961e6a38a3270040af1d9827e01581e634da2b23399dc636388ba72f80ae12980560798d3609f87668ac8ce63639dc622e9cbe32b80ae0f88b66707809e15885f61ea87f21f6898648f923a4909d5102bccae95f823227a8ba22ee8bc649e8eae00680ae504476709f8056586876626bc4ba1fdccc617f476718b827e07980561d98586027940a082476701581e634d8ce63639dc672f961a09f8f7695f848909fc6261d9805609f96191d9c0560798d363399dc6363a3ee22e862658680560798cae18a862618b856e34d8ce636385ca26b82324dd89ea2e88a3229092da49e427f15b8765082c20a1fd827d27cc16a7c045ff12e85fe01c845124ac5f221848fb03192a90c0c30292a423321e887e2ff420b23e98f1079c2320799f9e17682320828056079878e350843a7d99e4a8598ce909fd94207d9bad08cc23209f8ce923ed912080991d09fc1e601585ae1e38232350843a249827d18be43e4e88eea4f4427f5258e4d08cc1e6015855a0158d6e09f8232082862e2a787e518bc27e082862d1fdc20e07c995108cc27e0158cae0798d4210e854e35b87f623e8d2634687e629b823224a48fb1fd827e01581e6153961a1f9825e3e247f709f805635b81e6153862f95f87e509fc20a141862e0828f7601581e6350843a15887f635b87e60158cae21b840208e83f61e39df640c827a09f8e522c0891627c8a6d09fc05632b878e40c8efa77d8e4675382ca3458cee0248a6e7328c1e27d8bba7b3911609f88fa3b9961e55594ce585942a454a59d23ec2b653447f70158562707a5ca027462f0828f76141961909fd9ee36c99a9082c05615381e507fc1fe0829bae54298b9082c20a083988107fd91254297dd079c1e60158cc610c88fa0798a62829827e07f87f618b85111fdc27e07f80560798cc610c84fa3498d1a21b87f635b8d621f98a6e08e892b1e39f167539df63ab8e522e894c91fdc1fe34981e613e924507fc1e6015858607f872e15b8d6e17f892a07a8b1a1fd991124ac92a0899c1d07fc1fe4be827e21ba1b61f952fb07f80560798d6e35880561618cc610c84a670782264eea49e5a79242394a3460079d4d490ce1e1f74ff33fc830509fc0560798cc610c827e23ece4e37f8d62977949517fd39e23e9b3509fc1fe01585fe35b9242349924609f81d629b427f07981fe17f924213f8d2634692460158d621618cc610c89e609f9df67539ed20738419491c05635b8a7e1f952430798a6207fa0a612996193b6c0c63ba8ef25524ceb2c69bba3689bb12c6cdb23749c5923ed39e23e4a9f097886d23ed48e61647f76cd98826ec94263ed452363f991a2a79925129c4a64de42271489882644820a6eb41ff079856e01541e708981fe16381e617f822214142270158d6e08947e71f98dae3769bb91f9dbae36c9c51089c1e607f858e17f814256241ff18881e707988fa16381fe08985fd079c8fa163815a07981fe01585fe17e819e1fd87e61f687f235b8d6a70787aa261962e579961e55595f23868a3281e8e660dd8f9e7cb9d0d261d35e3b9924649095ea57d955a40c82ee0dd925e58a492732fa4c523ec62607f425b69c8dae69f41e7096858e3dd8fae07f825a1638f7612ea2ea4ea81e5096c9263b6825a23e49271d98eda01588fa4be89862498dae4dd492732b8b1a249891a8bd80ea7708cea57252fb5e6978e12397b5458dd4e9354faf0908f8b6b79a11079c5fe17e87f28ba81425d581e624788fe836a4bd07fc1fe829961907fc1fe1638f768ba87d712e8f764ea848b1f58dda1229b351f5dbae1f59b4912ec4ba6cda2666ec4f773eb943e6cd422f35a8f7507fcf8a5c381fe08b85c27e7970e0158d6e45889ae4dd51630158d6e27e89e6)) (q (ReplayFast.packedGroup 5 0x35b8056079801203c829634d8d6a2dd9db2362922637f87650a5cd363399dc629589160b38b7689142473628d8217c85e2008858d090c99a08940f303c820b5c2801103cc0f235b805503cc05603c858614281e60048d8a090805603c8586082856209185f276c42471218d2681293ae6d29c426be99524e19b71090c20a17f805603c858603c81e60048d8a08280ae34985060908a0269c871a7fd420b01580f22668012079820a089cd8a29d420b01580f2161824a14141c30918b2d03cc1e60048d8a0b38d8239a80ae308805634d9fc6388a56e76c85f2177881a16384323318ad249e9d4e2a499a643a8c060239dda198829603c820a070860e3fc41c33698117106827503cca6e869876502be12a00440a73888b85008cd3610c8cc672a401302980ae17f805602980ae00485123938d6e0798d362499dba37f87de00881162a740a700880ae004805603c886e029824212240a703c802202b801221b840201581e621887f217787aa8fd882a34d8ce636381d6349a2b234381ea121858e10c84fe09c89fa29393ba8a0827a0b280a637f8315029d4766ef94d6148861e3f98fe23fa853e3ca90a602982263bd865a14c95c250581c256d465b4fe8006070951d14cca8291b912e51042273b9a13642f90c2751905608985320ad8a8514cd5327b19521089d5c67b195b9041c29619840f30898056079802234d8ce636381d60048cae02b87d603c810613f858e10e85de1f7a3d614c8c8237f8e6e43a865a1b8ddda1b847d70898056079802234d8ce636381d60048cae07a80ae121a36a09c85069258a4e3fd87de1568e1e37f9ed210683ae3b682ca6f2992a66a999e66698ee3138c09089c056079802234d8ce636381d602b8012122806a04384fe092856217d82262c88e421fea199089c0560798d3602b8ce60088d8e07585f608c8cae089843e00f82c25888dda55d422749e9d4e2e88e522c0a199008c0ae0798226008886e21887f2177858e1f58e4e10c80562498d3637f8d6e17f8a7636187dd1f5c432015892634d8ce607f8c8238b41ff3239df637f9ed21054023015801202b81fe015801202b848a008899a95f402301581e634d8ce600480ae089848a349886217c823235b8926008448b1618505089c0ae00480560798d3618b848a17887d61638432331822602a807213f8e4e37f87de33d8e5a8a7a211089cd3608989de87b8d8e29e898e3398b6692847d7122805635ba242015858602b8506) (ReplayFast.packedGroup 4 0x828d6235a9f167259d4e49e90ea7a68baa197882607983d5082c1c2061863a079c2521f94187070801211c84360158d3617a8d8e2189f6235aa5660638056064a1068a08d6a1588186004847211b84360719d4e7c59c9649e9ca27a690ea8869dae369841a597996e2109bc9070c01211c843601580ae1638d4217585ce1e388627538d6a7c59e9a3ab9df62ea83e603c84f27b4841a09a40af015801202b84e633a40f37538e4d02bc4e6331847210d8d36029c7da393401301581e600480ae070970a02982427f18245029c20a02b80f201581c216180125c284ba0898e6a0798d363628d820b39d4e3ab80a62688a6e17f420b004970a76c81e617c805607980ae03c81c20928232070805635b81e63398cae03c858605680ae0048d363558d8a0828fae3dd420b089826249e80c63008209092ddc6161815a355899a09290922958f768a08262031820b57f960a5809aee58141c308281c10a5c8fa479422748c8ef248e41c30048e2207080ae089a02e091c41e69c8dda68c422707980560048d6e08981c301581e600482460a58056079801230880ae03c8e2276c827208c82760708b769368e4d070ccae3399dc62f7891e23f8b764f381c10a5c056))))) (ReplayFast.packedGroup 0 0x187004847211a846e10d80560708562061878e18081c6))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427027660813),(2,7316170302288301060),(3,39922311),(4,30114139196),(5,17480559673920),(8,8425382369393829),(20,39219120649),(21,31734200380),(30,55388813),(35,28507736741),(39,3392909146262108177),(41,8249116917350562),(43,7894242276231740),(45,2272956120020000248452),(49,33309),(57,4758337853920645636),(58,8212343658197129),(59,2291114748952090),(60,16111556461730),(61,13081979732033),(65,25012299415),(69,1059732018514307745913996),(74,14934711012484),(75,13766483845257),(76,4474470502514201),(82,11564216504336),(84,3500820990655270020),(85,2310156276534588028047),(93,9434636551461380),(94,17280317884556),(95,9434640178747908),(96,564409737510298432149983876),(97,2346778349406538505276),(110,1163855207281272144875158),(111,2198898610675049374340),(113,6836920374336134),(114,16383207117457),(116,14252499091089),(119,1968079594051564548757),(127,1107159247737486452276368),(139,17555472614562),(140,54625934),(141,4258024893036943420),(150,16383202115644),(158,55673428),(159,8248979206800546),(161,14675322630318099),(165,30115186272),(167,23932512403),(175,19250184202248),(178,55652501),(179,105667),(181,19246962976785),(192,21516592782),(193,28491950096),(194,4259153482138866821),(196,2347049764682007678618),(200,19248976242696),(203,785376304128700459016),(204,9857678891561489),(205,17552105882783),(207,4439366590967124612),(209,7931146786389144),(210,14864921989255),(212,21515020424),(217,11056284949046301),(218,4404043690494231714),(223,8988814572872866),(226,6838640511356036),(228,9433606430661130),(229,19524392069132),(232,1659439785157341713),(234,28493292685),(236,19657937923086),(237,19662099985430),(238,19662099985422),(239,19662106279438),(240,25543127697),(245,11016497343630),(246,15487425393817),(247,34276195985),(248,98999),(249,13078081645710),(255,8812479994764970),(258,34274623647),(259,2180397364772291549828),(266,7009011077551494148),(267,40012109325),(273,39209685029),(276,30645766788),(278,10348542382067215),(279,20217230544935),(280,20217226874374),(281,3595685158734345),(285,17554119148703),(287,1144975072032787807147140),(288,15829951401606),(297,15420865220689),(327,40012109327),(329,40024692234),(330,20493049026061),(334,4276251090083468932),(335,203559),(336,1144938178544641069892762),(340,16455287541928),(388,14321487022216),(395,17484862267408),(397,99003),(404,1533938094539286545),(405,6838643331768974),(408,25012299410),(409,32529542323),(410,32528492178),(411,32529540754),(412,16655125669522),(416,32798500004),(433,9575450416527889),(436,14525352717454),(439,10911423485731878),(440,8597931063600804),(443,32530851479),(444,25549431974),(445,9997656972077073),(454,7261750340919872),(459,51728549),(461,4258096022131628091),(465,889449726661424526932505),(466,8390129542062142),(467,11052161512006698),(468,32935873173),(470,13150835009173),(471,16861685962389),(472,32932980379),(474,2272956331818542517910),(475,16315023723145),(476,13081982624938),(477,4476813809827357),(478,13081982624922),(483,62490254),(485,55930521),(487,813100675713422602774),(492,8950049631125020),(494,6203463699599377),(495,8950049662336540),(496,3717731396597069839),(503,8530729333014690),(504,66945723),(505,16383202123836),(506,22969371630094),(507,8988401048061090),(510,64067260),(513,66942647),(514,33603810975),(516,34274623118),(519,8174891275718697),(523,4041993743646666902),(524,7894518091035800),(527,7612422758410385),(529,28942725298713),(530,7825318524579481),(531,23376048437785),(534,64060603),(535,7931629033045144),(538,6673722522137),(540,11406618723912196),(546,7927568107846684),(547,22276404709925),(548,55941833),(549,60140233),(551,15696548434117),(552,14596634151561),(553,15695473642116),(554,15696547383940),(555,64084156),(560,13696690890888),(562,2153088277497137930377),(564,14538715573292059),(568,5918588983300076040),(569,1984685499427855368),(570,5911824443227787784),(572,4204052000895486606),(579,16383207117454),(585,121573),(588,15970888667784),(589,7931355635427404),(594,8318657663957132),(595,27835835019),(596,16108059989642),(599,3848347209169083053069),(602,4258020146002547237),(604,2996110820129305),(605,7659361836674353164),(606,11688644665709068),(608,32927468181),(610,28640900767),(615,8390129541503036),(617,8847524773337796),(618,7930736219359372),(621,16245767637132),(624,11759150178276422),(625,4902700982944932366),(626,28507678796),(627,11759150178274318),(628,5156593958729039374),(629,4313266564174263434),(630,2180757794303800039484),(632,4294759441364491396),(633,62496963),(634,2273353388834905744546),(635,16383207117966),(636,1389223599745016328),(637,16383071587470),(639,4088545417140809),(642,30255717009),(647,6677217972756),(649,1533938092928676369),(651,6677217950225),(654,850137609374258180628),(664,61164169),(673,9999035523676692),(680,7444245411029359130),(681,5141254399153185818),(682,11970670340647444),(683,11970669802981396),(684,11970670339852308),(688,25146774169),(689,65661133),(690,29046965912),(691,32805040788),(692,17556010027170),(693,2995972832769041),(700,20843670148),(701,5138261802572352534),(703,30254925464),(705,31180534420),(713,26737658318351),(719,8636414237430952),(723,59081369),(726,494187944436691325194082312),(732,8390129546786876),(733,25279153804),(734,4440069457806963349),(735,55650955),(736,11759150581194310),(740,34289604821),(741,6147208857128571930),(757,3970781748956334225),(758,58820189),(759,8213794818171529),(764,1154336524786747744537736),(779,24202299093072),(781,30256771280),(782,15490927663776),(783,30256771232),(784,66952863),(785,21381067409),(788,20217631886863),(804,1116621849713988309372425),(824,9431337881833988),(826,16386423349308),(833,8142874722520726),(834,4258020139957767689),(846,8354870812833434),(847,8354875116201114),(850,8425243860378778),(851,8212343525023881),(862,548644595755258078064148),(873,11634166278289),(881,31735511205),(887,3753621665647458321),(891,25012299417),(899,33077704917),(908,12943198595120),(909,34291176167),(911,31054196374),(915,125160),(917,33079806680),(919,4458192573355610777),(926,64075963),(927,7894516073807921),(929,64303253),(930,1088250721305268557792410),(938,221977),(942,17212946891480),(944,23932717589),(948,13449173917031486),(949,66968759),(950,66699329),(951,17554119163042),(952,34290130110),(955,17483251630676),(958,16040147130565),(959,199463),(960,32932193941),(961,7154040715702963204),(962,8809175004832915),(963,7588219999861902358),(964,3736558609911311),(965,16797136160921),(967,203529),(968,207625),(970,201485),(972,207629),(975,207631),(979,217873),(980,109243),(981,576978741138354081641489),(984,211791),(986,219929),(987,32935062162),(992,8738797547037),(993,221981),(998,2994939759440921),(999,221983),(1001,201509),(1002,203557),(1004,5232362016805),(1005,3699312110344713),(1007,32935077525),(1009,217897),(1010,221993),(1011,13768501317273),(1012,9432782736202244),(1022,1071571583011993445396),(1023,222005),(1024,211767),(1025,8735306824217),(1026,215863),(1028,20440229005),(1029,211771),(1030,8742152990237),(1034,208769),(1036,15696680024226),(1038,4223547861681407138),(1039,9293627406424585),(1040,2290613196788608017),(1041,203589),(1042,11760318409382470),(1045,215881),(1046,217929),(1048,16386971754656),(1049,19737274522185),(1050,217933),(1051,2201912505165442591),(1053,4601566138008940688),(1054,217935),(1057,9998210889430041),(1058,215893),(1060,31327619725),(1062,7444104811786046486),(1063,7444245549811274778),(1064,7732475925962986522),(1066,4295601049061874729),(1067,28476211228),(1068,24202294082065),(1069,7895345002488337),(1073,1533938090377750545),(1075,33070338713),(1076,187149),(1077,1172757472211851555857),(1078,217969),(1079,1588262417285523468),(1080,1182845623998529956813964),(1081,1792762621681473227908),(1082,65660594),(1083,1659510221278818836),(1084,15764327860364),(1085,2092772301328890390),(1086,24608331417),(1087,14960928038361670),(1090,21515021448),(1092,1016519721563463126084),(1093,6838365632402564),(1094,16386946527240),(1098,28507683357),(1100,15966584508457),(1101,8425308004896420),(1102,4185192337487710217),(1103,1749582217047980564),(1107,8600477313896611),(1109,2346201182761977393673),(1110,8203810206132232),(1111,19527755643418),(1112,2162420405465361512610),(1113,59082385),(1114,30254908569),(1117,3609646665553687049),(1122,60640921),(1123,8174890991505929),(1124,34284603039),(1125,1533938094547155476),(1126,6768205724679711),(1127,10106652781723153),(1142,66962037),(1143,3824198903642761244),(1144,28368793254),(1149,516792650182480248278921524249),(1150,1681505132091699915806),(1151,19665731993114),(1155,53838523),(1156,4258024964297357369),(1157,5851778945556),(1158,4582848052438531615),(1159,3681704259594780721),(1160,2310084218940549592243),(1162,23380213668377),(1163,4474745374128665),(1170,491865409691184547768328),(1173,51161116),(1174,1848139093323991232521),(1175,1750392832935080982),(1176,4421140265082104968),(1177,4041990574075845184),(1179,60140237),(1180,23380213643801),(1182,4223477354418763938),(1183,28103220877),(1185,9291426235685385),(1191,34142454300),(1199,5849485163033),(1200,16386971754544),(1201,3908425618297865),(1202,23380213668425),(1203,1025200829231714276358),(1204,4042412786540909072),(1205,25953400502),(1208,1025254872427242722310),(1209,8737992228369),(1210,34287502012),(1211,30252810393),(1212,59063953),(1213,8951012521705500),(1215,5921439236299401),(1216,4583551739348680223),(1217,2069861580121076435520),(1218,3608801141105637385),(1221,2093335253306581512),(1224,16243073567373),(1229,14521590422153),(1235,4582918421191884858),(1236,14045654598225),(1241,23933807165),(1242,16455280183945),(1258,8212343652946566),(1260,2290823412890483226),(1262,16039743163045),(1265,15420849431117),(1266,4313690222970359458),(1281,16039733435017),(1282,16455282543241),(1283,9505357214520329),(1284,1159132840584402526343812),(1287,6767928974275112),(1291,15695472822345),(1293,4258024480442447910),(1294,14390073040969),(1297,4185967232827815977),(1299,8175717244237865),(1308,4313584118488730774),(1310,499023684895739720148221992),(1311,3753620555107148297),(1313,32927468169),(1316,64606433),(1329,13288138165903),(1354,64068283),(1364,1163698193149439382459524),(1367,8949636802314815),(1369,8319479992842289),(1370,4258024892759309372),(1371,8317830725400625),(1376,16934843550870),(1377,62770904),(1391,1750639672355467793),(1396,17480542355484),(1398,4582704558105436681),(1399,66951868),(1406,4185966545633048617),(1412,31178696840),(1414,17484862279720),(1432,4258765695987310756),(1433,8847732672919714),(1434,8175715633625129),(1435,4528064331283239556),(1436,6626913899541029),(1437,6626916070094905),(1449,4258020139957767717),(1451,16386960183868),(1452,8390129541500988),(1460,16455280185509),(1470,4439720704448733321),(1474,130737),(1475,15418979078184),(1488,59091664),(1492,4439155484330061838),(1496,6626902088117785),(1501,6676542143001),(1528,40026002959),(1529,2180902046927863978504),(1533,32812937395),(1534,64056985),(1549,3176313734648058376),(1554,32808217284),(1556,61962395),(1560,20574709896),(1561,15965644468881),(1562,144145),(1569,34291150495),(1573,8671255282410646),(1587,199467),(1589,64612565),(1590,30248091289),(1591,147229),(1600,15487693566096),(1611,55407795),(1617,19662099986958),(1631,26345809028),(1634,50675345),(1641,63810236),(1646,3519574730978107913),(1651,32798492308),(1655,7895069034315793),(1656,6697974966025276),(1670,14317584990288),(1671,8596278273656853),(1677,16797136956052),(1679,1126370396328040087066),(1682,59087505),(1683,12943195455636),(1684,13080634409022),(1685,33618500284),(1687,25140474513),(1688,50687664),(1690,59093200),(1702,60132028),(1706,64606359),(1707,16799277074540),(1712,7895413735628940),(1718,16380515141742),(1721,12805891771029),(1725,2044410214764047),(1736,3897947000169374865),(1740,7048439057683078),(1742,10071468409634321),(1744,1127235792521281681945),(1758,9857682924387865),(1768,53835931),(1776,16042431721685),(1777,13835339641494),(1778,14594338750485),(1779,31729999983),(1781,39922315),(1782,6626916070097433),(1783,4439684908055094931),(1784,1659438546595361297),(1789,10351223251427879),(1790,7982883289625),(1791,1811173899147758827570),(1795,32005791793),(1804,11547631627283976),(1805,15490524457101),(1821,14038809516682),(1822,20079519484420),(1823,32931145365),(1824,4476398137523737),(1825,7448935515048132113),(1826,4440175010922441877),(1827,10915272985439766),(1828,10915272582786585),(1829,16661983364258),(1831,8530935485400226),(1835,59087561),(1837,16383207117471),(1840,2106899606564699736713),(1841,17281800307874),(1843,11686650724760081),(1844,16040145817797),(1848,213845),(1850,13833189533832),(1851,146201),(1852,64082119),(1853,2347050046295766572186),(1855,9893142582298644),(1856,32805857988),(1857,33614573781),(1858,211743),(1861,109204),(1862,32932193938),(1863,28506688165),(1865,1007260601922826277892),(1866,27432946341),(1867,201515),(1868,66965705),(1869,15695473642133),(1873,213789),(1875,16867739141282),(1877,4902736579635454472),(1878,14868010840724),(1879,7367300252774537),(1880,8601097799812249),(1882,115360),(1883,21515020435),(1884,174873),(1885,4087720777101846),(1886,16933231366806),(1887,5660817894048296474),(1888,960764735757178124825),(1889,14320680929416),(1891,25146769567),(1893,4087232486191633),(1894,24603865748),(1895,34267280017),(1898,21515021460),(1900,130750),(1905,16455825723560),(1906,33618510524),(1907,9893138809500692),(1910,25012299413),(1912,14252096437905),(1913,25146769038),(1915,1749582148462719508),(1917,17005177570466),(1918,215833),(1919,19528694905364),(1920,5174288396266005526),(1924,7891755600197656),(1927,24202295917081),(1928,9856644067895313),(1929,25953925265),(1930,738952317704364890120),(1931,2125489690049353958554),(1932,66951873),(1934,59093152),(1935,9857472864203286),(1937,3241230900935193),(1938,8989020060222626),(1940,30256742041),(1942,213819),(1943,1533938094539289620),(1945,66945719),(1946,13834129845393),(1947,30256742553),(1948,15212555105970),(1949,19528694905369),(1950,2310264362924567262387),(1953,33616403132),(1954,7226149638314630),(1955,7894518634200728),(1956,4087235848452633),(1957,66942623),(1958,125079),(1959,9997661133613073),(1961,345333391439504313953297),(1962,59063961),(1963,2995972840897050),(1966,10002063475094548),(1967,9857679023157780),(1968,29847547545),(1970,66971864),(1971,8671259586045078),(1972,64612505),(1975,4087235841634838),(1978,9997661133616145),(1979,11969020535539732),(1980,1570135485110602893136908),(1981,21594976841245),(1982,60911257),(1983,8600685085300936),(1984,2114914514901000),(1989,17279518606498),(1990,7367231530934409),(1993,1740141148847410559623216),(1996,16248049867460),(1997,849633063622406318088),(1998,64598133),(2001,118901),(2002,66965720),(2005,11759150178277958),(2006,5911824443228312072),(2007,8670227180917398),(2010,4439684908055106198),(2011,24603604110),(2012,32799026854),(2013,24202299088921),(2014,19662106279450),(2015,10351428197436934),(2016,32811104459),(2017,48059039),(2018,2092913033848825864),(2019,6836922120737924),(2020,16039743163012),(2021,30256767177),(2023,66968766),(2024,25549431961),(2025,7330602957174327),(2026,785430348292074779144),(2027,20080190573060),(2028,14642206966562318),(2030,11759150178275854),(2031,2282486371669034747034),(2032,3536461789303968276),(2033,130719),(2036,174925),(2037,8353980147661466),(2038,19657938711054),(2040,11757088458445326),(2041,19253279076872),(2043,14252096430734),(2047,2995972839846408),(2048,115408),(2050,1088251226483723187340442),(2052,171807),(2053,1206513730503195102030862),(2057,7047339143139972),(2062,11979535153146436),(2065,4042838305208869000),(2067,11979535153146388),(2070,130743),(2071,56716917),(2076,14538715573272081),(2077,19662107340319),(2078,38401764895),(2081,7984500744212),(2082,2093088960677688345),(2083,14864923570824),(2084,3826100923738925065),(2085,8530729726726818),(2087,7612422760247953),(2088,66974958),(2089,130798),(2090,11635106588817),(2091,13833189533841),(2092,22967089928777),(2093,4087238131464730),(2094,16864778488461),(2097,12112909062693),(2098,4295322396969738382),(2099,7611459477776519),(2102,31998188233),(2103,14868010840712),(2104,16864779538629),(2106,2784864855931409),(2108,2356472129819516875793),(2109,19662099986966),(2110,19670830431773),(2112,2995972832769036),(2113,16313948932740),(2114,2208609394161232725135),(2116,52784809),(2119,12117353762951),(2121,28389479824922),(2122,130753),(2125,47270111824),(2126,38277523985),(2127,16930540708887),(2128,1116548495828880969533580),(2129,14593535063701),(2130,159513),(2131,19253279078937),(2132,9857682921763350),(2136,66945695),(2137,61196988),(2138,25953136304),(2140,2630862100785962719770),(2141,55658133),(2143,28398203977245),(2144,50675857),(2145,4474745380420116),(2146,8176613288129160),(2147,23376050819604),(2150,14321487285439),(2151,3665026206672904),(2152,8213862748890262),(2153,4439755275993715350),(2154,11970669802986004),(2155,16036109568655),(2156,15696548432533),(2159,30255718093),(2160,12944407090330),(2161,19662099986969),(2162,8319623091550370),(2163,31316855437),(2166,23450401652253),(2172,6768202503454263),(2173,65641148),(2174,384448640364048011469727740950),(2175,5173551107811849236),(2176,15143566666931),(2177,31853726345),(2178,5849895157273),(2182,15212555105962),(2183,8600134121500818),(2184,8600134121514648),(2185,24603868814),(2186,4512130080474495138),(2187,1389292250501490705),(2190,15966585308808),(2192,27417975433),(2194,2995182450250107400),(2195,109208),(2196,19598077604369),(2198,1443935713211720200),(2200,7983292773917),(2203,8174203805159465),(2204,33065617046),(2206,1071499419310914807825),(2207,31328406153),(2208,109252),(2209,34284602530),(2210,32931145362),(2211,7049060217328260),(2213,12943195449400),(2214,16315023723157),(2215,64606361),(2216,7258857692533897),(2218,7258857692535430),(2219,20218434833929),(2220,32140284639),(2221,20217226874383),(2222,20218434833935),(2223,14037734197265),(2224,29968112265),(2225,40026002954),(2226,10351223251423271),(2227,2346201817042747686455),(2228,31724757155),(2229,2346201177255962234911),(2235,16036109831814),(2238,16448426692230),(2239,2347050185929707836558),(2240,19662107328025),(2242,16929599869590),(2243,3771846210603000457),(2245,4530145099213014178),(2246,4087236378506265),(2247,34287499452),(2248,3826243522003241536),(2251,32927468164),(2252,34288008375),(2255,5921439236297348),(2256,6019629290723229201),(2258,17005571305122),(2259,32529540757),(2260,14595962014396),(2262,16930540702873),(2263,2051487103507484191878),(2265,32927468173),(2267,4583551739885551135),(2269,4151348840941320354),(2270,16383071298190),(2271,6697629222511246),(2273,30256766665),(2276,15489718126728),(2277,11757019469455886),(2278,4169151857939541654),(2281,54368913),(2283,12944403407500),(2288,15829951401615),(2290,14595961223300),(2291,25550747299),(2292,8951415958417941),(2294,8949346196012572),(2295,28501166741),(2296,42807445),(2302,3027142627265470812689),(2305,16383207119502),(2307,16929599869593),(2309,7050087910122048),(2310,14536653850295825),(2311,4438204754808360086),(2312,33078227145),(2313,15973969121928),(2314,32798490772),(2315,32932195507),(2317,60935896),(2318,7984500744217),(2321,7613663612588680),(2322,8812479994763946),(2324,16937801068745),(2326,48055961),(2327,13216057163830),(2328,8950049103183926),(2330,19662509981198),(2331,2994940296313369),(2332,30252827289),(2333,55935675),(2334,25146774166),(2340,50672273),(2341,23666706056),(2343,29180139664),(2347,33214006434),(2348,24202295128593),(2349,30256738961),(2350,30256763537),(2352,3910831196610054),(2354,61978811),(2355,59060881),(2356,8848075604984994),(2357,4403550420476721314),(2358,34289845410),(2360,95903),(2361,24202299093069),(2363,4404043690498163874),(2366,66971849),(2367,9998206727893516),(2371,3876132708717076),(2372,130773),(2375,105147),(2376,11759150042456590),(2381,16313948932745),(2385,3876132708717081),(2390,2093335253306593809),(2391,8811378325157022),(2393,8248979208898210),(2394,674479280155147645457),(2395,130747),(2398,2291069704031975961),(2399,8213379964543113),(2400,1749582213826227220),(2402,15836140111522),(2403,7984500713489),(2405,4087236379032089),(2408,2995972842205713),(2409,59081361),(2413,33612212924),(2419,16042700419222),(2420,17281662946454),(2423,8530729063515810),(2424,63553731),(2425,114883),(2427,29042241183),(2428,1173118641306393655828)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26657,get4 s26657 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26657 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5c00a2d8a1be0b38bf6794a47252791a68a18eea52d42e738a82fe2b087fe3f387010b7c37653942337218f4208c400b69280090a1e04e7c9426355780b9002c7a6002418381c8ece906400b0028bf62d78c3e058dfc6104400b2d7a1be002815e4f9946251b8d760589432406a51e51241632d7a1be002815e72b945a46093e62fd8c3e10482ce3068e2a0c3a51e51281625198b367cea261058d26e38295821008ac5057c0c6122400b2fd8b5e30f841230d89fa86f9cae0ec80c600281a24e693a62d188b635d81a64dc8e2a05781fe3948dfa382a2620c1415f38a88b62629de60c1819e27390727389f3a49c400b2fd8b5e30f84120ec878630a80c686f82ce30d89fa72b815e058a51e00296e659390065a1400b03480c609892b24ae965a5a481823bd82ea0dc82aa492902a0a18dd2002426322d8b460318d76069924e58c8262594926e382a4d22b142630dc88b60348b462faa2620c59be237e941e2b18e523938d2273141a730384b9058c0c65b29646401871259f8e7626282625b0415f2fd8b5e30f84120ec8786031a1be30d89fa38aa51e35b815e03481a65b99686304837239982de05882e5100df1633b8e490b9c0d208686167e196010b7c0c63d18f4a47d905677e88e25b741a70348b469478e2a0318b5e86f8e5237e8e0a05888e64d38d7689896ed058c19e205830e86f9cae30684ed057cb5e0eca51e38a80c672b967e8938e525b08dfa6fe400b0349e2a057816200282e60699e2261a89c50a1c2de1939e220a18f5d0eccbf62d78c3e1048c3627ea1be72b83b2544950653f932e30488b62d180d213a8402536898a0ba8e1a7f990ae3d68a8242644eb72b94fe0348b462d7a1be54192f63068e2a0c388e6067881613b43b372b878613aa51e1ef846e18683b113ac7862fd8b5e30f841230d89fa86f9cae3068e2a0c38eea54f95224cf95da1c8861a13a90363d2885627187aa06784ef0f98bc22f3876a2b187621c144eb4159dfa238a3d20c844bb0ba8e1a8538f5a3d88b82426448b3ba93fd11bceea4cf44031ef95124bd950653f94e65368c1222d8b4639982ea3868ed244091063c3907a2e043b33ba952295a94e10cccd1260543170ab8bea0c89f362348f59098de9237e8ac5096c7160ba87ae7a9424f22d80d22849fa903bc37603b424b2c48e2673d42478bf8601090cb3a0ab832508cca1a755422b4a480c6473422756880c652b41ff4e080c64ca41e74d080c64c741c356580c652841a34e480c64cc418751b81831c4965904ac36e65183b21eaa13d03dc36e55f40f3553a2d657b40bb029a2ce59640b356887ce5a240a746680a502bc2e20db8bea0ab9dce78f40a787c9561027ca1a90640570ba87ae1929c8e1b7874e2b78aea7f983328e59f5606892c5008ca2a4e54013004802216e80a6004802202785d2015858e08892fe10d933601aa2c202b82fe0609ef902bc2224bf918a8f04057027805688180a700480ae11e809e01580a616180b200885ee3b5961a5118cae34a8b6638a84363948dfe35887dd02bc05602780a6161801200885e602c80ba10da3c28bb8c5631c94463b79619029c01200885d217b858e02b847a3b58056331801210da58a01580b202780125868cc6029944d02bc0560088012174858e3318436179809e8f08c723b780ba8bb80b2027944e586409f008801217b809e13c8ce9027c01200885e617b9f9e02c809e174805602b85161638d26061862e27980f203d99de62e947e6eb40f3008801201589260278472179843603c8c7672540f311c843649e9d4e77d81fe2ea9e9a7b4882d02cc0125318021027c01200885ee33a846a17b85d286b858e08a87e5008c0b2004812a13a85be1e3809e008805635880f104ac12a02c809e01586225c3856e59a412b18980b103cc43624980f277d96f902cc0b20278ce902cc01233f805634d8436089801233f805634d812a027c05602780120918cf232b843634da566098409f02c81e61e3801213c84ee0158cae33c802210d8d261fb862e070809d079c0b200484f213b805632b8cf2008843634d8242959862e09f927a3778c0692740b300484ee21885ea1fc801213b80b221b41c337781872668a7d02cc78e004805632b8cf2008843635881fd008c02202c801216f8256093825904ac43603c40b302c81e682940b30158186004824a0158d6235a80220638186161801233f8d8e08c801233f80563588d6a10d81c2959961a40e944602c8129070ccfe3588d6a10d9a628be92d6009802e19881c108cccfe10d8232771402318a8021098c43633c8d2a2d9827d008c1860088012015824b33a8247249878e029c43633c8d2a2d98d6209f402300885be0044023004818601585d61638cc633f8d3610d85ea008823277180a508cca567fb8b6608c8ba2458418718c8185082d83e60286926244187061820a829424333f843636293c9089cc6295941e70798011082c01206181e717a9db1070ddf675389e9) (ReplayFast.packedGroup 6 0x77f40bb00280c62fea4ba8e187a2087912a0b3885e80089fa2d7878605a828602782b60e8959e02e964d0a1cc1a38a9efa5fe82fe844891a8699cea64b807a260974e5d2867a5d1421f4e5959a5a092e65b3421b0159eaa0a1a24e4bc9eaa2d7878611587a211b821e7e1821911bc40211b84020318652516967e2ce9006898a05e591446f07f9196068445700280c62d7945e2728b3a1e89682401a26281796490a1deaa89380562fea3864bc9eaa80089fa03184560a193124e68d761e8846e07f428711580567aa800a44a8bfa8e1a00227e80c60a194665b78d761e8968a11bce666d0428705a8bfa8e182ce7aaa00227e80c62d7878610083963dc8f7a3df8f6277e908a41a90da1e882860e894625938b3a85343a305a83963df906a3de908a3dc8f622a080c624f9cce25f88823558d763729f5678a88b22b680ca24b8aaa3478d1637e8ea63989f162a8837249a4287100816a0318e2a0c3a1120a194625a183a2580428724f897e35d8dca7d588b22b6a5d20a144570159eaa002912a4bc80c61e1939651787a25a083724019be2592a11257f43e70319e9e4e9425b5b989725b2421f031965251983065b0871203489f1086c0c65198306824960605a87267c0412b031956211b9645027c0c6089830627280ba594405700280562fea4ce4bc9d6a800a4ba27e8a5a099825e027951254c93fe52d952254f82e22d1850a1c883161e7832a55194d23d68e0a0d19efe2fc9002538a3da383845638586e9027c0568008a5a9338bfa92e800a3ba950253f92f6541a0b241c9ce213ba18e89390ad015c78604a933e544861a0159eaa52d809e53887a203b94f9027c12a47b805645a95467aa94b6544933e800848a2d79efa5fe8e2a0bf8d0e37e8dfe1e8809e548931603280d60d78b7a534409f0bf8e2a7be8b5e3068a5284488f6869953e534992e47881aa1c79fa21799751015c12a544933e1869d6a800848a1e193fe104821a538805654f8a52548825a53e8f52027405704a95124ff87861229d6a104821a53887164cf861a80089fa1e894fa1ef885640b903640090163d89dfa015421b4ff933e186a00227e8b5e3068e2a0c3872214285220c88f5a3d99dfa3d8905a3d39036087821a215815a06787aa0f98bc22f39f862cb8eba53488b27c685325488b467d645332d78c1a38a8b2e22c91ee47ca00227e8a528e6a1a623b953e40e9f563588da25f945234ff95da033a112534450b0a89d168f4412b80089fa75a848a2d787863ba932e470812a45a888a42b8a822f987a253987b239983763d5950629494fe14294da1929a3d142defa5fe8e2a0bf8d0e37e8dfe4c580ca035835e2de94c104aceea4cb9d6a800848a4f984121e894e639984ee14294da1ef8e1a0ba9c92403900a3da91027888ed204a94fd142c4ee4f9a0022d78e2a14894fe0348509148c30e38a89fa2d78c1a294812a8449506530893e03387260c88f5a3d887ea270819e22c8b2e20586d1142e24e396915a42b44ef0a89d166f244eb8389cd239343172d1831512ec31a0339309122c00a5408eea54c446f0db9e5d100ca9a0319bc90eec8b644443172f982b22219cfe6de412b29492f502ec36e435409f9689545002cbf6002a4b691c8b6286f82ce02780c602e812a450a28504ac0ba02780c60028b6286f82ce91c812a4a6a28504ac0ba0278e2204a836e10080ba0028b6202780c686f82ce91c9cae4a2a28504ac0ba02780c60028b6286f82ce2fd9e5291c92068a140bb02780c60028b6286f8bf6794a47292d9cae1e1a51e02e81a2079939a4e9914207f836e35d8e661dd93725fe8dfa45aa0b60c140bb947809e031800a2d8a1be91c9cae1e180ba5b996865af929a0dc916a5b7812a3e0964d04ad7fa37ea0b502ec78672b800a91c8bf67948b6286f8c3627e809e94780c60c5836e06a846e04a80ba7ec83ba7968f9641ea5227f8934e35d8b8a75f965904ac36e03197fa38a8dfa382812a82d96ed04ac2fe06a836e35d90429488ae241f88e63e780ca498812911bd6ca4b9967d0c5c00a91c8bf6794809e031a51e72b81c248195aa55f8d7645a82262cd831640695610c5d7fa37ea26108cce2a085c2fe1bf409f0028b6286f8bf630d89fa91ca4b672b831602782324cb94fe54187c238882165398376100ce6a83c42172018e8208594d908cc09e0028b6286f82ce2fda4b608c83b3447a28508cc09e0028b6286f82ce08c91d68a1423302783160028b6286f82ce2fd8c3627e9cae1868e2208c80ca39aa0a63ae9f4a154a2865c2a495085c2ee83c8b8e805409f0c58bf60028b6230d89fa86fa47292d9cae027932e53f95061f095124bd88b6273907e3e79b3a27494e61f482e6536409f0028bf692d846e0028b6286f83b272b800a91c8bf62d8a1be30d89fa0c5a51e18687b20b381aa3ba809e47b952253e904e3d0916a22da46a08595463e5815a2cd907a8d0a52224e8da2237888226c90f23a68d5e75843b33ba953d)) (q (ReplayFast.packedGroup 6 0x21d8792198a46200484721039dfe8619d4642f90b25b28896074a4ed103c62e3118bce1038ea5040dfc604083720fb8eee1e4a13a45741037f18c2a0fb8162040862d103c62e3a6858a35a8d62073a5de438402329080210d6c40e16841032db83ea0bda08e0d681021799b220de8c45179c04221d997d0fbc7f205883ee1e98865102c79200443671619321074ce267da41630d98c2a05881d21088652196840a1798a4218c465b0d98c2a05880c607484222f89312102944a13ba51277fa13a51946530d98c2a05881d241d463303181fe21a93710d9c3662d08c2a05880c60748be218c862e56fa46118cc36630a81620748422763863218b463b844961918cc0c63b98a425dd96910d9c0c60d981d3858a4e207483e22d081622f8863a89495be2f88ee618c464f2909f7518ec33621a8ee64df43df1fc88610cdcee64e341d307481628588ee64c6a47609e8a2e4839481074e1620618ee6515418730a87921e98011058c16206181ce2044187058a5120f7816239a98860cd85e60318a160748a2a21a81868e9964d0cdc1627a580c60f7816239a98860cd863a31094610cdc0c60f7816246191820cd463b0319432512864a1e48e6a2f89bca51982ca2cca0a235c863a516a50e193945d18ed43293e8dfa3fe870e18e9d31193d432512864a35b8ac637ea42e3fe99c61c38dca508863e668463b34994210f7c3de05845e72d080c67879776430884658c416366280c630a85e62d08ee60589e1e5dd90c25a49dfa7a38639058cee628a816118ec0c68539659184ca5618445e766285e518cde76590460f3b996d917fd21651645e70318365158dcc2228455307a90b514cc69e59c45230138ce112ecbb2275448b031a3d9088c2224bf447339b90e911bc78a35e44572d1879d0cfc06e0cf44032c79fbd0f9ce267b343bb34989310ecceea55243a30bfa2710e5cee656a43673b9946d074c1d228d967d0d1cba27e041635b68a3628581625b241d32858a2a5a181d25a0428747a80c64ab424b59580c6537422752d80c656a421b56980c652c416307496e504ade124fb40ef82b841d02ec472143400b1e98009015cd1227f400b02e805600287862fea00205892f2933a4ba296a51276c87aa031912a03ba05a0699e4604a9465069c0c65008226567897207040ef031945e56680ee272416302e8c1a2fe805639a878600281627aa87a2957a0a203181a6362a2864a6920683a9141069c0c64a5822a8a141630589d69061d12a031945e59289ca5a08b3a8539cee79d412b0db80c610080ee0e794328498f7103bd1da96540bb015a12a03b805639a800a2fea4b692ea0a28008d7229680ba54084ee53f9506943a51242b40bb03ba00229689fa0158e6a8288d722fea4ba92d800a944812a4fb93ea4fd93f2221a0b22cd8be602e412b00280ee2fea4b692e92f20158e6a8288d728008a5a944818676c87aa069821a04a953653c951a419a30104ae20a04a421b53ba20a27241a795b8055061d4a64f581c252aa54608940bb02e90723559ce280e8ea504ac31653a40ef1e9805639a8c1a2fe87a27f1a55e0ec805639a87a21e19fc63068bfa957812a03b91c28a140ef3068bfa39aa55e8a191a646e861a03b412b01587a27f18e6a3068bfa957a05a46ca28502ec8862f983b9015c7a601540a74238b8e25d409f12e930a03593e9015c00a1e180560318bfa800809e5b68bee02995aa02e8a6a92d8a5a5b2946e5b98b4625c96ee74583460a8818628e40bb01580c602780a656a836e4ad800a5b69d6a2fe87864e9841205aa0ea45a96e65bba38684096c9029c00a01580c602796da80089fa1e19eaa4bc946e4e984ee0f98f723de8f7e3d8905677e906a02996ca034865223896ed029c0c64e9816a2fba00227e8bfa2d7a3865b9893e733897e2208dca3659e2a7d580ca45588b2911409f8009d6a2fe8056031800a306878608680ba027a4b60998a5a04a81a68a08e0a7458346022a1067bf8af27e48ea6383824a39d88260298749069cbee03187861e881a6519822602c9e45069cbee0318402069836e797945a95e967d069d59e48581c104acc1280089fa031959a51796ba5b3836e0aa82e22d188b635d81a6592834644a89ca791839e2a08eca2bd409f02e821a75a800a104809e45a8e0a453409f015821a02e82861e1809e0798306068836e7ab409f015821a02e828675a841280089fa031800a1e1809e38a9efa5fe82fe1e88d0e37e812a08996c25a280b20db8e667ba8f723de9d0a40590560ed836670c8646035a30a581412b05a80c60ad83961948f72565967e742836e1f391fe898409f02782b605a80c60e5865204a8f7285f95950a1dd6a10480c6002878608a959a5ae916a0db89ca457a0b63dc8dfa74297fa83e9649087d8de83e40bb0868bfa01580c6002878692e885e8e180ba45a9142481929a83a822902ecbfa8e1a4ba30480c6002912a1e8821e02e81e60c181fe4e6836e2a082b6399a172) (ReplayFast.packedGroup 6 0xec12a17982ce21d801e010803a00b91c619084221048afe2d7a39297b82c647791ca46d80d228f87160ba98120cb8a4a474464317982ce21d801e010803a00b86422bf8b5e30ea3920b191de4749fc2472464304a91c63bc8285179c5e675aa5e5179c6e604a841e1a886e200282ce8008a521c188768a082ce3079ec20078c82010866a1798642031874e0db9209190c64238c474f031914a4a592a62b5928d1c1cc620b3a002294801e31c802e188812634a85e658446e30b3887621f89a91a8cb6e0b3801e00e819a04a86e21a886e732083f297846e3007803a2db819a0b38c3a97946a386f841d190d1c6186912518dce6a96d46270baa1510e8c7fe38f9e2d03bc2fe03b9d990cace3a0e841870ca80c606145535b580c654b450b0319525102cc023849bc22268cd50fdcd963689c650fbdb6212498e10ddc7925a3432b530878a52f41871e495ed058d2c23748db23729c7104cc16265a412b18d813286083f60ca818604a87a60dd813292487a604a818618d88120ca8132924a24e0fb4377102958d0cac18604a87a604c864218d8012924a18221883f653d93fa1ea94b20dda3023e39ce21e38b3a0ac8f9a1a98aae48a888254b8192074cd6e05ea1f5061e5a604c412b04a8186154a24d04acee630a87a6154878e004813219088621eaa1820fd812a799a16a1f6850a1b894f904ac5521e387a607482ca04c864221887aa86083f60ca812a0ac8c2a1e9801204c864221887aa86083f61a886e252d9e3218994a62d98a1e52846a30ac81321e9864253e9e321898b661a846e30ac837677b86a682246a353b8a1e53a46277b287ee37e8e32376a43904acc2a4f5850a4f793e278c82ee0dd812a497432b154878e04ca1820fd8c2a48387e254c87da14294e228a82e21c48329154e49204c453338a82fe3f39c8a5fe44537389d4693f895e21343df2888d1276041bf06f82ce29589e504cc62604c87a60f7441715493524b493b50f8cd1a90943378a585321a8867666141330cd8b5e2d387a607482ca09ea12a18983e218d88621fb87aa04c8bea11c8b5e0ad8e3236c8452561841600b803a010801e1b892be1fc91fa86192011b8d17e4688f8245e445367b99ca19d99d904cc7a618986360f8a12a0cd8b4e074827a2d787ee11c81d20b28e3211487e6105917247c91aa46d91be2ce8131105cbfa1b98e0610544531c18dfa39386e21b9a16600784511c1c7064f6949a52e9c8253447071d987621d39c821da46e72d78bfa3939e9a3ab99ce8598845105c8a221088050cdc7a6189886e218833638288ae2158d6e21043371e9a12a18d86e60cd83e2189886e10588621ea801209e818637b84721e482b64a0963e563882e0bb8dfa381a22e43d96a22cd88a21f596991b9c7a6189886e105886218d83e284a87da1b98e0a21584321b846e718983e218d87a621887aa37b86e61fd82791b9c47297894f653791e65528e66386864a0bba07a3e48f9e402910e1b98ed21c38db23688d961c19b8e6e48d6282547f737b8472978882e3818dfa21a8b6e00487f61c187e622888422909f167258806323a0862e8853635486a21a28d7e29d9be9228cc0635ba2d220147f737b882e37e8a4282182a21858e310cdc0121fd87920cd486b1fd8ee64cf47db1f694b5219d88e1a198391fcd5921fc9579217cc028dd485722b8d6e7a687fa39384162db9ed21948b2200782ce179a19a95f835d211cbbe2eda1a27c5484300d801a0668b7520bc65285d99cd206c2f28a248134fe840a51448077c5a2291fdd33a10293891fac1aa1fa47f31e497611fbc66690b97f51b8c6e21a047e7346a4350d2c87a21d892103ec0fa0d247db3b994b11f5ce262d9a4211f0cbbe7c58cfa55447af3589c9677da4511e7ce66386906d074ca8a2d48c02382a28274599a62b281d11e3c7a609e92562a28b523008e0a8a09d1666981d33ab88ae887a3e20229c962ed8d6e841828a07447773f18f651dac6164c94767185930d1d8c6164c7474f185933d1c8cee628a9531142d3fa3b993fd0cae1362ce90c277e832a3b985091c1d4d23b994cd1c0c98e59846eb8888f0a88746df3c09d1a196835d1b4da0a19f9a0d197c792960465b0099b31061c63606146537b4a4ae22b4187061827a30a82b628b865a0f88dee1e980121e486522db9ed23938e2622b86828598d6e358843249d827d196c27a0ad81861948c2a005818607a82ca10587a690a465337ea58d18ccf025fe418718d8185103cbc27d7418784a81860cda4920058ee656494560fbc27a4af87aa1e99e25058c6ae65640170588f5200541630059e9600581623b983ee03196ee2908e760ada08637e87a26958a2e5b6401700583ee3b980c67f19691058c1623b983ee031840e7a59a5e4e9440f0588ee600583ee03193827679691040c0d623a40177f180c604083ee0054103103a512040440f05881022d58a8a30a83ee1cc82f63098be20318c027458e0a8a082a20ae97fa))) (q (q (ReplayFast.packedGroup 6 0x42876635b8722236c0c6183478f2908a364d147670428277002812a35b8551042c78e361811627e858a15d802a002812a28a8a32288862e18d8e1e07588762a4827609c96c6044810a2539d7a1d984191e3c11635b800a04a850a1548a0621d96e1142ca2a285850a1e348d31e7950d226c89a5b88a1a4e8489b2908a164e6482b20a8a06226478f28a8a165b344a700283361e7800a129889a28395b5129ca3628595ad045cd8a00a8d6a11d878e17c89fa1628576002812a35b84a60488272044811522dc0c6187489b00295ce1e796e120ac00a57096d61e7cef220a800a1e7824a816889922cc00a4ce46ff90786fd1e7cef222c870a031800a1e1954a1e787a253d48b33bc8e22031802a002a51255087a253da20a1b89ed24fe48a303193fd226ceea031800a552487f5a380c653d487b0058ef2574487703183b10ddc0c60058376004486f31a89461b9486b1e99581218ce2a11c86fe11e85e518cc63277643bb0468d2643383ba3938a46397485f0028041215defa5fe87d632c884737f87ed210ce6e3a38805204c7a639447af5d08b4a0029d16382a282669881222b808a26387ae841482f0c3a399204c00a6a68e12612480f24e8bc67bc45332db82fe766a09e14c480735a87ad14cde6a14c422b2f48d3e254413308a81310e8ce922f4401f00783a11fdc01e21147f3007885d1fbc01e20147af00787ad1f0c01e1f047e30079e89194c01e19447df00789e91f6c01e59947cf007903909fc01e09f47cb0079551195c01e1954543007854111dc01e11d41df00781dd1f1c01e438422f007822d1edc01e87247a70079df5100c01e100478f0078edd0dac01e0da476b007a30d1d9c01e7e34763007a4d51d3c01e40c453b00785391d1c01e8d241c700781c51c6c01e4454717007a3151c1c01e82546e7007a0090e2c01e0e246e3007a4d91b6c01e7c546d30079d4d1a8c01e792466b00790e5193c01e3a246430079c9d18dc01e72545e70078c8d011c01e01143632be8b160d8447f56680c6529434b2358d290cdc71a5b18a0e5b843332f7835e0bc82fe8a2413304c83321aa9a1d0ccda661b09a0d0cac32a3b086d10cad96665a867a656413304c99810b6c2da530870e53642db1c7870a52e42c790599de4e842ab64b922108ad8d67b482c9087c8da3ed420b5e497962f441234f181222858a1a4f041234f193be290971900dc00a772402b04a803600a81220829205048c03604a91c200d812a0aa924e0bb821e49a822a00a8792048a5820ad92a1087c03604a82aa493802a10c843e470801648182ee04892a22cc82b608792b676c87aa960936643d421f47082b6005920697ca51e4a441230b1812a00d91c200a801648182aa493843210f8e0a944812208792b50b1c12a00d91c200a801648182aa4938c2a00f801a10d843e0b084ee106833265986da65742ab04a803600a8c2a10c803e006843e91691822d091c20b084ee0058be2481841a6939966656878619e8a3908ac7aa1f39db24ad420b00591c1048cace0a88a861e1868100dcef200ac12a0a5801a00f80360b0800a10c843e00a80c66f6916d00dc02a031800a048832a46c8bfa00a870a048843200f801a10f86360b4a29500ac12204a92aa0028036470820a00a92062fe822a49a82aa0ca924d0aac7920db87c67de8f8e751863645792a108ac00a203a3cd082c12a002843200f801a10f82c2693802a104403704a92aa00d812a4aa800a10e843e933833208287aa1dc9269082c12a470879210e803e006843e46082c21d18331048c12a0cb82c60b68037481802b04a803e0069d6a0fc82c2470800a10c801a10f802a0fe83f245091820aa803672b928a04880d208297fe1a1980100dc432006803610f822a066816a63d98fa1a198fd0b6c2c6002843210f868204a832e0b6833291782ee47082c637e8e0a75a92a210182b643d91422cda22e4a29cae4a4433304a91c200f801a0b091824af9d164a8432f3ba832704a83250b6c12a0b683274ad80c647b42db007843a10f82c600287aa1dc812a3218c7e00f801a00d8c660b6926a1f2847e49342db10e843e00287aa1dc80c61ed91b90b3c33659d42c704a82950afcba62694153007843a05442873c0a34e37c8eb5010c01e22b89262fe8b5e935403b2fea385007e5e6459812a179801e46180c645c402f0ac82bd007cc7a3208c8a31c8c621f7812a00b801e0aa91c61799d6a10491924a7402f44980c6452401f04a85e60b38876007804231c8c6200b803a04782da47191ae1ca80ce0c89dfa43082862bfa3920b191ca34a83310a1c2862f6864d0b6c02e00785e600e811e04a8c7a3208c8a31c8c620319236033832d00ec12a17982ce307801e2a3887a00b803a03281222d98d260d289fa29482862f68b4230b90c277e83260b682ea2cb8e2a46d80c6494403b04a8c7a3208c8a31c8c6200e80c666e832f1f7812a17982ce21d801e0108afe8e482c64a3980e28fa3222929811) (ReplayFast.packedGroup 6 0x8639fd225e430b316886d040ca3e04043032ce86250a6cd66102427715f8365091c02a45a422f10f8dea179422b13f88c9085e3ce150420b1c2846d076ca0e11541c71b68eb106ecb967bb414f125985d027c1ea04880c6027412345d9259046c90e19689e1045c44a168410f0e2878103ed3a2005932d01ed8ce8b140330db80c61e1a0fa3e39d46796915e7bd80320a8812a1e89d165a24033002878604a8a861e8887d003cb6e003800a04a82fe00c87a237f8e0a3a48e0601e841e18a812a002800e2db82fe00c87a237f8e0a3a48e0601e841e7be8e2a00880fa64b86320d780ee0cca27e33b814d03ec2fe38a802208586fa17385ea16582526f39c0e6e99ac619e9b9501ec2fe38a802200a9d9a8d38b7e08586fa173886217a85b6912859614c9c7500cc982521835d003c10e003807a00c9efa8a29c7e75b407b04a800e043802238282ca18880f900cc00e043802204a80321598cce01e8b06418802a1e88e0a3a7a146100a29d01ece8601e40fb0769bca65d997a370996101ece0a0769bca65d8dd26584033043803238281b900cc10e0ca800e00a800a04a8b6e03e811a61981166868a7e29e8032307894201e87e2265828e0e8411b6f1811a0bc8f6e8624033043832a00287526b0400f1888e46043802204a8032048820a008802a0b29bd6003875e0a48abe0c28045048ce42391812271f86320bfa0de13c86fd048ce4676a9d5a2064033043812a08a80320d4a0aa298812100cc10e08a8d261d480328a0824500cc22a0718d1a3908e46348810e00a812a1e88e0a3a78e9209fa14608ba40e00c42471128a620b4828a442422b349822a0b287528a0422f3088d4a828422b04a810e008820b74581da6f281df65e8dca65841db00280c61e78ef252c41c7390810e2e78a8a2eb8bba2ef87a279e81c60b297865e0867e5d641c72eb8b0e2c59daa0cf910906ec2ca0ca410f04a800a107841a2db810e20f87a20bf8e2a18ca309053c00a10682fe1078b2e2e68bb230784a60538252850414f5e98dca5f2410f04a800a107863e106810e00a83e21e886e23828e9e3a486d2209826214d81ba053a146618414f04a800a107863e106810e2db80222ca82f239681c60e3859605388f106ec02218f820a07785360438b6e06e8d4a0bc81da0718595082d7c2372979d06ec1de352874a0ff85fa39081b9077d7c637297a1076c74a13985f9071c63e00a857e84781c5073cb563c59d3668d4157309882d04cc4b26224123002841e0ca411700282c61e7878e086410b46381561319ab5008cd6e008410717ca10900cc2622099a51008c02a0088e9a041810a160800a04a803238a97fa1068131041cd6a0df822d00ccd6235a87a23a6855e160857600a812a098882611c87a618d810600c81163928b522db82c9045cce633c85f9041c1066c6869a6b441071b08692705403367099921a599fd008c10a008858215d802a04a87a264b8106048a42e1989dda19980320a68df23a88116098882607399ae5de99f636c9fd612e99f9073da861b09a15048c106160802a3a6874604c410704281220414157134918d048c00a04a8e9a5fe8419041c7a264b810a157857600a800a04a86627768666041802600c829a3178c6e31d8df23a8841e10681162098da62db84821f385f617ea2b20554117308822e3628229042cd6a00a8476042812a21e410b3098022157858215d802a002812a3a687a235a8d6211d811607381e20768a76254810a0f183d20de83ce04881de19b8c6e36385fa11a8e7e6af9bd21ab9b9d077c74635a98961f74123002887e09286627e9411735a802a11d800a04a87a221f8d623a58e9a008858a15d81228898302092866219281d60bd87c60f581162f08a7e29d8b6a1e99f5d075c00a09281de21f412335a802a11d800a04a87a221f812210881d609281df07780c651a90065bc41df00283b254341d735a802a11d800a3588e9a157857604a881620ca37e091860217d8bca33f9de234a8e4d048cd6a00a847635887a23a58e9a309858a002812a0bd87c60758a7e29d8b6a22e812209287461039f6d048c00a21f802a21a8121075ce96162802a3a687c635a847604a87a2002887e00885760758ace0779dda092864a04541d700a8e9a35a8476002812a1e8887e04897fa09241230028876002950e5ba8f825bc411765299166e281f218b410b3a88e963a69fd664b8bd208297ae1a597cd008c1d609d8022045800a35b8121008c11604289fa002802272d81e29018415008c1d6008879e045810a1e3a0da2909349075ca2a00880c60458a3222c402304a800a042811607280220b141cb28a9265008c1ca226a0da00841cb5b5a0da22641170458276045810a002812a25581d6031879e2818a2207281ce54ea37a54741cb27e800a20a81ca56d41d7045800a04a81d628896c5075c11604289fa002812a28181ca5b8411704289fa00a812a35b822e28a8a3614288da075890e545410b04a8116)) (q (ReplayFast.packedGroup 6 0x4c040570c68f5e00a82e209080ca42f9fda067a1c60eb8042106805627e9e1e8db86564c040572d9826e056836e2ce82ae93f90de3de88824229d8649c8b227ce40430ec80c62fe83fe015a4b60e880420ad80c65bb80c65b09eaa568802a2d780d238180923e58f4e029968a94789ca1b181da58140a73e39d460db80c61e4919e7ba89365b740932fe80d237f800a00a8e061fb8c6a0319eaa568a4b62d7a0fa59482fe0b981da1b78861010c0c62fe805692d83a27aa83fe80089fa0ec8b5e0028c1a02480a601095a25bb89ca86f96de06a8d767ee907e3e7a51e02c89d1010deaa0318bea2cd804239d803637e8aaa4209d0a94796da566a0fa0b99649010cb362fa802a002816a3de908a0108aa905acbea7aa80c605a9dfe55f416b2cd8bea00aa00227e8bfa2d7800a0db839a0e7815a0348dfa37f8e062aa87ee420908e742905a05a87e6061416b34480d60409c32220a0f60749219034c02a21740a7306800a2d783b22fea0020ff80567aa80c692d83a202489fa5b296c25ae81c22faa1be5af81823dc9dfe947967d024c9fa03180925b296c2070836e1bd8f72742a0fa59197fa0b98dfa212a27a1ea8ae288b409305a8bee00a80c602495a25bb836e1bd8f723df9d0a3d3906a83e86c6203965258182fe5fe8e2a7bea47a90387e637f8e061c186da0aa409305a8bee431a18e22180a5015c3fe2fe83b2031840202483a2015816a034827a51690c60ca8372355a4ca51240d30249d6a104800a093805603180920e883b210082ca00a83fe00280d25b0967e2cea262010cdfa01040d305a895603180d203c968a1e48b59015dd6a024841203183a201583b210082ca0ff8b5e002817a51996ee27296c20348b4686fa51e5b7968a6e88d7640188e60cc965105edd6a104800a031817a5b296ba516a51e2ce967e40181a65919f86027417b00a8b5e00280c62cd817a51b945e86f946235da51e5128792406a26267b943237e8e2a00d87da392417b2cd9d6a1048b5e00280c6034817a86f81a65a0824f39d8809069cbea0dc87928989f361ab998d05ee0022cd800a0318a7235ba51e22b8dfa898934e5a18d6e002802a87d8e721ed8e2622b8e060349d6a1048b5e0938882074818a065817a1f09f8659b981903cc16a2898dca0ca40930ec8056002a00275a82520ff8a5a2d78a0a0fe81a644a80c602494665bb922e8eb9689024c3b22d78a0a0ffa0022969d6a0fe81a600280560948266163840209d80c602485fe51840930ec8b5e28283fe8008a5a75a83fa069800a0158252099858e0b2840209da3520978092168802a031825a4af8b3a35a836e305800a03187d23b184523d79ebe1c981da0b380f214e95e109dd12a03196da517922e14b9681015c3b20ff9d1e11084020b29d6a800800a03180560e8829e09d9d5e02797d205a81d25ae945e57f921e0b587263448776136440303184ed0a7c02a100417b00a8bfa2d7800a87d8d6e9478bbe39c86da05ea2021e9818a0a787ca23387e1015c02a015840311381db2fe8b5e00287e62118041015e0022968b5e2829d6a0fe81a600a8bfa00280c60108dfa37f8e0601587ee0b88e263968d0e076960651e95fd076c0c607687267b741db5b781da5b043ff2fe800a1008d1e345802a21183fd100c7d62fe8b5e002802a3968e4e3878e061fb43ff2d7800a00d884222b43b300a87ad0c1d8c236598c50badcae7cc8a4a5d0a0b9053c14e0ec41ff0e88e6a4dc827e76c93a21eaa5120c18b324cb81fe0ad93420db82ee44f83b643d878687f8dfa695939507fc3a209f80f9068c95a213412337e82ea75d40db37e9229027c09e04881fe06880c603693090f8ce2a52443d712b9a950f4c3d26cb849261e43d31318496613414f0539b5e12498c9053c4c605343b30ec9b0d0f3c5ae16743b36a984ae61043a300e93a50acc2b20b5438f00e93a6031933d0e2c4aa135982d0b3c2ce8a543230c8838a5da86b65e2438b1a286865d7427f0df8e6a00a8b5e3888e5a395a0a238d8d3609f41a7069847d0dfc00a4ba405709e9422517945a01594610c8d7aa5e386925dc41ff07f803a84a931907fd312031930d079c0aa011403b04a803a3af862d00ec12a3ba91421eb83060c893124cb81fe37e803a4dc81e64e48b3689882e64e041e72fe800a215403b07f8dfa04a8bfa3ba83224c49e52079932e45087ae0c1a00227e82ee83e87d23e590f641e8ada2cd81a200e9cae4e6904a4e541ff04a8eea0c893124cb91421eb830600d97fa39d93723e081fd0c8c12a3ba91421eb83062d7800a0c68b3a0df932e0b2832207f9006898937237e8e2a0c3803622b8e4a39587f50c8cb5e4cb82b22fe800a39d838200d8eb237e8e0649c90963ff8eaa0c0937277988021de8d3a1df864608b85ae1f9831a4d687260c886ca04884b65d981550dfc31a04a9901076c726076436704a9146031912109ec27a51980c64fd435f13598350d4dc2a12a9b510ccc19e7db432b) (ReplayFast.packedGroup 6 0x86804601080c6005801e38296ea37e803251a92724258f862fa87a279d968d00cc01601080c60078e0a5ba8e0637f96f2304800e08682962db82f600c9efa1fd80563a787a25a3837239988161e18bea2a08c267e89e7a2a9915d015c3766148eb2200a5ce08540330038042005821a031801e5bc8032011c24e0dd403309282f60318e0a5ba82b62fa8a8237f8dfa30482961e8968e19983723999ef6192901a407902235c8db23688d9635d908a4289b9270697b25b88ab224e857218a8e4275e88826b08055007c042005829603196f2003821a00c801e5fe824a01188ae1e8968e192901a35c8db23658d765b88346015c1e283289ee27d83ea0f0876a18a88c21d69b91011c2960088651007c0420318016003821a0078022011824e5a3404700887320dd401f01080c6005800e086829600c80465ba805651a8b3a0ab80922fb801e5bc8c1222b87a20b2968e0dc8e6602980ae4c184ea68040a72a0896e25881b9011ca8a2d4a2823009d163d4804602288a602980220758ea605586d9029c8ae2108ead015c0c6005804251a8032024801e0a596f2003821a2a682ae0158b6602980ae3588d6a20440af2d98c2622b87a20b281d65df9a0638a830e8698e49029c2ae2a08bee30480c635588ae1e187a25a3837239983a63dc8f7a427908a06840570318016010946a0ab8a9a00c8092003821a5b193060ca83de03c8dca36e961a03e863e0b299b673499b100cc15a01080c600596f2003821a9478ac62f3803220c81d500ccac639b8bc6031a51e5a380220a58b6e5fe82f60928666406864a36c8da23659c1a6e487f615c8cb643c401f0318042005801e00c83368e982c500cc296029401f0038042005821a031809228881ca28196c65b89de22e88bc61fe80223a9401700380c60058395003c0c6003801e2f88eee3b98b52382a2823009d164ad82a200c946e2d0805630b8a3628a96ca2248091015d0be7518a861e19a9a1d84033003801e3bb9d160a88c023828ee60eb80c61e5a4620bb8e7a098865e5a4401f003804203196f25ba8e0a300801e5b88d7600c8796092901a39e968d00cc0c6010800e89396e9007c042031800e5baa282745808a3008e0a2d48a8a0a58c1e007803201188a6250a21e2bc828a0c286e62318869011cc028a08b523839a9a7418e2a39d81d500cc0c6010801e51a800e5ba8c023828b520a5889202480321eaa36e39d87a21ba40332fb9d160a88e0a2d490ee1e188ae6698805007cc1e01080c600396ea8a09d1602282a20a587960ae930209282ee007889222588ba024a22e0e8894e06f80460be8d7e21a401f01080c600396ea1e5824a38296f20078032056401f300a28238281ce32d8e4d003c042031805602b809202c96f251a817a37e8e060ad801e5b880ee5b1a18e4209d0a003a0fa092400f03183ae00380121e482e65a340ef30782b62a683ae22e81120bf8e2a03b9d7a86c833e0d88612107411303196f22fa930209282ee83ea22e3e383a273881122ac8882184401f02c8042031817a0ad8dfa015946a5bc80ae02483ae4858d7628196c60078182092401f0108e060a582fe031800e00488561e48baa007968d060c2ee1f4a0fa43d8f962b690fd05ec0c6015804202c946a5bc80ae02497fa092817a2b681825b88d762819f5641f8f9e83e4183031805601080b251a817a2cd96c602b80925fe824a0bb93022fa96f20ada22e0e88112386836e0eea0fa184961a3e38f92220870e7519ce2402a1fa2ac417b031804202c96f2015946a5fe824a876804202b809202c80c6015946a5bc97fa0928e1a0bb93022fa82b62aaa18e7bba22e5b188820e8811218496e235d901a5a387a200486a61a39e0283e40b302b8092015836e0318a2a2cc8ee684d946e42e90be7429ce202c97fa918a07a7de96921ea885902ccdfa0ada1a902bc0c602b8dfa02c8b323b9a262947969102cc04202b80560eb80c65bc946a02c965605ac02a2db9efa38182fe1fd800e87d40b385f82b637e8bea0db8f724208ab22209eba074878602c40af0108056031815a1e180ae5bc946a5fe824a02cc36e4ec40af0ad878630180562fa80c62a18b323b98f7a751946e42290be2db9eee30b88822908a1628d83a25b98bd65b240572a6836e0eb8042031831a0ab841a015809202c815a1e1a31a02ba46e0b287121c986ae1ea961a6568e4e1399f729189301056cd6e22b40b30eb831a10682e20ab8bea0db80c637e92727659f8a42090960e880ca7428f867f6a1c693f819e056826e27ea086947a36d029c7d62d98e4e3948d1e3878369024c042031860e15440572ce82ae0db80563e38f927519ce277e908649c86a67af40570ab836e30580c687187aa0159d467388452421a18e49c8e621cf8ec61e18dfa5a492b65b28eae22b8b6679c97f620140572558b3a0ab831a2fa8a9a01080c642f805613aa4e60eb841a4c182ca65c40570b88f5e09090be871804203180560e8a4b2033863a)))) (q (q (q (ReplayFast.packedGroup 6 0x6dd97e23f68f3e04d80e60eb81b626e80fe0fc8da203a9c5503fc00a04a807210c80561088a7629e834208a80fe19a9c5616d8351039c04e060805604a841e1048b620d0800a01484325ee97be0f98dc604240e30028182015806e013812a019995601485466dd97e23f68f3e15a992204d843235c97ba5ef80e206b83ae10784122d883425ab9c5632ea1a204240e30028066655805201b8486015804e04a85466dd81825f88fda3cc856a648813601c8d725ee97be0258002028811e05b9b520d0834e03185b68d7a3320e8404f002806e014804e1519b75013c00a014806e019995615a812a630992201381ee026805604f97e29308fd63f689ba26f8f1e3cc8f3e713817606b89560eb8a7223580e20c6815901bc00a6ed805201b98c270a84ce2989c5501bc00a0739bb5019c00a0148066630806e0399bb60558599039c00a01998c216e81d501bc00a01b856a6ed406f00281cd019c00a0148486019856a6ed80e601b9c55039c00a039406f8738051019c052019806e16e800a6488052019806e12180561519b7604e9c4e01ca33e02a812623597ba5efa2c63f590460d49c562449c46018896621c8ca269e9c620d0941101bc00a6488056121807202a81266ed859a1749b521289c562449c4626d81c9019c00a0158486014807202a81262469c5601980e66ed406716e800a014848601580aa01c8126246835271540530029b02019806e01481c263080aa07683ce16841db00284864ea896a71541c300284b612481c1014c00a01b80666c080526ed859216881da6d48cde1769c3a49f9c461118fa23bf9bf670a41db002805201985d2164412f0028cde04b40530029b0207698c201b806616e85ae6d4859e8ab8fba3e98051076c00a01980aa01b81da71585024ea83cd076c00a35c96ad070dbb604bc5ba6d4406f002806604b98c270a800a02a9b0248486aa00a99ea01b829205481be167412f00280666c0812e6ed85ba6d49c2a33781c232a8ca67119c6248486aa3ef99e9070c00a11986d655a414b052935904bc00a04b4067019817300280f9014c00a01484467159092711412f36d9c4d019c00a04b99566c0805605c98c201a854a6dd97e23f58faa14f8dae71381c26d494068a39c562429c2a3259c46130806671e41c300296a68ae4173002812e6559b02002854a6dd813e5f88fd63f68faa3cf805271581721119c464249c4e26f940d05cc00a079412f00299566c09922168859e05c812e630812a002809a07b813601585a66d484928ae8fc23c88f3e4a181ae0c683ae056c41269e412f00285a2070859e015891a140812e196815a14b90fa19c921270a41c335c800a26741b3235875105cc00a35c81722dc411b046936105cc00a07698c201599566489c4e07d836626f843a01781361098d7214085a66d480a206c8f3a3cd90463c18f2a0709c4626d89664ef888e05c811a0a9806e67a41c3070a27d076c00a6559c4e64881f604d800a71381e6002995607685a66d441e712f9c29078c0a24b341db02892e1015c62a01541d73429b51015c00a0159c5e03ecdb26ed40e71339c29015c00a8b480566d48cfe03980fa32e810b002818e00440fb0029c560159b5206085d6166825203e9c4d039c00a01591366d44057002805669e40df1b59c29015c00a0768252648825e630804e6ed849e075995604d859a168810a02881ea07980e603788d60c696d20159c2a0c799ea078861e3f7842a0a082c1078c00a07841e73c68f223ca8fee22d8521077ccb208b41db00281dd042c00a69e800a715810a6309bb609781d9078c83a1779c39042c00a6ed81d66558c523f08f3e3c884a202881ea0329a7a078992209c85a204d903e087928606b88d6711831a0eb9d2a2998109078c00a09481db3759c4d075c00a075800a07681df55b9bb5076c00a08d41d708e9a79073c4ca70a41cb002812a71389660029c2a126885257f41c3002974200441830029a79055c00a1279435042c00a04a89d903dc01639aa0a23818dfe00a8ad103cc00a00440a700287b5008c8ae002c00a069812a76c882276c87aa0558022002841a0429d160298ef2055818213b81dd029c00a1e180f608680a691b800a03c96e9060c12a002970a005410b055818103bc0ee07040b304280b1071c62214541c389b81c28929839070c4c644e41830608b920b241bf01a814207941bb175881d069c12a00541a300283e285981d9067c7e61b4418f0028bfa07141830558e85056cc5e31b8d29055c12a056802a1b8815505ed51253687d2527415b2db9eca04a81570028015045ccb21c5411336f80fb3759bb503dc00a234821903cc79e57540a700280a503be26e130838902cd8aa831983902bc0ae0dc80f502bc2de52740a751a879e50540930188c9e25b9d25015c18e04540333658da26c740173b680163b9800e544401f0098a960a2a35d005d50e003c016010801e003821a00c80223a3880a0dd40472db87e500cc016010800e) (ReplayFast.packedGroup 6 0x1ee803b00e822681681fe00ec0c6038803a09f933d08adf9606141db54f80c6076412b04aa04502bc12a02b417b04a8179003c12a00341ff04a81fd089c12a0e8422304a82d9087c12a089421b04a84ed085c12a4bd421304a87bd083c12a1ec420704a841d080c12a47041fb04a842107dc12a10441ef04a9659079c12a5b641e304a9505076c12a5b941d704a946d074c12a53941cf04a94d9072c12a54041c304a93e506fc12a54441b704a949d06bc12a5a441a7207850e010419b44c8041065c62201041870658186031818254841973ba818704a94fe003818309f80e105dcd1228fa3f9010c0e204a81760608ebe010418304a8176031827e583417704a94c209f8eea53440f710c843a00540e304a81a6944817603d802235a802a11d812a0b2841a0384177069812a38880f67b441731b6806905ac2ca02a415b0568169002c00a252416b00296b1056c00a5ab41570028321052c00a57e4143002a3c904bc00a074410f002810d049c00a87d411f0029669046c00a2dd4117002a201044c00a1fc410b00287ed03fc00a1c040fb0028b3d03cc00a87040e70028599038c00a90a40df002874d02dc00a16840ab00282cd028c00a6b6409f0029a99026c00a8864097002a16501fc00a16340730029bfd01bc00a193406b0028ead019c00a3ac40570028591014c00a709403f0028771009c00a626401f00286da1909e85005c00a007a51e0058d6e16781960628192164812a30195de3ac9ba222b8bbe2ed8e7239b805670d9cae0baa0ba00382be2d78e0600a85e61e9862202d80261ef871a212847a1fd8b2e02783120c1818620d92f642a4027002802a00f8026678403f6c48d9636e9b160459b0d009c6b61a799d5007c00a9478d6e04a8c0657788ae015801e794816a209401f0028d6e015859e22b812a3018eb239b8e722ed8bbe0649d6a2d78e06104802a0f283e617940170028d6e167819600780260b49012005952a0e0a1c21e59c7d005c00a0098d6e167819600782d200a901230182862d5829a1a08e020058e6a2b4882291286a23b840170028d6e167801e04a8016065901209182d1009c00a04a80265778015009c00a0078d6e16781960b092ee002801e35b859e064812a10482460ea401f0028d6e167805600782ea22b401f002828e04a8d6e0a485921678192019801e009805210440272059f6e16e86f1007c00a35b859218880560198c0604a859e064828e0a4a1c20df803e2a58c1a0c2801e0fc87ae0b2401f306828a0a38a9600984128aa88262d8801e1818d8e0c49471019dd6a015c00a57781a5014dfa216d8231004c0f2004805604a827e0e3404f0179fad004c00a004800a01980526eda2d20139c5e015806a63081fa0819956648927e17b9b5201c895601b8c923398cba063406f00280526ed806a63081fa655804e01b9c5d01cc00a050819a01f806f178859101ac00a01980526ed804e717805601b806a01c8a4a0d6940a5594073002806e01a8066014a2d20139c5e015807265580aa06fa2428aa837a29785f20f6a02501cc00a01b80660149bb60139c5e01c899271186163749c5650294066c085926d484461778fa270e8efe1169c2901cc00a01980526ed805629c891a559406f00280526ed804e717992216681f21789955019c00a03c804e71780526ed9c4e0839922080995608498c269e85f201a80568908956185811228f9c5601983c60f6a026088891213f9c463ec9b01019c00a050a2a21789f3216489124da4053002804e7178096002806664880526d4804e71781f607b9c4e630806e15184f65029c561718352002804e717940a7158cda6dd807202884623ee9d2e14787321cd9ae68cb99ea71886b270a406f002804e71785b2167406700280526d4800a0139c5e16c9b7615a800a0139c5e01b9c3a0198097172995501bc00a01385c671740670029b0270a848e1b59af66ab86aa48487323c099e9014c00a01385be717404f002806e713804e01480de648809a019820e6ed854604b85c26dd9c2a70e8d3204e852616e8fd66d4853e8b24067002805201998c204a804e015817213d8149019c00a01b9c4e0259b52039800a01485460199b75025c00a026809616e9bb5025c00a02680de1828095026c00a037992201b9c4e013805235c8056655813626f81f60789b5203898c2026a4c26dd8546039cdb66ed40e310c80721388119037c00a014856a03e406f002806e03e4097174859901bc052151800a0149b7601b84f613798c20199b5101bc00a060804e015801230c8096630806e00ea31e4db4097002805215a992204e8d3201380966d48cde3c4a2c66558fd6170853e70e80de1174097002805235c8056353899d01bc00a014856a648806607b9b5216e9955019c00a013805215a92c604e9921013c00a014806e12180560138072019995610c818203980e202580a20479b520d085b619a40e300280666558052121806e013856a64880e207d9c4e0608546)) (q (ReplayFast.packedGroup 6 0x432872e3bf98ce12184fa137852a62a98561cc9f7e1b39dd9012c00a62d802200f856e62b854661b856a5f68c9a34b813a00398a234b808e2558d5a434817d00fc02600298b61ae9839002c02200298aa00f854e15b8cbe358857a61b983a5f68da262c80f608b8cfe61580ee0138fa21728b265fb403f62b800a36e98a9002c0e232c8022002803e153857a15b8d6261b97da041813a62c804a01e9025012d83a009818a1cc80f61ad8f02601403f2fe80664468d4639b8ce6079400b32c804a00f8bfa00880065ce80265cd88366278e4637f85c200a800a04281ea3398cee0f989f61bb85aa2f2988e03c81f9012cbfa32c8dfe098812900fcbfa00181de629402301298aa374987d001c00661b803e00898ae15680b200f804b61f804a36c98b1008c03e008987d00fc03e6298266609403f001986e15398ae3668dbe62c81be62a40233678dc262c804a62a4007001828e01280b2017803e161802100fc0060a3804a00f9132144804100fc51a0a3800601280b2039805e62d802600f80621af9805018c0860a4a3de0b08b5635b808e740403f001851a009803e623405f146828e001804a02c84325ce80265cd8cce017844a1448cfe01880e634d81e608b8de2379988e1d081ae01b810e0e180c202f868a2cb98062ae82d1018c28e001804a02c98aa61f858637098ad017c05e62b8cbe0018d360a3804a009858626097da601813a0e48f26633819a00985ee33f97ee08b811a147405f0a3851a35580f900fc74206b85ea00f400762c800607c98a5001d8b2017813661f851a5f6807e04ea2c63f68f3205b8006018895662893ba36a98a9017d8b2146823e09597ee02497da04f8fda3cc816e001805e018895660e98a215b93ba62b8d9262a41f30a38db661f41073398105077ca3e08a41bf16c8049041d83a00986ba03d81de62d404b012820204181be42498a260e987e18584463e898ce61f8616009804214185ea17b85d662797ee61b873a14741bf012820204dc252609410761f804a1618105046c742623404b61f804a041cdca62b404b01281065fb404b080987e5f681f2081987e5f6804a07c80063c998ce3cb904614f81360808cae0468ce606f986e01f93ba14998a23128c4e01888720d28486139a2b661541bf3398cae34d85e606f8025012c202339811a32b8d36179802604197ee01281bf156983a1ae8dfe62d404b61f97da255804a3c998ce39b802661b842e1d0988e37a8239041ccae0808d360468ce6041404b07d81be628804a7e442036298dda61f41fb0a5986d07dc06206f40935fb986e5f898b1003c00e024417b0038179078c00e08841d3003821505fc00e05f41cf0038211072c00e08341c3003a3d106fc00e3f441b7003888906cc00e080418b003879905bc00e05b4007003800505ac00e078414300381cd04bc00e551412700381c9028c00e42b403b00381c1007c00e06f401700381b5004c242002c00a00580121558039004c1260ab82a235b8e0a11c8e0600782ca2db80125618d9602840531e28051049c2a202a401300481266b586766ba4127004869e1a19bed005c2ae38182a211c8e0a005801e0118169005c206002855604b844a00285560ab8cce1518d6e04980167458271005c08a096826e005814207e82f6618414383383560bc8141049c2ae06c825a0a98125005c1f6092400b35b8022005800a8d9803b1cb812d002c1d20058cce09e82aa112827200e82a211c844a3338d6e00a812600780460028d1a389818a15a81621f082990abcd6e008427b35b8e0a008403b35b803a09e80e50aac08a03842a700a8e7206742a30388d6e0088c1a301802a94781260458b5e381992e74686da38a9bdd003c0e209f800d0a7c23279b429b06482490a5c74206b4147051a2bd074cb5e03841ab06a87ea80483bd06bc1d206081ad074cebe3ba800e074428b08c9d69081c28a03841eb07a943907ec1ea08141f707a81f9064c1ea07d403b06480390a3c62a00e428b29980390a1ca5a00e42530948039099c26600e423f08f8039095c25600e42830fe803909ec63e00e40f72198025007c0f6007400b301800909dc8d6227427323588a9061c906061426f242818509ac8ee06142633458185097cd1e061425b2408185093c8be06141e700a85e5031c1e6031953107fc8a207541ef07b80c653841af06b80c653e41a30618a6a00e40df00a81a1022ca5e06140772ca8b0a07a80de02280762fe809e392815337f812b00a810901dc1ea02281fa01d833a584408b2c2807632d808a3bea1b2800812a07e408b745808a0ce9f9280081f9037cc560378d167349d3674540df2ca9aa9023c08e33484320374143039815207f407701d8142300825a3328ab6158824d096c02294d890a1db824f5d080e1092dd6a038424380080e108ec06a2fe80e108dca520614233101803904cc5360158c7631f8c6a18d40b3145804202c835e4638132611422724b818500bd22a75c802d07fc26a) (ReplayFast.packedGroup 5 0x9828606881d205a821a943402700480e206c87ae0288be600a8142009801a0488035009c1b20388ebe1eb80a200a81423868026724a14a0c0402b0048b5e2fe80de38a804203387260ac9ffe3d7803273880da39240130158011000c02a0388bfa00b8002013806639c8046029404f00a80e200b80023588b6206780d100bc0e209f80420008b621868bfa091a00275a802a27e800a0fc871e0158eea04b821e00f823600c802e0769efa032848a896403f34480d62cd8886956a19e04086c24178fca136402f00b8033013825e098817100bc0320894003001800234380e20608eea0c98b5e2fea0021eb800a04b803e00c8226032812e0169f4600b403f968805500cdcf20938e060544003000803e0384007060815d000c0e23ba8002010827e07f83260168bfa1eba002037812e00281c20b281ee00c8be61e2820a1928071000ceea038827e00181fe038a00275a848600080ea014405701580e1004c012049405b00480c5015c01209f8eea031404f0258dfe0988109000c72a0338001005c732005403f00f81ad012c73202b40331cc8115009c732073402363681ad006ce7606b400f1ff81ad002c04a009801a03881a2061826e002800e013802200c85b6169815a015805a36e98ea1319b25016dc6a63988360338039015cda236583f66389b7e20d8ece1ce80ce06ba56e075403342a8da236583ee00c402301385be17185b2052814e008873a06b809a932404f05881ba015400f012801a03881a2065800d012c04a2a2801a038808a8a680260688186096800a2a58b1200f8e4a7468155012ccc2006818609b825a002804a18880ba88e81321f3404b038827e330802600681a208d808a306818609a826e096800a010804a06b8d6275a8192013805a069854e008873a05383ca1718b2e42a87a60cb81d1016dd6a3588cc230684361f38076341404f010801a061826e002811d012c0e2009801a068803f75aa4e20644027038801a0969e3a0388c320098042006818609b800a00f809e03b84360428d028a7403f0388c32006808a0028c763218c6e317818e1b6811201aa29a08b80a9009c01a061826e00281c5008c3d260c83d66ac400f00280fe003401b00680e1005c1ca005401b0068012027942d006c012006809e1eb8275003c0b60158082051400b004808d001c01e1ca81fd000c026001802200298b600f856e151856a62b986e5f68c9a34b813a00398a21a3988e012800201681666018d5a))) (q (q (ReplayFast.packedGroup 3 0x14003000800d001c0060034013003831600440173ba800f038800e09f801d003c0e2009803a0038ebe2d8802a75a83f206d801601292e605a802281d83b60508ae22bb9a6a00680de08d905205d8041008cf8e006c0127389e5a00a800e75a802600e81b64b9816a0fc804a3af80162d881b23999a6a1eb8236028a18e4b2869a1af8755003c24a00480263af803a06c80e2008823206d8b6269a801a2fe8246019806a02889263588dfe04287a60118042185800e050817a07881aa00f823605a400f003847a8d6402b009828a00e4027004831a3af81b2038a0021eb80a2) (ReplayFast.packedGroup 1 0x24200180e200081a1001c0160388006003a00209f800a087a282004812d003c0e2000828275a400703880022fe829e)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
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
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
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
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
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
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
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
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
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
  have good : Claims4 f s26657 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z820,(zp true [11,14,31] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1610,(zp false [3,9,24] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [24,29,39] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨Z178,(zb 62 2 (by decide)),Z178,Z178⟩,⟨Z1034,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1874,(zp false [5,9,39] [] 0 0 (by decide)),Z1874,Z1874⟩,bk113.2.1.1.2.2.2⟩,⟨⟨Z363,(zp true [14,28] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R u87 Z1198 87),(zp true [19,31,38] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2051,(zp false [9,33,53] [] 0 0 (by decide)),Z2051,Z2051⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [41,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1411 u92 92),(zp true [35,38,41] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 33 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z883,(zp true [11,26,47] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u64 Z1634 64),(zp false [3,17,30] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2485 u128 128),(zp false [29,33,39] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,31] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1083 87),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨bk109.1.1.2.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk113.2.2.1.1.1⟩,⟨⟨Z390,(zp true [19,62] [16] 1 0 (by decide)),Z390,Z390⟩,⟨(R u86 Z1241 86),(zp true [26,28,62] [] 0 0 (by decide)),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u56 Z2069 56),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u124 (zu 59 1 [58,57,51] (by decide)) 124)⟩,⟨⟨Z596,(zp true [7,14,31] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1471,(zp false [3,39] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 41 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z986,(zp true [11,37,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1731,(zp false [3,23,29] [] 0 0 (by decide)),Z1731,Z1731⟩,bk113.1.2.1.1.2.2⟩,⟨⟨(R Z273 u22 22),(zp true [11,31] [16] 1 0 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u86 Z1139 86),(zp true [14,28,35] [] 0 0 (by decide)),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1969,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z1969,Z1969⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨Z406,(zp true [28,47] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R u26 Z1311 26),(zp true [28,31,37] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk109.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,28,31] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1517,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1517,Z1517⟩,⟨bk45.1.2.2.1.1,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1004,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.1.2.2.2.1⟩,⟨⟨Z331,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z331,Z331⟩,⟨(R u87 Z1182 87),(zp true [14,37,47] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2017,(zp false [9,24,30] [] 0 0 (by decide)),Z2017,Z2017⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [35,38] [32] 0 1 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1327 26),(zp true [31,35,41] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2201,(zp false [17,23,51] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z750,(zp true [7,37,47] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1582,(zp false [30,53] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.1.2.2.1,(zp false [23,30,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 27 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z824 u78 78),(zp true [11,14,41] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1614,(zp false [3,9,39] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [24,30,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z185,(zb 63 3 (by decide)),Z185,Z185⟩,⟨(R Z1040 u92 92),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1879,(zp false [5,23,29] [] 0 0 (by decide)),Z1879,Z1879⟩,(R u56 (zu 51 0 [55,35,19] (by decide)) 56)⟩,⟨⟨Z372,(zp true [14,37] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R u56 Z1219 56),(zp true [19,35,41] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2056,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2056,Z2056⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,11,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1416 26),(zp true [35,47,62] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 35 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z933 u90 90),(zp true [11,28,47] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u64 Z1643 64),(zp false [3,18,23] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.1.2.1.1,(zp false [29,39,54] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u86 Z1126 86),(zp true [14,19,41] [] 0 0 (by decide)),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1939,(zp false [6,29,39] [] 0 0 (by decide)),Z1939,Z1939⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z394,(zp true [26,31] [32] 0 1 (by decide)),Z394,Z394⟩,⟨Z1292,(zp true [26,31,41] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2080,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2080,Z2080⟩,(R (R u124 (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) 124) u128 128)⟩,⟨⟨(R Z612 u92 92),(zp true [7,14,47] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1488,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1488,Z1488⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [18,29,53] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 41 4 (by decide)),Z87,Z87⟩,⟨Z992,(zp true [11,41,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1768,(zp false [3,24,29] [] 0 0 (by decide)),Z1768,Z1768⟩,bk49.1.2.1.2.2.1⟩,⟨⟨(R u86 Z289 86),(zp true [11,38] [32] 0 1 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1143 86),(zp true [14,28,62] [] 0 0 (by decide)),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1982,(zp false [9,17,30] [] 0 0 (by decide)),Z1982,Z1982⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [31,37] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1315 26),(zp true [28,31,62] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u126 (zu 61 1 [60,57,29] (by decide)) 126)⟩,⟨⟨Z688,(zp true [7,31,35] [] 0 0 (by decide)),Z688,Z688⟩,⟨(R u26 Z1525 26),(zp false [17,39] [40] 1 0 (by decide)),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk45.2.1.1.2.2.2,(zp false [23,24,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 53 4 (by decide)),Z159,Z159⟩,⟨Z1008,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1833,(zp false [3,33,51] [] 0 0 (by decide)),Z1833,Z1833⟩,bk113.1.2.1.2.1⟩,⟨⟨Z335,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z335,Z335⟩,⟨(R u87 Z1186 87),(zp true [14,38,62] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2022,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2022,Z2022⟩,(R u64 (R u56 (zu 55 0 [51,63,23] (by decide)) 56) 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [37,41] [16] 1 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1362,(zp true [31,37,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z764,(zp true [7,47,62] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1591,(zp false [3,5,9] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 Z2328 109),(zp false [23,39,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z829 u78 78),(zp true [11,19,31] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1618 87),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z189,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z189,Z189⟩,⟨(R (R Z1064 u22 22) u23 23),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1884,(zp false [5,29,53] [] 0 0 (by decide)),Z1884,Z1884⟩,(R u124 (zu 51 1 [49,59,19] (by decide)) 124)⟩,⟨⟨Z380,(zp true [14,47] [16] 1 0 (by decide)),Z380,Z380⟩,⟨(R u87 (R u86 Z1228 86) 87),(zp true [19,38,41] [] 0 0 (by decide)),(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,⟨(R u56 Z2061 56),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u124 bk107.2.2.2.2.1.2 124)⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1425 26),(zp true [37,41,62] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 37 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z959 u23 23),(zp true [11,31,38] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1673 u92 92) u128 128),(zp false [3,18,39] [] 0 0 (by decide)),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk113.1.1.1.1.2.2,(zp false [29,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z258,(zp true [7,47] [16] 1 0 (by decide)),Z258,Z258⟩,⟨(R u86 Z1131 86),(zp true [14,26,31] [] 0 0 (by decide)),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1953,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z1953,Z1953⟩,(R u126 (R u86 (zu 53 1 [52,61,21] (by decide)) 86) 126)⟩,⟨⟨Z398,(zp true [26,62] [16] 1 0 (by decide)),Z398,Z398⟩,⟨(R Z1301 u90 90),(zp true [26,37,41] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2088,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Z2088,Z2088⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z616 u92 92),(zp true [7,19,38] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1498,(zp false [9,17] [46] 0 1 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.2.2.1.2,(zp false [18,51,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 42 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z996,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1779,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),Z1779,Z1779⟩,bk49.1.2.2.2.2.2⟩,⟨⟨Z304,(zp true [11,62] [32] 0 1 (by decide)),Z304,Z304⟩,⟨(R u86 Z1147 86),(zp true [14,31,41] [] 0 0 (by decide)),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1989,(zp false [9,23,24] [] 0 0 (by decide)),Z1989,Z1989⟩,(R u64 (R u56 (zu 55 0 [54,51,63] (by decide)) 56) 64)⟩,⟨⟨Z459,(zp true [31,41] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u26 Z1319 26),(zp true [28,37,47] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2176,(zp false [17,18,29] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨(R Z695 u16 16),(zp true [7,31,47] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u126 (R u86 Z1554 86) 126),(zp false [23,30] [46] 0 1 (by decide)),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨bk109.1.2.2.2.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 55 5 (by decide)),Z163,Z163⟩,⟨Z1018,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1859,(zp false [3,51,53] [] 0 0 (by decide)),Z1859,Z1859⟩,bk49.2.1.1.1.1⟩,⟨⟨(R u87 Z346 87),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),(zp true [19,26,31] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2038,(zp false [9,29,30] [] 0 0 (by decide)),Z2038,Z2038⟩,bk113.2.2.2.1.2.2⟩,⟨⟨bk43.1.1.1.1.1,(zp true [37,62] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1382,(zp true [31,38,47] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z775,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨Z1602,(zp false [3,5,39] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,26,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1627,(zp false [3,17,20] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨Z2476,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2476,Z2476⟩⟩,⟨⟨Z193,(zp true [7,19] [32] 0 1 (by decide)),Z193,Z193⟩,⟨(R u87 (R u86 Z1071 86) 87),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z1888,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1888,Z1888⟩,bk49.2.2.1.2.1⟩,⟨⟨Z386,(zp true [19,31] [16] 1 0 (by decide)),Z386,Z386⟩,⟨(R u87 Z1233 87),(zp true [26,28,31] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u56 Z2065 56),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,(zp true [41,47,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z969 87),(zp true [11,35,41] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,20,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.1,(zp false [51,53,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z269,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z269,Z269⟩,⟨(R u86 Z1135 86),(zp true [14,26,41] [] 0 0 (by decide)),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1964,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z402,(zp true [28,35] [32] 0 1 (by decide)),Z402,Z402⟩,⟨Z1306,(zp true [26,41,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R Z2098 u120 120),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,26,31] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1513,(zp false [9,29] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,29,39] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 44 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1000,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨Z1784,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),Z1784,Z1784⟩,bk113.1.2.2.1.2.1⟩,⟨⟨(R Z323 u23 23),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1178 87),(zp true [14,35,41] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1994,(zp false [9,23,33] [] 0 0 (by decide)),Z1994,Z1994⟩,(R u64 (R u56 (zu 55 0 [54,63,23] (by decide)) 56) 64)⟩,⟨⟨(R u26 Z475 26),(zp true [31,62] [16] 0 0 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1323 26),(zp true [28,41,62] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2180,(zp false [17,20,51] [] 0 0 (by decide)),Z2180,Z2180⟩,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z746 u16 16),(zp true [7,35,41] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1575,(zp false [24,53] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.1.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z173,(m.conC 1 (by decide)),Z173,Z173⟩,⟨Z1025,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1866,(zp false [5,6,29] [] 0 0 (by decide)),Z1866,Z1866⟩,bk113.2.1.2.1.1⟩,⟨⟨Z356,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z356,Z356⟩,⟨(R u87 Z1194 87),(zp true [19,28,47] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,(zp false [9,29,57] [] 0 0 (by decide)),Z2047,Z2047⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [38,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1407 u92 92),(zp true [31,47,62] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64)⟩,⟨⟨Z810,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨(R u87 Z1606 87),(zp false [3,6,29] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk109.2.2.1.1.1,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 26 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z821,(zp true [11,14,35] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1611,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z1611,Z1611⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp false [24,29,53] [] 0 0 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩⟩,⟨⟨Z179,(zb 62 3 (by decide)),Z179,Z179⟩,⟨(R Z1036 u92 92),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1875,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1875,Z1875⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z365,(zp true [14,31] [16] 1 0 (by decide)),Z365,Z365⟩,⟨(R u87 Z1200 87),(zp true [19,31,41] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 Z2052 56),(zp false [9,39,53] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 (R u124 (zu 57 1 [59,61,49] (by decide)) 124) 126)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [47,62] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1412,(zp true [35,38,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.1.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 33 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z906 u22 22),(zp true [11,26,62] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1636,(zp false [3,17,51] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R Z2486 u128 128),(zp false [29,33,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [7,31] [32] 0 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u86 Z1122 86),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨bk109.1.1.2.2.1,(zp false [6,23,30] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.2.2.1.1⟩,⟨⟨Z391,(zp true [19,62] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1254,(zp true [26,31,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2076,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z2076,Z2076⟩,(R u124 (zu 59 1 [57,51,43] (by decide)) 124)⟩,⟨⟨Z602,(zp true [7,14,35] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1477,(zp false [5,17] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z989,(zp true [11,38,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1742,(zp false [3,23,39] [] 0 0 (by decide)),Z1742,Z1742⟩,bk113.1.2.1.1.2.1⟩,⟨⟨(R u86 Z276 86),(zp true [11,31] [32] 0 1 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1140 86),(zp true [14,28,37] [] 0 0 (by decide)),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1972,(zp false [9,17,24] [] 0 0 (by decide)),Z1972,Z1972⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87)⟩,⟨⟨Z429,(zp true [28,62] [32] 0 1 (by decide)),Z429,Z429⟩,⟨(R u26 Z1312 26),(zp true [28,31,38] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,28,41] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1519,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z1519,Z1519⟩,⟨bk45.1.2.1.2.2.2,(zp false [23,24,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 10 (by decide)),Z139,Z139⟩,⟨Z1005,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.1.2.2.1.2.2⟩,⟨⟨(R u87 Z332 87),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),(zp true [14,37,62] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2018,(zp false [9,24,53] [] 0 0 (by decide)),Z2018,Z2018⟩,(R u64 (R u56 (zu 55 0 [53,63,39] (by decide)) 56) 64)⟩,⟨⟨(R Z507 u78 78),(zp true [35,41] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1330 26),(zp true [31,35,47] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2202,(zp false [17,23,54] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u64 (zu 62 0 [63,60,30] (by decide)) 64)⟩,⟨⟨Z752,(zp true [7,38,47] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1584,(zp false [30,53] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(zp false [23,30,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 28 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z825 u78 78),(zp true [11,14,47] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u87 Z1615 87),(zp false [3,9,51] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [24,30,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z186,(zb 63 5 (by decide)),Z186,Z186⟩,⟨(R Z1041 u92 92),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1880,(zp false [5,24,39] [] 0 0 (by decide)),Z1880,Z1880⟩,(R u124 (zu 51 1 [50,59,35] (by decide)) 124)⟩,⟨⟨(R Z377 u16 16),(zp true [14,38] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1220 56),(zp true [19,35,47] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2057 56),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z559,(zp true [7,11,41] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1419,(zp true [37,38,41] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.1.1,(zp false [17,30,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 35 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z936,(zp true [11,28,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R Z1646 u16 16),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.1.2.1,(zp false [29,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,38] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u86 Z1127 86),(zp true [14,19,47] [] 0 0 (by decide)),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1943,(zp false [6,29,53] [] 0 0 (by decide)),Z1943,Z1943⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z395,(zp true [26,38] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1293,(zp true [26,31,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2082,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2082,Z2082⟩,(R u124 (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) 124)⟩,⟨⟨Z613,(zp true [7,14,62] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1489,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1489,Z1489⟩,⟨bk107.2.1.2.1.1,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 41 5 (by decide)),Z88,Z88⟩,⟨Z993,(zp true [11,47,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1771,(zp false [3,24,39] [] 0 0 (by decide)),Z1771,Z1771⟩,bk49.1.2.1.2.1⟩,⟨⟨(R u86 Z292 86),(zp true [11,41] [16] 1 0 (by decide)),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1144 86),(zp true [14,31,35] [] 0 0 (by decide)),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1984,(zp false [9,17,57] [] 0 0 (by decide)),Z1984,Z1984⟩,(R u64 (R u56 (zu 55 0 [54,53,63] (by decide)) 56) 64)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [31,37] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1316 26),(zp true [28,35,41] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,18,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u126 (zu 61 1 [60,53,29] (by decide)) 126)⟩,⟨⟨(R Z692 u16 16),(zp true [7,31,37] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u26 Z1531 26),(zp false [17,39] [46] 0 1 (by decide)),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 Z2312 45),(zp false [23,24,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 3 (by decide)),Z160,Z160⟩,⟨Z1009,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1837,(zp false [3,39,51] [] 0 0 (by decide)),Z1837,Z1837⟩,(zl 49 1 [51,53,57,33,17] (by decide))⟩,⟨⟨(R u87 Z336 87),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),(zp true [14,41,47] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2025,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2025,Z2025⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [37,41] [32] 0 1 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1365,(zp true [31,37,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.1.2.2.2.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z772,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨Z1599,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1599,Z1599⟩,⟨Z2329,(zp false [23,51,53] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 29 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1621,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1621,Z1621⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z190,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z190,Z190⟩,⟨(R (R Z1065 u22 22) u23 23),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1885,(zp false [5,29,57] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u124 (zu 51 1 [59,35,19] (by decide)) 124)⟩,⟨⟨Z381,(zp true [14,47] [32] 0 1 (by decide)),Z381,Z381⟩,⟨(R u87 (R u86 Z1229 86) 87),(zp true [19,41,47] [] 0 0 (by decide)),(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨Z2062,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2062,Z2062⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1427 26),(zp true [37,47,62] [] 0 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z960,(zp true [11,31,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R Z1674 u92 92) u128 128),(zp false [3,18,51] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.1.1.1.1.2.1,(zp false [30,51,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z260,(zp true [7,47] [32] 0 1 (by decide)),Z260,Z260⟩,⟨(R u86 Z1132 86),(zp true [14,26,35] [] 0 0 (by decide)),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1956,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z1956,Z1956⟩,(R u126 (zu 53 1 [49,61,37] (by decide)) 126)⟩,⟨⟨Z399,(zp true [26,62] [32] 0 1 (by decide)),Z399,Z399⟩,⟨(R Z1302 u90 90),(zp true [26,37,62] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2090,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z2090,Z2090⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Z617 u92 92),(zp true [7,19,41] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1503,(zp false [9,23] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [18,51,54] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 44 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z997,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1780,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z1780,Z1780⟩,bk49.1.2.2.2.2.1⟩,⟨⟨Z307,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z307,Z307⟩,⟨(R u87 Z1175 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1990,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z1990,Z1990⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨Z466,(zp true [31,41] [32] 0 1 (by decide)),Z466,Z466⟩,⟨(R u26 Z1320 26),(zp true [28,37,62] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2177,(zp false [17,18,30] [] 0 0 (by decide)),Z2177,Z2177⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨Z696,(zp true [7,31,62] [] 0 0 (by decide)),Z696,Z696⟩,⟨(R u126 (R u86 Z1560 86) 126),(zp false [23,39] [46] 0 1 (by decide)),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨bk109.2.1.1.1.1,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Z164,(m.conC 2 (by decide)),Z164,Z164⟩,⟨Z1019,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1862,(zp false [3,51,54] [] 0 0 (by decide)),Z1862,Z1862⟩,bk113.2.1.2.1.2.2⟩,⟨⟨Z348,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z348,Z348⟩,⟨(R u87 Z1191 87),(zp true [19,26,47] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,(zp false [9,29,39] [] 0 0 (by decide)),Z2043,Z2043⟩,bk113.2.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [38,41] [16] 1 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1383,(zp true [31,38,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64)⟩,⟨⟨Z776,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨(R u87 Z1603 87),(zp false [3,5,51] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.2.1.2.2.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,26,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u64 Z1629 64),(zp false [3,17,23] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2482 u128 128),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,26] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u87 (R u86 Z1072 86) 87),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1889,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z1889,Z1889⟩,bk113.2.2.1.2.1⟩,⟨⟨Z387,(zp true [19,31] [32] 0 1 (by decide)),Z387,Z387⟩,⟨(R u87 Z1235 87),(zp true [26,28,37] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2066 56),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1467,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 Z979 87),(zp true [11,35,47] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,20,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.1.2.1.1.1⟩,⟨⟨(R Z270 u22 22),(zp true [11,14] [32] 0 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1136 86),(zp true [14,26,47] [] 0 0 (by decide)),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1965,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56)⟩,⟨⟨Z403,(zp true [28,37] [32] 0 1 (by decide)),Z403,Z403⟩,⟨(R u26 Z1308 26),(zp true [26,41,62] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2099 u120 120),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,26,41] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1514,(zp false [9,29] [46] 0 1 (by decide)),Z1514,Z1514⟩,⟨bk45.1.2.2.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1001,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.1.2.1.2.2.2⟩,⟨⟨(R Z326 u23 23),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1179 87),(zp true [14,35,47] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1995,(zp false [9,23,51] [] 0 0 (by decide)),Z1995,Z1995⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨(R u26 Z478 26),(zp true [31,62] [16] 1 0 (by decide)),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1324 26),(zp true [28,47,62] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2195,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2195,Z2195⟩,(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126)⟩,⟨⟨(R Z747 u16 16),(zp true [7,35,47] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1576,Z1576⟩,⟨bk109.2.1.1.2.2.2,(zp false [23,29,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z174,(m.conC 7 (by decide)),Z174,Z174⟩,⟨Z1027,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨Z1869,(zp false [5,9,17] [] 0 0 (by decide)),Z1869,Z1869⟩,bk113.2.1.1.2.2.1⟩,⟨⟨Z357,(zp true [14,26] [16] 1 0 (by decide)),Z357,Z357⟩,⟨(R u87 Z1195 87),(zp true [19,28,62] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2048,(zp false [9,30,39] [] 0 0 (by decide)),Z2048,Z2048⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [41,47] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1408 u92 92),(zp true [35,37,38] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),(zp false [17,29,30] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (R (R (zl 63 0 [62,61,59,47,31] (by decide)) u60 60) u62 62) 64)⟩,⟨⟨Z811,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R u87 Z1607 87),(zp false [3,6,39] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 26 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,(zp true [11,14,37] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R u87 Z1612 87),(zp false [3,9,29] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [24,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z180,(zb 62 4 (by decide)),Z180,Z180⟩,⟨(R Z1037 u92 92),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1876,(zp false [5,17,29] [] 0 0 (by decide)),Z1876,Z1876⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨Z366,(zp true [14,31] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1201,(zp true [19,31,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2053,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2053,Z2053⟩,(R u126 (R u124 (zu 57 1 [59,61,41] (by decide)) 124) 126)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [47,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1414 26),(zp true [35,41,47] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,29,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 33 5 (by decide)),Z35,Z35⟩,⟨(R u86 Z921 86),(zp true [11,28,31] [] 0 0 (by decide)),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u64 Z1638 64),(zp false [3,17,54] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.1.1.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u86 Z1124 86),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,24,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z392,(zp true [26,28] [32] 0 1 (by decide)),Z392,Z392⟩,⟨(R u26 Z1255 26),(zp true [26,31,37] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2077,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z2077,Z2077⟩,(R (R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124) u128 128)⟩,⟨⟨Z606,(zp true [7,14,37] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1479,(zp false [5,24] [40] 1 0 (by decide)),Z1479,Z1479⟩,⟨bk107.2.1.2.1.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z990,(zp true [11,38,62] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1754,(zp false [3,23,51] [] 0 0 (by decide)),Z1754,Z1754⟩,bk113.1.1.1.1.1⟩,⟨⟨(R u86 Z283 86),(zp true [11,35] [32] 0 1 (by decide)),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1141 86),(zp true [14,28,41] [] 0 0 (by decide)),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1975,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z1975,Z1975⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [31,35] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1313 26),(zp true [28,31,41] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk109.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,28,47] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u26 Z1520 26),(zp false [17,24] [40] 1 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk45.1.2.1.2.2.1,(zp false [23,24,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 53 0 (by decide)),Z141,Z141⟩,⟨Z1006,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.2.1.1.1.1⟩,⟨⟨Z333,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z333,Z333⟩,⟨(R u87 Z1184 87),(zp true [14,38,41] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2020,(zp false [9,24,54] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u64 (R u56 (zu 55 0 [53,63,23] (by decide)) 56) 64)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [35,62] [32] 0 1 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1331 26),(zp true [31,35,62] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2203,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨Z756,(zp true [7,41,47] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1585,(zp false [39,53] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk109.1.2.1.1.2,(zp false [23,30,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 28 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z826 u78 78),(zp true [11,14,62] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1616 87),(zp false [3,9,54] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [24,51,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z187,(zp true [7,11] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1042,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1882,(zp false [5,29,33] [] 0 0 (by decide)),Z1882,Z1882⟩,(R u124 (zu 51 1 [50,59,19] (by decide)) 124)⟩,⟨⟨(R Z378 u16 16),(zp true [14,41] [16] 1 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1221 56),(zp true [19,37,41] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2059 56),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z565,(zp true [7,11,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1421,(zp true [37,38,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,30,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z957 u23 23),(zp true [11,31,35] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1654,(zp false [3,18,29] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨bk113.1.1.1.2.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z247,(zp true [7,41] [16] 1 0 (by decide)),Z247,Z247⟩,⟨(R u86 Z1128 86),(zp true [14,19,62] [] 0 0 (by decide)),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1949,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z1949,Z1949⟩,(R (R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22) u62 62)⟩,⟨⟨Z396,(zp true [26,41] [16] 1 0 (by decide)),Z396,Z396⟩,⟨Z1296,(zp true [26,31,62] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2084,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z2084,Z2084⟩,(R (R u124 (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) 124) u128 128)⟩,⟨⟨(R Z614 u92 92),(zp true [7,19,31] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1493,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1493,Z1493⟩,⟨bk107.2.1.2.2.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z994,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1774,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z1774,Z1774⟩,bk49.1.2.2.2.1⟩,⟨⟨(R Z295 u78 78),(zp true [11,41] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1145 86),(zp true [14,31,37] [] 0 0 (by decide)),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1985,(zp false [9,18,29] [] 0 0 (by decide)),Z1985,Z1985⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [31,38] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1317 26),(zp true [28,35,47] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2155,(zp false [17,18,23] [] 0 0 (by decide)),Z2155,Z2155⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨(R Z693 u16 16),(zp true [7,31,38] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1543 u22 22) u62 62),(zp false [18,29] [40] 1 0 (by decide)),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 55 3 (by decide)),Z161,Z161⟩,⟨Z1015,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1015,Z1015⟩,⟨Z1853,(zp false [3,39,53] [] 0 0 (by decide)),Z1853,Z1853⟩,bk49.2.1.1.2.2.2⟩,⟨⟨(R u87 Z340 87),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),(zp true [14,41,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2028,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z2028,Z2028⟩,(R u64 (R u56 (zu 55 0 [63,39,23] (by decide)) 56) 64)⟩,⟨⟨Z512,(zp true [37,47] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1371,(zp true [31,37,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,24,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨Z773,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨(R u87 Z1600 87),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1625,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1625,Z1625⟩,⟨Z2435,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z2435,Z2435⟩⟩,⟨⟨Z191,(zp true [7,14] [16] 1 0 (by decide)),Z191,Z191⟩,⟨(R Z1067 u22 22),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1886,(zp false [6,9,29] [] 0 0 (by decide)),Z1886,Z1886⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨Z383,(zp true [14,62] [16] 1 0 (by decide)),Z383,Z383⟩,⟨(R u87 (R u86 Z1230 86) 87),(zp true [19,41,62] [] 0 0 (by decide)),(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,⟨(R u56 Z2063 56),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u124 bk107.2.2.2.1.2.1 124)⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,(zp true [38,41,47] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,53,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 37 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 Z967 87),(zp true [11,31,47] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp false [3,18,54] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.1.1.2.1.2.2,(zp false [30,51,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z262,(zp true [7,62] [32] 0 1 (by decide)),Z262,Z262⟩,⟨(R u86 Z1133 86),(zp true [14,26,37] [] 0 0 (by decide)),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1959,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1959,Z1959⟩,(R u126 (R u86 (zu 53 1 [49,61,21] (by decide)) 86) 126)⟩,⟨⟨Z400,(zp true [28,31] [16] 1 0 (by decide)),Z400,Z400⟩,⟨(R Z1304 u90 90),(zp true [26,38,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2093,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨Z618,(zp true [7,19,47] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1509,(zp false [9,24] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z998,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1781,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z1781,Z1781⟩,bk49.1.2.1.1.2.2⟩,⟨⟨Z309,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z309,Z309⟩,⟨(R u87 Z1176 87),(zp true [14,31,62] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1991,(zp false [9,23,29] [] 0 0 (by decide)),Z1991,Z1991⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨(R u26 Z471 26),(zp true [31,47] [16] 1 0 (by decide)),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1321 26),(zp true [28,38,41] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2178,(zp false [17,18,51] [] 0 0 (by decide)),Z2178,Z2178⟩,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z697 u16 16),(zp true [7,35,37] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1572,(zp false [24,29] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.2.1.2,(zp false [23,29,33] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z165,(m.conC 8 (by decide)),Z165,Z165⟩,⟨Z1021,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨Z1863,(zp false [3,53,54] [] 0 0 (by decide)),Z1863,Z1863⟩,bk113.2.1.2.2.1⟩,⟨⟨Z353,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z353,Z353⟩,⟨(R u87 Z1192 87),(zp true [19,26,62] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,(zp false [9,29,53] [] 0 0 (by decide)),Z2044,Z2044⟩,bk113.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [38,41] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1385,(zp true [31,41,47] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64)⟩,⟨⟨Z808,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1604,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1604,Z1604⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,26,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1630,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1630,Z1630⟩,⟨Z2483,(zp false [29,30,53] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,26] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u86 Z1076 86),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1890,(zp false [6,17,29] [] 0 0 (by decide)),Z1890,Z1890⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z388,(zp true [19,47] [16] 1 0 (by decide)),Z388,Z388⟩,⟨(R u86 Z1238 86),(zp true [26,28,41] [] 0 0 (by decide)),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2067,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2067,Z2067⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z592,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z592,Z592⟩,⟨Z1468,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1468,Z1468⟩,⟨bk43.2.1.2.1.1,(zp false [18,23,51] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 38 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 Z980 87),(zp true [11,35,62] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,20,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.1.1.2.2.2.2⟩,⟨⟨(R Z271 u22 22),(zp true [11,26] [32] 0 1 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1137 86),(zp true [14,26,62] [] 0 0 (by decide)),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1966,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z1966,Z1966⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨Z404,(zp true [28,38] [32] 0 1 (by decide)),Z404,Z404⟩,⟨(R u26 Z1309 26),(zp true [26,47,62] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2100 u120 120),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,26,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1515,(zp false [9,30] [46] 0 1 (by decide)),Z1515,Z1515⟩,⟨bk45.2.1.1.1.1,(zp false [20,30,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1002,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.1.2.1.2.2.1⟩,⟨⟨Z328,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z328,Z328⟩,⟨(R u87 Z1180 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1996,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z1996,Z1996⟩,(R u64 (R u56 (zu 55 0 [53,51,63] (by decide)) 56) 64)⟩,⟨⟨Z489,(zp true [31,62] [32] 0 0 (by decide)),Z489,Z489⟩,⟨(R u26 Z1325 26),(zp true [31,35,37] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,(zp false [17,23,29] [] 0 0 (by decide)),Z2197,Z2197⟩,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z748 u16 16),(zp true [7,35,62] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1578,(zp false [29,53] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,29,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z175,(m.conC 6 (by decide)),Z175,Z175⟩,⟨Z1028,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z1870,(zp false [5,9,24] [] 0 0 (by decide)),Z1870,Z1870⟩,bk113.2.1.1.2.1⟩,⟨⟨Z359,(zp true [14,26] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R u87 Z1196 87),(zp true [19,31,35] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2049,(zp false [9,30,54] [] 0 0 (by decide)),Z2049,Z2049⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [41,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1409 u92 92),(zp true [35,37,41] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z812,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨Z1608,(zp false [3,6,54] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [24,29,30] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z823,(zp true [11,14,38] [] 0 0 (by decide)),Z823,Z823⟩,⟨(R u87 Z1613 87),(zp false [3,9,33] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [24,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z184,(zb 62 5 (by decide)),Z184,Z184⟩,⟨Z1038,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1038,Z1038⟩,⟨Z1877,(zp false [5,18,29] [] 0 0 (by decide)),Z1877,Z1877⟩,(m.sepC 51 (by decide))⟩,⟨⟨Z369,(zp true [14,35] [32] 0 1 (by decide)),Z369,Z369⟩,⟨Z1218,(zp true [19,31,62] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨(R u56 Z2055 56),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1415 26),(zp true [35,41,62] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 35 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u86 Z922 86),(zp true [11,28,41] [] 0 0 (by decide)),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u64 Z1640 64),(zp false [3,18,20] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.1.2.1.2.1,(zp false [29,39,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,35] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u86 Z1125 86),(zp true [14,19,31] [] 0 0 (by decide)),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z393,(zp true [26,31] [16] 1 0 (by decide)),Z393,Z393⟩,⟨(R u26 Z1260 26),(zp true [26,31,38] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2079,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2079,Z2079⟩,(R (R u124 (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) 124) u128 128)⟩,⟨⟨Z609,(zp true [7,14,41] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1487,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1487,Z1487⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z991,(zp true [11,41,47] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1756,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),Z1756,Z1756⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113)⟩,⟨⟨(R u86 Z285 86),(zp true [11,37] [32] 0 1 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1142 86),(zp true [14,28,47] [] 0 0 (by decide)),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1981,(zp false [9,17,29] [] 0 0 (by decide)),Z1981,Z1981⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [31,35] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1314 26),(zp true [28,31,47] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨(R Z665 u78 78),(zp true [7,28,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1522,(zp false [17,29] [40] 1 0 (by decide)),Z1522,Z1522⟩,⟨bk45.1.2.1.2.1,(zp false [23,24,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 53 2 (by decide)),Z158,Z158⟩,⟨Z1007,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨bk107.1.2.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk113.1.2.2.2.2.2⟩,⟨⟨(R u87 Z334 87),(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1185 87),(zp true [14,38,47] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,(zp false [9,24,57] [] 0 0 (by decide)),Z2021,Z2021⟩,(R u64 (R u56 (zu 55 0 [51,63,39] (by decide)) 56) 64)⟩,⟨⟨(R Z509 u90 90),(zp true [37,38] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1360,(zp true [31,37,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2204,(zp false [17,24,29] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z761,(zp true [7,41,62] [] 0 0 (by decide)),Z761,Z761⟩,⟨Z1588,(zp false [39,57] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.2.1.1,(zp false [23,39,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 28 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z827 u78 78),(zp true [11,19,26] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1617,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z188,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z188,Z188⟩,⟨(R (R Z1063 u22 22) u23 23),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1883,(zp false [5,29,39] [] 0 0 (by decide)),Z1883,Z1883⟩,(R u124 (zu 51 1 [49,59,35] (by decide)) 124)⟩,⟨⟨(R Z379 u16 16),(zp true [14,41] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1222 u22 22) u23 23),(zp true [19,37,47] [] 0 0 (by decide)),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2060,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2060,Z2060⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨Z579,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z579,Z579⟩,⟨(R u26 Z1424 26),(zp true [37,41,47] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z958 u23 23),(zp true [11,31,37] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1672 u92 92),(zp false [3,18,30] [] 0 0 (by decide)),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨bk113.1.1.1.2.2.2,(zp false [29,53,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z249,(zp true [7,41] [32] 0 1 (by decide)),Z249,Z249⟩,⟨(R u86 Z1130 86),(zp true [14,26,28] [] 0 0 (by decide)),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1950,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z1950,Z1950⟩,(R u126 (zu 53 1 [52,61,37] (by decide)) 126)⟩,⟨⟨Z397,(zp true [26,47] [32] 0 1 (by decide)),Z397,Z397⟩,⟨Z1299,(zp true [26,35,62] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2086,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z2086,Z2086⟩,(R (R u124 (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) 124) u128 128)⟩,⟨⟨(R Z615 u92 92),(zp true [7,19,37] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1497,(zp false [9,17] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [18,30,51] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z995,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1778,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z1778,Z1778⟩,bk49.1.2.2.1.2.2⟩,⟨⟨Z300,(zp true [11,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u86 Z1146 86),(zp true [14,31,38] [] 0 0 (by decide)),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1986,(zp false [9,20,29] [] 0 0 (by decide)),Z1986,Z1986⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩,⟨⟨Z455,(zp true [31,38] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u26 Z1318 26),(zp true [28,37,41] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2175,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨(R Z694 u16 16),(zp true [7,31,41] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 Z1549 126),(zp false [23,30] [40] 1 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨Z162,(m.conC 9 (by decide)),Z162,Z162⟩,⟨Z1016,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z1858,(zp false [3,39,57] [] 0 0 (by decide)),Z1858,Z1858⟩,bk49.2.1.1.1.2.1⟩,⟨⟨(R u87 Z343 87),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),(zp true [14,47,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2032,Z2032⟩,(R u56 (zl 55 0 [54,53,51,39,23] (by decide)) 56)⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [37,47] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1381,(zp true [31,38,41] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.2.1.1.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z774,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1601,(zp false [3,5,29] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk45.2.2.1.1.1,(zp false [23,53,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 31 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1626,(zp false [3,17,18] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R Z2457 u16 16),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z192,(zp true [7,14] [32] 0 1 (by decide)),Z192,Z192⟩,⟨(R u87 (R u86 Z1070 86) 87),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1887,(zp false [6,9,54] [] 0 0 (by decide)),Z1887,Z1887⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z385,(zp true [14,62] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R u87 Z1232 87),(zp true [19,47,62] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2064,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z2064,Z2064⟩,bk107.2.2.2.1.1⟩,⟨⟨Z589,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z589,Z589⟩,⟨(R Z1438 u60 60),(zp true [38,41,62] [] 0 0 (by decide)),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2241 107),(zp false [18,20,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z968 87),(zp true [11,31,62] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.1.1.2.2.1,(zp false [39,53,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z268 u22 22),(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1134 86),(zp true [14,26,38] [] 0 0 (by decide)),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1962,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,(R u126 (R u86 (zu 53 1 [61,37,21] (by decide)) 86) 126)⟩,⟨⟨Z401,(zp true [28,31] [32] 0 1 (by decide)),Z401,Z401⟩,⟨(R Z1305 u90 90),(zp true [26,38,62] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2096 u120 120),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,19,62] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1510,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1510,Z1510⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [20,24,53] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 44 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z999,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1782,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z1782,Z1782⟩,bk113.1.2.2.1.1⟩,⟨⟨(R Z321 u23 23),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1177 87),(zp true [14,35,38] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1993,(zp false [9,23,30] [] 0 0 (by decide)),Z1993,Z1993⟩,(R u64 (R u56 (zu 55 0 [54,63,39] (by decide)) 56) 64)⟩,⟨⟨Z472,(zp true [31,47] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R u26 Z1322 26),(zp true [28,41,47] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2179,(zp false [17,18,54] [] 0 0 (by decide)),Z2179,Z2179⟩,(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128)⟩,⟨⟨Z724,(zp true [7,35,38] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1573,(zp false [24,39] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.1.2.2.1,(zp false [23,29,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨Z172,(m.conC 0 (by decide)),Z172,Z172⟩,⟨Z1022,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z1864,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1864,Z1864⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Z354,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z354,Z354⟩,⟨(R u87 Z1193 87),(zp true [19,28,31] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2046,(zp false [9,29,54] [] 0 0 (by decide)),Z2046,Z2046⟩,bk113.2.2.2.2.1.2⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [38,47] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1398,(zp true [31,41,62] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z809,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z809,Z809⟩,⟨Z1605,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z1605,Z1605⟩,⟨bk45.2.1.2.1.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 11 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,26,41] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u64 Z1632 64),(zp false [3,17,29] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2484 u128 128),(zp false [29,30,57] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,28] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u86 Z1077 86),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨bk45.1.1.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z389,(zp true [19,47] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R u86 Z1239 86),(zp true [26,28,47] [] 0 0 (by decide)),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u56 Z2068 56),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z593,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨Z1470,(zp false [3,39] [40] 1 0 (by decide)),Z1470,Z1470⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 38 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z982,(zp true [11,37,41] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.1.1.2.2.2.1⟩,⟨⟨(R Z272 u22 22),(zp true [11,28] [32] 0 1 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1138 86),(zp true [14,28,31] [] 0 0 (by decide)),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1967,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z1967,Z1967⟩,(R u87 (zu 54 1 [52,38,22] (by decide)) 87)⟩,⟨⟨Z405,(zp true [28,41] [32] 0 1 (by decide)),Z405,Z405⟩,⟨(R u26 Z1310 26),(zp true [28,31,35] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2101 u120 120),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,26,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1516,(zp false [9,53] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1003,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.1.2.2.2.2.1⟩,⟨⟨Z330,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z330,Z330⟩,⟨(R u87 Z1181 87),(zp true [14,37,41] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2006,(zp false [9,24,29] [] 0 0 (by decide)),Z2006,Z2006⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨Z500,(zp true [31,62] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R u26 Z1326 26),(zp true [31,35,38] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2200,(zp false [17,23,39] [] 0 0 (by decide)),Z2200,Z2200⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [7,37,38] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1579,(zp false [29,53] [46] 0 1 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.2.1.1,(zp false [23,29,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 62 1 (by decide)),Z176,Z176⟩,⟨Z1031,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1873,(zp false [5,9,29] [] 0 0 (by decide)),Z1873,Z1873⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z360,(zp true [14,28] [16] 1 0 (by decide)),Z360,Z360⟩,⟨(R u87 Z1197 87),(zp true [19,31,37] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,(zp false [9,30,57] [] 0 0 (by decide)),Z2050,Z2050⟩,(R u126 (R u124 (zu 57 1 [56,59,61] (by decide)) 124) 126)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [41,62] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1410 u92 92),(zp true [35,37,47] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z813,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z813,Z813⟩,⟨(R u87 Z1609 87),(zp false [3,9,17] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk109.2.1.2.2.1,(zp false [24,29,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 25 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
