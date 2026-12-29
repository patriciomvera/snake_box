import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s31908 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 212253) (lf 3589) (lf 3589)) (node (lf 8194894349) (lf 20417886232) (lf 8194894349) (lf 8194894349)) (node (lf 64843431) (lf 15421648453716) (lf 64843431) (lf 64843431)) (node (lf 111303) (lf 11428946791444) (lf 111303) (lf 111303))) (node (node (lf 9808654857) (lf 200005) (lf 9808654857) (lf 9808654857)) (node (lf 5299825134215644166) (lf 27669322780) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740697631) (lf 14523474927652) (lf 8740697631) (lf 8740697631)) (node (lf 30257029793) (lf 13079559568426) (lf 30257029793) (lf 30257029793))) (node (node (lf 4866635141830415366) (lf 199555) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8199096845) (lf 14177450105886) (lf 8199096845) (lf 8199096845)) (node (lf 31327621829) (lf 6273006981097480) (lf 31327621829) (lf 31327621829)) (node (lf 119401) (lf 8174891259944998) (lf 119401) (lf 119401))) (node (node (lf 76309) (lf 30089969699) (lf 76309) (lf 76309)) (node (lf 23801712784) (lf 30096277550) (lf 23801712784) (lf 23801712784)) (node (lf 10892384841) (lf 14315162738700) (lf 10892384841) (lf 10892384841)) (lf 16868812368052))) (node (node (node (lf 75403) (lf 208165) (lf 75403) (lf 75403)) (node (lf 25677872791) (lf 12527377345560) (lf 25677872791) (lf 25677872791)) (node (lf 8471737899) (lf 15971274248200) (lf 8471737899) (lf 8471737899)) (node (lf 31769177) (lf 6203876797598740) (lf 31769177) (lf 31769177))) (node (node (lf 7047339141565572) (lf 210255) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14105727525) (lf 14593515615260) (lf 14105727525) (lf 14105727525)) (node (lf 17071665) (lf 14523476500522) (lf 17071665) (lf 17071665)) (node (lf 118501) (lf 15966851354674) (lf 118501) (lf 118501))) (node (node (lf 10876100109) (lf 21917397016) (lf 10876100109) (lf 10876100109)) (node (lf 45435533) (lf 15415736565800) (lf 45435533) (lf 45435533)) (node (lf 54368971) (lf 8174062599686152) (lf 54368971) (lf 54368971)) (node (lf 28087851) (lf 8386822664648746) (lf 28087851) (lf 28087851))) (node (node (lf 28628560517) (lf 10464699887632) (lf 28628560517) (lf 28628560517)) (node (lf 8527424343074466) (lf 12806281786422) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 25469513) (lf 6907838048785420) (lf 25469513) (lf 25469513)) (lf 126142))) (node (node (node (lf 18106885) (lf 210223) (lf 18106885) (lf 18106885)) (node (lf 15414813339792) (lf 11840967949340) (lf 15414813339792) (lf 15414813339792)) (node (lf 25684698779) (lf 14521858541582) (lf 25684698779) (lf 25684698779)) (node (lf 42571) (lf 8597238751192084) (lf 42571) (lf 42571))) (node (node (lf 44906123) (lf 221531) (lf 44906123) (lf 44906123)) (node (lf 44386953) (lf 15420568410140) (lf 44386953) (lf 44386953)) (node (lf 8036632798268098) (lf 14526162962482) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 117349) (lf 6274247689784356) (lf 117349) (lf 117349))) (node (node (lf 23794622089) (lf 26216529960) (lf 23794622089) (lf 23794622089)) (node (lf 8468059663) (lf 7894104281216044) (lf 8468059663) (lf 8468059663)) (node (lf 54893259) (lf 6697968228399112) (lf 54893259) (lf 54893259)) (node (lf 62772943) (lf 8177091625394224) (lf 62772943) (lf 62772943))) (node (node (lf 41758343) (lf 11564216242192) (lf 41758343) (lf 41758343)) (node (lf 10844766129644564) (lf 15418152484922) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 15421268398224) (lf 7331287467587596) (lf 15421268398224) (lf 15421268398224)) (lf 209815))) (node (node (node (lf 10235399) (lf 219447) (lf 10235399) (lf 10235399)) (node (lf 5263726381305709572) (lf 15415736553500) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8740170269) (lf 14525349788692) (lf 8740170269) (lf 8740170269)) (node (lf 25475613) (lf 13078754262052) (lf 25475613) (lf 25475613))) (node (node (lf 23257750149) (lf 211313) (lf 23257750149) (lf 23257750149)) (node (lf 25144153739) (lf 12390729017374) (lf 25144153739) (lf 25144153739)) (node (lf 14112034373) (lf 16798746208360) (lf 14112034373) (lf 14112034373)) (node (lf 60132005) (lf 6626916047021092) (lf 60132005) (lf 60132005))) (node (node (lf 7329364009621640) (lf 24470388790) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 8737021457) (lf 24190674990) (lf 8737021457) (lf 8737021457)) (node (lf 6020121941324106766) (lf 6624438924614668) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 30729779) (lf 8389848737566780) (lf 30729779) (lf 30729779))) (node (node (lf 40184457) (lf 13763241607184) (lf 40184457) (lf 40184457)) (node (lf 8597930391455892) (lf 14596199980096) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 29718055573) (lf 16376747580430) (lf 29718055573) (lf 29718055573)) (lf 215313)))) (node (node (node (node (lf 9739) (lf 220445) (lf 9739) (lf 9739)) (node (lf 9998691925767180) (lf 10878095211544) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8668436843023510) (lf 14521856968712) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126675) (lf 12940775290900) (lf 126675) (lf 126675))) (node (node (lf 20573393543) (lf 209221) (lf 20573393543) (lf 20573393543)) (node (lf 15829951401634) (lf 12805997094940) (lf 15829951401634) (lf 15829951401634)) (node (lf 8471211567) (lf 14526159292452) (lf 8471211567) (lf 8471211567)) (node (lf 30256771232) (lf 16378094476330) (lf 30256771232) (lf 30256771232))) (node (node (lf 21378702983) (lf 21915252752) (lf 21378702983) (lf 21378702983)) (node (lf 23801976461) (lf 11842330056744) (lf 23801976461) (lf 23801976461)) (node (lf 31329723081) (lf 11428943645704) (lf 31329723081) (lf 31329723081)) (node (lf 16267907625) (lf 8175715893671974) (lf 16267907625) (lf 16267907625))) (node (node (lf 11416121877) (lf 42790976) (lf 11416121877) (lf 11416121877)) (node (lf 91699) (lf 12806013350964) (lf 91699) (lf 91699)) (node (lf 13040393801) (lf 6203738284902412) (lf 13040393801) (lf 13040393801)) (lf 64874167))) (node (node (node (lf 99987) (lf 204071) (lf 99987) (lf 99987)) (node (lf 11016497343630) (lf 14039194304536) (lf 11016497343630) (lf 11016497343630)) (node (lf 8471209515) (lf 14519710525452) (lf 8471209515) (lf 8471209515)) (node (lf 31765017) (lf 6626364143719444) (lf 31765017) (lf 31765017))) (node (node (lf 7048439728771716) (lf 218447) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 44388005) (lf 27400372252) (lf 44388005) (lf 44388005)) (node (lf 101059) (lf 14526160865322) (lf 101059) (lf 101059)) (node (lf 117411) (lf 13494292351036) (lf 117411) (lf 117411))) (node (node (lf 6581131785) (lf 17596444) (lf 6581131785) (lf 6581131785)) (node (lf 8468586027) (lf 12392604916780) (lf 8468586027) (lf 8468586027)) (node (lf 61707915) (lf 8174200038640648) (lf 61707915) (lf 61707915)) (node (lf 62772939) (lf 8177090820087850) (lf 62772939) (lf 62772939))) (node (node (lf 14588969297028) (lf 10877012555792) (lf 14588969297028) (lf 14588969297028)) (node (lf 92725) (lf 14592978747446) (lf 92725) (lf 92725)) (node (lf 30253883085) (lf 8596687921632268) (lf 30253883085) (lf 30253883085)) (lf 62017))) (node (node (node (lf 51712645) (lf 201009) (lf 51712645) (lf 51712645)) (node (lf 22051) (lf 13765120637980) (lf 22051) (lf 22051)) (node (lf 13081982624922) (lf 14525079779342) (lf 13081982624922) (lf 13081982624922)) (node (lf 63003) (lf 6909213512072212) (lf 63003) (lf 63003))) (node (node (lf 10342373899) (lf 215393) (lf 10342373899) (lf 10342373899)) (node (lf 61170345) (lf 27680349212) (lf 61170345) (lf 61170345)) (node (lf 8036632797480068) (lf 16795918985266) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722629) (lf 6204153822991396) (lf 30722629) (lf 30722629))) (node (node (lf 28097979023) (lf 23128240172) (lf 28097979023) (lf 28097979023)) (node (lf 14914706983) (lf 14179318136876) (lf 14914706983) (lf 14914706983)) (node (lf 54893253) (lf 8386818101245960) (lf 54893253) (lf 54893253)) (node (lf 29151825) (lf 7331292567861298) (lf 29151825) (lf 29151825))) (node (node (lf 19244814706696) (lf 11839108831248) (lf 19244814706696) (lf 19244814706696)) (node (lf 64318131) (lf 14181208202298) (lf 64318131) (lf 64318131)) (node (lf 109267) (lf 7331424906542092) (lf 109267) (lf 109267)) (lf 200969))) (node (node (node (lf 39657095) (lf 203069) (lf 39657095) (lf 39657095)) (node (lf 30783394469) (lf 12530044393500) (lf 30783394469) (lf 30783394469)) (node (lf 11122667829094444) (lf 28363014180) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 59095765) (lf 16789606033444) (lf 59095765) (lf 59095765))) (node (node (lf 14038137640068) (lf 218023) (lf 14038137640068) (lf 14038137640068)) (node (lf 8245948021818506) (lf 12528182651934) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 10890807817) (lf 5990982246471688) (lf 10890807817) (lf 10890807817)) (node (lf 29150759) (lf 6909078220601380) (lf 29150759) (lf 29150759))) (node (node (lf 7330465535301768) (lf 25007259706) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 12868137) (lf 24981304366) (lf 12868137) (lf 12868137)) (node (lf 28105873039) (lf 6202638773266444) (lf 28105873039) (lf 28105873039)) (node (lf 16937804211378) (lf 8389851421921360) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 7610840062175368) (lf 15412515340304) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 10915272581735462) (lf 28485658688) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 8600134121530516) (lf 6626363338413070) (lf 8600134121530516) (lf 8600134121530516)) (lf 198933)))) (node (node (node (node (lf 71301) (lf 217375) (lf 71301) (lf 71301)) (node (lf 10069194215795726) (lf 7470652178059288) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 47534745) (lf 14523736024072) (lf 47534745) (lf 47534745)) (node (lf 126615) (lf 5851895635134484) (lf 126615) (lf 126615))) (node (node (lf 20573393541) (lf 216393) (lf 20573393541) (lf 20573393541)) (node (lf 86569) (lf 24190674972) (lf 86569) (lf 86569)) (node (lf 11193036841708590) (lf 16795915315236) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 54885) (lf 13080364874800) (lf 54885) (lf 54885))) (node (node (lf 7258857692533894) (lf 26210238480) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 49633963) (lf 22580059176) (lf 49633963) (lf 49633963)) (node (lf 8177645701663940) (lf 12940772145160) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31333140680) (lf 6908254392180778) (lf 31333140680) (lf 31333140680))) (node (node (lf 4974931403244577796) (lf 27431596108) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 5516420680164066322) (lf 14592710311988) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 13040393745) (lf 7329638200133644) (lf 13040393745) (lf 13040393745)) (lf 31779433))) (node (node (node (lf 5509637) (lf 203051) (lf 5509637) (lf 5509637)) (node (lf 13078081645710) (lf 20432584728) (lf 13078081645710) (lf 13078081645710)) (node (lf 5660817894048289818) (lf 14523468636172) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59093705) (lf 6626776460582932) (lf 59093705) (lf 59093705))) (node (node (lf 11279883) (lf 214357) (lf 11279883) (lf 11279883)) (node (lf 23800925833) (lf 31490076) (lf 23800925833) (lf 23800925833)) (node (lf 11428729413) (lf 16383600024618) (lf 11428729413) (lf 11428729413)) (node (lf 118435) (lf 16792827258940) (lf 118435) (lf 118435))) (node (node (lf 9575653213215756) (lf 30115938332) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 6589009423) (lf 23116930092) (lf 6589009423) (lf 6589009423)) (node (lf 10891856397) (lf 7330049980126216) (lf 10891856397) (lf 10891856397)) (node (lf 120493) (lf 6697973597108272) (lf 120493) (lf 120493))) (node (node (lf 8139287) (lf 12801165244432) (lf 8139287) (lf 8139287)) (node (lf 7126927893) (lf 14043232376886) (lf 7126927893) (lf 7126927893)) (node (lf 30253883025) (lf 6908250365648908) (lf 30253883025) (lf 30253883025)) (lf 199555))) (node (node (node (lf 43330181) (lf 202035) (lf 43330181) (lf 43330181)) (node (lf 87715) (lf 15414394371100) (lf 87715) (lf 87715)) (node (lf 96829) (lf 16383592684558) (lf 96829) (lf 96829)) (node (lf 113307) (lf 8177087867297812) (lf 113307) (lf 113307))) (node (node (lf 10342373893) (lf 197987) (lf 10342373893) (lf 10342373893)) (node (lf 87595) (lf 11566109970462) (lf 87595) (lf 87595)) (node (lf 19172871) (lf 15971287879740) (lf 19172871) (lf 19172871)) (node (lf 64344805) (lf 8174478674646052) (lf 64344805) (lf 64344805))) (node (node (lf 23798817421) (lf 51150894) (lf 23798817421) (lf 23798817421)) (node (lf 90673) (lf 7472853885685804) (lf 90673) (lf 90673)) (node (lf 58038981) (lf 8176261622958088) (lf 58038981) (lf 58038981)) (node (lf 29139505) (lf 8599304362041394) (lf 29139505) (lf 29139505))) (node (node (lf 19253271211016) (lf 15412515331088) (lf 19253271211016) (lf 19253271211016)) (node (lf 49638037) (lf 14183076237376) (lf 49638037) (lf 49638037)) (node (lf 109141) (lf 8177086793555980) (lf 109141) (lf 109141)) (lf 203021))) (node (node (node (lf 52252295) (lf 209815) (lf 52252295) (lf 52252295)) (node (lf 8034429471640226) (lf 15416273426460) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 25416264365) (lf 28366684210) (lf 25416264365) (lf 25416264365)) (node (lf 113365) (lf 12941583743014) (lf 113365) (lf 113365))) (node (node (lf 14041896524420) (lf 207221) (lf 14041896524420) (lf 14041896524420)) (node (lf 8200149547) (lf 13765120655390) (lf 8200149547) (lf 8200149547)) (node (lf 5912387393181747208) (lf 7327988395808776) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 61198023) (lf 8597928093448228) (lf 61198023) (lf 61198023))) (node (node (lf 13380115) (lf 26221277242) (lf 13380115) (lf 13380115)) (node (lf 8737018385) (lf 27669332014) (lf 8737018385) (lf 8737018385)) (node (lf 32132404879) (lf 8595176093132812) (lf 32132404879) (lf 32132404879)) (lf 16271059509)) (node (node (lf 15482395) (lf 7472850127589392) (lf 15482395) (lf 15482395)) (node (lf 50163379) (lf 14045648296008) (lf 50163379) (lf 50163379)) (node (lf 45639) (lf 6697969033705486) (lf 45639) (lf 45639)) (lf 208149)))) (node (node (node (node (lf 71303) (lf 199973) (lf 71303) (lf 71303)) (node (lf 5155429569463331854) (lf 20432575512) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 47796376) (lf 14311926571016) (lf 47796376) (lf 47796376)) (node (lf 23374409) (lf 6625951826855956) (lf 23374409) (lf 23374409))) (node (node (lf 27017945737) (lf 215373) (lf 27017945737) (lf 27017945737)) (node (lf 6587436553) (lf 15417615608860) (lf 6587436553) (lf 6587436553)) (node (lf 50163359) (lf 14525354507302) (lf 50163359) (lf 50163359)) (node (lf 58987) (lf 16378899782704) (lf 58987) (lf 58987))) (node (node (lf 14177456166022) (lf 13425302336536) (lf 14177456166022) (lf 14177456166022)) (node (lf 46488229) (lf 13766462832680) (lf 46488229) (lf 46488229)) (node (lf 8177645701663880) (lf 6203737748031496) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 31333126312) (lf 6697972791801898) (lf 31333126312) (lf 31333126312))) (node (node (lf 24333593235) (lf 28505337940) (lf 24333593235) (lf 24333593235)) (node (lf 25146254995) (lf 14180402895924) (lf 25146254995) (lf 25146254995)) (node (lf 10891858449) (lf 6626088192068620) (lf 10891858449) (lf 10891858449)) (lf 113341))) (node (node (node (lf 9705989) (lf 212269) (lf 9705989) (lf 9705989)) (node (lf 30241272465) (lf 14176644799512) (lf 30241272465) (lf 30241272465)) (node (lf 25416263339) (lf 14527763619852) (lf 25416263339) (lf 25416263339)) (node (lf 48733) (lf 8597101312237588) (lf 48733) (lf 48733))) (node (node (lf 53287563) (lf 210263) (lf 53287563) (lf 53287563)) (node (lf 31317118601) (lf 15420031537180) (lf 31317118601) (lf 31317118601)) (node (lf 28642218693) (lf 14527773057072) (lf 28642218693) (lf 28642218693)) (node (lf 124611) (lf 15970877886544) (lf 124611) (lf 124611))) (node (node (lf 21647138445) (lf 26213908510) (lf 21647138445) (lf 21647138445)) (node (lf 14911036943) (lf 12530047020076) (lf 14911036943) (lf 14911036943)) (node (lf 11686719445829644) (lf 7330462296989704) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 105133) (lf 8386823469955120) (lf 105133) (lf 105133))) (node (node (lf 41759383) (lf 14175560022032) (lf 41759383) (lf 41759383)) (node (lf 15719492133) (lf 13768878751802) (lf 15719492133) (lf 15719492133)) (node (lf 30253879953) (lf 8597100238495756) (lf 30253879953) (lf 30253879953)) (lf 203659))) (node (node (node (lf 69127) (lf 219445) (lf 69127) (lf 69127)) (node (lf 5262036981152760836) (lf 12804386476060) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8202775085) (lf 14522128550932) (lf 8202775085) (lf 8202775085)) (node (lf 29583053978) (lf 11704364717092) (lf 29583053978) (lf 29583053978))) (node (node (lf 4830535838627795972) (lf 201065) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 5370334616419582986) (lf 12528165346334) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 60661447) (lf 16383605267518) (lf 60661447) (lf 60661447)) (node (lf 117445) (lf 6626778608066596) (lf 117445) (lf 117445))) (node (node (lf 28093784713) (lf 24201953332) (lf 28093784713) (lf 28093784713)) (node (lf 12869165) (lf 14591646017580) (lf 12869165) (lf 12869165)) (node (lf 106063) (lf 11014211902476) (lf 106063) (lf 106063)) (node (lf 41521) (lf 8176268602279996) (lf 41521) (lf 41521))) (node (node (lf 42283671) (lf 12526288923664) (lf 42283671) (lf 42283671)) (node (lf 64318101) (lf 14183613110336) (lf 64318101) (lf 64318101)) (node (lf 6128138514200037396) (lf 12116139991054) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 197903))) (node (node (node (lf 3359904261) (lf 219457) (lf 3359904261) (lf 3359904261)) (node (lf 85543) (lf 24979725340) (lf 85543) (lf 85543)) (node (lf 25416001708) (lf 31999213678) (lf 25416001708) (lf 25416001708)) (node (lf 48671) (lf 16789874468902) (lf 48671) (lf 48671))) (node (node (lf 10611335695) (lf 214393) (lf 10611335695) (lf 10611335695)) (node (lf 8199099917) (lf 15414394388510) (lf 8199099917) (lf 8199099917)) (node (lf 31325523653) (lf 6624438387743752) (lf 31325523653) (lf 31325523653)) (node (lf 62770855) (lf 6204154091426854) (lf 62770855) (lf 62770855))) (node (node (lf 40709779) (lf 27431573568) (lf 40709779) (lf 40709779)) (node (lf 5478632320136138768) (lf 26875039790) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 16383207117966) (lf 12116139466764) (lf 16383207117966) (lf 16383207117966)) (lf 64349877)) (node (node (lf 49100435) (lf 14175571057680) (lf 49100435) (lf 49100435)) (node (lf 50163367) (lf 14595940984908) (lf 50163367) (lf 50163367)) (node (lf 36375) (lf 8386818906552334) (lf 36375) (lf 36375)) (lf 217369))))) (node (node (node (node (node (lf 5637) (lf 215325) (lf 5637) (lf 5637)) (node (lf 9996488740972556) (lf 13764315330584) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25683650215) (lf 14518904167432) (lf 25683650215) (lf 25683650215)) (node (lf 126681) (lf 11703824700436) (lf 126681) (lf 126681))) (node (node (lf 4757210232804084740) (lf 202053) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5299825683971458054) (lf 28476202012) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740695599) (lf 14523743364132) (lf 8740695599) (lf 8740695599)) (node (lf 30255981217) (lf 13491876431914) (lf 30255981217) (lf 30255981217))) (node (node (lf 4866635143709463558) (lf 201607) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 10559441249522700) (lf 14589766969374) (lf 10559441249522700) (lf 10559441249522700)) (node (lf 28104297097) (lf 6624850704607240) (lf 28104297097) (lf 28104297097)) (node (lf 31773257) (lf 8597241167111206) (lf 31773257) (lf 31773257))) (node (node (lf 3898878483) (lf 30107549760) (lf 3898878483) (lf 3898878483)) (node (lf 46487696) (lf 12531120761908) (lf 46487696) (lf 46487696)) (node (lf 13040393805) (lf 15964430192652) (lf 13040393805) (lf 13040393805)) (lf 126583))) (node (node (node (lf 83595) (lf 197927) (lf 83595) (lf 83595)) (node (lf 25677872783) (lf 12802240574488) (lf 25677872783) (lf 25677872783)) (node (lf 8202774059) (lf 16383591111688) (lf 8202774059) (lf 8202774059)) (node (lf 25473561) (lf 6274245542300692) (lf 25473561) (lf 25473561))) (node (node (lf 7048438653193348) (lf 213327) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14103628297) (lf 15418152481820) (lf 14103628297) (lf 14103628297)) (node (lf 17070641) (lf 14523744937002) (lf 17070641) (lf 17070641)) (node (lf 120549) (lf 16379168218162) (lf 120549) (lf 120549))) (node (node (lf 6581132809) (lf 26212364312) (lf 6581132809) (lf 6581132809)) (node (lf 49633933) (lf 22580068392) (lf 49633933) (lf 49633933)) (node (lf 53843595) (lf 6203875186985992) (lf 53843595) (lf 53843595)) (node (lf 122603) (lf 8175853869497386) (lf 122603) (lf 122603))) (node (node (lf 28635902613) (lf 10464704606224) (lf 28635902613) (lf 28635902613)) (node (lf 8527149196461202) (lf 13768341880886) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 21271057) (lf 7330050516997132) (lf 21271057) (lf 21271057)) (lf 122046))) (node (node (node (lf 37032581) (lf 216367) (lf 37032581) (lf 37032581)) (node (lf 30107054224) (lf 12390725860380) (lf 30107054224) (lf 30107054224)) (node (lf 25684694683) (lf 14522126978062) (lf 25684694683) (lf 25684694683)) (node (lf 42523) (lf 7331288541329428) (lf 42523) (lf 42523))) (node (node (lf 53302923) (lf 207763) (lf 53302923) (lf 53302923)) (node (lf 61166245) (lf 27411912732) (lf 61166245) (lf 61166245)) (node (lf 7473132551373956) (lf 14527773581362) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30724709) (lf 6626091413294116) (lf 30724709) (lf 30724709))) (node (node (lf 28089589385) (lf 15419379335208) (lf 28089589385) (lf 28089589385)) (node (lf 14914706987) (lf 12804939609132) (lf 14914706987) (lf 14914706987)) (node (lf 53843653) (lf 6909074462504968) (lf 53843653) (lf 53843653)) (node (lf 62770895) (lf 8599304093605936) (lf 62770895) (lf 62770895))) (node (node (lf 48053911) (lf 7470651104317456) (lf 48053911) (lf 48053911)) (node (lf 49638067) (lf 24995987514) (lf 49638067) (lf 49638067)) (node (lf 15421267873936) (lf 8175712404011020) (lf 15421267873936) (lf 15421267873936)) (lf 220075))) (node (node (node (lf 37556871) (lf 210235) (lf 37556871) (lf 37556871)) (node (lf 24338846373) (lf 22580056092) (lf 24338846373) (lf 24338846373)) (node (lf 8740166173) (lf 15971277393940) (lf 8740166173) (lf 8740166173)) (node (lf 24422989) (lf 13491071125540) (lf 24422989) (lf 24422989))) (node (node (lf 27552717445) (lf 213361) (lf 27552717445) (lf 27552717445)) (node (lf 12804953031818) (lf 12390743697438) (lf 12804953031818) (lf 12804953031818)) (node (lf 9816541705) (lf 16799551514734) (lf 9816541705) (lf 9816541705)) (node (lf 118375) (lf 6697284791723044) (lf 118375) (lf 118375))) (node (node (lf 7330463521249416) (lf 26220199990) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 17064495) (lf 12806265531438) (lf 17064495) (lf 17064495)) (node (lf 6020685853485732878) (lf 7328126371634188) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64875251) (lf 8600954971672636) (lf 64875251) (lf 64875251))) (node (node (lf 56963733) (lf 14038120562704) (lf 56963733) (lf 56963733)) (node (lf 93751) (lf 15420836846656) (lf 93751) (lf 93751)) (node (lf 32939281045) (lf 6625951021549582) (lf 32939281045) (lf 32939281045)) (lf 216337)))) (node (node (node (node (lf 34315) (lf 210207) (lf 34315) (lf 34315)) (node (lf 5119330265992800268) (lf 7188490004479000) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 48065193) (lf 14522125405192) (lf 48065193) (lf 48065193)) (node (lf 108183) (lf 14315164835860) (lf 108183) (lf 108183))) (node (node (lf 22720877191) (lf 211273) (lf 22720877191) (lf 22720877191)) (node (lf 15828072088710) (lf 24175994908) (lf 15828072088710) (lf 15828072088710)) (node (lf 8471211551) (lf 14527769911332) (lf 8471211551) (lf 8471211551)) (node (lf 30256767136) (lf 16790411339818) (lf 30256767136) (lf 30256767136))) (node (node (lf 27821153927) (lf 19344930832) (lf 27821153927) (lf 27821153927)) (node (lf 46488235) (lf 12392068045864) (lf 46488235) (lf 46488235)) (node (lf 29180138121) (lf 11703821554696) (lf 29180138121) (lf 29180138121)) (node (lf 6489412817325690920) (lf 8386822127777830) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 11422413333) (lf 51179584) (lf 11422413333) (lf 11422413333)) (node (lf 7933291059) (lf 13768073445428) (lf 7933291059) (lf 7933291059)) (node (lf 21274185) (lf 6274107029604364) (lf 21274185) (lf 21274185)) (lf 126695))) (node (node (node (lf 6836920372497540) (lf 207143) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 13078217176214) (lf 14176633782296) (lf 13078217176214) (lf 13078217176214)) (node (lf 5658706694147429402) (lf 28361955340) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 59093717) (lf 8174476527162388) (lf 59093717) (lf 59093717))) (node (node (lf 71179) (lf 221519) (lf 71179) (lf 71179)) (node (lf 22726658697) (lf 27669331996) (lf 22726658697) (lf 22726658697)) (node (lf 102083) (lf 14527771484202) (lf 102083) (lf 102083)) (node (lf 120551) (lf 14318926078012) (lf 120551) (lf 120551))) (node (node (lf 10876099081) (lf 51150876) (lf 10876099081) (lf 10876099081)) (node (lf 6589011471) (lf 12804923350060) (lf 6589011471) (lf 6589011471)) (node (lf 8247326714725514) (lf 6204150064894984) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772907) (lf 8389846321647658) (lf 62772907) (lf 62772907))) (node (node (lf 14592728181394) (lf 11564209944592) (lf 14592728181394) (lf 14592728181394)) (node (lf 8201201189) (lf 15417615614006) (lf 8201201189) (lf 8201201189)) (node (lf 28105874065) (lf 6274931663331340) (lf 28105874065) (lf 28105874065)) (lf 31769153))) (node (node (node (lf 39131781) (lf 207153) (lf 39131781) (lf 39131781)) (node (lf 26147) (lf 14039999593500) (lf 26147) (lf 26147)) (node (lf 13081982620826) (lf 14525348215822) (lf 13081982620826) (lf 13081982620826)) (node (lf 6237280849675981850) (lf 8175850916707348) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 6047408653) (lf 217441) (lf 6047408653) (lf 6047408653)) (node (lf 31319216777) (lf 28485658652) (lf 31319216777) (lf 31319216777)) (node (lf 101959) (lf 14525360274492) (lf 101959) (lf 101959)) (node (lf 30722597) (lf 6274522567693348) (lf 30722597) (lf 30722597))) (node (node (lf 21647137417) (lf 26217607212) (lf 21647137417) (lf 21647137417)) (node (lf 14910508559) (lf 14591636570156) (lf 14910508559) (lf 14910508559)) (node (lf 28105345677) (lf 8597924335351816) (lf 28105345677) (lf 28105345677)) (node (lf 29151793) (lf 8597929972496434) (lf 29151793) (lf 29151793))) (node (node (lf 9857674860046344) (lf 12526286298128) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 24340417173) (lf 14593525065786) (lf 24340417173) (lf 24340417173)) (node (lf 108227) (lf 7331837223405580) (lf 108227) (lf 108227)) (lf 206089))) (node (node (node (lf 43851399) (lf 205117) (lf 43851399) (lf 43851399)) (node (lf 24338844293) (lf 12804923349020) (lf 24338844293) (lf 24338844293)) (node (lf 11122667829090332) (lf 28363538470) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 59095757) (lf 11704633152550) (lf 59095757) (lf 59095757))) (node (node (lf 7189451020506244) (lf 199029) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 16105366963338) (lf 12803045880862) (lf 16105366963338) (lf 16105366963338)) (node (lf 14112033289) (lf 6202088480577544) (lf 14112033289) (lf 14112033289)) (node (lf 27037223) (lf 7331290688813092) (lf 27037223) (lf 27037223))) (node (node (lf 75283) (lf 14594750326842) (lf 75283) (lf 75283)) (node (lf 8737020433) (lf 24995984430) (lf 8737020433) (lf 8737020433)) (node (lf 32132931271) (lf 6273007517968396) (lf 32132931271) (lf 32132931271)) (node (lf 125557) (lf 8600957656027216) (lf 125557) (lf 125557))) (node (node (lf 79387) (lf 19358842896) (lf 79387) (lf 79387)) (node (lf 10915272581735446) (lf 30096277568) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 8599858840176788) (lf 6626775655276558) (lf 8599858840176788) (lf 8599858840176788)) (lf 202005)))) (node (node (node (node (lf 75397) (lf 218399) (lf 75397) (lf 75397)) (node (lf 10069198377858070) (lf 11840167893016) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 24474898584) (lf 14525078206472) (lf 24474898584) (lf 24474898584)) (node (lf 16934037458070) (lf 5992633124538388) (lf 16934037458070) (lf 16934037458070))) (node (node (lf 22720877189) (lf 221513) (lf 22720877189) (lf 22720877189)) (node (lf 6587436581) (lf 12806265531420) (lf 6587436581) (lf 6587436581)) (node (lf 25684700831) (lf 14522670142502) (lf 25684700831) (lf 25684700831)) (node (lf 58981) (lf 13492681738288) (lf 58981) (lf 58981))) (node (node (lf 14175577117830) (lf 21915299856) (lf 14175577117830) (lf 14175577117830)) (node (lf 45438605) (lf 12392071194664) (lf 45438605) (lf 45438605)) (node (lf 7614145052117128) (lf 14315161690120) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31333140648) (lf 7330466860392490) (lf 31333140648) (lf 31333140648))) (node (node (lf 4974933052512019460) (lf 27700031566) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5516420955041973266) (lf 15417347178548) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 21274129) (lf 8174063136557068) (lf 21274129) (lf 21274129)) (lf 13237654830239832))) (node (node (node (lf 9703941) (lf 204075) (lf 9703941) (lf 9703941)) (node (lf 21650813585) (lf 7472851201331224) (lf 21650813585) (lf 21650813585)) (node (lf 25685227187) (lf 14523737072652) (lf 25685227187) (lf 25685227187)) (node (lf 59093657) (lf 6697145205284884) (lf 59093657) (lf 59093657))) (node (node (lf 37558923) (lf 217429) (lf 37558923) (lf 37558923)) (node (lf 31319216807) (lf 14045636759580) (lf 31319216807) (lf 31319216807)) (node (lf 5840188786643076100) (lf 16795916888106) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124651) (lf 15968461967422) (lf 124651) (lf 124651))) (node (node (lf 9575653213215752) (lf 42790940) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 14911036967) (lf 12392608065580) (lf 14911036967) (lf 14911036967)) (node (lf 12502469133) (lf 8174474916549640) (lf 12502469133) (lf 12502469133)) (node (lf 61708973) (lf 6909079831214128) (lf 61708973) (lf 61708973))) (node (node (lf 14430743) (lf 19344144400) (lf 14430743) (lf 14430743)) (node (lf 15717393957) (lf 14180671331382) (lf 15717393957) (lf 15717393957)) (node (lf 30253882057) (lf 7330462833860620) (lf 30253882057) (lf 30253882057)) (lf 199939))) (node (node (node (lf 51718789) (lf 205107) (lf 51718789) (lf 51718789)) (node (lf 91811) (lf 21237873692) (lf 91811) (lf 91811)) (node (lf 8740173365) (lf 16795909548046) (lf 8740173365) (lf 8740173365)) (node (lf 108235) (lf 8599300335509524) (lf 108235) (lf 108235))) (node (node (lf 10346576397) (lf 202083) (lf 10346576397) (lf 10346576397)) (node (lf 7931189803) (lf 11840973199390) (lf 7931189803) (lf 7931189803)) (node (lf 54366919) (lf 16383604743228) (lf 54366919) (lf 54366919)) (node (lf 61196997) (lf 8385584908751908) (lf 61196997) (lf 61196997))) (node (node (lf 28093784717) (lf 30115938350) (lf 28093784717) (lf 28093784717)) (node (lf 6589012521) (lf 13767012290604) (lf 6589012521) (lf 6589012521)) (node (lf 53840525) (lf 8177086256685064) (lf 53840525) (lf 53840525)) (node (lf 53841) (lf 7331431348993084) (lf 53841) (lf 53841))) (node (node (lf 19253271209992) (lf 19358833680) (lf 19253271209992) (lf 19253271209992)) (node (lf 64322229) (lf 14595394670656) (lf 64322229) (lf 64322229)) (node (lf 15727897109) (lf 6202639041701902) (lf 15727897109) (lf 15727897109)) (lf 204045))) (node (node (node (lf 6977933276680327) (lf 211265) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8033879178167428) (lf 23116929052) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 49641141) (lf 28369305660) (lf 49641141) (lf 49641141)) (node (lf 113357) (lf 14315973287974) (lf 113357) (lf 113357))) (node (node (lf 73231) (lf 203659) (lf 73231) (lf 73231)) (node (lf 6588487181) (lf 14039999610910) (lf 6588487181) (lf 6588487181)) (node (lf 5912387943877872648) (lf 8172413332232200) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61197991) (lf 8598065532402724) (lf 61197991) (lf 61197991))) (node (node (lf 4938833749578622995) (lf 26886312000) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 17064489) (lf 28476211246) (lf 17064489) (lf 17064489)) (node (lf 32132402831) (lf 11291505739788) (lf 32132402831) (lf 32132402831)) (lf 13096848487663668)) (node (node (lf 41760403) (lf 13763254194192) (lf 41760403) (lf 41760403)) (node (lf 48064167) (lf 14595404113992) (lf 48064167) (lf 48064167)) (node (lf 61017) (lf 6909075267811342) (lf 61017) (lf 61017)) (lf 211225)))) (node (node (node (node (lf 75399) (lf 202021) (lf 75399) (lf 75399)) (node (lf 21650814607) (lf 12389923711000) (lf 21650814607) (lf 21650814607)) (node (lf 47272088) (lf 14527762571272) (lf 47272088) (lf 47272088)) (node (lf 31765077) (lf 6696320571557908) (lf 31765077) (lf 31765077))) (node (node (lf 27022140041) (lf 216397) (lf 27022140041) (lf 27022140041)) (node (lf 14105727527) (lf 24459111452) (lf 14105727527) (lf 14105727527)) (node (lf 25684438174) (lf 14526159816742) (lf 25684438174) (lf 25684438174)) (node (lf 54851) (lf 16791216646192) (lf 54851) (lf 54851))) (node (node (lf 74257) (lf 21917368344) (lf 74257) (lf 74257)) (node (lf 49636013) (lf 14041341788200) (lf 49636013) (lf 49636013)) (node (lf 8177645701662856) (lf 6625950216243208) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31332602024) (lf 6909079025907754) (lf 31332602024) (lf 31332602024))) (node (node (lf 28628560531) (lf 30107562080) (lf 28628560531) (lf 28628560531)) (node (lf 32664021683) (lf 14592719759412) (lf 32664021683) (lf 32664021683)) (node (lf 25469517) (lf 6204150601765900) (lf 25469517) (lf 25469517)) (lf 64075964))) (node (node (node (lf 18094597) (lf 216365) (lf 18094597) (lf 18094597)) (node (lf 21650550928) (lf 7895888303269912) (lf 21650550928) (lf 21650550928)) (node (lf 25416263323) (lf 16795909023756) (lf 25416263323) (lf 25416263323)) (node (lf 47691) (lf 6626913899537428) (lf 47691) (lf 47691))) (node (node (lf 40705675) (lf 214359) (lf 40705675) (lf 40705675)) (node (lf 46486181) (lf 26875039772) (lf 46486181) (lf 46486181)) (node (lf 30789702341) (lf 15971284734000) (lf 30789702341) (lf 30789702341)) (node (lf 124579) (lf 16386415975528) (lf 124579) (lf 124579))) (node (node (lf 23794622093) (lf 21918969886) (lf 23794622093) (lf 23794622093)) (node (lf 8468059687) (lf 7893829403307052) (lf 8468059687) (lf 8468059687)) (node (lf 11687544482993164) (lf 8174887233413128) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 31466821804) (lf 7331429738380336) (lf 31466821804) (lf 31466821804))) (node (node (lf 40185479) (lf 19358824464) (lf 40185479) (lf 40185479)) (node (lf 15719492117) (lf 14043757707322) (lf 15719492117) (lf 15719492117)) (node (lf 15421268400328) (lf 8175025209238540) (lf 15421268400328) (lf 15421268400328)) (lf 205711))) (node (node (node (lf 3936775) (lf 210231) (lf 3936775) (lf 3936775)) (node (lf 5263726381306497570) (lf 22565376028) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8202775069) (lf 14522665423892) (lf 8202775069) (lf 8202775069)) (node (lf 113245) (lf 12116681580580) (lf 113245) (lf 113245))) (node (node (lf 4830535840238408708) (lf 207209) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 5372024291182269986) (lf 12803044301854) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 54365831) (lf 15971289976900) (lf 54365831) (lf 54365831)) (node (lf 117413) (lf 7330466055086116) (lf 117413) (lf 117413))) (node (node (lf 28097979017) (lf 15419382480948) (lf 28097979017) (lf 28097979017)) (node (lf 8737021481) (lf 15416279744556) (lf 8737021481) (lf 8737021481)) (node (lf 14919441935) (lf 5780013988191244) (lf 14919441935) (lf 14919441935)) (node (lf 25303558692912) (lf 8177093236006972) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 40185481) (lf 12526303603728) (lf 40185481) (lf 40185481)) (node (lf 25414683285) (lf 14595931543616) (lf 25414683285) (lf 25414683285)) (node (lf 6128983214411523092) (lf 12253578945550) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 206095))) (node (node (node (lf 5509489161) (lf 220481) (lf 5509489161) (lf 5509489161)) (node (lf 7394316839) (lf 16800796) (lf 7394316839) (lf 7394316839)) (node (lf 97855) (lf 32804520052) (lf 97855) (lf 97855)) (node (lf 115297) (lf 12117486886954) (lf 115297) (lf 115297))) (node (node (lf 10615529999) (lf 215971) (lf 10615529999) (lf 10615529999)) (node (lf 8200149541) (lf 21237891102) (lf 8200149541) (lf 8200149541)) (node (lf 28104298121) (lf 7328125834763272) (lf 28104298121) (lf 28104298121)) (node (lf 64868007) (lf 6626366559638566) (lf 64868007) (lf 64868007))) (node (node (lf 47001235) (lf 27700010048) (lf 47001235) (lf 47001235)) (node (lf 23801975441) (lf 27411912750) (lf 23801975441) (lf 23801975441)) (node (lf 16383207115918) (lf 12253578421260) (lf 16383207115918) (lf 16383207115918)) (lf 64342741)) (node (node (lf 49100427) (lf 14587887921168) (lf 49100427) (lf 49100427)) (node (lf 50163351) (lf 15420574711884) (lf 50163351) (lf 50163351)) (node (lf 60951) (lf 8388193296097294) (lf 60951) (lf 60951)) (lf 218393))))) (node (node (node (node (node (lf 5639) (lf 217373) (lf 5639) (lf 5639)) (node (lf 9998687764228108) (lf 14039194286104) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25683650199) (lf 14519709476872) (lf 25683650199) (lf 25683650199)) (node (lf 111255) (lf 12116141563924) (lf 111255) (lf 111255))) (node (node (lf 4758337232222555140) (lf 204101) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5299825684776764422) (lf 31480860) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740695583) (lf 14525085546532) (lf 8740695583) (lf 8740695583)) (node (lf 30256771280) (lf 14316510158890) (lf 30256771280) (lf 30256771280))) (node (node (lf 21378702987) (lf 213919) (lf 21378702987) (lf 21378702987)) (node (lf 10559441249519628) (lf 15414400696350) (lf 10559441249519628) (lf 10559441249519628)) (node (lf 31329718981) (lf 7328538151626760) (lf 31329718981) (lf 31329718981)) (node (lf 31773225) (lf 6697972254930982) (lf 31773225) (lf 31773225))) (node (node (lf 11415071251) (lf 30089971264) (lf 11415071251) (lf 11415071251)) (node (lf 46485648) (lf 12531135441972) (lf 46485648) (lf 46485648)) (node (lf 21274189) (lf 16789063919628) (lf 21274189) (lf 21274189)) (lf 31780407))) (node (node (node (lf 99979) (lf 200999) (lf 99979) (lf 99979)) (node (lf 25677346447) (lf 12802255254552) (lf 25677346447) (lf 25677346447)) (node (lf 8202769947) (lf 16795907975176) (lf 8202769947) (lf 8202769947)) (node (lf 31765065) (lf 8596414117465108) (lf 31765065) (lf 31765065))) (node (node (lf 7048439726935172) (lf 215375) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14105727497) (lf 24995984412) (lf 14105727497) (lf 14105727497)) (node (lf 21998972991536) (lf 14525087119402) (lf 21998972991536) (lf 21998972991536)) (node (lf 124645) (lf 16791485081650) (lf 124645) (lf 124645))) (node (node (lf 10876100105) (lf 26221245468) (lf 10876100105) (lf 10876100105)) (node (lf 6626779844921484) (lf 7472853348814888) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 61710027) (lf 6626087655197704) (lf 61710027) (lf 61710027)) (node (lf 120523) (lf 7331841249937450) (lf 120523) (lf 120523))) (node (node (lf 28635900549) (lf 7469551592681488) (lf 28635900549) (lf 28635900549)) (node (lf 8527424074368146) (lf 14043220836406) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 25469457) (lf 8174475453420556) (lf 25469457) (lf 25469457)) (lf 64609470))) (node (node (node (lf 39129733) (lf 220463) (lf 39129733) (lf 39129733)) (node (lf 18979) (lf 12528165338140) (lf 18979) (lf 18979)) (node (lf 25145726619) (lf 14522663851022) (lf 25145726619) (lf 25145726619)) (node (lf 63051) (lf 8175713477752852) (lf 63051) (lf 63051))) (node (node (lf 7118946179815563) (lf 211297) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 31317117577) (lf 14596199980060) (lf 31317117577) (lf 31317117577)) (node (lf 8036082504795268) (lf 15971285258290) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 27576901) (lf 8174203796737060) (lf 27576901) (lf 27576901))) (node (node (lf 23798817423) (lf 23128202284) (lf 23798817423) (lf 23798817423)) (node (lf 14910510607) (lf 13766999703596) (lf 14910510607) (lf 14910510607)) (node (lf 27567950477) (lf 7331286930716680) (lf 27567950477) (lf 27567950477)) (node (lf 32139496654) (lf 8389847126954032) (lf 32139496654) (lf 32139496654))) (node (node (lf 6414433838244998) (lf 11839094151184) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 47539877) (lf 7472855764734010) (lf 47539877) (lf 47539877)) (node (lf 43603) (lf 8386818638116876) (lf 43603) (lf 43603)) (lf 222127))) (node (node (node (lf 39654023) (lf 212283) (lf 39654023) (lf 39654023)) (node (lf 23264053893) (lf 23097530396) (lf 23264053893) (lf 23264053893)) (node (lf 8201198109) (lf 16383594257428) (lf 8201198109) (lf 8201198109)) (node (lf 24422941) (lf 14315704852516) (lf 24422941) (lf 24422941))) (node (node (lf 27560059533) (lf 215409) (lf 27560059533) (lf 27560059533)) (node (lf 16105367230114) (lf 6556821374921758) (lf 16105367230114) (lf 16105367230114)) (node (lf 14112034313) (lf 5005819820644360) (lf 14112034313) (lf 14112034313)) (node (lf 29151847) (lf 7330603494040612) (lf 29151847) (lf 29151847))) (node (node (lf 7330465535302796) (lf 15419383005238) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 12869137) (lf 24444431406) (lf 12869137) (lf 12869137)) (node (lf 6020685853485730830) (lf 11015017211916) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64349875) (lf 8177094309748804) (lf 64349875) (lf 64349875))) (node (node (lf 42283657) (lf 14175560040464) (lf 42283657) (lf 42283657)) (node (lf 8470160935) (lf 27680349248) (lf 8470160935) (lf 8470160935)) (node (lf 8600134121530564) (lf 6626088460504078) (lf 8600134121530564) (lf 8600134121530564)) (lf 220433)))) (node (node (node (node (lf 4650039322884967428) (lf 213279) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 9998691925764108) (lf 10878109891608) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 48065177) (lf 14522662278152) (lf 48065177) (lf 48065177)) (node (lf 126663) (lf 15964432289812) (lf 126663) (lf 126663))) (node (node (lf 27017941639) (lf 213321) (lf 27017941639) (lf 27017941639)) (node (lf 8104935117636742) (lf 14180391872540) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8471207455) (lf 15971281588260) (lf 8471207455) (lf 8471207455)) (node (lf 30255718560) (lf 12255731147824) (lf 30255718560) (lf 30255718560))) (node (node (lf 27824824975) (lf 26210220048) (lf 27824824975) (lf 27824824975)) (node (lf 23264578189) (lf 22565379112) (lf 23264578189) (lf 23264578189)) (node (lf 31327621769) (lf 12116138418184) (lf 31327621769) (lf 31327621769)) (node (lf 31333388969) (lf 6274935689863210) (lf 31333388969) (lf 31333388969))) (node (node (lf 11422415381) (lf 26894725192) (lf 11422415381) (lf 11422415381)) (node (lf 5514450355327091730) (lf 14042952400948) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 10892382737) (lf 6625950753114124) (lf 10892382737) (lf 10892382737)) (lf 126647))) (node (node (node (lf 68101) (lf 197931) (lf 68101) (lf 68101)) (node (lf 13078217176206) (lf 14588952215576) (lf 13078217176206) (lf 13078217176206)) (node (lf 5660817894048293930) (lf 14521858017292) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56994505) (lf 8596688995374100) (lf 56994505) (lf 56994505))) (node (node (lf 3938827) (lf 211285) (lf 3938827) (lf 3938827)) (node (lf 31317118629) (lf 28476211228) (lf 31317118629) (lf 31317118629)) (node (lf 104131) (lf 15965762922026) (lf 104131) (lf 104131)) (node (lf 124647) (lf 15968193531964) (lf 124647) (lf 124647))) (node (node (lf 10884489741) (lf 27423184924) (lf 10884489741) (lf 10884489741)) (node (lf 14911036971) (lf 23102250028) (lf 14911036971) (lf 14911036971)) (node (lf 105037) (lf 6626362533106696) (lf 105037) (lf 105037)) (node (lf 61707947) (lf 6626917657633840) (lf 61707947) (lf 61707947))) (node (node (lf 14592727393412) (lf 11839088900112) (lf 14592727393412) (lf 14592727393412)) (node (lf 8201201173) (lf 24459116598) (lf 8201201173) (lf 8201201173)) (node (lf 30253883081) (lf 6626775386841100) (lf 30253883081) (lf 30253883081)) (lf 49729))) (node (node (node (lf 43326085) (lf 197939) (lf 43326085) (lf 43326085)) (node (lf 84643) (lf 14177439071260) (lf 84643) (lf 84643)) (node (lf 12944407090330) (lf 15962004825614) (lf 12944407090330) (lf 12944407090330)) (node (lf 113363) (lf 8598063384919060) (lf 113363) (lf 113363))) (node (node (lf 10342375949) (lf 220075) (lf 10342375949) (lf 10342375949)) (node (lf 61166217) (lf 30096277532) (lf 61166217) (lf 61166217)) (node (lf 20746823) (lf 14526165583932) (lf 20746823) (lf 20746823)) (node (lf 26511909) (lf 6626366291203108) (lf 26511909) (lf 26511909))) (node (node (lf 23794621065) (lf 25007256622) (lf 23794621065) (lf 23794621065)) (node (lf 5444222897855681550) (lf 15416273436716) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 58041037) (lf 7331424369671176) (lf 58041037) (lf 58041037)) (node (lf 56913) (lf 8598067411450930) (lf 56913) (lf 56913))) (node (node (lf 19253271211028) (lf 12801165253648) (lf 19253271211028) (lf 19253271211028)) (node (lf 32930883237) (lf 15418158792762) (lf 32930883237) (lf 32930883237)) (node (lf 124627) (lf 8176262159829004) (lf 124627) (lf 124627)) (lf 208137))) (node (node (node (lf 52240007) (lf 207165) (lf 52240007) (lf 52240007)) (node (lf 30783396517) (lf 23102248988) (lf 30783396517) (lf 30783396517)) (node (lf 11122461266434076) (lf 28364587050) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 115421) (lf 12116950016038) (lf 115421) (lf 115421))) (node (node (lf 14041896524426) (lf 202101) (lf 14041896524426) (lf 14041896524426)) (node (lf 88621) (lf 7471889933956126) (lf 88621) (lf 88621)) (node (lf 14114132489) (lf 6624300948789256) (lf 14114132489) (lf 14114132489)) (node (lf 62771943) (lf 8175715625236516) (lf 62771943) (lf 62771943))) (node (node (lf 6040083) (lf 15419384053818) (lf 6040083) (lf 6040083)) (node (lf 17064493) (lf 26862452782) (lf 17064493) (lf 17064493)) (node (lf 32132931215) (lf 6624851241478156) (lf 32132931215) (lf 32132931215)) (lf 16271074901)) (node (node (lf 8141339) (lf 7191375148781584) (lf 8141339) (lf 8141339)) (node (lf 10915272581729302) (lf 7262026287585352) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 8600133718083732) (lf 7330463102296078) (lf 8600133718083732) (lf 8600133718083732)) (lf 205077)))) (node (node (node (node (lf 83589) (lf 220447) (lf 83589) (lf 83589)) (node (lf 10069198377858062) (lf 11840182573080) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 47802536) (lf 14525346642952) (lf 47802536) (lf 47802536)) (node (lf 111193) (lf 6203739358644244) (lf 111193) (lf 111193))) (node (node (lf 27022135941) (lf 211277) (lf 27022135941) (lf 27022135941)) (node (lf 5513169417) (lf 24444431388) (lf 5513169417) (lf 5513169417)) (node (lf 50165431) (lf 14523743888422) (lf 50165431) (lf 50165431)) (node (lf 54887) (lf 14317315465264) (lf 54887) (lf 54887))) (node (node (lf 14177456430730) (lf 26210267152) (lf 14177456430730) (lf 14177456430730)) (node (lf 25413638821) (lf 7471478959269928) (lf 25413638821) (lf 25413638821)) (node (lf 8177095005538440) (lf 15964429144072) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16042568028328) (lf 8174891796815914) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 4974933053048890372) (lf 15421668114516) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25146780339) (lf 24190681140) (lf 25146780339) (lf 25146780339)) (node (lf 13040392777) (lf 8385169370662924) (lf 13040392777) (lf 13040392777)) (lf 125661))) (node (node (node (lf 18092549) (lf 207147) (lf 18092549) (lf 18092549)) (node (lf 30241275545) (lf 13764327936024) (lf 30241275545) (lf 30241275545)) (node (lf 25685227179) (lf 14525079255052) (lf 25685227179) (lf 25685227179)) (node (lf 56988313) (lf 7330463907602452) (lf 56988313) (lf 56988313))) (node (node (lf 40704651) (lf 218453) (lf 40704651) (lf 40704651)) (node (lf 44387977) (lf 14183076237340) (lf 44387977) (lf 44387977)) (node (lf 5840189336398889988) (lf 14525088692272) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120515) (lf 16793095694398) (lf 120515) (lf 120515))) (node (node (lf 9575653213214728) (lf 51179548) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8468585999) (lf 12392622745644) (lf 8468585999) (lf 8468585999)) (node (lf 11687544482993220) (lf 6626774849970184) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 117453) (lf 7331292299425840) (lf 117453) (lf 117453))) (node (node (lf 14433815) (lf 13763241588752) (lf 14433815) (lf 14433815)) (node (lf 15717393941) (lf 14592988194870) (lf 15717393941) (lf 15717393941)) (node (lf 28105347729) (lf 8174887770284044) (lf 28105347729) (lf 28105347729)) (lf 201607))) (node (node (node (lf 51726981) (lf 207155) (lf 51726981) (lf 51726981)) (node (lf 84517) (lf 22560657436) (lf 84517) (lf 84517)) (node (lf 8740173357) (lf 28361959444) (lf 8740173357) (lf 8740173357)) (node (lf 108187) (lf 8600949602963476) (lf 108187) (lf 108187))) (node (node (lf 4829408839209325572) (lf 207203) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 7931188747) (lf 7893140329486366) (lf 7931188747) (lf 7931188747)) (node (lf 60658375) (lf 16795921606716) (lf 60658375) (lf 60658375)) (node (lf 61196965) (lf 8596691142857764) (lf 61196965) (lf 61196965))) (node (node (lf 28097979021) (lf 42790958) (lf 28097979021) (lf 28097979021)) (node (lf 8737021485) (lf 14041890199596) (lf 8737021485) (lf 8737021485)) (node (lf 58038925) (lf 8388192490790920) (lf 58038925) (lf 58038925)) (node (lf 53809) (lf 8386962519522364) (lf 53809) (lf 53809))) (node (node (lf 21649239701) (lf 12388849969168) (lf 21649239701) (lf 21649239701)) (node (lf 47532693) (lf 15420031537216) (lf 47532693) (lf 47532693)) (node (lf 15725791765) (lf 11428945218574) (lf 15725791765) (lf 15725791765)) (lf 206093))) (node (node (node (lf 70153) (lf 213313) (lf 70153) (lf 70153)) (node (lf 8034428933981316) (lf 24172846108) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 49641133) (lf 28371402820) (lf 49641133) (lf 49641133)) (node (lf 49759) (lf 15965240741926) (lf 49759) (lf 49759))) (node (node (lf 10607664651) (lf 211321) (lf 10607664651) (lf 10607664651)) (node (lf 8199099941) (lf 14177439088670) (lf 8199099941) (lf 8199099941)) (node (lf 5912387943877871624) (lf 11014210853896) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64872167) (lf 8177090014781476) (lf 64872167) (lf 64872167))) (node (node (lf 40708755) (lf 26894700608) (lf 40708755) (lf 40708755)) (node (lf 12866065) (lf 30089969710) (lf 12866065) (lf 12866065)) (node (lf 16383207118022) (lf 11428944694284) (lf 16383207118022) (lf 16383207118022)) (lf 13096641922902068)) (node (node (lf 41760395) (lf 7262018771392528) (lf 41760395) (lf 41760395)) (node (lf 48064151) (lf 15420037840968) (lf 48064151) (lf 48064151)) (node (lf 45591) (lf 7331287736023054) (lf 45591) (lf 45591)) (lf 213273)))) (node (node (node (node (lf 83591) (lf 204069) (lf 83591) (lf 83591)) (node (lf 25677872795) (lf 12389938391064) (lf 25677872795) (lf 25677872795)) (node (lf 95803) (lf 14311929716744) (lf 95803) (lf 95803)) (node (lf 23374361) (lf 7329639273875476) (lf 23374361) (lf 23374361))) (node (node (lf 27022144137) (lf 218445) (lf 27022144137) (lf 27022144137)) (node (lf 14103629321) (lf 24981304348) (lf 14103629321) (lf 14103629321)) (node (lf 8740698673) (lf 14527770435622) (lf 8740698673) (lf 8740698673)) (node (lf 58947) (lf 12943194355762) (lf 58947) (lf 58947))) (node (node (lf 2285640201) (lf 26212335640) (lf 2285640201) (lf 2285640201)) (node (lf 46488205) (lf 14178781265960) (lf 46488205) (lf 46488205)) (node (lf 20748875) (lf 6907425195051016) (lf 20748875) (lf 20748875)) (node (lf 120427) (lf 7331291494119466) (lf 120427) (lf 120427))) (node (node (lf 28635900563) (lf 30115950688) (lf 28635900563) (lf 28635900563)) (node (lf 32664022707) (lf 15417353486388) (lf 32664022707) (lf 32664022707)) (node (lf 13040392721) (lf 6274519346467852) (lf 13040392721) (lf 13040392721)) (lf 64872127))) (node (node (node (lf 9710085) (lf 219437) (lf 9710085) (lf 9710085)) (node (lf 30107057304) (lf 14588961663000) (lf 30107057304) (lf 30107057304)) (node (lf 25416259227) (lf 14519711049742) (lf 25416259227) (lf 25416259227)) (node (lf 63069) (lf 6697282644239380) (lf 63069) (lf 63069))) (node (node (lf 44899979) (lf 217431) (lf 44899979) (lf 44899979)) (node (lf 23800924809) (lf 14183613110300) (lf 23800924809) (lf 23800924809)) (node (lf 30791799493) (lf 14525089216562) (lf 30791799493) (lf 30791799493)) (node (lf 100003) (lf 16798732839016) (lf 100003) (lf 100003))) (node (node (lf 28089589389) (lf 26213937182) (lf 28089589389) (lf 28089589389)) (node (lf 6319525391) (lf 12530061700140) (lf 6319525391) (lf 6319525391)) (node (lf 11687544482990092) (lf 6626912288924680) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 122479) (lf 7331842055243824) (lf 122479) (lf 122479))) (node (node (lf 48050839) (lf 10877021469712) (lf 48050839) (lf 48050839)) (node (lf 15717386773) (lf 14181197185082) (lf 15717386773) (lf 15717386773)) (node (lf 14390073069712) (lf 6697968765270028) (lf 14390073069712) (lf 14390073069712)) (lf 206083))) (node (node (node (lf 10228231) (lf 213303) (lf 10228231) (lf 10228231)) (node (lf 5263725831013024772) (lf 13766462820380) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8202770973) (lf 14523739169812) (lf 8202770973) (lf 8202770973)) (node (lf 25475669) (lf 12254120535076) (lf 25475669) (lf 25475669))) (node (node (lf 4830535840239196676) (lf 209257) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 5372023466279846922) (lf 21223201822) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8106588688450694) (lf 15970863195728) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342725) (lf 8174890991509540) (lf 64342725) (lf 64342725))) (node (node (lf 28097987217) (lf 26219704372) (lf 28097987217) (lf 28097987217)) (node (lf 6589010449) (lf 24175994926) (lf 6589010449) (lf 6589010449)) (node (lf 14918913551) (lf 5991120222297100) (lf 14918913551) (lf 14918913551)) (node (lf 124531) (lf 8388199470112828) (lf 124531) (lf 124531))) (node (node (lf 21649238665) (lf 12801166832656) (lf 21649238665) (lf 21649238665)) (node (lf 32932981397) (lf 15420568410176) (lf 32932981397) (lf 32932981397)) (node (lf 6128982939130169364) (lf 12940773718030) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 211217))) (node (node (node (lf 9804456457) (lf 222127) (lf 9804456457) (lf 9804456457)) (node (lf 5298136284355380230) (lf 26862443548) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740697655) (lf 14522132745252) (lf 8740697655) (lf 8740697655)) (node (lf 25473617) (lf 12254925841450) (lf 25473617) (lf 25473617))) (node (node (lf 10615537167) (lf 217465) (lf 10615537167) (lf 10615537167)) (node (lf 6588484109) (lf 13765133242398) (lf 6588484109) (lf 6588484109)) (node (lf 31325523593) (lf 11015016163336) (lf 31325523593) (lf 31325523593)) (node (lf 60657319) (lf 6626778876502054) (lf 60657319) (lf 60657319))) (node (node (lf 47003283) (lf 28496930880) (lf 47003283) (lf 47003283)) (node (lf 23801712784) (lf 27680349230) (lf 23801712784) (lf 23801712784)) (node (lf 16383071587470) (lf 12940773193740) (lf 16383071587470) (lf 16383071587470)) (lf 64342709)) (node (node (lf 12803069781130) (lf 15412521648144) (lf 12803069781130) (lf 12803069781130)) (node (lf 64847543) (lf 14596209420366) (lf 64847543) (lf 64847543)) (node (lf 6165082517612825622) (lf 8389842563551246) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 220441))))) (node (node (node (node (node (lf 9735) (lf 218397) (lf 9735) (lf 9735)) (node (lf 9998691925767188) (lf 20432566296) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25683644055) (lf 28361953288) (lf 25683644055) (lf 25683644055)) (node (lf 108231) (lf 12253580518420) (lf 108231) (lf 108231))) (node (node (lf 4758337233296296964) (lf 206149) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 12529537205382) (lf 12531118139420) (lf 12529537205382) (lf 12529537205382)) (node (lf 8740691487) (lf 14525353983012) (lf 8740691487) (lf 8740691487)) (node (lf 15491466895520) (lf 15965777612842) (lf 15491466895520) (lf 15491466895520))) (node (node (lf 27821153931) (lf 211867) (lf 27821153931) (lf 27821153931)) (node (lf 23801976485) (lf 11842315376680) (lf 23801976485) (lf 23801976485)) (node (lf 31325522569) (lf 11291504691208) (lf 31325522569) (lf 31325522569)) (node (lf 27562537) (lf 7331290957248550) (lf 27562537) (lf 27562537))) (node (node (lf 7121154581) (lf 30115938368) (lf 7121154581) (lf 7121154581)) (node (lf 23801712784) (lf 12805998670900) (lf 23801712784) (lf 23801712784)) (node (lf 10892384785) (lf 5992632050796556) (lf 10892384785) (lf 10892384785)) (lf 126707))) (node (node (node (lf 83603) (lf 202023) (lf 83603) (lf 83603)) (node (lf 25677344399) (lf 13764315349016) (lf 25677344399) (lf 25677344399)) (node (lf 16524801579) (lf 14518905216012) (lf 16524801579) (lf 16524801579)) (node (lf 23368217) (lf 6204151675507732) (lf 23368217) (lf 23368217))) (node (node (lf 7048439728771718) (lf 216399) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 23800925861) (lf 26862452764) (lf 23800925861) (lf 23800925861)) (node (lf 35395) (lf 14525355555882) (lf 35395) (lf 35395)) (node (lf 117443) (lf 13081975487548) (lf 117443) (lf 117443))) (node (node (lf 10884489743) (lf 42762268) (lf 10884489743) (lf 10884489743)) (node (lf 6589011495) (lf 15415742873640) (lf 6589011495) (lf 6589011495)) (node (lf 54367883) (lf 7329775102217224) (lf 54367883) (lf 54367883)) (node (lf 120491) (lf 8176266186360874) (lf 120491) (lf 120491))) (node (node (lf 12389946041476) (lf 10464719286288) (lf 12389946041476) (lf 12389946041476)) (node (lf 8527424342803602) (lf 14180660314166) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105874121) (lf 8385581687526412) (lf 28105874121) (lf 28105874121)) (lf 62049))) (node (node (node (lf 43324037) (lf 198961) (lf 43324037) (lf 43324037)) (node (lf 20003) (lf 21223193628) (lf 20003) (lf 20003)) (node (lf 13081982624938) (lf 14523737596942) (lf 13081982624938) (lf 13081982624938)) (node (lf 38427) (lf 8597925945964564) (lf 38427) (lf 38427))) (node (node (lf 72205) (lf 213345) (lf 72205) (lf 72205)) (node (lf 46486153) (lf 15420836846620) (lf 46486153) (lf 46486153)) (node (lf 8036632260609156) (lf 16383602121778) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27576869) (lf 8596416264948772) (lf 27576869) (lf 27576869))) (node (node (lf 28093784719) (lf 15419380383788) (lf 28093784719) (lf 28093784719)) (node (lf 8468057615) (lf 14041878659116) (lf 8468057615) (lf 8468057615)) (node (lf 53843597) (lf 8175711867140104) (lf 53843597) (lf 53843597)) (node (lf 56937) (lf 8600953361059888) (lf 56937) (lf 56937))) (node (node (lf 78361) (lf 7893138450438160) (lf 78361) (lf 78361)) (node (lf 47539861) (lf 14043769247802) (lf 47539861) (lf 47539861)) (node (lf 42515) (lf 8597924872222732) (lf 42515) (lf 42515)) (lf 198921))) (node (node (node (lf 43848327) (lf 198973) (lf 43848327) (lf 43848327)) (node (lf 24337795717) (lf 12392604915740) (lf 24337795717) (lf 24337795717)) (node (lf 5694805928496355356) (lf 16795911120916) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 24418845) (lf 15964972306468) (lf 24418845) (lf 24418845))) (node (node (lf 11839114384516) (lf 216433) (lf 11839114384516) (lf 11839114384516)) (node (lf 16103487915146) (lf 12528167971870) (lf 16103487915146) (lf 16103487915146)) (node (lf 14114132549) (lf 11013942417416) (lf 14114132549) (lf 14114132549)) (node (lf 27577895) (lf 8597240898675748) (lf 27577895) (lf 27577895))) (node (node (lf 7330465535302792) (lf 26220228662) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 6588486161) (lf 24459111470) (lf 6588486161) (lf 6588486161)) (node (lf 32132931275) (lf 5780426305054732) (lf 32132931275) (lf 32132931275)) (node (lf 64874163) (lf 8600956045414468) (lf 64874163) (lf 64874163))) (node (node (lf 56967833) (lf 14587878473744) (lf 56967833) (lf 56967833)) (node (lf 10911423350197270) (lf 15421642156096) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 7755433910044820) (lf 6204150870201358) (lf 7755433910044820) (lf 7755433910044820)) (lf 220435)))) (node (node (node (node (lf 69253) (lf 215327) (lf 69253) (lf 69253)) (node (lf 81439) (lf 11565289984024) (lf 81439) (lf 81439)) (node (lf 48059033) (lf 14523467587592) (lf 48059033) (lf 48059033)) (node (lf 102039) (lf 16789066016788) (lf 102039) (lf 102039))) (node (node (lf 27022135943) (lf 214345) (lf 27022135943) (lf 27022135943)) (node (lf 15829951136902) (lf 15417347172380) (lf 15829951136902) (lf 15829951136902)) (node (lf 8470158879) (lf 16383598451748) (lf 8470158879) (lf 8470158879)) (node (lf 52837) (lf 12942925920304) (lf 52837) (lf 52837))) (node (node (lf 10877042234502) (lf 21915271184) (lf 10877042234502) (lf 10877042234502)) (node (lf 45438629) (lf 15415736556584) (lf 45438629) (lf 45438629)) (node (lf 31329718921) (lf 12253577372680) (lf 31329718921) (lf 31329718921)) (node (lf 31332864681) (lf 6626779413372970) (lf 31332864681) (lf 31332864681))) (node (node (lf 4973805503337735172) (lf 27423207500) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 5516420955310679586) (lf 14180391878708) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 25469519) (lf 6907425731921932) (lf 25469519) (lf 25469519)) (lf 64868023))) (node (node (node (lf 3412485) (lf 199979) (lf 3412485) (lf 3412485)) (node (lf 13078217174158) (lf 15413589082136) (lf 13078217174158) (lf 13078217174158)) (node (lf 5660817894048293914) (lf 14522663326732) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994457) (lf 6274932737073172) (lf 56994457) (lf 56994457))) (node (node (lf 11278859) (lf 212309) (lf 11278859) (lf 11278859)) (node (lf 46486183) (lf 30089969692) (lf 46486183) (lf 46486183)) (node (lf 100933) (lf 15971283161130) (lf 100933) (lf 100933)) (node (lf 118467) (lf 16380510395452) (lf 118467) (lf 118467))) (node (node (lf 10884489737) (lf 30107549724) (lf 10884489737) (lf 10884489737)) (node (lf 8468586023) (lf 15416273427500) (lf 8468586023) (lf 8468586023)) (node (lf 10354461197) (lf 6907837511914504) (lf 10354461197) (lf 10354461197)) (node (lf 120525) (lf 8597242509288496) (lf 120525) (lf 120525))) (node (node (lf 14592728181380) (lf 19339425808) (lf 14592728181380) (lf 14592728181380)) (node (lf 15719492147) (lf 13768354467894) (lf 15719492147) (lf 15719492147)) (node (lf 28105872017) (lf 6697144131543052) (lf 28105872017) (lf 28105872017)) (lf 197891))) (node (node (node (lf 51714693) (lf 199987) (lf 51714693) (lf 51714693)) (node (lf 85667) (lf 14589757504540) (lf 85667) (lf 85667)) (node (lf 13081846043802) (lf 15971275821070) (lf 13081846043802) (lf 13081846043802)) (node (lf 113355) (lf 8176263233570836) (lf 113355) (lf 113355))) (node (node (lf 10346570253) (lf 221537) (lf 10346570253) (lf 10346570253)) (node (lf 8174891678910600) (lf 11566095290398) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 27038279) (lf 14527776202812) (lf 27038279) (lf 27038279)) (node (lf 119525) (lf 7330053738222628) (lf 119525) (lf 119525))) (node (node (lf 28089588361) (lf 42762286) (lf 28089588361) (lf 28089588361)) (node (lf 5444222897855679502) (lf 23116939308) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 54893197) (lf 7331836686534664) (lf 54893197) (lf 54893197)) (node (lf 56881) (lf 8177091893829682) (lf 56881) (lf 56881))) (node (node (lf 9857674860046344) (lf 19344153616) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 49638053) (lf 14045636759616) (lf 49638053) (lf 49638053)) (node (lf 108179) (lf 8598474628040716) (lf 108179) (lf 108179)) (lf 198925))) (node (node (node (lf 43855495) (lf 197951) (lf 43855495) (lf 43855495)) (node (lf 6345029317903492) (lf 14591636559900) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 11122667827517468) (lf 28366159920) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 58043085) (lf 12254388970534) (lf 58043085) (lf 58043085))) (node (node (lf 14041895736452) (lf 205173) (lf 14041895736452) (lf 14041895736452)) (node (lf 6588487205) (lf 12803060560926) (lf 6588487205) (lf 6588487205)) (node (lf 5912387943877872708) (lf 6905775927597064) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64869095) (lf 8386821859342372) (lf 64869095) (lf 64869095))) (node (node (lf 7088659) (lf 25007288378) (lf 7088659) (lf 7088659)) (node (lf 12868113) (lf 27400372270) (lf 12868113) (lf 12868113)) (node (lf 32132404935) (lf 8172963624921100) (lf 32132404935) (lf 32132404935)) (lf 16271067733)) (node (node (lf 15481371) (lf 7261743893483536) (lf 15481371) (lf 15481371)) (node (lf 5588619561848556566) (lf 7473132521691208) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 48729) (lf 8174888038719502) (lf 48729) (lf 48729)) (lf 206101)))) (node (node (node (node (lf 99973) (lf 198949) (lf 99973) (lf 99973)) (node (lf 10069198377856014) (lf 20417895448) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 47802520) (lf 14526151952392) (lf 47802520) (lf 47802520)) (node (lf 25473621) (lf 6274108103346196) (lf 25473621) (lf 25473621))) (node (node (lf 22722978441) (lf 212301) (lf 22722978441) (lf 22722978441)) (node (lf 14103629349) (lf 14592978742300) (lf 14103629349) (lf 14103629349)) (node (lf 50165407) (lf 14525086070822) (lf 50165407) (lf 50165407)) (node (lf 58983) (lf 15966582919216) (lf 58983) (lf 58983))) (node (node (lf 14177456430726) (lf 26212317208) (lf 14177456430726) (lf 14177456430726)) (node (lf 23801973389) (lf 12804388058152) (lf 23801973389) (lf 23801973389)) (node (lf 8177644761352328) (lf 5851894024521736) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16042568028328) (lf 8597104265027626) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 4974933053049678340) (lf 28496949332) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32662973107) (lf 14042963941428) (lf 32662973107) (lf 32662973107)) (node (lf 21273161) (lf 8596275604768780) (lf 21273161) (lf 21273161)) (lf 125629))) (node (node (node (lf 5511685) (lf 211245) (lf 5511685) (lf 5511685)) (node (lf 30241275537) (lf 14039205845016) (lf 30241275537) (lf 30241275537)) (node (lf 25685227163) (lf 14526153000972) (lf 25685227163) (lf 25685227163)) (node (lf 15422343712920) (lf 8174888844025876) (lf 15422343712920) (lf 15422343712920))) (node (node (lf 44898955) (lf 221525) (lf 44898955) (lf 44898955)) (node (lf 61166247) (lf 14595394670620) (lf 61166247) (lf 61166247)) (node (lf 5840189336935760900) (lf 14526162438192) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120483) (lf 15969267273796) (lf 120483) (lf 120483))) (node (node (lf 19499129481) (lf 21918941214) (lf 19499129481) (lf 19499129481)) (node (lf 14914708015) (lf 6556823253969964) (lf 14914708015) (lf 14914708015)) (node (lf 5984022775292528652) (lf 6908249828777992) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 117421) (lf 8175717235849264) (lf 117421) (lf 117421))) (node (node (lf 40185491) (lf 14038120544272) (lf 40185491) (lf 40185491)) (node (lf 8201194005) (lf 15417621921846) (lf 8201194005) (lf 8201194005)) (node (lf 30253882001) (lf 8385994004389900) (lf 30253882001) (lf 30253882001)) (lf 201987))) (node (node (node (lf 6907426824589445) (lf 212277) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 7125357093) (lf 12392068042780) (lf 7125357093) (lf 7125357093)) (node (lf 8740173341) (lf 14521860114452) (lf 8740173341) (lf 8740173341)) (node (lf 104091) (lf 11429486808100) (lf 104091) (lf 104091))) (node (node (lf 4830534739116168196) (lf 209251) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 14376787499) (lf 11840987879454) (lf 14376787499) (lf 14376787499)) (node (lf 52792967) (lf 15971288404030) (lf 52792967) (lf 52792967)) (node (lf 125669) (lf 6274934884556836) (lf 125669) (lf 125669))) (node (node (lf 23798817417) (lf 51179566) (lf 23798817417) (lf 23798817417)) (node (lf 6589012497) (lf 14179329154092) (lf 6589012497) (lf 6589012497)) (node (lf 7754883078391948) (lf 8599298724896776) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 27566641) (lf 7331843665856572) (lf 27566641) (lf 27566641))) (node (node (lf 40185493) (lf 12388864649232) (lf 40185493) (lf 40185493)) (node (lf 64318117) (lf 26875039808) (lf 64318117) (lf 64318117)) (node (lf 6128983214411523140) (lf 11703823127566) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 208141))) (node (node (node (lf 9808646663) (lf 215361) (lf 9808646663) (lf 9808646663)) (node (lf 8034429470852228) (lf 24441805852) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 49638061) (lf 31193907304) (lf 49638061) (lf 49638061)) (node (lf 48719) (lf 16377557605414) (lf 48719) (lf 48719))) (node (node (lf 6316368399) (lf 213369) (lf 6316368399) (lf 6316368399)) (node (lf 6051088909) (lf 14589757521950) (lf 6051088909) (lf 6051088909)) (node (lf 28104298181) (lf 6202225919532040) (lf 28104298181) (lf 28104298181)) (node (lf 62770887) (lf 8599302482993188) (lf 62770887) (lf 62770887))) (node (node (lf 47000211) (lf 27423184960) (lf 47000211) (lf 47000211)) (node (lf 17064465) (lf 31490094) (lf 17064465) (lf 17064465)) (node (lf 14321487285390) (lf 11703822603276) (lf 14321487285390) (lf 14321487285390)) (lf 64349909)) (node (node (lf 49102491) (lf 14038132103184) (lf 49102491) (lf 49102491)) (node (lf 64843443) (lf 14183624121420) (lf 64843443) (lf 64843443)) (node (lf 60999) (lf 8175712672446478) (lf 60999) (lf 60999)) (lf 214297)))) (node (node (node (node (lf 99975) (lf 207141) (lf 99975) (lf 99975)) (node (lf 21650812559) (lf 12527362665496) (lf 21650812559) (lf 21650812559)) (node (lf 8471737907) (lf 15961199519240) (lf 8471737907) (lf 8471737907)) (node (lf 25473609) (lf 8596276678510612) (lf 25473609) (lf 25473609))) (node (node (lf 5921439234722948) (lf 221517) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6587435529) (lf 14181197181980) (lf 6587435529) (lf 6587435529)) (node (lf 17071677) (lf 15971282112550) (lf 17071677) (lf 17071677)) (node (lf 6381115388755739682) (lf 13080633310258) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 6581132813) (lf 15419375140888) (lf 6581132813) (lf 6581132813)) (node (lf 49633957) (lf 14591099699240) (lf 49633957) (lf 49633957)) (node (lf 28088907) (lf 7329637663262728) (lf 28088907) (lf 28088907)) (node (lf 29152811) (lf 8175716430542890) (lf 29152811) (lf 29152811))) (node (node (lf 24333593221) (lf 10464695169040) (lf 24333593221) (lf 24333593221)) (node (lf 6556824359486610) (lf 12806267106358) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 21273105) (lf 6626363069977612) (lf 21273105) (lf 21273105)) (lf 126190))) (node (node (node (lf 18098693) (lf 220461) (lf 18098693) (lf 18098693)) (node (lf 30107057296) (lf 15413595389976) (lf 30107057296) (lf 30107057296)) (node (lf 25684698795) (lf 28361956366) (lf 25684698795) (lf 25684698795)) (node (lf 47643) (lf 7330601346556948) (lf 47643) (lf 47643))) (node (node (lf 53288587) (lf 212315) (lf 53288587) (lf 53288587)) (node (lf 31319216805) (lf 14595931543580) (lf 31319216805) (lf 31319216805)) (node (lf 28641168005) (lf 14525357653042) (lf 28641168005) (lf 28641168005)) (node (lf 8530729332999330) (lf 6203878945082404) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 21647138441) (lf 22566165544) (lf 21647138441) (lf 21647138441)) (node (lf 14910510631) (lf 12804924929068) (lf 14910510631) (lf 14910510631)) (node (lf 28105348805) (lf 7330599735944200) (lf 28105348805) (lf 28105348805)) (node (lf 29138479) (lf 8176266991667248) (lf 29138479) (lf 29138479))) (node (node (lf 41758355) (lf 10877036149776) (lf 41758355) (lf 41758355)) (node (lf 10844766129644580) (lf 14593515618362) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 15421268400272) (lf 6909074999375884) (lf 15421268400272) (lf 15421268400272)) (lf 207763))) (node (node (node (lf 10231303) (lf 214327) (lf 10231303) (lf 10231303)) (node (lf 5263726380768838660) (lf 14591099686940) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740170285) (lf 14525081352212) (lf 8740170285) (lf 8740170285)) (node (lf 25475661) (lf 12941315307556) (lf 25475661) (lf 25475661))) (node (node (lf 27552717451) (lf 205711) (lf 27552717451) (lf 27552717451)) (node (lf 5372024290913567754) (lf 21237881886) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102985) (lf 15971293122640) (lf 102985) (lf 102985)) (node (lf 64342693) (lf 8597103459721252) (lf 64342693) (lf 64342693))) (node (node (lf 6203464102779016) (lf 13425310200886) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 12869161) (lf 14592710305838) (lf 12869161) (lf 12869161)) (node (lf 6020685853485732934) (lf 6202226456402956) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32303731) (lf 8599305704218684) (lf 32303731) (lf 32303731))) (node (node (lf 42283669) (lf 12801181512720) (lf 42283669) (lf 42283669)) (node (lf 32930876053) (lf 27411912768) (lf 32930876053) (lf 32930876053)) (node (lf 32940337813) (lf 15964430716942) (lf 32940337813) (lf 32940337813)) (lf 213265))) (node (node (node (lf 9808650761) (lf 198981) (lf 9808650761) (lf 9808650761)) (node (lf 5299825684777029154) (lf 27400363036) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740697647) (lf 14522669618212) (lf 8740697647) (lf 8740697647)) (node (lf 12391577405141072) (lf 12942120613930) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 4865508142411944966) (lf 221561) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8200149517) (lf 14040011151390) (lf 8200149517) (lf 8200149517)) (node (lf 29180138181) (lf 5780425768183816) (lf 29180138181) (lf 29180138181)) (node (lf 8671741968485542) (lf 6697147621204006) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7400970914441363) (lf 28505319488) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 46487720) (lf 28485658670) (lf 46487720) (lf 46487720)) (node (lf 107089) (lf 13490529011724) (lf 107089) (lf 107089)) (lf 64334517)) (node (node (lf 8194897421) (lf 11565283686424) (lf 8194897421) (lf 8194897421)) (node (lf 48058007) (lf 15420843147342) (lf 48058007) (lf 48058007)) (node (lf 111315) (lf 11291507836948) (lf 111315) (lf 111315)) (lf 211229))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a98de68139a7e8159a3a148a05b3678e25815c2da68f8d963669aae6a78eca2549ef1813e04a6a98de640b82da68f8072122a04e13084b2360a0531488e25813e04a6a98de60b69a3e1d99aae15b8da2389604b40b82da68f80721228d8e68e84c21509a7218da039811c0e214660430299f4d80ec75212782da68f9a8a4f787561dc9a7e6ab87e63b29b1d808c5ba0058d3d804c3f60fc80557fcc492210893a7f85f937e49aa50b6dff20b64f5f3d780197fbc0d61738d5614751db08f86f13d9cf6600651d73b29aad460c93a234510747990d1113c44e087509b3cc81713fecba22ea9a9e3afc9522a1caa62644a672538d922ea896d1edc49a02887b613b4a5f3168bd1235caa22a18cb10b6d1d669c849a0b685da36d84e6138809a67885fe1e79a890b6e0226a2a0126ab9fee009805a02699e202a9a9e02882da68242df48090990b6cbaa364840223591d669c849a60e98320b688de236893a20e9a9a0b79ff60b89a7e1e287e21cf42df1268eba3b09a7e1e287e21d142db2ea8d9225390d23dc8fd644191da0ca832e25a896e3ba82da0b78c4e2998a5e3af8c9646083a23e2cf8a3fe5ff73ba832a478cf7e4785fef80e9a0a8089a8a8049aae235849a36d84e613a861e1e29a627fd9a7e12488463b082e21c99fee80fd0a24799061809e026426603b12687aa36d84e9209c3be2096037254899180ccdda389602f253896e3ba910a80ad1be477602748090cd808c79e36d849a18f84e1807c0d61456013804861e805cdbe126a015804cdbe126a012805c7ae13860136988dbe126863e6a2a01220e884669f879a7ea802613a60131eba0117fdda624759a727da86567fd80d667d601319099e218f9a8a698849236f88d64759a7212684ea00780a26829ff62519fe17fdda624759a721269f6a196851637c9aa93d8c49a3d848d78049ff6235883a1d4849a8058dbe13b80260289faa6829a7e1d68f2e6a260178049aae8059a8a1dd9a0a1d4a01b02891ad805c7528049ff6235883a23c60137fd88d6126861e698a01669fa01220e87522109a9a1f887421cf8eca0bb9aae1dd9a09805c61e6989ff62358846804c63e6a2600f48090457fdc48e69385521249a621d4849a36d861e13848d71d4849a7fc88d61768f6336d84e1235c7527fc91d669c849a36d84e213a863e190861e00980a26a299e26989a0a1dd875a1009aae69f8eca1d19ff67fb905a3d890ce235600712680aa37084e9413cf7241351af126a0053e0cd3e3e091ad802cf2e6ab600736d84ed800c9560368ae637b89b97e5df966985fff3aa9aa57fece4a32c5fef4759fee69c5ff76989a727da86522019a993f7c8723f75ff31619aa64758eaa69c48d725188d57fbdfee19099e17fbc15e17985b1475c6324755feb4129fe7481905d7e3c2e21c650a719d9f8e6984f773dd90a57e3c6921a39f8d7f8c40205785f223385b27f590cd7f7c95202a8dc22625fdb25480aa370898d3f7ce4e1744f7f3df8fdd7f5d2024165fd33938e757f3d04a427d2064275fcb125800e02c87221f185197f1c2a26895fc300c85cd7efcc6a28c5fbb11184757edd1863ea5fb33e89faf47991057eaceca1d251d715d849a7e99a9e4758022016809a02899e26828db613887521e287ae1e79a7e6ab9a8a12582e23b08baa100832a3f48f62426872620e88461719a61475c5767e99a9e12684de13987521ea878a1eb879e3518d826829a7e6ab9a8a0b88baa1258ec23ba91d63d8909a1c9883a21185ca6985fa712680aa37084e57e8d1e640d5f9f0a29a257e6ce5a06185d17e5c8726a25f933a59aa9469cf724698d3d7e3d9f66aa9f8b05e8e561735f873348c563435f833ee97db483901508bcbfa40791f645d422b08a803208b53eb1e487e220b53df68f9a8a1db9a094f6d3de2d18b2e4f653df4fa93da2c293dd4facb3e2c997d94f6d3ea2c593d97dfc0ba37385017ded61238396a57ddc18632c5f7305e8e4e1755657178884659551fb47e9f6f47491217dada4e69c864e6985f673188b723434e3738d8d4238c5f632e48c563095a4314d85266905f5f2d49f5b2908aed7d5ca0a27c8c257d4ce563a24a370fa805528aca363008a297d3c9522f18dba2645f4b3618f223855f473948cb17d0d20a4575f3f3328bb21029f3b4589f3747d90057ccccc21028cfe7cbd002482918d454ca4e2be4f873e191517c8cc622d69f223278d097cac9a62908b4e2bb5f272698af57c8c9a62d68aed7c7cb667c6ccd63425f1739585d57c4c3a27c3d0164838fe57c2c3de22d885d7c1c87a06085d17c0c37e0f984617bfcda238856833978e6a35f54e35a0954622a94e15a0c8ae23196817bec6ee2cf819a0985ef733c83da7b75ef33988e6e35f5eef0fb84557bac8fa7b9c7161f55ee33068c0604e8a2d7b7c90a7b64c730f4812e20a4bdf2e28bde31c8bb57b6c36a109417305a817232c5b1f0bb874568ec48a12e59df68e807201999dd68edb1e0179a39) (ReplayFast.packedGroup 6 0x1e84c240e91be3f690364798fa240c920646c902e48091a200084a6148859215788166a99a4e1d38dce00980520b5832a2e88baa6a78ba63518e3a264898e29689be06d8e160058eda34f4ba72ea9a9e2e88dce10082da68f848a365807a13090364798fa240c920646c8d1e06d8a5a26189be7d24a0b1e49aae1d4878e68280022828bc61648ba5347c1560578f712f1c7521e39a0a1e49aae28289222e9cf226a94a8b26b8055282ceba0b69a3e1228d9601e84c240e91be4778ee5248cd5a3528e2519ada9e12dc94e2ea8969000da720b69a3e000852669385221f984a61509aa63798511081cd9e35f400712285de05885b241891e640d84c1000da7200080061f984a60818bc620e87e612982da68f801e00c8036035874667d87866a2892240b90324809206416909212d9a62195816241744b70b69a3e17d887e6a6866a24e86f208d823e81242071f984a63568ba6144400700087e669c84a60b69a3e12280062828bc281a85d66988d1e3568eba3b2851e1449aae00d80b2035856e365873e67d9aa61d4878605884b66a2902e480905a3ec91a24178a8a2109aaa6a689363a2841e2ac8205347c4a61f9874e00d8bc7143851e15b8df27e44bc31298d56359851e00d874d2e9c56e7ff4a8b38f8dca8084a0b1f980c312980c1036c40243740071298006030c032010851e356874d001c4a6001851e00d80d61d399f635986563dc40073558df21759aaa1969a61000da721299a4e00086627da866619799f66aa9a9a05e8e5621f85d5000da4e69c84a60b69a3e1229836030920240b89226a287862828a8612e805a0008006020807a01c9a9e68299e225482ee0d3835a0f183ae0ef8bc22e98d4a3b38172309805626b80da2628a8a32c88760fe873e1f8845d2e9c2ee12982da68f848a6c7874a1f1883a21c84fa698904a7f985b12a1c2da68f8d968024a0b12982da68f85da17e85de3f799e1248c2da68f88a217d89226ab84a63b28f6a1e482da68f848a60d8dae28284b212e93de3668d8e6c79a9e6a987ee25480a62f19f562634a0b36b82da68f805a020807a01c9a9e68299e22548bc62a149231228d961dc84b5030da4e69c871212982da68f848a411905a2488d1e1d4878e1e187926829a8a6ab85f628296be698a062213884221282da68f848a01e84b240e91be4778d9660e983281985ba34a8d3239084fe1408ee63ba80c23c28ba61f58c9642e920a45f60670b69a3e365848a002815e14099e234b8dce3ba9aa62ea8d9e6a7809e3fe56bf39382da68f848a69c9a8a17d807a12c90364798fa246099e210090de67d817a175518305b862617450df056823e06a4a0b0b69a3e1229a7217d9a0a01e84b240d91e64349a4e20ea0624609a61248d0de416904612982da68f848a1f18a0a1f884fa34a8dd26a6800a02f9aaa67d96be16e9a62395817a175883a21c9a8a24e89215afc4a60b69a3e17685fa17d85de6789a8a3f7da6205b8fdd347da4e69c84a60b69a3e347873e1d18eca6aba0660b69a3e365883a122a062698887e21c9a9a6a2893a1dc96be12d6063416904616d85b234a800a140518320e887e4609a99347d05a69c84a60b69a3e122804200980520b582fa0bb9a0a01e8d1e81887423528d663ae8eca6ab8d961de84be40e91be3f6a06a81b85d281e86226a2607b0b69a3e1de807a60d862667884020ca8ba22eaa0776a7a073235899181bc2da68f807a122877a36584be40e91be477905a69885ba05799e23fe8ee981ac2da68f85da17785d269860630b69a3e818a06717d85de7e5606320e82da68f9a0a01e848a16d9a6221f88726a69a8a4f7893a12c903240d9206479909243486f22338236100a04b67886260734d1f0b69a3e0bb9a0a01e905a4119a4e69c848a3488d2a140800a02f99f6347883a4179a6221f88726a69a8a4f785f624e84be5afd036479961743488d1417c48a17785b1347c2da68f82ee68282f601084a61d08d4a3568ece3b29aae1de8d1e16796153dcc5d66984d1f0b69a3e1de8e3a60d85d66988e3e6aa8e8a2b98c263889f563169a9e2ea96bd282c2da68f848a1f187e6693852613f49f305782da68f80726a6848a40b89f216e85b2348883a210885268e84c26a29a7e148875218d84a669c85421499aa66938de61f9851a00d873d27cd02e0b69a3e01c9a9a12298364188f72428a04a6938d1e13084b23498d823658d8e36685221499aae6a99a9e69c863638d8e266a289f22828d5a3588dde2108c263da9a7e1f2871d3dac7921fa82f61d14d1f8129a4e4178f6a412902e0b69a3e01c8d1e6a6605f369882a20d87ea1fb83c6813df563098de238b4d1f1d482da68f848a8139aae8179a3a34784fe1f187ca69f84a63b29b1e1d088ea4f7605f36b87520b69a3e60d8522149852e69c9aa618d9a8a4f78e2638d87563568d623788dde69f9b1e3c087ea815cc5a309604f0b69a3e365877268e9a8a149863669c604b40b82da68f8072127a04a)) (q (ReplayFast.packedGroup 6 0x21d888a0fb88826a29a626a68d1e17a801637284c240b920241685b2057816267899f618e8276073801e0874dcb0b69a3e016808201c9a9e6788aa618e81dd209c4a61e48eca1d140171a0867600599f60359a4d062c2d6004800212982da68f98360628a5a23587326a799e236680822aa8e3a37288266a2878621987463b38f41209c01238e82da68f8082366894e0b5848a34788261308ba240f896e3b6d1864434e3b0b69a3e17b86027e54dcb20e84a60b69a3e12281b63e88f9e479920240d905a12e84c2148875234787466a28d5a21c88666989a9a16c86761449a4d2aac1560579a62185892339385cd209c4026829a261e383be0d5418b0b5801220e80020b69a3e122818a1768636185863a6a2889669899e201c815e24885b216f8e3e6aa8aaa6a981d640d91e63e890d2209855e1bd9a4e19e99f634788da1009a0a68984460ef8475347c4a60b69a3e1d487724758745209c2da68f807200088263474aab0008592294cd9e80c49230b69a3e01c848a41891e640d81d66a989221d48792294492300085920b584a62488745209c4026829a261e38825062c01212982da68f9836062887221f8e4e6a29a9a173816e06199e232c860201c9a8a004883a0b69a3e3728f2a40d9aae479877224f961516de00e40b418b0b584a60b69a3e698818a17a8aaa6a2418b062805a698801220e80020b69a3e1228e3a16d9a4e372902e48086fe1c18522818867a7e799f5372c0020759aa61648d833678e763558e25294daae36584c116dc55e1bf418b0b584a62aa8189075c2da68f8d8e1228dc9062c2da68f81d66a29a6217a800236099e201282d6129983668987060a2818a3278a5239d8d4a36b8db21d19aae1e39a0a2f685b610094dd360c00219adfc607841d7698800219a99e27f181d519ac2da68f807238e9a8a17a82d600084a660d8d8239d8d6635a8e4a1d18cb21e387923389a0a6ab85b619a94dd360c2d6004883a00084a60b69a3e1228d4a36087461d4878e1309a0a40d866a47990d22364dcb13084ba80e8dc938ec2d61298aab1e18746282cd4a3598e750b5c0120b69a3e60d804200982fa0b585da2aa9a8a21c9a6217b8a092aac5da0b69a3e60d8602282d9e207787332a38aaa32c42d70b69a3e0bb9a0a01e80121cc82fa0b58052009804220e8002122983638e9a8a4f7866a2829aae36b88da43491e640d8fd6130832a3668ba281d4a0b0b69a3e01e848a3658a0919ac402689866a6784e3b0b69a3e0bb9a0a004873200d800212988722199a626a680162e9cba61dea009372c52e6934ba718d965116dd8362e88baa6a78db281c401719d9a4e157850d004c002004801638e9a89005c2da68f80121298dca1d08eca6ab873e0bb9a0a1de85b61228d9601e84c240e91be3f682d62e9882e100838e67880160c94dcb00480023728e3b18d88f1372c7e669387e26a687ee1fa87c616d801200084a60b69a3e60d9a8a3b69aae3b29faa01082ee68293de01e8dca38e8e326a94e3b0b69a3e1228d8e373852e1308e3a480902d38cc59220d8f023388e313b6c7e26a685b600480026a282da68f877224f970e59988421859a61390c0960d34e3b0b69a3e122904641684fe00286926989f166aa4e33317a04e2f34dcb0b69a3e1228d463608da21309aa640b8dce14b92024118e3a13f86766984ba716d801212982da68f848a1d0873e3b282d60bb9aae6828d9601e877a282c4c240e91be3f6831e0e3882d16dc2da68f84a6000801216d9a6217a9a8a17688f116dc5da16d88f26a245b70b69a3e18085b6678401300084a60b69a3e1e19a8a004860217a8dca67840130b69a3e1e49aae365878e682807a1e19a8a1d48002129848a130902e48090464168a0a0048ba61d387c61f887e66a69a4e0028dcb69885b7184816e171400b19d884216d85b234a800a1424ba70108026689866b0a8863a07340172ea9a9e36c80263fe401328282da68f848a1e49aae36587521e39a0a01e84c240f9186443903a46f8fda40d91e63e887866a284a660d99e210080163729a4e004852e6a9866a1d3802601482d60bd832a2e88baa6a78ba6369898e7d58dde35f4ba73518ba6296899119ac2da68f87926ab8d961e39a0a01e98361fa87ee38d89be7d58669372c4a61f9874e00d850d004d9e2005878e68287866a2840228282da68f848a1e49aae365875201e84c240d91e63e8902e480904600084a60048dca38e8dc63738dd26a99aaa7d485d6293817a2bb89a638c4e3b12982da68f848a175804205e874e67d87c602f8505372d9e2698815e347401367880161e39a0a1e19a8a1008a0a0b69a3e12287926ab8d961d4807a130903a46f8fda40d91e63e8902e48090460008ba62968012347c1aa2f1c2361c2401335a8d460b69a3e01e84a6122800a004815e0ca9a622e88baa3959a9e6aa8992374802614187c61d34ba706d815e3939a61005c78e68287866a2840228282da68f848a1e49aae3658752) (ReplayFast.packedGroup 6 0xd8839981ecb92338a07983bc0f60e85f370d89f3583ac3d20de8829839ccf22479ed9838cc1e0f460df4008fbd833df6e3fc46fb1bea0ce836516b4669169836d5ae3d495a53f2d0fa3f260d78128fc1450d20e45060cf0fba0c6833883220da0d32399a99833e0c62498831248c08607343a712889210e4c3a62fa8391832c46e4e260c73368bcb11aa0811bec6fa2f260c33248c7a103538f81290ed1bed38e1be5fef2e28c360c68ee23328bb525ccb9225c5dff0668b0e09850472e4904559dce1231280fe2668b1a279565f1ad95ab24189494e3c92e3fe88e620a51cf47491cd1bec6fa2f2d5aa3d695a51bec92e0fb88921299dfe20c892e83083ee22484a677f967682f88960dc905a118846605e9fee1be497b25e8bc91bed60e4e386e21be965d830e0be24b83ee22484a677f8f5620c892e0fb88921299dfe59e88960dc905a118846605e9fee58393921b886fa59860bf5a6a0bb3d3969d7cdc39a0e883020c3831204096665a5968a297cb923388efe2975dff3c69f3680846fb1be890613d9dfd81dcc3a81d43472e48ce20d1508b43e908982dc4f61f65087474908582cc3121035f8b7d383997cdc92a0fba0ae7e288953fbccce0668fee7cd84090cec34a0ce805582bc38682ac3ee11860a738189e5828c3de22d830e103609f0668409826ca4232c60970c68cca3b891a1824ccca0c483624774bd32e48efe2f4608f2b68229822df4247b4113048811201550cb48290c9821cb8a2588bad42dd20e42d60833198d1145cd20e45c8bf981fcf0e3c58d7d81ecc5e2f450f743e90f5453d1d2453561303e83a1372cefe372560f5838f5258460770c4839981ccf0a7b95f0b1c59f097bbc92e7bb43470d18bd181bc21a7ca606b2e68cb1819c172015606336a84e1005cb92005502b43e9029817ccd62db8d0d813d1f642f604b47d8fed811cbfa3f9920e45c5a3f33a83e233f918a48383622469a3d693da4e4054ed32e68ed180ec68a79c602324b8f49802c21a2bb5fff2e48bd125cc9722f25fc72d58a422ab5fc32e48bc97ead01648390e67e7c6c62525f973918f717e4c2ee1cf5f6b0f788ae1035f571039f4f4008fe97d2c3da0d890a61095f0f7c383996c7c3625af415326b8c25053c14e00781516abccda3cd5aab3678e296a7c312468cb8a4685a9b1ca8891693d20e4625a3f4058425682c3ea0828451477cc3a2e291dd67dd19a43c515f2e28c3a0d883160e68fe63fa920e4829016457842631f8bb560ec9260e19eed60dc92a3fe58332698a315afccf224083e2109565327a961745793df4829119458d1f645851df2ed839a457920a3fa51d7457920a40651a32ed916247d900610351833768f3d443d19a40950034829001441ccda34450d7405920e43950bb0f69ef6429c40e417d0164838ffd416c3727bb44bb02084b9411ccde25c8bcd40dc10a41192023e34dfb37e8df63094ffb3c68f413fdc49e37ea045004c49e20a88023098dfa0044fdf02581dd3f5d19a3fd4fab0b7902d3dccd9e39d42d719182d53dace4e46049f337989f138ec18232c4e3339385c9078cdae3cd41db07680220784aab44190352a1cdf23959fc214749f3035851d264cd9e222cde61598e25209cde6159a01d1cecc063cf466b46f90d5075c44624d40173348bd1004c0e2145400b05e85cd000c82600587e669387e26a680121ce87ee1fa872a1f18002129866a0029a6207585da38e99e205b8921075c00a69882da4f79a0a6a2883a075903647990d222290a6594488b18499e210088d9075c2da68f9a0a01e93de1229836075400b0b69a3e682807a4f79a8a122983617a800a480902e075c4c20758d966a98aaa6ab466b2099a8a00587e669387e26a687c600082da68f848a19a85da185863a69899e219d800a48089f119ac8266a280120b69a3e60d8a866a7888a69885ea60d800200488262a19a9e2229a6200587e669387e26a69a8a1ca87c60b69a3e122800a480902e19a81d66a98592817466b0b69a3e01c99e22a98669222c0a636c895222288d62649f4e372cce23cd4a872099a8a00587e669387e26a680121ce872a1f182da68f848a2578d9a0208dca69885ea2a1902e480800b411905a0024a876a282da68f848a13084ba07587721489aa66ab8d9e2a14dcb12980161f99a4e1f88826004872a00098362228dca38e99e21cc8669372ce4e6a690a66a282da68f98361739652061877232c8f2a6ab4bbf16487092a1cf023898e362ef88833788a2519ac09619a482700587e669387e26a680121ca883a00084a62a1887221d9a6219d88262204ba733881712aacda238c48830b69a3e122983618d88822e999e201c8aaa16c906241a91e646190363ea84ba14b9aa6367870608d81b22968e76347cf327fe4ba71cc82d5220c2da68f8ba66824827004800221d98361768e3a67887324269fc607642d7025909a077418b7f5902d005c2da68f82d62099aae365801220e8002129848a06283f6))) (q (q (ReplayFast.packedGroup 6 0x2f45f3f536a0be11b95a684394260d89f3e81d617f336a17b3188d097cfc3da3f997da7cf61633698989843d69680bccd23158d097fccf5e3f45fe302a8dc213b5fcb28e8abd7e3ccc285c5f7f02989897d2c96284e916e3e2a0757cfc426596891e246967260d967d7ccca8232c5a9f0d9a075690ccca85c919268fe04a81d520f02280922f3520b2698a25481ca6a2af914244a520333ba16147dce4639d51f3332a10d479ccf27d251d33329a9d46fcd9280b4007195800546ec49e7f251ab1249fe1466cb8a7cf4ceb33a9f31461cc4668f515f33c915d45fc6527fc44bb36684b938cc4a238c4a871288a8545ec53269051771259f8d43ec53a7df442b33c842913ec48e13e472312587211c7c4961c7472712587251c6c4961c645031238501142c48e14244ff12384fd16ec49216e45b312485b116fc49216f4967253896525ac94e25a496f253896d2eecb8a2ee44c312284c12b0ccee2b04bb72e28bb52ebcb8a2eb443333c8431108ccf2108442f33c842d2b2ccee2b24abf33b8abd2b1ccee2b144bf12284bd12cc48a12c42e743e82e541fd0fa41f500f466900d006d1e60064f674818f65440d2064405033481903144dd1d244d507747490753f1d1d23f14f6f47d8f6d44bd1f647c4c974828c95444d20a44b50af48290ad41cd20a41c50c748390c5420d20e42050e343891b93f6d0e24444fb74618fb53e5d1863e54fcf46f8fd93d7d2023d74fb34808fb134fd1aa34f4c9745f8c952fed17a2fe4f6f45d8bf90b9cfce0b9401b3db8019141cdce123850585dc36a109ccf210961733118cff33a8cfd1fac7923b282f61fa874525ccc5a33789717b7ccf27b7497b3388979852cc6a8525f931299f91299c07e29949f312789f1002c4a2002601f127a01d7dcc4a27dc5f1737c9f517c1c4a27c544ef12684ed13ac49a13a49832548981263c9522635a7f1289f050bfcb9e0bf44e312684e1139c49a13944df12684dd146c49e146451f127851d171c4a217145171278515144c49e144450f127850d2f6cb922f64bcf2e48bcd2f5cb922f54a572568a55261c952261498b254898926ec95626e45d712885d5172c4a217245d312885d1173c4a217340030009a7d1d2c4a61d2474f129874d1d1c4a61d1473f129873d1d0c4a61d060cb318a0c982bc92682b616f3c38ed13dac4a23da482712788257e6c4a27e65f1f3189f1d85ac36e0f4616726a8c25858c4223238ac1857c9a62d78a31855c3661f6497b2e48ef625e51833c5918184bc31684b60ff2698c25832ccd62d98d0d82ed11a3fa83962fc836227995a62d1a0c944ed19a44e53df4f7912d822d6162775f7b8228f2567dc20a0848055448c3727bb505b7d58391405c46a41646fb67d901644886fa583a15e7dea0ba3d496b63188c5685560bb3d494297ded12258386e667d90163d4942a5ad8cda4418d0a82e84762dc82b20ae8e365a99f7a0409a7583dccf20d8842582ed01682e60db33283127da50174489016319a0f5818c49a8185017448a16222b83de3d6960e1b9a0fe441846a11ca0da33c890225290e6483901610a8f524e481ee59861631be9122857cf525a159f73d69121447d1f64474bb32e283127da9f3a2ec502740999f6252615b42f8949404d0fa40461575a996b2040a15333283120e49f4e7da614f2288f35852c37211981320f4569b1e888f1428d1e64285677401a04a0e45123583969e59d8f4e5a69122569a0bb850883159de0ba569969e5838f4e5a68cda3828c663448d0a11c8afe4e286ea853969207c96765a29f1e5a38cce77f8fbe482912e852567703f9675853d60e4e286ea1c38b5a2d48e365a381da0669b6982ee0ba8319699802c9a62d7a009852c19a851ca3a29d43473178345850c9323fe613f071805584ecb8a2ec613706684111bec6fa60d883184cc3620c38cca84bcee2477612b33291cb0c491dd42fd00243a46fb1be91ca0f68cf2583a12e2fa8be684a983659e9ede242901e47d90be1f684f6598612f8408c663368d0a2bf8d1211c86fa47283da33c960e1b9a12a4e4983659e9ede242901648390e63ee915a25288a22308f3659a8ed63bf96b22e28cca2ed8402098826a07c80fe5ab8b5a5a9612b3d491c9847dc6e6da840279b5f370f29a7559dd676099911e47d8fc1472e1021be960e472969e448d4260d883da33c841e3149f363f98ff248391d2405912210988f65098c523828cda847a1273018f41848c8a2103611f5098d1234284762bf8b722d8968a5a4810226689e57b6d1423ee51cb8408c665a791ca30d969660d834620a51cb583a1025a78e0a3198cda1be83da33c910660d8d0a11c96722bf938a3c286ea20a88e63cd8ed63c991ea47c920e47d90164729eda3ada11b23d8e7a3d1609f333a09d845c4727d961131b98949468ccca468610f0c691a1842c96227761070c6840d840e0be83de0f683fcf525ad60fb407a04e1f660f73d6a0bd3dec01a4618f790d1cefe0d160f3) (ReplayFast.packedGroup 6 0x17985e26c651eb17785fa6d44f273568f01378c0a2272cdbe13b49c33108de10e7cb8a270915a45b9f4245c8f8a47b839e2728f252f7c3627c3a0f52eec0a680d49c728ea191270cb8a2f78bba271839e3f98f8a45c91fe27049c727189d645c91ea3c954770da83665064de330d8c5251d4ddf3788dde30962cf51e8c4660062b30d89f0d8abccc629da08a2ed4aab2aa88dd8aae2b28aa875e8ab62c736da2c58b2c13616762c719084ed8b0c3660e662b3758a2b275262bf258a1398aec36257462b7058865616c62b31d59cd18abc77272e62ab74e876672f516b18983a542cd16a42c5fe77f990916acdab267a82526ec62a70c38399693d002104435f693a2610d5c35e00983558a8c71285b629f8848ac98a6c022050629730ca1918a4c4264758bb58a3c09a073628b1b282658a1cada2e0628387a8ac989fe04a0e5627b05b85cd89dd0b63f962732568cb189bc1fa10849c32708f25898ccba33f60d31b281ee09960bf30884617bfc91e07b842d6ddc3e26b7c91a10a569f0fba0d1387ce1a3878d7d5a5cdae5a4ce4635f49773878976288565b07c965a2b1568f3238a755a2c1f210851fb3f690412f4cbd282f8c6647e910559cce863a08d7d599dffe7f08342569cdb226254db3c28f254e2cc223d051fb2f4a0be3198cda342a26211c94da1be938a5a3819a33381da11a95a60f683b20ef8822207969e59996720daa26e5a48b5a5a28c4a38191fa265a2725a58bce7ff8ef67d8898a7f78eee3c580267bf87466b79b261d89b7589cc9620c6919947ecbd282f94da5a78c663368d0a11c938a11a95a60f6a2625a38cce06686fa20796720daa26e5a48b5a5a28e063128f0a20896660ef8b3e89c96962f39ffe2578ed627791fa3c962730c69f4989bcb3e28e81f289ac422406a2674448a75898cbd282f94da1be846a56984724e28c663358d0a2d4969207c9f1e5a2899a2bf83da33c881e5a796723128f0a0da92021088f6e4088c824538ac1894cf3e3d08e7a23da2522b2625f0f68425896c9ba30962572eba08a29e6253455902a10a624f3ff97da450a1fb87e8421892d7da10a624736e8981890c166073623f3068a3188ecde27bf62372698ae988ccc8a29d622f3018c220f44987027898588ac99a7f2622736c898d888c0d6147621f6938cfd886cdc280d62172ce8cfd884d14e46562038808bb5883e13a880df424638cfd87ecbf22b061db24583e285d565b3238421594c9a62df542723d8f412f4e0be5968bd24e294262d18b3e5a2a0ca5a3542782f965a336a1da596a0be5a78cda88094262f4938a53696960c4a20e5a280fa38196525a38d162d4969226689e64498f8a87e620f596a0be882ccda84362074008409880d426314969d87fc95e29b56532588cc6594a139878c09e26261db3158d11871df422ed614726681f2480911e279610f3188d1182ec95e0c08bcd59fcf1a24c8f49596d67e2bf8bd24e294268718d02341a1fe5a3969e314965a5a58b925368cce066a10e878900a400913685196922d6968a03e8e0682e565b509969e314a1fe5a3967e8718d022f4938a331965a30494da06683128789006458a13a2ed89623b5968a87f968e59fa1c62d6969228e942653683122f4938a0668cc63408afe3cd88a21068a76853d136402565b509969e314a1fe5a3a1c659f8afe2f4938a536819a0c4965a5a280fa2588e06876565b871a14e5368bd24e2a1fe5a3819a076967e2d696924e28f42111965a1c186ca07d9abd878c41a10288a20f5a1e1876e1da82e61ff59fa1c63418d022bf8bd24e294262d98b525a2969203e8c4e266969e38189e64498f8a536a1fa5a5a10e0e461fb0c4839187dc0c605061f324b8f4187bcf423cf88f639e842e2b1a1eb4539021054c0d205461e70c591dd878cf3632c8dae3928e75853cbd211d567f509a1c6336969e3148bd24e294da11da02e34296963018c6233283125a2a1423d080fa381967224ba0ba0d9967e40091de0f78ed6853840d877c4362bb61db3339002444840a875cc8e29b4f1302581cd1cbcf121cb8ed1874cbfa7db89e5873c0420d356175858bad872ce561735203407914a48061c72f48485870e07e3cf61bf7d18ae229561bb2698aed86dc3660e85f3f2668ac12f4cbd22bfa0be8638bd22bf9f3d86cc3620f6842186bd18a5f6842186ad05e1086193258a13a29aa08b44d91657d2ccc68224bd37d2a0be8648b6e5a38b725a28b625a49426313969e3818bd226694da333a1aa822c962822a1392f4c30233694da0c4830e5a58bd259961ab5a5a1a73159105868c9de4f78a69829c99a829619f0df8055866cdba26261972908ae9864df4a82fa18f3368d15862ce7e2b261873238ac10bfc37e0bf61837d18e897d2df3e53694265a78c5282f8d0211b8b6e2dc8b6234195a65a3968a5a483da0d88a3a2669f4a5a5a10e0e68fe65f69142109a11a2af610f0c0830e7ff8efe5995f4b33383127d24d3f3de8d3d2f4cc56)) (q (ReplayFast.packedGroup 6 0x762853e6945b236c89b4593ec88632c64f72cc9e2d8a4ccca8a464df3c6a4dd93cde666f9865678d4c8332f8b0628e8c827f9519744d919593bc952255813231a8a256e7db9e3c89b99780da2e69d9dba14a9e0193accba8dc9fe5939c57e92964db9368f5a35fa4e39339315937c37a3095f2f22d83de10344277e39f2e828435f0d784258a4c31a0f6a291936cd7e935e4ce4ce5c0f2309c0d934c61639d438b0e28c25703c31a33290b96ffdc0e1d99bfd933cf523d3930d932d2f225892fd324c20e2938aed271ccce3138312271485b3348bcd215c85a3248855474cc3a47464c73199105930c17a87264bf379a0593afc09e36c8ebd92eca927f74233007802208c516b05b916992dced235f50fb12390f93eacfaa1c964b31e1889d92bc0ce04f63ab026a3a992ac16e17164a736aa4a302684e5062c18a1f4649f0a28229926c7f23798511925cec21c964930f8a0f5923c12e11e648b36a858a91bc08e139457315ca46d921c10a920cf9640f647f3558e75919cd9691940db01b80d991ecde6146647757b8962578647306284c191bcde691ac0ce146646701c84c1918cdf2144645f7ed90d9916c78a2246457035850d914d6e207c939d90bc06e100a42d913c0ce145644b033850d911cde614564431eb8f3590fc23a02d810590ee00e907643730f97a590ccd963b08ee590bdfb606a641702ea41590acdf2145642738f85b9908c236074641f02f8696905641b205851d905cdd2140641305e9f05898c3da33084097f9cc2e89846f31959fe61bc4bf737ca01d1f4c07212c47cf1f48bf61f3640f393861600263a73918df28e9640b01c9a397f9dfe616e640701889d2299810a3e6cfda3e66403057864e16e63ff319847281763fb39f8b1e2b1480f3088f3e3d08df2203851d8cfc08609ba33d202c2f620287450a1caea2be82862e163f72838da6024898d8fccbb67cea09d78bcc3278b63ef0ba817601563eb035a32d048cc5e04883420f463e73938db61878e758f0d2ce49193324c8926a8f093398f8d2ca48f926247293298f7cce2339a0358f6c9be3885d7f00a80460735a4738294b968cce0652e5a2f68c854214d854a68b5a3368c854614b9a4568cdd7e68c63d736f87ae3c063d38f49e3e77685de79b63d38f485e217d9da18f4ddba17a9e298f3e3ce7769b8617e9e6d8f3e3ce6da85f66c963cf18085fe76e63cb8f29b468f3a3d21808ea678f63d33a99b498f3cea676863cb6c8a3ca17c85ea3a99b258f2e3ca3a99dd98f2c5ee3a99b856c8db2277585ee6e05b2317c85ea6c85b4778e9b461809d9d8f1ce0a78063c32cd836669063bf09d82aa2bb63bb14b853676c63b710d817608763b300e803e81f63af023a3ab36d84e58e9cada3a263a300f9ef1880cc2e880435f30b835d8e7c8b647c639b06682698e5cb523426393391a38f1768e758e2c5da1c062ff0c6a2fd8e1c3128bf63836bb85ea6b95a4f69390198dfce4636da35e13b637b338a3458ddcfea40084058dcdf2e1045a7f7e68e5669f8cb18dbce561725d7f14e9d7d764c6a67646303571a302574636b5ce979a1c5976d8d9cf3232c60970108359765c1722fe81cd6c5dd966c585de6d55e1b30da095765c5ee1799dad6cedb3a78685fa765636302583598d7c02a00ba07d8d6cdb68cd84ed888ccce0698415106cdf288844071018c7e1066357288859a28963532b18c7633f634f1ab9cf58d2e07e8d1cef636c9fc16e3db8e3c89b858d0c09e8cfc166074633b0288bd98cdc0a202a8bcd8cccd463a2632f147a0cf3c58df23d24c83899918d27ad022453901e33c8c810e8cc5238180fa0e8a0ce27a4c8307c899a3db8c822b0620788190190e6cc520e6632b3c59ef18c9cdfa147632330783822bb8a4e015631f32b8461411cc5a411631b3388cb18c5db5e1009e6173bc66273b63133558e212fec0960278bcd28dd14e2fe445b367859d115c456117845a0e08a35045c12604580558b1c09a8b1630f0598225352cd4a1d0630b7469d1e2119cf58c1c3ee116421726d82162bb5b538c19b521d8875a72f63077039d3a1db9cb9115c3e60df84558c0c71657751fb47e89650bfc3e60bf538b4e2845d8bfcc2e3328b3a0668cfe33a918e323a2651e0cee27fb831a22d87161e05f8b7e2a0a18becada2df62f702181d1895ca3a2b15b376cda25687662bb0d9a2b9867c38286749c72cb89c58b4ccd68b450b30c48c3a0f690b18bccb6251c62ef0da899a247a1918bacc3631294658b9c3660d894898b8e12644162df4478f2227762db3188b7234661d333b899a8745f7b30d9f7a2ed51cb332836647262d70f6a0f58b4cb6e345628331480fa86d5b370da9b35895d10e430619307e9f0f8a0843178bccc6258a2556d4dc121d59bfd6cdc91681c50b30da9f0e85d478342c87816c3db7217b9e2d47bd1ee6d49b0e78786026cd5b5317785fa17d9b3d6c3c5ea17b9b5947bd1ee76c9b1217c9d9147bd1ee6c385fe76651ef) (ReplayFast.packedGroup 6 0x2f766fb0c491e5952c42e10a8bea9be565b45097da5966353408a3524538be22b2651f2c2a549944c46e94462bf30ca2bd815cc6a9474bc3396a055030c80621f80c22f085d50e7cc4e0e763f3332a3f1765cb927655667338966527acb1a27a63230dfa3219d6cf5a4f567573d697c99d4c1f207b96f99d3c90a24396cd9d2c41a167674796086494e1d38603e96496b1dac60949bd99d0cb9e2e687459cbc1fa9cb62138848ac195aca4295a673f2c781fa39fa35210b60672d0a0659ced1425f681f2861c42e10a8bf286167370d8842d9cccdb61318e75986c1ee986672f243842d9cac91a5cf672739a967189ccb9689c67232d08b4a4f0671f37b8e899c6cb9a3c0510b3f391099c5ca9e2a38ae99c4df2a388670f44091b1596c1f25968bf22b2670b07ba2896b7c3e26b74b4f2908b4e88d6707169a70310a869a42190219bfcb2232f8cfe46297da450a6f5885ccbe885606b81a8d7d9becc7e33f66f728ea1fb07ca1f98d4d0225f6914e462a3516b7c1ee6b766f30d8a5359bbc8ba5e060672c797a10ddcc160dda0659bac91e0f6a1759b9c84674366e322e8bd19b7c3122ed66db05c81dd9b5c8ba99b664b04d86f699266d37ff8bda3169fdd9b3cb422cd979d9b2c0a20d666c7460a5dd9b0cee245756c724296c5866cbce8669ffd994c36a242842d0d0cc6a0d0a6519afc4a612788119aecefe00566b720584199acc3da0c38bdd9abc53290566ab5f696bd9a9c4a6128888d9a8cdb280d664b2daa6499a7c216804661728ea6159a6d83654a669785a805582dc36a247a0b583ec36a247a0e613da0f99a4c0960d4668b2c5899a07ea6899a3ce7a88a5f5b2d59f5987fca3a87f668b2468e7e7c3668739f8699862c99a8625f130d89f121086683031805599fc19a258919999ec06612f62278898aad99dcc7610449872a5898599cc08a0d45f872db9f8599bccce069841199adf8209965ef97b84295b1c90e5b1666736384c1349c72634984c1998c196104665f05c8a55996c90e24294ed995c8161454baf2588bae88a4bfb2fe81d1994c97e4838bfa8cd80ad88acb0288a53431bb86c64d0664f28ea14e29b664b07282d1892e24a43966472b58c25893c1f228ea24e10453971bb9395990d012455663f3e190f1971ce0a38196312ebe5c62eb663b2588bad984ca3a9844baf30d8cc62eb49af0dd89ad7dddf7632c61673c7a16598dcf1a24a8f4998ce5b27b2662f2698b5e949662b3be8ef235f662707ea251988d04e3e8610b2cba109981cb3e067a60697c65e7318a5e57dddf76225a61f3968a55986c6c20986617266a1a1984cb0e2b0660f3048f3d982cd423a2401731580152a2c9562a266070988fca44f660397593c997fcfba09965fb0c0885997dcdb23678a210e8cb3e25883a197ccb3e0678a7597bdf8209865eb3c68f3d979cb5a34265e32d89f85977cd9e388503743e80ba40d561f1b186e658765db3bd9ffd7c9cb5e7c965d72c281fa95265d32c281fa10ca1ea95265cf3cd8eee7bc65cb04d8a31971d14e4594dfb37e8519970cd523588e2196fcd4e3578e21508cdde388421f031821d4d2d42203f9349886c0aa88665bb2589d6d96dce4e17565b336c8981816d18281665af1eaa5ab02884e9969cdae90049b726d8055968ca1a38d659f059821d966cd5235b8e75965c50e14480de37e659331580168668859963ca064838989815c18617549af26ba05529ec49a128864929cca7231d8a79858ca02858658b0bb878e1d1658707b86ca098658336d84e995fc0c604f602780988cd95ec8061d3657736b8db22f6657336f84e995bd7da7bf656b26d8af9959c9a68156563246a491957c1ee1ab8261594ca2e5948a29956c1f28944bbb36c8bb9955caf22be89a62e15f777dd8895954c1ee10a654f22c88631698861952ce7e8956547007802208765433188b5a60c60d7835826994fc6e61b6960d88ccc7a88c653b1d2881194dccc684b5a472558b963095a336918e1268c4ba72e48ba585acc5e0cda16994cc58628080ad94bcc063088f1a31c652b2ff8c160f460e3300a0e1949ca322898da680d652331a83d204e8829325cb8a3318c95585d616277651f0dd811a0f461bb2d7a1b9946cf1a3c38745343cc622d68d0d945cc0234365132d88d0e3008c0a2bb8cae11462bf331a2bd84dccce84d62a70d9a2a57d2cc327d264d331494d9900ce4e9346397179a401880ccba88062cf270a2cd7bfc36a7bf5a9b24a9a992e3cc5286d42e72e382e58baccd68e5480f037880d5a7cc528ba44bb249969d122c48a12e620f30b8cba883485b3158859378c7be378497b3168979943c8e6372650b1cda16d815cb9281565072668abd940cade3a261bf32c817e86f520728e9205465cb3a29e91967f964ff0fb8ce632c64ef0fb84518a2c0fa8a25e0304d8b75762cc563349fc16d1c9522558d5e3538c622dc8a2228981363895a532daa4ed15ec57a1395a2f31b8c2545eda2e780917a)))) (q (q (q (ReplayFast.packedGroup 6 0x5ac8c3a24a89325a18e5256b687780b9f622658afe24a89323cf968656b8ad60f8a6265ab68738418ffe40090b643190ea1f38856193894998fe63e2525dcf3139dcd941cb16941686f3339ff1a1acdcaa19c7a29ae6863333a24e5ab685f3d495ada16cf5259e68571bb9dc11d0c8661e18741a14c86e1cc61632a5a161a13c41e07f4dfb309880237e667b124816202d8f5d925cc5e7f044df1fca46112dc07e12d43b702887aa13740cb03283b604f50e300c81cd410c2e29254ee736589d6151a67a40e904280a90e23b98d2e385457b0238579a10c092569633b8ce9cb21809cfd8cec5f217b9cbd6bfc7ae15d8f616b2dafe065819e561557f74385f275647b7176a83e55fa84e6bb8db6a1087b602a808e6b285e67019d0668582523cb9d162eaa33a4f35aff4fb81a64dd5acba0f957ea139aca3cb9b096b2e83e55f9aeea13a84202a9afe1768db61ed9aca2eaa8521b793cd89dcf2289d68533b5a33b3cca3396bbe8526bb85de6b9685317e85e672c684fa1185fea12c5e673f68476be85e26bb6843176a84155fe83e73d9af255f85f23cc9d1d55fdaf217b9cb617c9d1e3cb85da36d87b6702957ea10c79e46b557f74da33a02a9d262ea93ce065819e55f683f17681d999dd8de17798d17fdcbaa01f82e23b0876a7fd61fb07c83da06586d60988fbf3ee8fbe87e900299d538f4e38949218c8aa2184e5324083e23946187451901a861633b02aa3398fac48611f837282a50b324290b1834ccca0c4890222b91e53f0cb4683481ee3ee8fc25f6911e8fa842d7cddf3674b683b2668b1a2b268374229155a0cc8c6a0bc6aa252682b0c4a139a09cc4e2f766df332a6dda08cc8e8ab56770c39676101681f0c0a6b9a06c31230ea3f1a05ccd62d48aada04ccca0c48409a03e0de101680b5f6a25d73bc47273b68073368d09a00e15a104661b68f9f82986624f0f6819a2c3a24d9ffe5123ff655311ca4c568fc90e9544e530c58bdd295ce522954dbf68f90051efcdbe1ef6777362a7759fec3ee24b88959e0de3e784867a6fb4ac328ea7822b05a6379289d669859df01a99dd9fde1a60ef80159fcd1ee1928bd19fbdf9a3938e3a17467eb2399aad9f9c90a24097419f8c4a6128889d94fc59238d56c74f586ca5bb55cb94f8bd21b486de4e055b76bc823a68655b35b195b657288fe56c55b723e890656d56c724096c5997e65e32c67df72d9cf617b9af199ecd9699e67db5b495ba24596c99c7cc267d1a71d0ddc37a0dc89350dbc36e0dd5663598a7d73d48bd19f4d8368db8f3d9f2c1da33981719c3c57e8185f0f2668b1a07c9f0d9aacbea9aa8ffd841ccca84166e32c99659990c46644864ef11a9ced927c44692762770188d862758baa25aa70e385619b0f383b230944e315d84e1004e5961ff8011864c37211aa4ed83ecf0a83e53f7266a1914f3d3f64f360730f788ba2185f8b81ca2768a953f73d493f57a5e6428285de3241894a435a7c9773c30e7e25dc3409a175483d20e8665467334920e96453e322ba6e13eacd2234c8faa130538795d8bda7ff8aa6316a1e14d2d34a4e1810203d93e14d2d34a5195d03369898d73bcc6634647eb38d8da21fa87923b28e263778c5a3c040df30287fe0375c8f1d8876a7345c8370c9d4e20f885273f4d274189fa24288d25138c62a1e784e170cc83e2119d016f0cc9a3cd451b36a8de638940df3fd851a0378c256eadbaa74c9cee6f05bab6ea86721a59cd96eadbb21999ba970bc03200881451dcdc2e7a59c8e1dc87567205c2f70b9c32778876a7705c331d687767735c2f70b9c321d79c3d723de9671d87667235e971de876e1d89e9525bc07e25b4a132848e351c8cec21c8626301aa26204267cf36384bd8d0e3428cf8a258b6c46e8b667cb07ea7c70da842d85ecb7285e66f711ca081584cc4e584411b31a8a8a015811a289664f0f98451944d1425f683da9bd51e333380167628302257a64e101510b2d8a5110c9c2e22ea8ec20c991e23ba496f0c9910a25b51bf2ea8ec246f67c386f8f3d9efc7e21cf431f0b8831d9eec9aa28b67b70ba83f932eccba32f8cc255f6263920848986ac3da86aa261105ca7685384159ecc17a1755f6711b9f659ebc92e0fb8f423d18c2293084613e6cf9a25967ab023a7a736a84e99e8c17a17165ab2e78b920d647bf1efa5a99e7c0b6017823a042679b36290fa259910241267970f2813d9e4dfee0c6916e40484057ddc92e0fb9f7582fe1be82f63eb2fa8bf2279632f0fba02293088950e0e32e8fa8382118678f01b840206a678b1eba571902c542902678702f86621405ff30c391e50c8dff20c861fb45097da87e4ac728e8b0e07d8ac69e0deda77f677f0ba834d8a2cb468a2654304ea541944c21a944846e3278ca22bb8c1e114626b28e8b0e07c8cce06683da89a677b1fca7699ddc9d6259677321f9f059dbc61e46b676b154850d9d9c2369c88b465ea639f0f7a39d396ce5a173676339380099d7c312) (ReplayFast.packedGroup 6 0x464a04a46291422e5931611e92ae2c892ce0d996aa2419a424aea8324cc92962388ce27dd4b2382b81e68958e7a98d4ac349a92464c89b464c689c64e49331165c14a4b892f6254802e255804a48a9bf62c8926a4c58b261bb85964a093220748c822b0819a318927a6bc983a20c858e1648a2d4a0c5964bd814a4b89bf62c8922a491802e012803e832931a05080fa4a0927a08899e94a0c95a2e5a4fd165c14a4b89bf62568b9611da4fe6fd847648a93164bd814a4b88b221bb8b2649a802e0129322074819a3208c621658d0289c4597254802e255803e6d98a26288859604f4c8349a922a4c8819a00b804a07492f66fd8b26491803e4c681422de92812c8cb2249e922a4ce92f605292e22568b9693fa27249a9322338819a320933177cc92e8c14b2348a9bf6491933a4bd8b2207c836249a83da86b9f8d6fde8be48a9df249e92f607c803e012822235a8d5e4ab931649a86c20f69a3e408914e3f19dfe4c88e8a2c98e7e6fda83a2d9931977cc14a4b8804a00f92a24ce822686459eb07c99e9767ccc282c528303e99e12f3cce2254802e0148bce4a09fc11a9c4f61a99df1753de3a78985f67675bfb161a5ad6a8cc6a937583f07c8ee54a8ccf6a2f414ba2f814a83c8f5220e895200b805249a9246336966285092ce0d9a24a4a893314e4c95200b80524a8c85a76292833bf834d1bcc46e8b445ab2e58956317a4dd052c14a48885aa4a093161bc92ea03f8d4e3578e2e384802e00f81461ba870a69d46f31bc814a48893169339f1e831a3711bcd2720f8814a488931620e92f61bc930e310a6fe75392f11bcd31616a928205292224bd81f21bca0f248e46f33149391052c5aa4bd86f24c3814a49ca55248e83626d1a81a4ba414b11b92824c5895200b8d5e353803e954a2da8b4a1a648e92ea38b814a9328e120409aa11bcd31633da4cd16bccda59845ab938983e488852220e92f635a804a357a1d226f8b1696f92a21758e8a39f9e567b485a616b85aa2f486f67a286f26fe828e75d681b9a292a19eac85a3789d899a2c3e29a261d34c5983e8749221938d83e4889316381a1d34ba9b46933583f4c5883a4bd802e00f82362c9a4e283c923a3148cda598a1424b18f0a0d9a3727c7a5be4ba814203e8e0660fa1d18dcc83a336966285092564bc895a3368b9632c83d648e8d6a353882ea1a8e764bf88ee539a81983cc83a336a0c65985d4f339966170cc3de3309f8e06588ba8dc528f7539c3274f52871f0928e13192857d5c3da7d5a0f14c9c46a44152f74c98f524bd62730fba271162c58a9ea68bf35c8d7a3538d6a357a4d9a2ec8ba9984fbb07c8fba77f44273308425a2dcce27f061470d8a145a2cc02200983f9a2bc1a693a68ab0a981d9a29cd8627584b5183c60e15e68a3160a789a27d57e6c1689b2d48d15a25c23e67368936859a1e2119a2129bd13629b688f0f78c4e258819a0c491993e0c48e3748f81352cd4a13a68771148cae80268633b5a7e9a17df4681f685b0669e2d1cbcef21cb5ee70d99ee59ffc3163b8839d2b0c1f21bba26a2fc8ac1321d12a29d49eb27a8f6e32196899f5c31683c663b0f6a7fe827621f45c915a98e44330d881ee88784319ddcb6273b660b391a60a47d675f5a99179851cc4e03ea1459beccca82c65ff319a2e9693ccce06683da6939edd92cc44608a561730c89622c0899a58560ef0f681ee83b62030c6a2018b7ca1a2e1621f7e0a289839ccc20f6a21e839624f8b79149892cdbe83661539748b0a2fca251840c06a9dd60ef1b2819a97b5edb03e899a07d8b1a0999eda2b2538f4e39611435c94a4359ef57eaddfa6f5867a7875f1372b854273a5f0f14f9cad725cdee2b98e892f7c3e22f756b30d996115abc3da30ea75d5aacc468a943c70d9a0ed0ebc3c60eb8c255a9c51291896873c58f3d598c04a01483fa89c54e73b59aad1bee7d61be4ee789289491becee61be94e5596c1f2596a5fd4e4c0f60f89f113b9e8763fe8ee5405ccca9be4ee7a1da1023b996b24058bd25a1a85ea168f423048f4639e88a23198cda342a6f62f4890a0da96625aa9f1e3d494e64e496a65ab83da7c356ab3d494e64e4a8625aa5c93333a24d598cbd224288a22b3966232c83d67ea9edd5a1e1023b9a87620896855ace8768408ee620888f25a1cc6633691066ab8f4234283be3c38f463918dae3c08e762a48859394cc3a394529392ca7f93b9c82e2f4a85a3d4a102a1d8f423d18e46a1a8f162f487524a4929681fa62a134a7ea6ab87a23d492924a5942a5ac94e65a1a07e0d9831284a88fa8548db23679c367258ee6724688b6a79f4e836687b0f68bdda1dcbd2840a87620888163d4a879a21e7eaa20ced6472687b2f4967a50a94e6a1ea86a5ac687b0d991ca81d8ed63fa9002836a7ea5a168778408bd259888f6a1d882e9f5966a59e94e62308cda831a6f656ba87a4e4687f31289e9a1ec3da1b09dc1a1de1022f4966220787f61fe8f522f4966a50aa876)) (q (ReplayFast.packedGroup 6 0x25ad81a25a89be8ed93da8fe995d4f6d81a25aa3b665789be8fa996125ad81a019853e68e903e3e5a1ae622896a617825204280ba649a3a68a2496b606853e0199a3a40f8f9686b988a237827a25aa2fa8a2496b12f85da25a48df606a0ee237995e47eceaa65048df650806614f9a3a40f8f9640ba00e902a1ae62288de658a3e2649856e379a01d237c53e0199a3a40f8f9686b988a89c8eda40e866a12f85da2b6a41664980ba042810e08d82520e3985e81198b623793da25aca5a2a591fa65448df12f85da280995236684b625a99660c483167a287a66528946237641715b8bf5902c9be650a3ea658a3fb376a5dd8fac06614f9a3a40ba00e8f8992615b8de66aa63e3199a6ad89ccc9a2ff8d0983bd81a89c8522164855e657992602e806668e903e3e584be3048c9a2ff8d0a18e985e8eda0ee04263b72e489be27599522a4a5b189ce2721c25a3b12f85da68e84b23658d8e1d499667a2995d8eac63a61760ef83b8f418cbcdda8a562733268bfe8ed602b3698a25261cb92261532b1fca449250c28a63644bf8cb994a8ea8d962508b9a3048f421d099461d9a2721bf852216484be657903a3c8a02a4ca583b27598398ead9663cb994a8cbc9428ea86fa180a32e61763b734482ba34263ab1c189418e8ce8e658632f0a898d97a2cb9a2e49e893bac3ca6364943650a32e2508f2e659494365086fa17e985e2508522150852614f995e649981a379a44d250ceea25063732ea98b53bac7521dea12262d494389c8d968cb84be40ea02a2e48ebe65489421e187a265198b63b08baa3ba49432e48ebe6548b9a84898b62ea8eea5c88ec26518742250994d8cbd94a17d86f98b6e78607598898a5cb9a2e58d9e5a4628b3a7996189ccb9202080726548ebe617626f19286f9887ce463a261d30ae98d9261c9be27589da654898665561af02d824604261931918a9ea2a6123025a5a983cc29663660ef08e825262298da2b49941821e08663660b30218b962e781669a053db2de93da65560872e48b9e0ee8351811cb922e7a6917e1cbfe32c4d032ada41e4158fb60804ad37e1a046111a49e0a2847e3408c1211d8c661c18ad23c58f0e8ed803a8e86047111828a7e1a08e3cf5ff730ca0857e1c4460a29f8611f5feb3068f3a2ba5f8f2cfa0ed7e1c4460a285957b4c59611f524b548924a5cb96c24eba0ee5715e8b3688f012b4ccb22b48d09795c06612ca4820435e2797a893577fe5fe11d5df338f867e9059fea16e5c1715892616bbdaee9f75bf718d87056d1c3ee22444bb1b784b9694c9d625a4aab2aa84c1037cc2203759eb56ca7d9677c92e8cb583b01aa79946fc76a46f51fb02091f95aac05e90f568b3649ff5585ccc6585566730ea829519cc5651953933c6a7d14cac76690c531b17ea409410c76a41047431f887414c3c0ea67752f730ea6dd12dcd9212d52e315ba4994b6c08ea2852d718ba4e54b3c6428ea4187061a61d396c186396400b8078d5600252cb1b7a6054b1c59a94c519732f91954afcc5e59952b7331a2954a9dbb29e89cf54a8c3ca1675287231a66149cc5869e251fb36691fa1225263033a429492d72e2cf93ad48fc5fa1be44571288022012817a11552337389d1e1999d5d466deee308a0212c4c1fa24384291f5cc362e28cee266a21d16bce722f44597336814b345a806319847500fd19a16b814a00f85964bd930e495918a0f58cee60d92c63c2836a1f592229549b464e4923a4ba92fe5a7899a249cb8a8119a9d1f5d68a89a92f27c7a87e4ba45af3d3859512ec196098414b00f841e05292a216b92d900fc14a49c92a200f84ba4b6924a48c895a2e58cda4e4a1424b58cb24af8cca0c483d66a791ca3fa8ed6400a1226ab44bb4a8803e2c4923e49c859600b8d720148d4e49892824ca83520c4930e1f5983a249a0ae12e84860a292b63c08ee2726894271c47d7498923e4a0932a0c4802e014835231492ca8f88f0a0d9a2c23b58ee23f9a04a4ad90b643b88e64a989061f687d6a0c84f61c492852c4cb1249c52bb308a1f100fd2724ae8372012803e24ba642089a0a94aed2724a8814a83192d94a5cf0a0d991714a0cce289c527b8faa30549cd272466cf52165518b2568b963368cb12c8c3da10a4b13336a2712c1c1f68a24ac38668479165c14a2568b964b88ac2165a4fe49e459749a8b122c192460d88ac2165895200b895a01483da4a8933a2dba05e3359f868328c2a2ab93320d4931a0638312466a8127059006274a27d2c4cb06491841e2b085964bd926a11e83da254895a2db8cd62ab931606381ca4a588c62c48ffe5f68c824ab4b13254a8124cca5fa1014b0705292e21658ac28ff933a4bd9a524c68b1230f926a3308cfe46297da4c59ef660d92cd2b0e8be2b0a5521654ac34bd932228e859605292e24918ac24ce8b0649a9f8e46297da4508b224ab8c8249ea3fa0799df1320c3620f6a26d2c8d2464c892f605292e21658ac24ce8b0649a9f8e46790f6) (ReplayFast.packedGroup 6 0x5a28baa27593e25e2432f8099175043c4c61be40a301e9942652985e17f808a01998fe028801e135808e133960e2f4981a152853224e995e649994e1fca479028cb922e780a20d4810d0c7c27e95f410f652985e62d8402022806663f8b921e287ae65199665a29952886810e16081bb39c9fa5043cb9201998fe65298b632a985e100808a1e2994622687ae659968a654a21a2969fda3b082e2125806e01e994217f8752606825206e8fa23e790a21c9872220f87c6653810e07598d9043c07a650985e606825262280b60568f5e4858b6a0b140a301e9942652985e17f808a1d4806663f8caa3058bfe0e380a262d806e100878a1eb881a651889a65982e20c78ec23f48fce0b78fa61c990de20f988a6538eea07583d1028c06663f87aa022cb9e2e68caa022810e226408b1418b9e01998fe2e4a6ca617994a2e68b9e1d29946022994e20f98b6100875a544408b2e68b9e1d29946652807a650806663f808a1f1850661785fe1fc99260cb808e028981a62d8532100875a53384ca52b432f617807a650806663fa5821db8582657981a094805e0cb408b0228506617476f161a7a51d7cb923038bfe28b8a322a5a219141c0668b198fd022c06663f808a60684bf02383b7160a581022c18e2e68b9e1d29946652807a01998fe12f9926022855214180a29d183b5141c06663f855201e994265285fe06398b610094ce52ba746152801e91e995d138cb922e7a6c9022c06663f855202244bf017807a65082526528b9a2e7874a651806663f8b9212f875e8f5996512fc07a650853203a806663f8b923038bfe12f84e28869fda2a48a31138d95e373807a650853202e9952275810a3e398da803a2d912fc06663f8b9236a84be1619e8a96b995258aa37265944bf01998fe1268b9a2e58b928869fda7f8a0063998e1d0cbc07a650853202e806663f8b9214190563e5810a26f89d67f699510a0c9be7f6410f1d187e2225407b01998fe18c8079022c06663f875a1d798b61ef996501ec06663f807a805806615d98fd01ec06663f996601e857601983b663f407b01998fe62d85767e9995201e995e36aa4a69c384e2617878a6529946100968901ed8b601998fe15d9fa66548baa01e981a3038c162ff8e022758a2e02283d204392ce617410f2e496a23298c9a063810e5f78aae0ae870d043c1a655b408b3038bfe01e8e0228b981a65489d63298b92326934a63682a20ae985e6558aae29897dd01ec06663f807a36d857901ec06618c98fd019c06602298b5019d8da019807a16382ae1c2407b01983ca0a0988a043996601e876e65784be12a99420cb8542021829668e902e80388de649856a92b48df373a7850a0c10e659876e65791fa01984aa12f828216387090a0c28209b832f3cb864904fc0929a8410f04f84be176807a1db995e363877a130903e3b68066043894265484b627399560ac98d9043c13e043806504fc4be176807a1db995e363877a130902e80380660cb995204f9926250858e23749431db995e01980922e4994236c898e2818eae65548df1db995e373852e237988a9e1870a65048df0198092250413f019809215a80ce3ba813d0cbc4be176807a1db995e363877a130903e3b6903a3f3902e803806612a8b9a2e48b9e2ea8a6612d93ce26f832e148858e15a99426498dce9e1988a237a1f6021985e066832a00382e214199461f187461e18649237c06615a858e1db84aa4a898d90cbca5a2e4832e4f3476f01984be1768b92166a3f6654808236688de02298b61db896a6598baa4f3877a130903e3b68f7e29984b629689be0cbc14e70b838e0cb819a8bd985d25ac7a67a2408b019808a821476f2378066166876e6558a1a3ba814d1dbc066166876e6508a5274049433baa57d1dbcafe12f85da0198b928fd99520208d9a652876e130903e3b688de3298c9a18e985e2ab8402298936e2d18965237c0662378b928fd995263684aa12f806625098b6617823602085da0ac82ae09f9956192988a2988f2e056996606c9fb229949432e48b9e0f0a671237e0f2019410f0ab98d9019c8de655981a250988a09280b6019896a26f810e9219a39043c10e6068c1214a99264b88f4125ac10e25aa53e650494325a9942250810e25a8bbe65048df043896a65085921c2896a8749941043d81a657810e276a3b6655410f65788de655810e8e848df261981a25a994212f82568ea410f657898608d981a019854668e903e3e588de2e0988a02d810e636838e1214b83657898608d88de3038bfe2b6a2fa2e08a9228b498760680661519a3a40f8f967ed896a65088de12f85da3a499563a39962261810a02d80ba62299261578bf5261d81a26f898661793da29681b2056988a0a4a2854f6c9be8748b853a4c9da04280b602e988a649855e2fd8e92658496b25a99564f69d033a899614f6c96a65593da3ab995d4f6d81a25a9956097806614f9a3a40f8f962e48dda8a5849e00a992602e810a26f89d27409951))) (q (q (ReplayFast.packedGroup 6 0x39186a22e68b964d6921219284c6136a32e35f93566628df214d9929022c23608f988e6388446823401b01b85e6057801a40f9fb602290de06d81aa6238a5a08d825a09499866088ada2de8a1a3aa9989022c5e601b815e006903e7ed8b923038bfe02280a2661825a06c8a5a9a8a5b200a80928cb8a31028c08a2a48e4636c88ee39d408b179879e641806e1d4998236684c240b903e3b68f9602287a6664408b25398e201b8b922ea8a660668a624f399860ac828e608988e14fa67a0c196a9001c08a1e7808a001800e179815e062998e62e997a64a807a01b8402418906a4139fb68f8a78e4379822638823662380c6028418b1e2808b001800e17985a21a8818e1d4808a1e1a26d022c5e6057998e64a990601e8526062400712a800600385e6057875201b808a1e287921e199a664299aa01e8d9691c408b179815e663997a01e90627e8801b1d4879e1e999060229991001c00e179815e006893a12a806e1008006663997e638807a41a9fb69e390de094988e60883ca1424007100806e24e88a213c85e616886a2063875216f99b215598f2201883a1e28792192991e67194d236587ce00190c2628910e111a65252045bf10088a217985a21a8818e196878a19294c912ac00e179815e1d498ba632807a1e2879241898ae6339fa2919408b36584c1006c00e0228de600698ca3a598c5006c75245f84aa20e85560068e9666245b31fca455155cb9a2e786b912ac40201b88a2179815e168875232a88ce12a91aa43490ce436889a1ca865a1959fa27f59fb662885be9e3a45634882521309846155991d022ccaa228800e168875202285b220e889a1ca91aa196865614780d662845b31d4917e2e68b9e16c865a1aed98e95e99b116cc40222885e605785a21a8818e006998e01e906a7eda78e0949822532831e192408b179815e632865a01e9fd6423808a00398ba179872a147851203585224769879022c00e62e801b2e68b9e1f9874d003c01a2118caa06388a2168871222684aa17986a200398b21278a9637c808a2e68b962f4a7f21369691022ca960068846179815e32a88a2168871222684aa00398b21ae85b241a8fb624e808a6304a97006884632a88a2168871222684aa1c7ce9e63246bb1968656632876e61e44ab22885e605785a21a8818e1d48402535864a13194b212a86ba1ada78e1c6e45e23344ab179815e16c91aa41a86e290b400f32a85a21c4801a228889a0638846179815e1a8875219385b241a9fb6003840246aa78e53586e219284c652c400f1d485e60068846057864e16c9062428904e00387ca12a98c1142c44609f847512ac752006884619385e605785b241890a2413800e1f1818e12a8236094823e602987a62a83ca7ee400f1c6871e0038d2e14244ab211864e16c906a3ed8caa1688712228889a12a987a02f81fe107893512accaa1688712228889a21186a22e58b9e595929a4e6893619284d667d408b05784de37c87f215a876e1478936602987a02c841e094865607f401b00684aa16886a20638a9619280892a5c5e6261c8ee1be496b37c851d250cb9a2e596950c7c556913401b179815e0c789420068e3e01e906241a9fb6179815e12487522e4879e1eb855262f99aa01b82e225a999a8868a5a06c8a92096999d25acec2428894e3648f7a4698dc646e401b00688521e7855266584de66949430c7801a214990e4b886533aa99190c7cc120c798fa6428f3e19385e63aa991a8cb88ee4a244ff14d99190c7c01a214883a179815e1d4879e1eb98be64b99aa0b8864e0c787c620587223dd9052419807a8e599a634a8a5213f8536668431f1e7992e1939996179815e194807a418906a4138fb68f8863e639808e16083ca0c7989224d823e02fa84d194c49a66983b78cb8eaa668401b179815e00683b6194879e1eb98be64b99aa1938897410a03e16c465363e990a62b864e1e985b2648906242890410edc5e6057875212a807219482e20ed401b00685e605787520ed806e0b88652225990a41887a6428904264848978ad98821db807a647476f37ca6b680746533ea8d2616f43b7179815e1d498be62b87a601c98ce36584c240b9fd60ed807a632401b006879e62f401b179815e124806e0b8801a42a8f7641985be16c8d361948f7a02ca76a1e787f2665401b0b8806e179815e12487521c9917634e8d3216f906200685521f180b2143463f1e79825141c4d61be44cb18f86f90eddfd60b785be16ca2b634c864e1c787261f182e261e841a62c408b17986f901ec65a909406701998fe01e808e022879e0ed40a302385829e5407b022806663f807a01998fe022879e161863e818407b18f995e01998fe022879e3038bfe7f88a2e3cba01a65998b6606806663f808a1e79fe265489d601e99421528b922eaa8a659296a243f855280397a664986aa43e408b01998fe02287aa62d80a2022994a01998fe32a8b9219092ce3af99521e287ae1608586651889a659981a657875e) (ReplayFast.packedGroup 6 0x2614283355a01d081c0a208141ab028808a17e81a9028c79e326a44101cc00601980a212a8072149820702281ab3a7991d028c5fe176807214c852614880060198b9206c800e62b828260480a21e187a664199228fd991206a91bd06ce3ae18f407301c81b208185fe1e7992d081c1b200184aa01941b301c85222e498fa17e854214f993e605a3f664d81b2298a5a264e41b31d498fa62c806e36684c240f8eda25980db26f8e3501cc006019807237984a22e68b9603641ab2968e4e1888f7101cc6d206c830608181aa01b852202287520c7854263b87861e983ca662807267082e240b82de1c887c620c431f0c18522634831e1fc8c123d2431f0f28831081c1b206a87520288206379832e1008306148831e912432f6428542668431f1f1832e1f987f2641831e643432f1f185421f987f266299ae0c7c83e24e832d0c1c306150853e6104307604854a646420706c81aa148808a913851208184020c787f20c1431f24e83b60c7991d0edc53e611831f19b94f5081c2066424307643853e60a420714f982506cc00601981b207fc4a22e68b963938db635f41b306a852200180662e48de606c854a1eb879e67099a217f84021879fa65378baa66d41b306a8522001806606c863e17f84021eb984a1878b927e994de2ea982d06cc522001806635081fd06ac522001806606a81b23508de6631854a60281ff023861e13941b3001806606a84a22e68b960c7980a15298c636a8e4e35f41ab1288b9a2e598ae15098c637980db3938205022c0da02298ae06a8522149853e62c926260241ab0018066036800e02298ae17e81fe61e8e7a128875230484b240b903e40ca00e3ec9fb642481b262c8df206a830623885c225087c29dc8f4107fc752036808a62b800e17e876e62c852612c903a19a8006019a4c290488e262f883a25188d1022c006019808a07f84a2930a41223883b507fc08a10080da0018066128a4c2904a32e00385da20e876e07f82821d488da4349fa21f486510a0c52613f41ff1d481fe63e84b240e866a25188cd07fc5222fd84d5022c0da02288a217f840207f82821488496620988614f8df29139805125c0da003800601990de3e89fa214884a28cb84962508df2135d8fa150993d125c7521f0807263e87e6918428307f85fe22880da00380060198e5612887522e68b960a090de3e88fa67e8866a1f498fa37c830635f883a36b88ce1f0893a030990d0a0c8a239584a21d48b9a2e5988262184b237c830640e8d7e20e866a36b88ce1f0893a030989507fc00601984a28cb8e7a036800e17f800601984a207f85261d484b240c909240f9fb640ba00e3ec81b26278d8e1d489462aa41ff17f98824378fa2413a32e6468536237408b036800e0018066022828207f862264241ff1768e7a1d4852612c902e40f90328038fb27ed909206c862262441b3056823e19880be9e190de06c91da13e81fe0808dd67bd8a3a2c2a1ea2af428302280da003800601986220a0430737c9f0600ca41a14542831768e5612887522e68b96642992e37ca32e35f8942668807236c87c266a903e66687e63b6a8a6144856a609408b0368006019808a06a923e63e41ab37ca1ca2a18032995408b036800e0018066128808a149853606a408b128808a48f81ab8cb9919022c75237381aa1e187a6022988262398a617e84b240b82de0a0408b0228dce9e1904a40c909e4c699066488283410883a8db41ab642989217e84b216da785036c0060198e5612881aa1e287ae1e780da0c184f265e99aa62f99a264b84960b8806e14d8dce0a09892056866202fa786412909e3d9904249f883a131a36d0a0c06e1288e5606a99a22e58b922e7817a930a412135883a015904202c80c642a863e3b68f96094a8a6042828266644f30018066136c5fe12ac61e1be430715484dd036c79e1eb878a00180661288e5606a875232a8c12305889290484aa204830617f80da64c98b264a988624e806e100883e1c690dd036c5fe32a889203684da62e861e20f87ca59b40db62599ae036853698888dd136c402136988e20f87ca54944db197893a100806e17f90de3e99fb619a909623391da20f8536662430765e99aa62f99a266598920c1992d12ace561288b9a2e58df235f84da8db43070b887ca14d88de7f3872106acb9a2e58dda36a8d7d036d99663080da625418b10088cd028c5fa17f990901ce6661308d96670400f01c806e62b40070018786003401b2e48c0e2ff8019022cd8e3619921006e6a296c809228c400f00185e606386fa16886a21e28649001c00600385e616886a206398ba006808a66186fa192849a8cb8eae662408b003875262e8006006997a45f997e100806e179815e063808a9e38fa27eb98ba16880a20628b6a2968a926608a666648dae06a998a84098220ac98e106acdda388418b16886a2062998a8cb849a192a599062dfa21d4818a9999905062ce462e68b961268db69cc8d7e37c992a193853652a40a3)) (q (ReplayFast.packedGroup 6 0x345a2d25fe899a39e8afe7f290914bfd0524cc932e45287da3db8cda58183da7b7890a40897da45390e65bf86c6a0c894a1be88a22308f365cd8e6239b8e723bca07e4248f3e97596725fe529b0fb8cda24b8f422368f463018c123c5a2ea860514b1f6914a46acf5251e514b1f690525da914a60d9795452d14a8509605452c8ae2409b1e5f690e67e796fd44ed0927c797e5414cf521f64f6f1f689e74278f5260047db51697d241497524988cda27990921f688da57b83da44e93ce11d8f6e84397a544eccda85e97a6381913a407a6ea5b9513b314912e812a4d28a992fd1f6c9e642497d249890525d4945a5df83de1f693ce3db929a5e94f6f381a2823fa8f8a40091fe84da4d222894e51f6d77e4248cda5f48f0a0d98c5285e97a69b18e0644e846e44291068b88d265f08bfe30288f65b98e7a33b899a682a22a7c18a564528cb28138f6e11287da626867a656513b5f495ee87691aa406901e400912e484a4d21be8ed623b9aad279d7d249890525d4945a7c797a69b18e062798e722f4913a4f3a28203e8b4606586de835513b5168c5244e95ee5b9a6ea247901ea1e912e13ca4d24bfe8625c849e75f49f1e5e98e063369752314977e4bf93ce8a080fa2d18fe63fc97da7dba1da41e89e657b97c22658b522909f5e34599be10d8cb14bfcb6e8b4a80611b92fb30192bb24d8f414a6d3ce336a5e65f096e64a3c6ca2b1528b39e8d25498d7d23d397cd414d45a42797ce3fe9836850a5ea23d96e65df95ee498928a4f3905212c90914a2e49240690020d88e7a33692fe4bea17a5e9a68a5f08b623a18e82a018c024a39092333921282886fa4a297214a3ce727d78bd207986b29c1528b23ba62a6ab513b11b9eee302a05d25dcb4e269897659c505351693ce107847683297a641496e5320e5d687a8c8141ecc5203ea0a541bc1a622e85a61ac860641b907a431913a88c9175321c19a3338a3a9448c85413c1ee413a58549fc91e7e34d633588d6e3a252630f683de576523f9558b7d485cc9e3cd52130f7a6d547ece721be51db07c899a2c6a25146fcb46266a83a45291564478fca2798eaa09951bb837826946ad5ee5c89b365f451a74319f0945fc3dea2e5177244a071443c1fa86250fb2be803d437c362243a25d436c1be84f50d3167879e91650a79eba7f9428c196101509f3d68f4e5f4470318e8701425d2ba7bb509342497b5236c3ee24ba1f22368f45329c13232950933d497f1423c8c277050670f6830ea0950532d181ee9c2904f7e0a1b1412c18693e450b0618cb113cc50a13c940140ec2162908fed40dcee68d84fa732888993e8dd4e3e985ea3e84fa73e99dd540cc77a797500f6c59b393fbc01e00c81dd3f7dbc676c8656766467379086726f44fd378a9b6a17c9e6d3f3de666d885f27884fb717985fe78f4fab02e8a629014fa775385e276d4fa378e85de79a4f9f3dd8f9e17a85f673d4f9f72d85e272c4f7772f9cfe1779d1d174c16e1744f733bc882d3d9ccc67fd4f5f314a6b13d2cce23bb8f353bad79655292f65124ee701080260774edb1989df53a4cb928c64e673568f1e94e4dd700d801e0d646a75a986a5365cc5e3654dc734ba7b5369cb2e2588a71368c5c69e881821144d97338a359363cce22f64d3b6cb85e676a4d3701080260734d33463a17134bc0228254b2b2588b2a8834d2b1a8825e0919ac50bcc0360bca259349c73a4414d2330ba0e52b1ce7e2b14d0f07da51d16fd28e72085be2109cf9329cc6a8574c3f0c48fee81d409332b8ca20718b560868aae02482c12e5c19a403913a875a1352e0c1ee07d8aab3d496012a5e15a4a148a72a588c222995492a5d52222b9711270e7e657488fa57749871738e5a17283f632c493b0f69e19238d5b267a88e2244891e57548e39ca95cd237c1723f748db304a0bd234cce297648537629f7e0054807230831a84187d37cea2bd1f2c92e6d147c374a9a260949b011e4cdb618c857a2a486327f69fa615f8a3116ece3e19f85b91dbcd4291f474f057852a17b9df11cac5ee634472301790351c7c4a29dca4b519ac66a1c6d6ea3d497011aeccda343444f1fd8c25034c0d2113466f36a857e389466b3d38f5a5bb46533398aad192e2ce2708c2e30e947d18fe02a38d45bf7209d3916de242007a30d155cffe2faa809145c3de4299add01cc072692450b0c6830e51644ff008a1cd13ec3be1dc44f30c59559135cda63689fc1130cc3e2d0a0e512cc91a7e3449703f8fc1118c1ee3b9407301c9e11116c1120f443b72b589b90cbc30e71d8852714431f85e84750c1c67a1a29e15081c64a06ad1ee1be418b36d8459055c6c656a40a30e18461022da6a14e9e6d01cc546761400f3839d59001c3060228006251832d001c08a1c7875201c80a200381aa08184b240e866a022800620e818a0cb40071d48006019808a01c81aa028800e08184b2393903e7ed9f7217581560c7823e9e3832f3a799a50c7c08a3a798a10c1c1aa) (ReplayFast.packedGroup 6 0x4ef41571b186ee4e940a3218864a50e831a434944a22b83de05580a2850941a5168ed63369aae0c788f251a8e72201946d192c86243481563c680a2192941a336872e0c7946a3cf943251283de490924627c947259c8e863be9aae36c862239b968250a946e1698b2e06989627929d06a2a9b4127cc1fa2668b168944863055886243488a685089f23ff90025f690ea42c95be3079f9d218cc3a0558f1a0288cca19290d2336872e3fe8f3e598831e23d8e7a3ba901627c927657795be57e8ffe0f78bb2431914225895fe39c96821be8e862189602322a5053bac0a22e888a222b9aae5778ed642c91d63ba50d360d815542ce0d243796d5307d5be23f95dd27cc312332a0da10383da577464b850815720b815651080a2192944a27c941a51d8cda0c7946a24d94323d0a2e29a28c0611d94722d8a80527cc156510864a51288fa22b83de49092460288cca50c89f24d38c1e51ba1362cf900a41b8fc650a9efa23b81f66ab94723be8ef259c9149307ccca02889f24d38cda7c7946a30794722908b528ba9f863458c028774c1f1b188ae39f81f64f649f3336846e4429f668b489f2345947251a946e4518afe28e89624448a6927cccda11b910a7d9a2d2349947251aa68e51b464b055944249092460288cca4a6941a7bd901a4089f424539432336a7ea0c78ed63bc946a7fd946e5a08f163cf8e8651c86372c5910d055c0a205586368ae89c242c901627c463705580a2a2195d25b3864a43788a24069f426ab8ed64bd41570288c1e42c90d205597420f791d23368ed63cd86366fd846e442a2d29828d25434c0a230790b205597425b383de83686c6474900a3b590766ab88ee188967a1699cf6181846e06593b5055c31230e83668b0a24a81296d643b815542cc8a222b974253991c9307d29a02849f389295dd192c90e40540a302894ce19288f65ab84b5192cffa028878653390b212dcf5a58240a385089f21929836028882d0e0c5ce00884e5028c92e3d180a224b83ee0e0883243492329f88ba212d81263079f523c58f41307c21a82aa30630782b24d2a3c28c8523324b83ee4a440a3028909b850882d028c0a2426967e27c919a535828a121509b028864a27c89320e1859238d870a56a821a8c7a00927cd4aa1e1a88a53347873d6976d198c8fe23e96cd192d096121828a53740a3028960e29480a316180a21218ba2192866259f919a1e194aa22b909a74c9d1e19a923207989f2736867e23b92a548cdd326ec9baa1a28de673d851e2f0a56a955509b4d083128369006812a2c24e547870288486198919a00f878642686231888e31426c48623b8f3e46086fa3048f0e6bb87b642681ce00a96811e1c66259f80a2121919a4e288ae1e192e248c86694e2d74251297925e683662c79a411e1cf46198e14202894d212d86629048ae2121841a1e1844a4e288ee8d986fa99d80654e2d4aa22b9d1e73f9ce219386691e1cdda02894d212d8662904a5de3678ada2b9938a84987a61e1a35685b895217296714e2cba2849a3563af8205198c0a253484b637684864e28d9e9779f2a47d88ee52a88ae6ee9d1e19a92e21989ce14e2c0a2121938912dc486425420b7549c1212d9d61028c20a38d9606086a00a32b962a24c80a158ac20a20c55ab37695a9581c20a581960f59f8831535d4d68085607376820a56ae33280c420b172820a56a821a7c9968697745cb3d69335082c03e172858636795aa452820a36783a659f89f21be88c65818f323cf8f46304a07e1129ff9581d1ee19a827248c45cb00f85ca56a8d9e45245cb36795aa5818e4e81fa022172560756a8d9e3d186fa23196063cf8f32304a07e7fe843a4b89baa19a560719a86aa576dbd680e9e1d56cc92e3d155ab2e894d208695aa127802a01384a249092aa0d483121b194c956ad4d20868e82376a5de367a00a7ca8c9e25691f698a88ee3cd54df87c94d724b8c2282a54d3376a21d533cf5a51f54cb6e99c4e19e9c4152bc92e0fb889d52acf5a5e64c872c38c8547cdcda74b853a68645570f6a10615591f1359cd5a359548318d86f951eccaa11450bf7da90be597545b0f68cca103a6aa46853db98fa8394e6c8f625253971b193954dbe15a841535b1699cf5359cd663a2534b0869f594cccb6e7c64dbf0d883da0c48cca36f840d4cbca3a07ea2522fca1ed4c6e15a7cb52ff07ea151498c19aa0047db1f69262279a0c65bf96065f4890e0f68c66a018cda2bfa6f64f39f8e68f90924089f1e8ba914e5f9910e5fe49e749889e65f452633d4926149ec21203952631f69262319a4c611a847257b93ce5b9927a42484b249f977e60d975149ed5ee4f396e607b86caa018b668ba97a69b1822a3819bde46ace721c1514b398a1c144ec92e49e505323186f90c7c31e8434f6f167879e91047db1f691aa4528f6e1f6836641492fe5bf86c6241929a5e583de22b894a43990ea43b9142400a04a4c693ce584a13644e531b3369f6611b910a5f98d26))))) (q (q (ReplayFast.packedGroup 6 0x5ce502700387da0638c5e2e4892e0fba7e2a2fa1f256ca37a1f2cce2a17478f00387da0d1818d198c6c642c418f3d6818e198947e582979a5c086c66c788ae2409025198c00e1f69836188e50e20b418f063848600387da055909619a94aa850882e37288ee6fd86224d686f9063cf5a51f878e5e683de22b97021b188fe063973a0c3894a19890e631e8cce431a54e0bfd7f639c96b5063c18e850976d063c78e5e6970223f86c622b93364ce800e1f68b921f1894a3bf90e643a90c640090721f28dca23b96b645d85a6484a0c221586065fd83021c4818e36382fe2358a9220c83ea10e844a04582c11f2c00e1f68ce24cd933a3d08f463918c068d2478f40b800e1f687c65c086c6241882e24b83ee2e48ce22398cb21f2a7fa3968616189a3161e39c65443c90a77050df11ca5e1434e1ea88a50bf75a9cc21d99d3d42cd02683d508323d9ff13bad1427cf4bd723e894a19890e631e91a52edc97e2f54b8341792bd2b1caee00f48070f683de57747d32589b611adc19a1f48405198c8ae4c6455746e917d145cce67f140a32d4a195003cac600386b6229866202883da841900243a85163fe81564e6451700386b62298ac60289c0e198a7e64ed97421558ed64178ee9028c6622b1831a00386b622980a21458c66332a80683195de4df83de7cb86ee3ff9142420a5ea39e95be42c95fe2018bb657e8b5a2e050b3319a2ea7c796022e0a83a57e50831ad95de0f78ac600388a6270936d2b1c00e19893ae1ad97120f788a614580a21bba0c6571890211896c11adc6b6230866260d8ac60f69c0e84193b63ff97da68f96cd2b1c51660d86b6230831a19880a21cd937e57486ee2b195fe066840640090ea252890656f4ac702885161cd86624df85962bf86b6230831a3198e728ba95ae5808196101900a3f184ba07d95bd1adc0a2145873600395c60f686624eb8cca60d970a2429ede40690024a1966a39c9249198c0a295485173d690822b188c20c686b61988cca58293fa5e685165c050833d690811adcf5a198800e0288cca5ce960a0c688c20f6a1063ff90065f69162420979a51696be3b58bea5c08b125ff86b641797f5420c00e5ce86625829c0e40bd8365db46633d6a1422b188c20c6976e19893fa40b979a21883de1bb936d40bd3fa44e95b20798e7a5c086c2241894a43990ea42090021a6840616881969fe88ea5ad46632b1800e850976e028a6425c086625e6a36a40b505f3398e7223c8f3540bc3de230a8712edc19aa039ef92b1c00e3d69739003c0a2206800d1ade2be84e86b65fa49473d088f64bf46b72578c6a04c8b5e482400f028800e319a4c611a84721ad8ac6251974257493b62ed8eeb5d884b25b34bb7a018afe8ba8e725d9a1fa1be494700380a2931846a11c86b62518ac7336966222888ae4149aae4b795de4ef8e723be8ef2452978e32196725e4494700380a2931846a1ad89c2336966233289462ed8eea7bd9a4e406978e4c7900245f8ac53baccda5988cca49d95de57f83de066a13640291362b1a5f23698a3a57ea5e65804bb739c86fa2ed83da7bd905e4a14bb71bb90b2577494700380a2931846a1ad8cda59884723198cca489937e4ef83da7bd836a406900210489466b28ac71be88ee6ab8efa398a07e4ae49477c7a2ea4f993f29a293a51adc00e0288c66a018afe931847211a86b657493b60f6a74e5b39f8e98697620658e7259e46b70038cda9fa8efa3b586b60288c66a018afe931847211a902e251905239c8eea2b19ef64069f422ed819a49f8c8678b96f297996f92edc3da3988cca4c793225bd914a81f81ee986967210097ee2ed8be2894502f00388e60288c66a018afe931847211a8cca40b86ee42f8c1e2b1ccda9fa8ed657f819a56f9e2e57ea5e62b1960142fe80639c8a9e1be81961c19b5940be7ea3be86b6489922a4df8eea0f69ef61be93a640690021049aca7c7a2ea39793e64fca07e27c4eeb39c922648a937e4fb914a0f6836a24293a659ca5d24fc4c1f7bd890a4094bb31b186e65884a9730ca67d1cdc46a448469f99e902e9f3400f3d6800e028976e5829ef65f690e61a7979a22b976e582890a208a112593469f5db800e5829ef65f690e64089086407a04e242873602886b65c08a962518bb24ce933613da0b63c18f3e39e869e07e97fe39b96712a5d702307976d231d7da43986da25247371be8f5a003976e5829ef624297da439a8325c046b73bca509003cf5a23180a233293364ce976e5c089061cd979a1ad83de22b800e4fe8e7249897f5003c8c64cd933a1cd979a22b80a21ad88ee5c0976e3328822003964e0c090bd1cdc8ee24b87ca3d087368ca400f11988228529d1e59397ea94f800d231c0a23328f5a1be88c65db97023ba89061aa979a0f790d22a593f9434c6fa1698eea0dc84663689cf620886fd42cc3de2a54eeb23990a5307d65e2ec46b75c086b62ec4663198974224196d52ecc82259348635db88fa5e6464b4ed88fa) (ReplayFast.packedGroup 5 0x1bb893e5d8819a84d900a3f19efa09a8b8211a90712e0d3b6334944203e975e5b3a5e607d976524fc01223093b60638c5618897420f788ae80b8afe8699f1e8ba8bb25d7976624f846a270983e574493f5c293b651080fa0c3905a0e496ce31d8fe607d8ee9230c622004974222b818e869a02e334846e2dba6f62708a7e5749762510a86e5c24863004882d188c18e21888c2414893e18882369438b8239c8736492462321888c2063a1a6188847294393ad218c18e34482362e0873608d818e055902e41c8c1e063a02e2bf8cd2315801256f95fe21888d3333819a234894941cc0125d896ce57488627e3502f08d8cd2315a2ea39c822a1be9d961c181966afa75256f81f65804b838698cd231584762e088d9409c90aa154d13063a1a6004862211c87364ed85cb05585c9188c0121884b834a68b812ece02e3bf8a927624b97079869926ed0da0b148d343a90f24008b9682e8405004c00e1f680120638c5685089ba2344b83441933211d49bb063933226e48d3850818e00488d229f9071234e142004818e2348a7f3bf9d8a9ae834a336831e56948d306380128508c56234943256f96f65b08ffa3339081234c18e33688d226e902e1b18a7e571972e3208d0a2d8973129fc30e25290e643a97da400a2d657f8cce60d880610349bb0638cda11d8d11234ccda51b941a4418f1a0f6847634289468bc47874d3830e4eb42f351c830e5cc40130638c560048b82411a0c62168cda342a2ea29f8c562e48cda60d8f1a937a5ea32c8dee0bc89ba00c83f9004c18e83187860638b82831834641c8cda4238bb231588d2005885a2e48d0a409a58e207870a801801242c83da243846142cd5a2937917a27ba239423cc56207a11611c920e83a507360d88a51e1ccda9bd937e48a93ee48993a660d8f1a0f689461e193f140bc8f63fe50274ab95be4aa96f660d878672496f92ecc81e2ec4b830638c560ef9105172d37e17290d5116c3721199a0a11648eb73f864e7384863241890e574478f23a86f9172d3b6242937d12dd60226695f90bfc95625690f9063c78e00387da0638346172a8be3178b923d682fe12d866a40b976e937a5ea37ba21e1e1e5ea3c6837a317a37a0d18b9283f96723bb8b810bfc00e1f6818e0d18f5a5ce878e52a88ae0f78c5e8508786218a36a19a86c62f5894a0c090e643a8c7243190024fe885684d85a60bf4c730dc846631c478f1e3902612d98361e1866a40bc90a0f68f5a1b1908e)) (q (ReplayFast.packedGroup 4 0x9c242d784882d51d3cc524a546232c6a145172dab256d8246a2544b705c8bf90bcd0461ee897109ac3f6291a069063dfe29ea400f3d4800d004cc564cc400f00387da0bc86ee09a82f2063a1a6172846a0d1862220188a612d8012270a02e2bf8cd231588d244395fd12dc62217283464178ed60638c568ba9f1e188826a0bca1a6172846a0d18806229878600489c280b8afe1bb894a43990ea43b97da42d90c645090ae4479ef68c095fa12d9602571877e1f388562178bd631e8c8a0c0a8022af885a1d38e8e25789e11e1d02657745cb0bc8236063a1a611d85ca2188efe8698cd23158b926aba37a23b864b39d91f67fe843a3d145cb0638bb221842f309a8622063a1a600482f211c846a0d188a617242f3188818e869801223082f211b93be19293ee22b8cce055894a43a90027da83029ae87850bcc62206382f229f88a50bcc18e29f818e80ba1a611d8b6209a9476334831e18880122708afe24f8b823338c1e7bd90ba40683020bc91122168a3a2578a69307d41a57e9dce5714b8357f946e5f890665cb493f512978e5c4a86e57748c3063826a188a02e2db93be2ec88ae4eb87860558bd509ac622063a02e2bfa1a6004974222b83de23093b6) (ReplayFast.packedGroup 1 0xdf30580dd218cb0e944485f18c9afd201ccca59947bb035a7791e1c09e858432736483251dfcb46))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14311925769224),(1,14524141822477),(2,11842745355919),(3,33309),(4,30254930577),(5,32808217236),(6,15971293173957),(15,105667),(25,55399466),(28,2143214871364120891942),(30,10492577332614666),(34,2143215221273492738599),(36,3736204304238584453),(40,16385488820934),(48,25682597543),(50,11565176787588),(52,13145724755594),(54,61165641),(55,30914203287),(67,24337795628),(68,3500503712831706249),(69,3500750621911618697),(70,984109663875323186975876),(72,7505286945907333),(79,28507736713),(82,15491464772752),(83,13766483845257),(84,8670227179314823),(85,19358843441),(92,29583022731),(97,27702433451),(98,15760426880136),(99,15490517915813),(106,6626779710703756),(108,3807418299190638600),(110,27566362789),(117,13150432346767),(118,27425579149),(120,60143804),(127,30925477541),(129,12942928595084),(130,2992774962254965674044),(133,14321487258247),(135,10877042234505),(138,27690344591),(139,5174290599591316502),(140,27690344069),(154,1107159247597509179950219),(160,31585291919),(161,2199205067248520760457),(181,14044187667085),(182,14315832778760),(183,199475),(185,15238272583739411),(188,14664815966901),(191,62490254),(193,4294052922707957263),(199,15491462937752),(200,203411527983025379720301572),(201,2110115927547718148),(203,455398260050649357795736089),(206,3843905110712587398),(208,15146926027397),(209,55929497),(213,28501422229),(215,1750392832935080982),(219,3970004593401469572),(221,25684423319),(224,8248834239844517),(226,1163698193148614210036870),(228,37587527688),(230,19257700396052),(231,572496795310984970644500),(232,2182738192479038481),(233,45176458),(235,16933228982933),(237,8424898512916102),(241,9857678891561489),(257,19524392069132),(261,435196975903411574155276),(262,32125832847),(264,19657937923086),(265,3418389583510041),(266,19662099985422),(267,19662099983374),(268,1317235756244677137),(275,8670227178553015),(277,13079693835915),(278,1995748864086720455825),(280,600638189470324896785),(290,20075359784997),(293,1876070171075165713),(298,44911148),(300,2713257416342033),(301,3970782161945043085),(302,9575652813709838),(303,47270537),(304,3417908008730141),(306,49629740),(309,16042431721685),(310,11773192462861),(311,32128192679),(312,28367211157),(313,15691170269828),(314,15692244011652),(315,15692245060228),(316,14588946967061),(318,4402140152387154485),(319,24199113355),(320,10351220965264902),(321,24336730668),(322,7755020652074650),(323,24471752326),(324,30917873831),(325,14252497773196),(326,31316856485),(327,30917873286),(341,435196650728413934655496),(348,31320526473),(350,15691842407049),(354,31320001161),(357,30253595792),(362,28639587993),(363,53772332),(364,25679711887),(365,14179335478925),(366,10492576661261834),(367,6697973893906491),(369,25009673866),(370,6203463699599377),(371,31452124810),(372,16105367230093),(373,31455794826),(387,15691842144905),(392,3664613341934097),(397,22962927590943),(399,4205426945293897864),(402,4115037880537137823),(404,14321218848908),(408,1173121463670813721),(410,114734),(411,31333114533),(412,2198555242800705986090),(423,254186578698316495552516612),(425,861097081723268883567657),(429,1533938094539286545),(430,30253355680),(444,30252809873),(446,88108),(448,23800651917),(454,58769454),(455,595945969281611906607306378),(456,969752721797568010761),(457,10774259677816338),(458,7435193991583245),(459,63794869),(460,28239541389),(461,30248091289),(462,122073),(463,12806297577106),(464,32530856627),(465,16654588274322),(466,16655125145234),(467,7444210364093853209),(471,8177301155289736),(475,60659884),(476,8597929985124405),(479,9575172046336529),(480,4263158111562269),(481,31327619725),(483,49641004),(484,3898583279050515109),(493,7189729393057837),(494,25679448719),(495,32927468181),(496,3753198353402339345),(498,2282486371049217279130),(499,21311373730854),(500,1810956385024806772748),(501,1118157802722487996950),(502,55617565),(506,16867599673000),(513,23376048437785),(514,16655796233879),(515,85655),(521,31319215759),(532,8600685085300936),(533,11052161512006698),(534,30254925972),(535,64316069),(536,14536584854256145),(544,4205497314038876296),(546,31332590247),(549,1080181160995548047882),(553,12806013354557),(561,19731230259245),(565,28239563418),(566,29581473439),(567,7755020375239309),(568,25012288575),(570,3392699691961442863),(584,11839114384521),(585,558107830212640699068950),(590,4263158245244445),(592,16868410238626),(593,8660794719616538),(601,11406618723912196),(602,32125832838),(603,923853091921182337554),(604,32805067465),(605,1144808691506584289366690),(606,60140233),(608,15696548434117),(609,16109940594859),(610,15695473642116),(611,15696547383940),(612,61170343),(619,16933632422535),(621,3735995534868550788),(622,503883018599093222262771846),(625,2996110820129305),(626,16860476164740),(633,30120388637),(634,1018473647945519507741355025),(636,8660794182745626),(642,63805612),(644,31329723048),(650,15970888681608),(653,6038981728046451734),(660,62771880),(661,16451657373322),(663,28641159828),(665,22280833894933),(667,7659361836674353164),(668,22825623914508),(670,12942929381004),(673,16448427742887),(674,7085755747341444),(677,1533938090377750545),(682,14177439089182),(688,8670776934351518),(689,14320815146638),(690,11759150178274318),(692,25682068111),(705,9575587857052177),(708,10068167992557082),(712,19662099986958),(714,6677217972756),(723,31998188233),(739,19257708261896),(741,5445387282548809258),(745,55909003),(747,2183831177381321289),(749,8599858837792901),(750,28507736725),(751,61170320),(752,53310635),(753,46485521),(754,30256742041),(755,29046965912),(756,45121580),(758,16797136160916),(759,3100493278360084),(765,32122162831),(783,1533935066317859857),(796,3897526024654891153),(800,2784863111100953),(801,5439181568529),(804,14321486209675),(805,7516303142908367898),(809,15970754441873),(814,28507685469),(826,1750498381620848652),(831,24202299093072),(832,524930602805904386298886),(835,22962928639505),(839,31596313242),(840,1750392831999753757),(841,62505632),(842,7328126363509257),(843,28501420683),(844,28600345600025),(845,23124058253),(846,2253571004612508670500),(847,276136600307031751799606276),(850,3357094072058727044),(856,62758051),(857,63823566),(864,31326296232),(867,32805062804),(869,14661452909209),(872,6556135951777430),(873,22826295005708),(879,5849216727577),(881,7471892906194581),(882,55933109),(885,28501420679),(887,16042699105430),(888,32928516757),(894,3898512425235590278),(903,4367733621030212258),(908,48847019),(909,61182120),(910,15146523645579),(912,12389946041485),(916,2995146326294041),(918,53303467),(921,2134028233123330337938),(932,55940250),(943,55675533),(948,33081648818),(950,1737062235410834150415),(953,27425580685),(964,11839786261130),(969,16867335973044),(978,63810236),(983,4261576751987225),(984,24204365989),(985,23380213668425),(986,48846477),(987,4187093477951360136),(988,32947137688),(989,3392911073634973741),(990,7298155903778819076),(991,207637),(992,7335878853892539431),(993,219983),(994,221977),(997,207625),(998,9330740770671108),(999,6626779440693293),(1000,3753621669412905005),(1001,15212286403754),(1002,553265216034288647019017),(1004,199439),(1005,4185966812435077645),(1006,7424717049151896081),(1007,1289945344837040302727692),(1008,1876070171072537096),(1009,217873),(1010,221969),(1011,1811173830293925683245),(1012,2143215223620707049517),(1013,219929),(1014,208709),(1015,1737170469698690637348),(1019,27425577607),(1021,26757124263),(1022,97463),(1024,213789),(1027,3212767088534905901),(1028,221981),(1029,2994940296313369),(1034,221983),(1036,2253715536025596480021),(1037,7473129860442765),(1038,7332597449693831),(1040,21043878585877),(1042,3970570573867480747),(1043,1442807680449389068),(1051,1443865139252845085),(1053,217901),(1054,5912985528313328145),(1055,221997),(1057,217903),(1058,221999),(1060,28507678796),(1061,49103007),(1062,47267480),(1063,55624276),(1064,9996490889242641),(1065,25282042015),(1069,211767),(1071,4402210521131023413),(1073,211771),(1074,213819),(1076,19737274522185),(1079,15490524983953),(1080,11839114382980),(1085,222017),(1088,201541),(1089,59093152),(1090,30253334161),(1092,213837),(1095,215881),(1099,215929),(1101,217933),(1102,15418303258766),(1104,211791),(1106,16385888049826),(1107,217935),(1108,16383070510219),(1111,4087236653235737),(1114,87693),(1116,7444104811786046486),(1118,8174891275718697),(1119,9998691795745297),(1120,119527),(1121,1750639123141246489),(1122,59082394),(1125,3418735600738828),(1126,31992922271),(1128,2092772301059929108),(1130,53830288),(1131,24204364420),(1135,1984685499427855368),(1138,7982882241049),(1139,217969),(1140,4087236378506265),(1141,174879),(1142,8660794178548753),(1143,4087720769235988),(1144,1154336520415557232638476),(1145,1659510221278818836),(1146,4401504215877573157),(1147,6626779440683053),(1148,4185544332631105577),(1149,32137910444),(1150,105004),(1152,7568867561991580686),(1153,1984826306456751172),(1156,19526681647645),(1157,64067260),(1167,4295322534408691854),(1180,32944507524),(1182,3572702457211719815),(1183,2712982538435089),(1184,28639590047),(1186,59064431),(1187,5439185762833),(1190,59078303),(1192,4185544539602240153),(1197,2996179539890708),(1199,16796194279577),(1201,4204722221812357253),(1202,3242263575798286),(1203,44124813),(1205,31319214733),(1206,64309897),(1213,23380213643801),(1214,29174099102),(1219,13491065852421),(1225,30255693465),(1226,25679711881),(1227,4434362222285438490),(1228,30255717009),(1234,14252498304657),(1249,16797136136333),(1251,674479280154202090513),(1252,48060587),(1267,28491950096),(1271,170825),(1272,23101470237),(1274,32933504664),(1277,520199608588817691063318),(1288,8213655783575702),(1289,126015),(1305,7931148401453193),(1310,14521326185614),(1312,49635884),(1323,25145463967),(1330,1626381777028373306900),(1334,13237654558650423),(1336,7894104281219645),(1375,4185966819965688333),(1385,27432946308),(1388,62486175),(1394,23129563185),(1398,2198555455842092605487),(1412,19251257945105),(1413,4088545417140809),(1415,15415736566321),(1428,2143865151686605611144),(1430,1984404021099373064),(1432,29579113630),(1436,8531072656442530),(1437,2114708356470792),(1439,62484127),(1440,16661037286562),(1443,11687544482969100),(1446,25415997589),(1447,14595412521561),(1449,47796391),(1451,5849485163033),(1452,19251265810961),(1457,19358842929),(1526,211743),(1548,8177645703238280),(1549,95927),(1550,3699591022661129),(1655,8668299939364495),(1666,11016496292491),(1675,2272992219877267288214),(1676,13766475698716),(1681,33074284182),(1684,5840366359381545476),(1688,1921998196476869644842),(1695,4313196262131849387),(1702,12944408406682),(1703,19252876425753),(1704,14458119876249),(1706,31333126312),(1707,64078524),(1713,1921636923615767436297),(1714,14038132087309),(1719,19661701529105),(1723,6204153852401709),(1731,2253679302109797833253),(1735,19662509981209),(1736,3753621256284446765),(1741,8322989976095),(1748,6626916073285685),(1757,19661701529102),(1763,4403688948722071564),(1767,4403689498477889548),(1770,8385997507206191),(1776,64071356),(1790,31332584085),(1791,3212344186721561108),(1797,32124522121),(1804,1750215465683399185),(1827,8596278272615957),(1828,2784864855931409),(1829,32139480719),(1851,30253593233),(1887,23128252557),(1890,32808217284),(1892,1626381699705941283364),(1893,7755433900056717),(1895,5119507910001701913),(1912,1425428596998037023),(1916,2001149307240846345),(1919,7930736208592016),(1920,4042592983527531145),(1926,4263158245243418),(1929,31993984158),(1931,4087239075467788),(1941,665021086242160251398),(1954,32944531124),(1957,11793094774372889),(1972,27959573648),(1974,1984368424414622225),(1976,8706509853774489),(1977,5588619562386745881),(1978,5588619768545176086),(1980,16661034392226),(1983,19661164658193),(1984,25543124622),(1985,32126883466),(1986,5660817893913029149),(1987,2996171391300291593),(1988,4185192351448453670),(1989,32132126375),(1990,30255718605),(1991,59087561),(1992,30253355662),(1994,27836912270),(1996,15146525498010),(1997,8174889515114504),(1998,174877),(2000,213845),(2001,16455553885338),(2002,1876493624525753364),(2003,146201),(2004,32138435755),(2005,1660425014953128468),(2007,15489719176334),(2008,16935246204054),(2012,48846479),(2013,3970570573866694303),(2014,2183901960995908116),(2017,29584888986),(2018,572219120138842524627478),(2019,2713463574772241),(2020,12806297577109),(2021,32139221164),(2022,27295045803),(2025,26486067365),(2026,1737170469836129591343),(2027,203589),(2029,207629),(2031,8177095005516424),(2034,11759150178277958),(2036,30655207595),(2038,28506688165),(2039,27432946341),(2040,26488166565),(2041,47270111824),(2042,17001682408639),(2043,23380884744733),(2044,1659510224232135193),(2046,31598945434),(2047,16797136956052),(2048,32130567823),(2049,26488164517),(2050,14252096437905),(2052,6838640511356036),(2054,24204364437),(2059,59091664),(2060,32139233448),(2061,15696548432516),(2064,32936921749),(2066,215833),(2068,31333140521),(2069,13834129844359),(2070,119464),(2072,16035842445477),(2073,14183081222720),(2075,14252499091089),(2077,19252869607958),(2078,32805040788),(2079,17005177570466),(2080,30256742553),(2082,174925),(2083,16452047937679),(2084,7982875949593),(2086,15146524973722),(2087,9997656972077073),(2088,9998691797842457),(2090,13081841052814),(2091,25146769038),(2092,14521590422153),(2097,59063961),(2098,30252831392),(2099,60652711),(2104,13696690890888),(2105,1750498385116020253),(2106,3897454831411210376),(2110,4261094912966170),(2111,8670227180917398),(2112,22279223282185),(2114,5912387944550011462),(2115,30256763552),(2118,56895),(2119,2143215222108878561309),(2120,28367202957),(2122,7982875423254),(2123,4263642637021718),(2124,4263157299952153),(2125,9997661133616145),(2126,11969020535539732),(2128,93855),(2130,13833995626641),(2131,170781),(2133,10915272581729305),(2135,8177645567419016),(2137,8142461598002838),(2138,14658763564680),(2139,64087730),(2140,24202299088921),(2141,19662106279450),(2142,30256763537),(2143,59089097),(2145,14642206966562318),(2147,59089056),(2148,28101132941),(2149,16383207119558),(2150,16933228987033),(2151,6836922120737924),(2152,491976252532953694112836),(2153,59091616),(2154,1748489366777371660),(2156,19657938711054),(2157,19253279076872),(2158,14252096430734),(2159,8424211453392015),(2160,16386702279842),(2161,14679866991487508),(2162,32123213450),(2166,38401764895),(2168,15695473642125),(2169,4087720776577558),(2170,171807),(2171,4434362221878586382),(2172,64583327),(2175,5987717959399545356),(2176,4088064381053469),(2177,10104240880494604),(2178,59085472),(2180,12425591528131598),(2181,24202298038801),(2182,28507736741),(2183,62770382),(2184,5118802502559740948),(2185,2032968233056112547972),(2186,22967089928777),(2187,16995225774216),(2189,16383207118025),(2191,8706511870202504),(2192,11839114910340),(2193,16864779538629),(2195,3092013497195602152516),(2197,11759150178277902),(2199,19662099986966),(2200,665327331016819347974),(2201,14678216110543884),(2202,2784860963089425),(2203,6626779440683052),(2205,2111386003336866313),(2206,31452124813),(2207,14818671324571656),(2208,9859949053882897),(2211,11841933744778),(2212,1071499418283345197590),(2214,7047339142091398),(2215,12427653247962126),(2216,64087603),(2218,8597929985130549),(2219,1071499419523528271884),(2220,19734309122580),(2223,23376050819604),(2224,19253279076884),(2225,47270541),(2226,4186424630343977105),(2228,30252810385),(2229,19662099986969),(2231,8213379964543113),(2232,59079840),(2233,12528158519831),(2234,30255718093),(2235,1016014860524095028762),(2238,8424486197076111),(2239,3418735596812817),(2241,13081841319566),(2242,3392981855501317680),(2244,31602362568),(2249,7614279932783750),(2251,32139224738),(2253,15147331832453),(2254,6626366317419021),(2255,27417975433),(2256,1996002546301737705101),(2257,30793642197),(2259,3176526482360259601),(2260,10105486972067342),(2261,7614145052117161),(2262,7755433902168229),(2263,33213237381),(2264,14592727393421),(2265,28238772890),(2267,32126884011),(2269,19318233638924),(2270,60141781),(2271,17005836064933),(2272,3068228997557279244),(2273,3418735590519313),(2274,23800651821),(2275,31466821677),(2276,32137910317),(2278,4902736442195976712),(2279,4087445900257821),(2284,33213237383),(2286,3392910653373043239),(2287,7297072978272909),(2289,4185544327373541926),(2290,4186671745716000813),(2291,4185967232828887085),(2292,4185967233640484909),(2293,32946890917),(2294,31333140553),(2295,30659676804),(2297,53565093),(2299,3500503850672786564),(2300,1071499419310914807825),(2303,30252806801),(2304,30655210155),(2307,46487183),(2308,32126883471),(2312,14037734197265),(2314,32122162822),(2317,7472843820673088),(2318,26746785123855),(2321,31316856454),(2322,24471752329),(2323,30914203273),(2324,7257884856958479),(2325,24471752335),(2328,32125833383),(2330,15829951401609),(2331,15691170269833),(2333,3826100226458157086),(2338,31317904009),(2339,7892934590014089),(2340,19662107328025),(2341,16797136160921),(2344,15691170269837),(2345,16034767653517),(2346,25009673869),(2348,14181890072719),(2350,28104034981),(2351,61165735),(2352,32123213455),(2353,59064473),(2356,13237654558633497),(2357,58820192),(2358,8530729333014690),(2359,14871644696217),(2362,1750392832666121228),(2363,30253596313),(2364,1811173830294194124847),(2365,4087238671737356),(2366,7755020111804075),(2367,14458657797791),(2368,16455422285511),(2371,55932597),(2373,15491464793760),(2374,33199056530),(2375,22962928639502),(2376,3627310047146880148),(2377,1996074744839839223940),(2378,14521324611720),(2379,8702930926774417),(2381,4263160526942742),(2384,8178264042721945),(2385,21244223109),(2386,6351137682297994766),(2388,59060881),(2390,4434362221341717521),(2391,4902734380209545740),(2392,19661701529113),(2393,16933634019990),(2395,28388538203665),(2396,16860475116164),(2397,30793640596),(2399,5921439236297348),(2400,24203315844),(2401,9575653082669580),(2402,32528492181),(2404,7931148401453188),(2405,14871640494247),(2406,53565603),(2407,10877042236038),(2408,31327604873),(2409,32936911531),(2410,28367202948),(2411,30645766805),(2412,28507738309),(2413,48846474),(2414,4186247600226474569),(2416,61182115),(2417,13766475698752),(2418,4186954599251923601),(2419,4151066882376555170),(2420,1425850945823847446),(2421,22962928639519),(2423,61197512),(2425,30256766665),(2426,122039),(2427,738988346639628114956),(2428,11687544079538705),(2429,15765805830854),(2432,3084322298252031180304),(2434,32132143276),(2435,122067),(2436,11757019469455886),(2437,960891118228694405700),(2441,4434362221345914394),(2442,8636282440346274),(2443,1996074709655453241476),(2444,2143648697429356748868),(2445,62486199),(2446,1443936741721647121),(2448,25140474513),(2449,4439965969909390998),(2450,7226632157085841),(2451,11016496293518),(2454,12515685449244),(2455,4223124271870850189),(2458,10103418794548232),(2459,9997661137811994),(2465,5443132182320927758),(2466,2784589848002070),(2468,14588969297037),(2469,1007656318998974965025924),(2470,25115520028),(2471,984165112195654569763460),(2472,28507736708),(2473,25550747299),(2476,3100492473055769),(2478,30254918292),(2479,16930540701334),(2480,4263158513679897),(2481,119496),(2483,14045642269248),(2484,8600133716494996),(2486,7755020375235204),(2488,28395928567313),(2489,4185332806545864243),(2490,19661164658205),(2491,4041776165008202269),(2492,4263160526945817),(2493,30256738961),(2494,9998210889430041),(2496,1015689508846934176782),(2499,16035843758245),(2500,8213794832358030),(2501,16383072373901),(2502,16866929125044),(2503,2273262717743547364502),(2504,13763248169536),(2505,8531069837345954),(2507,10068167992557078),(2508,16107785507493),(2509,19662099984910),(2510,14536653850295825),(2511,1750498317336067606),(2512,28367743155),(2514,2208571672935565172360),(2515,12523067964959),(2517,27680358990),(2518,19358859792),(2519,4185756127139532841),(2520,45176463),(2521,15420027600913),(2523,24204102276),(2525,30253331089),(2527,12390349482628),(2528,2143215012239865051183),(2531,4830008073718340106),(2532,4263158245243404),(2535,9293627406424585),(2538,15490522110117),(2539,25143891615),(2540,31455794831),(2541,12803069782666),(2542,8178677567555720),(2543,13150431831698),(2544,8670502058013839),(2545,19662106279438),(2546,14454213384843),(2549,9857682921242137),(2555,15146519451819),(2557,32808217241),(2558,25282040991),(2559,1118157028665490420246),(2561,59093200),(2564,9998206727893516),(2565,7930736219359372),(2567,30254918165),(2568,1071499419523515951116),(2571,11263474171665965),(2573,171823),(2574,11759150042456590),(2575,27418237485),(2576,27432946313),(2577,3392699276957342220),(2578,3392699266219923981),(2580,7402831316612749),(2582,2092666406639516177),(2585,30254922421),(2586,59091637),(2589,3736063566748918414),(2590,3100489519739412),(2592,16847694739993),(2595,1533938094405071377),(2596,3392981441835988488),(2598,15491464534688),(2599,4185966819975155757),(2602,14389796225677),(2603,896201131497450912282),(2604,25005995653),(2605,32805857988),(2607,114883)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31908,get4 s31908 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31908 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a289d67ab53db7568eaa74753bf4ef8eb23a99e6d3b4ced27bc53bf79a8eaa7ad515369685ee68d469378f85ee776423f1a4823e45444eb4a1808a02384e93b6c27e3b69d1d327c5e66e04ac700393050dfc37e9934957255895a2b146933279ac10abc2ae39384a21a4817a0e98f3e3c38f164edce6e93646931a482ae0bf8e4e1288f3e81f8d9e3a753af39384a287051536f5824279a46930ab84a2393861690382fe4eba60e3cf86fe19a83a62618c06306a07e339915236c858e28b8b761a453af367a1c14e9ce4e2614c9f6d6824e6e0469332786914d7c0328a652af009873d490d35e747423f096823e6fa45fb642996a17e986948ccd729365227489923279a92426a25233095825a69a52276d69242676408b022922677e430748c99690abc3060ab8e9f3a79e723a39e6d3a7ce9e3aa9ec1489c08a48942af4ab82ad489d226692407f7af9c8601f9e913ddc2060728f750abd3a60c182060ab934209e827209ba60e3cf859e062a5ea3018c2230694222898ebe2a9809e8f78dca3cd882e810a5213ddcf761be53a7983830608193420598f463cf8c1a4e98e5e39a87329c5a3b211282214e9c30608193420ab93a68cf859d4e9cd9e3cf8306081934205981da398a35e074523f301a341483c4824839d1d0c1c30619a4c9f3a98e9a7b041e348f93a632781e14e9ce76392923d4e8dd7e5a081d94e6d90a65a85de01953977769b8617b9e3d285ca9e285538b8ce9af90abc5d60aba05a4a1534319586694a1d28677ea3ba79b514b39b9149196c65a57651bb46e9db269a854679b52a776c9a6a799a26279989d679b517745d92a669a526349884194ced3426884e274ce8e2548acf1a5a950e300790e1337d22a337537f05b861a8a3537332ca4fa0609f054dbd7be8bf97294d7c23e6ee535b31a84854a9d2a679a5297796929676c467319c9d1d4d5d35619d9b3e0959e394d5dea60959b794d3d39e003935d4d0dafa08e9bb94ced33a6e0823a6fa533b095824a6b053376fa867a78e46571959fa94c7c5da073408b022853614c9a8d017c0ba01752ff86684851a3da226be825675544f313c94350abd2fe01ce05a17580720ab868d4c6db32692825678352ff4c685d681692fd4c6d31a175c5d600396423d396454c6e05a01c52ff448868d4b8d3a63d393a14b7da5a19d9a81389da8a676824267c46934b79e0d1a1c6927ac89da6a146831a086851a4c9ce2749a8d1a3dcbe738852e756468b019989219e992d1a0c6826f286766f446831a3868277d46876f89e0a19e9e310c1c3061a18ad21a2407301c869214b853a68d46937769a8e14a9e111a2ce2673846871a286867858676790468b78c9eaa19f9e091a1c6921a19df50c1c3067859df61a29bc90c1d2e20c1867e6fc52e379086966f452df7ae86966fa52bb11e9d1d4abc58681652ab3d49535337ccde6d652a70929bd54a5c762718504b5578f573d39561175d4c652d8f565304187061904a1755293866882d4a1d286149853677652877618542784527778e864e783526360da411492d3922a14edb756853673846571959bd21939bc9195c6563b6524767c8656696524309782526e0520f4839a2145dd1766a2824e67c467319c9bb9028c0a2300a2e9017c05e0425233001986948ad22a676823e67c522b09182526b052271528532784520f0979d55120c446120520b66a999a2ea98bd19cc246688465b19c865a1959bf1032c0ce021829e03251bb46e9a361529dd946ec54214f9a8d469c9be2de4df73cf8df6147498b26f898945dc25e0919be9458ce461858985184ce56184a279448c3ca1214dfb8868dca7f84a170aa863a07649f72008c25032c0ca05189f62858df915ecdb618c8579443cdb287850fb4d593fe03e94b913dd7565ba84f659050f358796421af96e9436d7ba5f389625ea50d707d955542ed0d642e94f223e94ed435d53a53d891254a50bb23f890654950b342c94f61bb935d42cc6ca1b1936542bcb3e4f4508f4d1944e03f941d420d08291481ee07e93c9420d37a57a81f656e507341c937207e935d41cc1ee07c950138ece4e2f085d738e85d5419d36607c9555417e476579502f003937a06695e5063c5da0638c56334a02e86993320a982ba176902d416cb56290a69e8265053003819606993c5411ddde6e285ee790502f47ba3467f444b72e484b50eec3ba5195027409938204093c1409c0fa03d96311adc3121ad4eeb0669635389dd5e19f9cfd362cc527e249bb2908b5608589b9344cb569c9a1951c3c8221c34cdf69a823a6f54c7b27b8c2531dc1229a54afb0768cde765445f255895a00f9a460868afa3ce845d307c4d63894a7f0088a7d2ebcbae893a2292fec1a61814bd702e9e552ecd01a100a1c52e0ce627bc8e1e9ee4a732ea8a712afc46e4254a7f291a225278e1fe21646ab1aa9de1270de9688a493f60d882d234cefe20b43272c3a639055c1565b1407f01f8325230cd8a69448af0a4a2f9) (ReplayFast.packedGroup 6 0x8785d5078c70a337410700c855e09a808200c849e0788e4637c8e8a4fe880e19c91762a781062b5828ea2a41e345a808200c849e0bf865a07892e10a3d3b62e68f0e4d68c2509ac032157808233793f907fc1fe4ef423f1ff89f5087ccde4b391b9083def24e841e345d914a2a781e107fc56e00c41072a78b85020c106020803205ed22a3cf4167393861e36d8381051e4be3a7410700c80829188f1a1378f41020c0321578081038dbd217b9bc502cd152676408b68d9a061d89a7901ac06a2304083020808a00c408300c8df2391849e2038e8a15a808245a924a0af82c639b8b5e2b38ad605193b681f8b9a047a19a32893f1020c03215a855215b8e4637c8e8a148849e081866a05180823d08f1a3c3851e4ed96823fb408300c849e3918df2051820620382363ce87f225a803602c80e226e8fee3f7820600c8df2391849e17693b62e68f4a3098ebe93c92a6020848a491903e8988f9626f81060e38c6d051cd4e48c408b15b8e9d01cc55200cc032022870a00c808a01c86321bf412b2cd8d21031cac6497408b00c82ae391812a81685d64a1808a36d808e13a84e63728e72187a21a4d0a2fa031a57e0518c6a7258a2104ac03281685d60228eda00ca05a175928636d808a02384e61879341047cb9a4dc8f4100cc11e00c863a04a82761c1412b047803218e812a0a6870504ac11e00c863a1c182ae047803218482a20598a5a2a9812a05e41670ab8a1618e86127e5933619a407f0aa870500cc11e0ab8032903807e1c18e7222b858e059407f047803290386f60a28ad100cc11e163807e04780321c1861604a8e264cd934d01fc11e16382ae04780321c18e722df8ad6185866a4fe86821a2933a3ce92fd00cc11e1638032255811e1bd812a0ab8e4607f84a2872a36e39680220608e9201f8ce639a826a8899f8637b8a3101fc11e1bd81fe39682ae87281823a4a36e429802200c82c208d812a14891f6982a3e69a88dae2bb8c1a11e8f420e383be21f87720838ea601f9ead083deb67849b867229a8e7ac8faa7b141ff19a803204a933500cc2ae00c811e1bda60a33982ba07f98e645841ff04a811e0ad82ba0ab86f600ca60a2968a9205edbba7569cfe7389a22754804319e983900cc11e0ae82b61bd812a14882ae2d58ad62d791f62828db236b8f36328866a00c86828db9392224a58a07f403304a86fa0ab91f636d8dae3cd8ce23268db21488f3a4e2a1ca8db939200c8042429817a2088d2e07fdd5a7389a227549d627048dce89d417b31b8389059c66a4fe931a1a392dd04ac59204741274c48f4e4c1411f0ab812a50c812a4ef8166339811e39c86fa0ab8e46049916a4e681721cc812a3a2817a07fa5de19a93fa1b29dfa78786767988f3a034844a83f821e31a920d07fc2723dd417b0ab8e463a29f2a977416704a93be0ab8e463a2811e07f812a05ea5de19a916a2b9820e059923e3d041672b981663ce80d2120a5660f38ebe8d5420f7389d1e1939cfd05ec17a04741ff04a93be0ab8e463a2811e45a812604a85223679f9617681c219a865609c826e0868ae697789be07f838e208881e31aa35698ba3de3d2a16a3cd8746810927677e9a6a76c92962f541ff23a92b9062c00e3d48f5a56641271268db68b181263398f363bca4d904ac11e2a782ae04aa2fa05ed16a4d0412b0ab8e460478a9e049827a0a7859e7e586264d041279cca2c5047c2ae047943204a820612882ae0478126062a412930817a0ab8e464fe93b64898f0e87c821d062c11e049823e4fe412b16193be047c1260ab8e46062820650a84a22dfa2fa2e18e862b393fa337a2de04a811e07f8f3636b894247d8e3a32c93b635ca01107fd3fa3378f2a44892426d69b8e055418b04982ae391849a36d818a47d8ce62a081fe00fa07e3d089ca19a93fa19586ca08a996a1128cb107fc2ae47d8ce63cd8e463a18ada25089864d0418b04982ae39c861e8be9341049c2ae391828e04981fe50e41270ab8e46049942a081828e47da4c28db818a0b290a692341ff0ab8e8604982061288e460a38e6e4ed8b9a35c8f0e3d081fe0838ae21c78f2a4dc41ff4fb82c5049c28e0ab8e4650e8db6126828e19a82ae3918e860498ae207f8ce639c85163cd9356254a62907fc2ae19a828e3a181262b9821a36d849a39191f64ed8b9a3c385822b082d1049c49a25582c619581268f9861e07f8ce6416a36d0a3c2ae39182b23a28dda0a3942a780859d0a3c2ae39182b23a28dda19a8dea3d089ca195828e4ff9d1d272ce468f9861e3398a821738f364dc8022378830627242b319a82ae3a18b562b68b5e195a5de8f9859e0aca5de4f6543b3a2943337693bd50ac2063398e721be85fa26153fb4fe8f4e9d653fb4f48f524fe541b5f5800e56653379e08ea64cd9e0d34dcd360fe52773ac92754ffceaa784864e78f53f37bc8e922e69a2d0bdc2f61cf53ef16693bd2b4c6fa15d93891a3cad21a353577f8865247d52df4d592dd4f9deb6)) (q (ReplayFast.packedGroup 6 0xc581f27c79576552865654242af0c58cd6075a6f64dd83160758c668ba959260d868e0c58cd60758c663428afe22882ae1bb90e611395351a3c3160758cd62f294a50c5c1d6319a2ea3358bca9bd9f1e0c5800e9b1868e1208e0639c8bd24d3822a1c190821ac9bdd1a3c7020c5868e33581d63198d0a2bfa2ea9bd9f1e228800e0f6a6c639c8bd206586de1a2971e5e89e1a38186aa1f647030c5868e0f6800e33581d63198d0a2bfa2ea9bd9f1e22888ee23983462f487da2e28c361c084824f2851e266822e4ec8f1a27c934d08bccf20da8f0a08ba1d91c0c3461f68cca0f6800e1b781961a282b65de97a23ff85565f680fe876963a207974d1a3c31600381d63198cd62f2a6f67c788a21228e069b1868e570800e4de8e722f486de065a79257b86ab76587066da468f0758c663359f1e2f2848a0c5800e9bd937a3428afe23b88e60d18bd257585621b78cca15580fe208959d1a2c1f20f681963ef84b90c5ccd60758c663428afe8ba8bca9bd9f1e3d49366523954e55590660c5952a3c6983647683930f895390c5c99a3128cf20da8f0a27a92010abe73a846a6e1075c1d60ab940e00394610abc1d60aba2d211b8b6e80b88a20e4831600387da504868724e94350e4c1d60ab9332301a2d211b9f1e2398316003941251383da3d08e6a24d8f3e48d923a1cb967250b89f251543170758f5250041d70ab933230aa2d211b8b6e80b88a2075865a0c583920038cca0c49f5657d43934cc8c2a8b4846e54895625298e529f5954a8128e7243b86fa60d950a9d3a82d0c5d332301a2d211b88a223b88e61be83160038cca0c495f650991e50c5e2d211b956255294a66c7890223141d70aba2d211b8b6e80b88a207583161f6868660d83911a1ccca0038dbe57095ce3b8839f0d9a1e50c5c1d60c5839339c88f10c5c2ae2dba02e07593323018bfe8b4846e3359f1e39c86fa0e4817a545948e55383163b88cf20d8839e3c2a6990e4c8a260d8f4223d886e82683921a1a6c254b95061aa95891a1d50e53a86aa54643938b9848a5218562522839252641d70ab93323018bfe8b4846e2dba02e3359f1e22888ee23986fa075800e1f68cca0c48f3e3d0966239a9a7e23da6c6405848a575926e0f78e0610390068129a9e573872e59c95ba57a85a62c59e51075c2ae239a2d24cc8c06300846e7c78f52495953a493948e55383e23cf8f4239a86865559f5e59c872e075468727c94f5196c7da565465718da1ea6dd444f24289490e4cf0a33ba7fd0abccd60ab8b528ba8d167b48c023019f5e1118f410abdf1e113800e0ab859611d8afe4418c060e493465139456504899a0f6a5590e4c44e00382ae11da1a605e910630a9f1e228a2e234988f639e90164de95ea57880fa42091bd0abc44e0039f1e0ab94625138e06850a6c620b800e515934623b8bd21b7819650b87066da81f616d9bdd0abc44e0039f1e0ab84824f58c4e85093b20d9839205e865a4d3851e244a86a7e293a90e4c00e85093b23c283664f2899a33b8c4e24942af113800e1a2a1420ab839205e42af003975a22882ad0e4c00e7c797ae03e8b4622883925ca868659d43930e48c7e00388e623b86565e1468b113800e850868a1a3817a1c0974e8a08f0a4a696e23f9a8665de891242d9ee65c747032d1800e41e91263e28fca8a08b065b2468f00388a21a382ae5d3468f2e28b4600388a233b899a41e9116446874e4009f429be9fee0f79706239973d1a2e142113800e7c788a25d183660ab817a19696da5dc8912a198d8a5c542af0d9800e0ab868706585ad195cbd21b785550e4c00e22888ee9ae8bd20c081960e49f4e0ad444f7c78656555954e5009366558844e2c6907a03e91263e2a1422e39529195c63a1959f1e18985962bf84763d4957656494a603e86ee4a29659195c63a18988a2195865a3d4954a1bba14254d86730d988fa4e3465b2399099195df1e188463b3d4940d189cf524dd46233d49575113d54e50093665589556113948d155c196155461f4bb800e496456357b800e527451f4ee800e4d844eb4de800e4d4448b578800e52444834f0800e4da44132cf8b465e742b7104840633282b5113ce06188441b0f695d50f3c9de26694550e2dc8e752877a72e4383351a3110bfda1a74b854672d42cb930a3050ade81e1f642b30d982af0c4a37681d428f3c2a15507ac36623e87167ba87ce2158be62fba1b60f1a6127f281ea77c427b1fe844d09ac7061ed421f3c29ee507fc24e09699c9078c2566af417b1f69559051d3d65eb8b325ef408326f8e2d01ccd9e47d8dda9c4a21d00cc08200c80722fd817901cc072157803101cc03202080722fd814501cc03202080d601c81e2967a1421068df5078c08201c827a07f407302080720819f7200ca7620358e6e60d92624eb8d5e14741071a193e5020c03202081061589c1605e410700c80820338106913a44637c8e9d041c03215a808302081064fe81e21c08082041803292f93fa) (ReplayFast.packedGroup 6 0x3198cda23ba8069bd86fa2bf90520ad900a3f191360f38da629d8a3a101a5e64f0a55e5b644074f2a55e5b843cf4f1a5865b743a330d8ba203c81ea107800e07588a20e88cda23b831e1bea6c610181a636f944e2cb89623818da618e91322d8911e0f344070038dbe51443a303c8cca07a841e00381d6228847633688e623ba2e284386fa23d905240594521ed934507ac0f207a821fa1987d907ac1ea95481d603c800e07a821e5798ba2228941233688e623b831e57586fa417868d087c46e44283a107ac0f2332800e075821e57984ea33688e623b95d61be917e4029136113a5f21228a3a07a42b313a800e579847650486b68828489087e0c603c800e07588a223ba1421be905208793460ac93b1087c8ee1bea1422398cda18880f200388a2101a5e60878415101c8ee1bea142239862203c800e101841750f942e5118b3e41b440707580f223b86fa41488e633288a20c4821e1018c62402a80644d8afe5a3a66e401a04a00383126a7974e28e8415188c0f200381d6228945223ba1421be974a41482b116bc3da0039c9284d974e5b8a56e3ff42af00382ad118c00e57d8dbe518421f00386b65dc97460f7836630f41eb97995e9076cd423c940f30768cda9bd80f207581ea087956254e882e336a17a553a6f6500a14252394f60d8a68a5558b6280b85ad087c1ea07680f2228821e336828f9bd882d087ccda9bda1423fe88f60a38f52503954a54283e219841eb0768cda9bd80f224f41db0879376087956222881d603c821e076878e07a94a655286ee0f88902118950907ad376188958655895228318cda552940e2cf86ee23e894a19c90e643b957642d90c6450a04a97981ea56446238509535087c62603c862233681d63d49552545953a2cf821e165948e0f89b3654a8f1a97a94f68239ade07b932e40895563f1a5e62b5a6c65538e061df989e6ef9402341a4dd087d516850952a83194020d9953a33690ba53d821e4308fd63e19612553a5e63439555188c78e076c6224dd85da03c81d623c86221ff81da19290b21c19562067986217680f223c983633681d69969b5e21b88664629b563cb876e282a59a7fe9b7235f8db66c48766548464b33688da529462318886273d49365188c5da03c81d623c98361ff81da0678f5254586de1c1882e3cba7f66dc8ee2556426b2588c322668bad03cc7fe07580f28698cda44188e623b8d268438d162ff86fa39e9a7e2bf826a2d88622189839a5658f5205e46275558f52564439b2588399188c62255340f31ff81d6336862611ca17a07ca6c603c9402558955a5538c523318b2e381896218e8b62985955518ece062cba63103cccda189a17a07580f2239847207c87fe18e864a2d8866639e8f3e3c18f5233c9596503959255d8b8a3318c3a0d889621c746673d4940e552959255d90d26c7464b10792faa01463b18988ee1be80f223984723fe88f622886da25290e65f68f52503a492552462723b86fa23980f210787fe16584760d1881a1898afe4d9953a54a955a06786de0f88916876a5ee40690664448b5a369954d189c8ee03c841e11d81d616583461898b5a96c870e03c841e11d88ee1be86da07581da0d187fe3d495966b287d255d462703c841e11d88ee1c381d603c841e16588ee11d8d0620688e633686262088d81189cb7a10784760d1863a9838f3e30684760f2862628b8e7680da8b27fe463b107847647d862736d8db220883ca28b8ff645e8f52531460b4758f650f1e36e3d1439b331868903cc0f23368d160e68b620e8c8ee34981d6982439b03c91062ff88e623b8cda3499a7e075826a1be430b0d98f0a1f540f303c846e0c240f303c830b523828f3d494a503cc8ee1be8cda1ff875207588a211aa1420a395624949366500952a0d9864a55680f2555a5e60e8954d03cccc62e286de2cf83660678c5233b8a3a4b2a5f244a913244f91121d3a04a41f91c62ae8b8e0e683c6181860a3ad80f20c2869d0a3c46a23b81d6076864a189828e18e464b3368b92315a37a192428f23b86fa1b5a14223988a20a392aa0d990ba4e386210a3c8ee1be86d61ff819e85088e62288c62a018afe42e870625290ea3cb87a23d491126dc9ad229c959507ccc563bf81f1099c1f62c38b8e3f98ff242d91423f1828e895866609947ff07595863d49551105ccce06984151fed1663238a6d1abc1961ab40f703d90fa03f94051abc6ae6bc47cf003971e72495c11edc00e513944645fa14e369471f28e899a2c0917244a8a691c0c3ca60c40f70e380f643e468f0f7868d13ccba2003831213c46ab258868f0c488067cea2211a2c99a48145af5549516556948e9bc9401113c19a3694317570a79215842af424971a24e95e507ce37a21441d707c800e0c58cd6075a6f64f581f200383160758c668ba97ca07c82ae0038cd60758c663428afe228868a16b42af07c800e0c58cd60758bca57d41f30c595620c581d6335a6f64dd83160758c668ba95920ab868e))) (q (q (ReplayFast.packedGroup 6 0x3ff97da876881a5d542b707c80f2003821e08b82ae57c88e65e083de23b8bd21c685a61ac891a0ada70239e84150adc1e607e9f2a5f1422f07c800e03c821e0d197ce33288e65e088ee2f497aa0ad80f207c800e08797d65ea8e060d197ce30d8b8a239978223b8bd2228871a16986b210397ba0bc95f224683c65f18a422d5881a5d5a1da08b902226590868658aee39e8b950f1c1fa19542f30dc8466368a6c674342b74f486de9d9855603f8822590421f23b800e2f488e607c80f25e0871a169945e0f788a21ac840e5ee821e11e82b60bc97ce9be9006812a1426a797550adc0f207c800e22888ee2f488e65e0871a16986b210397ba33982b67e6a36e17181829838cb10adc0f207c800e517871a087847a85088a223b8bd2239978216986b210397ba5ea97d63818ce69b1975624480660f19e465f3843a5a687a62358bd9087c0f207c800e22888ee2f488e65e0871a16986b210397ba0f784ea0ad82f25f3a6fa0c48ffe5f6a56257c821e5a69c0513ac00e2f4978216993d21c1a34e92a86ad103d2122fe907640242b700380f207c97aa1c688ee2f488e65e085a6031a4d6228840e57c891a9248362405901a9a297ce43297c63bf88568a882b5103c00e03c81f25ea871a23b8bd22399782169821e5f5a6c63819d0d0ddcc220dd8f410f1c00e03c81f25ea945e23b8bd223997821c685a61ac83125f58e0620c969a713859271541f33d681f10acc1f69a141f33d581f2239868507cc3de0ac81f20d188ee2f488a21f6864a2cda8ad07cc2b20d1909e30b8f4e07c840e03c8e6a33988e659886660f788ee2f4866a169891a1ac84ea5d689368398f420f18afe2d086263018f0e16b89765eb44eb1cba5ea39e96729c081fa9d5440f3d395f50adcd1226c96810acc2b2192866218842b307c80f211e862207c88ee2f480f219a85a60ac8ffe5f68f4e0ad42b333983de33088ee23988a210382b20c08b923bf82f2363a7ee9b18a927438ea674242b70ad95f507cc8e61a183de13a834623b8bd203c88a214787da07c93f9147c4ea23b8bd223980f20ab8466206866a08785a63cba6c67459d0e3c88ea614744eb23984ea1a1cf4e5e144eb18888ee2f480f213a93fa2d29c3113ac66213a8649199cf4e4c4466333088ee2f492124008b3634c464b3d397bd13ac8ee2f480f219a85a60f78cc22288ce613aa172463900210382b20c08b923bf8d8e7ff93a62a488d63019d0a18ec43a3d044eb33988ee2f484ea81b86273d38b1e5f244eb850a0664d28a423068c0e32c8f420fa843a2d084e9188cf4e51845af1bf86a6175451f14788ee2f485a60ab975a5eb86b22448622079821a9d5899a39f85ad188c2ae9b193164c4837268288ee11483e604488221e786fe9d7964516bc69aa0d8ac913ac3e65d192ea4b984ea5e7934a02489b5147c0f219a44eb2cd906d118d7560039531113d5f200394a1105cb4e39f97c5101c6b21b496190f3cc2e90d43a30f6835d0d2cbaa749431712984a252b92d10acc2b242742b795896ed0acc3de76742af1e8a149087e36e3688c223cf41f30658b4a93a41eb0d28c5a2ed41d7003941215895ea271848903cccda03c81ea07588a207c8c66831a6f6a0182ae0ac88a207580f233681f29bd82b608783ce07aa0c6319a8060ab83a20c5800e97984061059c924ec9b3614744175de9b365d34407336a5e622880f20ad81f20f3a6f60f68cce07581ea8318c66a0182ae0e88afe003878e414a66e402913629d8a3a16b93c90adc1f231980f2336a6f607a81d6228a0c6a0182ae00384060ad95e9101c0f207a81f283188a20758cda9bd8c66a0182ae40b83ce2bf8f2e47843cf22881d603c81ea07ca0c6336a6f6319a8060ab83a20c58afe00397be4f1974a5799b360f697761e390521b796de07b891e97b43a32e48c66a018afe336a6f60038f1a3fea5ea93788f639e89962b58dee2de90823a289ee7d1885a0f583020e88cce1038ffe5f691422c89fca57a43a34f195e695697b10c5c1f231980f2336a6f607a81d6228a0c6a0182ae003971a4ea87ce0adcb5a0accf2e4af42af00387da0ac83da0879e1a0ab93aa84d87ce4028b5a44d844e5c542b300395f640b831507cccda03c81ea07588a207ca17a0aca02e8698b6211b882e0038f1a60d8ffa97a88f639e82b60e88cce0f39ff2575848a27095e90f3c00e5119412515942e0f789450e8c00e51497be3d795e50adc00e5c695c25ae971e0f689450acccda85e87da42684625a7882e13c98363fe88f60ac8ee200391a28e784190acc00e570901650d41f307a80f200381d622881f211da1a68b887da23d82b211890161a141f342681eb03c800e07588a207a8cda23988ee1be97be5e182b60f7a6f685e946207c97ae1aa87d90adc8ee1be88e607a80f200381d622897be4f5821e5e18b3e57da1425d6906e5bb421f0f6800e5ef93d60668b3e84d900a3f1a5865bb41eb03c821e03c81ea0f6800e07588a233283a2) (ReplayFast.packedGroup 6 0x8fb471f00ba0111c5c02e387470f00b96710cec02e0ce46f700ba07d1b6c02e5a046d300b9ef11adc02e35f405700b80551abced67de46671489a32383957513ed5e6003949512ee0665ea8b165f1435b9c8a7664f4434f18b854e928432f70985e66b3422f76986026d341d327582b5050dc5a17b9ae1022d91632c404f1eba2c5011c22e6c39dbd00ec0461998039011cf5a00ec03a0038f52499403b35d849a35484a64c192b203c8046487924e013803a0d6926e13e859602292d205092c216a8f01050db364c4408b2bf83da03c98369a992c223da1764a7902207b8fc649f84ba47e92ed013c0f24ac849a013802a129834e6d4803a11d40474c180464c180f24ac84a212981d2022814223d888e4b441d311c8359050d2b249388b6128804e00a84a648d834e0cb808b48d92b24938f5e4c4404749b803b4ac804e00a835a11a834e49380f2126802a129803a11b846a48792360c380467c792e605080fa02299fe1d59a01011c49a00a8046129861e074819a6b39ad61d59ad90d6e1a603c849a013802a129835a1ab877106ac4a21268a7a06a46af35d8d523c046ab53a800e5ae41cf5c9800e54740531809da100be8be254802e315a1a621683be2f3404b23d8ffa238403f336a5e500bc05200f802e35a8d7235e804a3578d4e9368cda1ab86aa2d48e7207386d234546af4c88f524bc40533538d5e35e8d7235aa4da00f8cda9798e221b6800e4c592ea3818b2e01487da0bca7763b5a85a1ab4053254802e01483521ad87da0c4896272746db49a8f5249546d30a9827225546b748e800e48b46af486800e48846ab00f8952256a8151a9ddae76f876a70a469f2a79f191a6ccd6a2645ab2e48c5e9378f1a0de851216aa6be24a893201380460fe8e9235ba5023cf468b5ee800e5604687003957916acf1a3cf85aa2e48c5e937851260d8e463a289a6317a37a35f8f4a3bb841639c92bd198d7860039549170d72622d9781156c8ca22c88be54e45130de8b923178f1e3098dee3cf450f8cea3824e243f70fd85c222644c73a18a55119c3da881a2d5117c3da33281ee6b78bb297b445b338a5cd0edcc5e801a33695ca4950cfcc363b8831a8fc433799aa7350bfd2ae35242130bf8212683854a73343337008536706431781f8f410b5cece9624037144850e35680361d1426314d9a11084c2fe150853e68a41233b8836a247a291044c112131800e0c581220fb892e0848b923178f4687ca37a4a087c9084c7da30b821233d84c6048a64244e81e60038cc22d28cfe4678fca12e8bd23d38e720cf936d084c4c60488cf699093f9048c1120038685044c00e199811208d8cf60cca1420f7800e195866222d8716116864a0668b3a84d8ffe402900242d90c63f1918e8858bea2f98c4219a81562448262215867a1f7411333d8332044a1421318c5e0ed837200386564fe88b61199a0a117812231c80320cd83c220a80561bd82120af81ca0b54333044834613141130cc811233d83b600387da195a2fe39c8649044ccf620e83320ed84c60dc800e0448c6a85093fa31c846604c845e7e4882a99286561a68f2e2eea16e2e041133d3811200393d5044c3328508cc200397d25ca97ae5d696ee0c68112244845a5efa2be258915a45990c644d9f0a3228a69116ccf639c83b720e84164f880310cccf4e33d81f200c93e20cc833f08d84c63308cf600397d239c97be066833e30ba21631a919e2088fca175a05a1ba855a03a965225791950cfd7be5f48cf60f3a76633f918e4448da65eb433333d81f200c93e2131833233d93fa086c372119869e00f82190ccce7207c8cf600c800e5f497be5eb8b367f982c32ca918e1009112369421b04ca14a31a83721199a0a208833e0cc881a1a282c1044c4c60038afe819a6ce2d0821a2908af24d292ea4b98c0204442c30158a8a49e41130dc84666828dee80084520f98112116a36237583b60b0469f086a8751a6c8b600c468f7a28f351a2e45651ea595195cf4e5ca46277c08749181c8ca42844c742686061318cf600386224fe8e72147864a8e187d9131c626003a14214787da198a882003862618181f239c851e1f683121928b2a195a1421999216398a00a00f914a3a2918237c883213186f68b246633d39759195cf4e5eb46270038621181c1f2429800e2f481f233d803222e8685156cb3a8e642cb46682ca9fe42b31b282b109acb0209a451b1568519171c16a34d40cb15a80c916bcc3284242d707c82d50e6cb020e6418f03c818d155d03a438453b0d18d95147c1f237244eb07c9a99105c1f223c440f2a9910d0fac1f284842f303c9aad06cc1b23d842b714e87210abc792886422f47a8d39087c5c647b41f308780f207c8217062955d024ca422d5821682683ea0f98092015421f23b800e2f481f203c821e0d197ce33288e65e0822e4f4917e4029076228871a0038bd24f486de06585a6181422f087822e03c81f2239800e5e088ee2f482ae57c82b65ee9212)) (q (ReplayFast.packedGroup 6 0x903980e61f823a0d3857e8e2434f60398ea3038bfe63b8a2e2758481010cb92a0f8a5a29e809a4df88b20198ebe36da2c661f98ea07c98e617898de4b5857a0d398ee60380426354a7b6348a7a07383ea62a877a3cb98f529eca7a45a806529eca7a63945f717d85f92d5cfce17985fe78d4b4f3f385e26d047ef6d287ee6e14b3b2ce8b4e1789b863a59b892d3db4e3a59b492cedb6a3a39b6d17dd86217d98592ccdb0a6b987666bd45eb78e8c9e79a422f411822e17c85ea6ca4b233e88ea68f44b1b1f9a4692c1c9da2749b992b7dd0a75585ea73240e73058c0e2e780e5038c0e22b74a7b17a98d1014d39601485f229e4ae336ba3912b7daba6ad85ea6b04a7b17a9b2526dcdae0bc496b240a4fa25a48df3849a75228ccda7e1a8051fbc5e26da47d30df9515014c0526d247cf2a7a83d1e7c3a6008a76d1e5e2be8228da50dfc00e3d49521045da0a0df8115116c4a211643f71e383f50b5c7ee0b544a71298eca1ad411f3c3811d1e0d7a203e9455109d7a2003956907fd0d653d40f708d81fe00380f50b6d7ae0039575039c0e601542431e587c907fd02642341e307882da07f824267b41e310981e11cfda126868526683471f1c7889907fc1fe34a82d91a9d56204497d5192c00e53f406b4408069191d97632c41ff34a81fd116cdda11642cb24b82c9156c55a2a188ba22a9515131c4c623744ff5d5811254a44cb4f481124d944c733889b5118c6f63cf445320a882e0f0859d093dcfa1d99d15090c24e09099d5109c24a29e41e36b1825e07842fb11f82f90e2c6a60e29c5e1d99c710e2c76240c43772c88b190d5ca922e140371f980350bec38a6ff9c1d035c0d68c942f707c803a3cb8f321e391fa20188561d586f63d08356376a32e1e78e8a1f889360be82f69f0a3661148ade4a443573cb8376132864652081ce03c84260d583be0f082d24fe866a1b287c23a99d2d0d5c1f200e880621586f63d0875647e878e3cb835613f8b9220b84621f8a7b61e784c68d9442710987ce3a99c6e7a3877a76e44273ac8eaa1cf8b050ddc37614881f220d81f200e880621586f63d085221d584de47e8f2e132948203c882a29487e245e879e0f083ca3a18b761f48b7d0ddca8a21588061e38f323cb91fa19281ce03c84261c68a7255796423338376517a0a23ff97da958844e118c1f2426437703c955e29c81f200e81ce20797d611886f60dd87821f68b929258c5e31e92bd109c856201878e2bf91fa1928cbe3d581ce22881122b8830e31184267d595d52b8c11207c803a03c85d61bd8f4224d881e188464b2b88b3200386492cccf5a5544b2b2a69f311cfded61de9ca10bec1f221d82fa1cf48133c688112c8cb22779876a7714b231de87627a64b1b71e9c361d99c992c0cb0277b9dca1da9c392c0cb027a887627294b0777a8eaa76d4b031d9877a71f4afb2cd90ad2b9cb2e5ea4ae303c91fa1a24acb2cd8b1e1a18ae11edc4ba00387b52b1cae22b18b0a2b24ae32cd8b1e5ec4ad303c8a8a12e4acb03c8a8a5f14ac703c8a8a5ee4ac303c8a8a4f4493f10581f224f4abb7639c221da9d812a2cf5a00380f23d49599073c1f203c81ce07c8f5a1954a87544800e5c34a7b34a9ac608e9b6529cd78200395451d2c74a49e8055203c80e9bb955d29bce5617347b71ed958e2c595711edcb422c795691e8c90a9fe45db17687a11bec5da1ed45d317685d101fc5da01f43f70fd86f9087c5da087402f00b86f929ac5da8d642cb17682c901cc5da01c492317689211e7c79e1be4a2317693a5282c5da91b49f7176a4a1171c5da17149f3176924927ac5da7e549df1768df914ec5da14e49cb1768f11270c5da2be47571d586f90e9c5da0e949bb176a6d926dc5da40d49b31768ee5155c5da155476f176876d265c5da9f248df17688dd261c5da9ea4977176a28d25ac5da9fb41b317681b116dc5da16d400b1768009257c5da572495b176a061255c5daa2a4953176a76124ec5da982492b1769fe1249c5da9c3491717699dd242c5da9eb49031768e5923ec5da46b48f31768e3123bc5da28248eb176a599239c5da92248c7176a4a5230c5da8df48b3176a24122bc5da3d848931768de121fc5da2a1485b1769fa5215ce621be464319086f918cc6321be44ef17684ed18ac62a1be464719186f9186c61a1be462f18b86f9185c6161be480f17694e1139c5da13946ff17686fd1c1c5da1c141df17681dd173c5da173480739b86f9105c5da10541c307086f91ffc38685946d31b486f91f7cdb23bd9d89072c1ca1be47d73b5a0911f4cc6a04ca0e91f3de8671a877a76d45df01987ce17885de64247cf65a85ea64047cb176a0191e9c7a617f85e267447a71e999d51edce367c78d811e9c5f269547a37c78e75116ce561ad402f00b84590c5c02e0c5409300b80911e7c02e3b4420f00b820d1e4c02e416477f00b8c751d5c02e452411700b81151d3c02e98a474b00ba19d0dbc02e0db411b00b81191c8c02e) (ReplayFast.packedGroup 6 0x21b82fa04b81422a78b2a01182ba94a414303c866a0f08f2e07389ea24e8ca62b383ea8d98ee263340d710581f20858f1a03c803a0628f163c386da3068c063cc8f2e0bb805e0dd81ce23680d63d185fa27aa5f606c874626c866a0f085820fa81423b887d90f0c0f241241430509c3d06ccf4603c818a07c8f1a20b856e306805e0dd81ce2278b020be8cae2b1a52e2bb828a06c40d73cc81f200e82163c58f0e1b688da03c818a3c6882e15b8c1a3048c223018f2e01781ce3ce874221b8b020be8d1e2b1a52e1bd8af6367828a03592a1085cf2e0bb805e07c803a07380f23d08f3e06283c219a841660da1f221982160be882e85b8b0216087da1c38d9e32983ea3b88ea672a43eb57d87625d684c20b643c33cf8f423cb805e07380f2062893e0f0856e105a1f221982fa8878b0204b918237b9fbe12e43c303c818a207983612b42ef01781f200e81ce3388f2e81e9ffe2f6882e95d8c06316a5ea3d087e285b870e8e48ad22a48b01017c1f200e841601783ea131a85239a85f9017cf2e017424f1bda71d017c1f210582ee60d882e0ef85a60f080f2062821608d983615b85220dd81ce03c9aee2cc824e1ca859215781a617b8a8a19a9cd27339a0e19d805e3c890be73197be21b88d5169c1ce1978b32065821512bc37607380f217584ae19a86fe1699d91085c0f208545a703c866a169896d1d8c0f25f5465f1059836289456f07c88290ddc3760bd445307ca51a9ef8f410ddcf2e0dd438b06285824124377105838a8f983750e2c37621a8b7d0ddd8360dd431739583150ddc3761e3886a07c882a20b838a15b845221f8f4515bc87221a8f4624289f20be812e167438b0e2887215b890a0be456f21a81f23d18f4294b8a6e3068f160ae8c927d4438b240887a21a81f23a48d2e29b8f450ddc1f2282878e07c882a15b890221e887221a81f207380f23d18e9229b8d2e0dd838a1d8865e19a49c3301a23d22ee4fe11d418f3158cda03c851e0638a6a270877b1c182051d9c66222e88aa558424f0939cb1017cd8601747632ae87661de87627814767712876671142fb07380f20be4b838d49b752dfcdb61268e5e0c54b573bb8ef61ad4b4f2e48ce225a4b0f35189f52b9c4be6f385f26f547ef1fb8fb63f44ac32b08ae617f85f273d4ae7a129d1d2b0e8466bc4a9761598de17f98e52a2dcae737876673c472b1ca9855160c31a1f6406b2cd8ae5017c9d6160805e3b8806a3e4441b2e4a7190e4c3920f784190e4c3925234a7b3d3955d116cf3e1168bc204742ef07c82ee219a51a3d042d70b5a22d289ca26073481324c8811078c1ce0b181e2289ca8a132462782b8625204c3862044a0b1648829278ceea4e0432f5ef800e56143272c38325011c0460e2900e1d9876a0cb45832758dce1608e1525bc6623d39781085c2160628f55085c0f2085495b003a81251748d30038196181840a0f695c11fec19a3338a968af89621fe47c708b8e8e01445af36993de16b475fa0f8a160a88d151a3ce3a89b45f72c98b465e844cb4ec93d617d93ce1328f4e2b044cb338838e4de93d60da9366132a25e407902244b914e3cd8ed64e7868e3128c424f093d27c7a5e698093c51a3c38e4de93d64d98ce20da83da5368e064fe93c29799f1e4f2a5d24f145fb3d18f4239186f5132c38e132937917dc38e4de93d64ec836a4d98ee230da292132c91e4e7438f0e384ca4d9a0c617d438f1328c560e39326040438f0e3a1424ec438f132838e1f188d20bc45f74f393fa04082f23b592f645697da47293b260da1424e793ba9589379171c72e1b44327333819a0c988620c0912a27845a32d58b4d067d05206745131448f01067d3660679551160c9d646c91b64408f96840819e01744931248a9e1248cd634582a21c14493124a83e0a8a18d12fdabe6b085e26ae421f08785de1718731124c2aaa0f432317d85fa17f860264041d707584f90abca3a07e8b0a87b427f420800e41c41b309fa749040d346003933d016c05a15d92cd016c57601680ef22b8631016c5762e481ba7f68caa1d481f21ea878a1eb86320598066226805a003868e03b999a482986a65e98be06c8d9258f81a60b897a6040896d03bc00e2e485f222e986e6148baa5df405b36d84e60168caa2e481ba7f68492168889a0ab999a482986a65e98be06c894e55b94be05782e203b81020c842af2e485f261b985261d98662ea884655041bb2e481ba07c84be24a895906ec4be2e4a21a0ab858606e42af12f8b928868c0e2ff8a0a24a885a2088582138875e28c82ae2d98485282c4be2e4895b47ea219138cc0e2ff8b6a97244bf12f87ae138430707c8305138c4be07c9bc112fc4be138468f633987610099a9138c4e22ff8c0e28b8c9a1a344ef1b986be53d44e32ff8c0e28b8a26138a2c60bd8daa13b92c625648b361498761da9865183c582282434f019834e61a85e2618434f17c85e665a42af2e48c0e2ff985663985f217f80666378db60ab860e)))) (q (q (q (ReplayFast.packedGroup 6 0x47e80321c181f100cc04604b8a9e04991fa9fe87063e893fa00c8b4a203412f011877a47e412701191fa1de81262a78595049cce60498d16a018bfe301804647e8f421c1843a1cc8205049d1fa1c180d5039c04675540d70118a9e081409301191fa33980920818a9e3978e6a03980d6049804608181c600e86f62a785de3cf803215687923a291822c8412773b882d035c04603580920818a9e47e859607c40e70358092039804608191fa049983608740e7011809239a82062a791fa03998360bc819680b933215682723c08c020f540e747e98360118389035c04647e809217782061cca7fa1568e5e00e8e6a1bd8a9e339863a345805d024c04647e91aa1bf855e16480d604b83960e1803a339850e06f81c60aa82762a38aa60db8ade0398a2a1cc87b615587928ef80921df8dc683840d7035882d0e5c0460e191fa0e5a7fa0e243970e1847e47e80d601182a20ae9b2220a85923a980510e1c0d647e87068ff882d035d1fa46a83961028e6a035847a60d82f200493321568f0230083e9035c04646a840a0a88e5e47e82ba6c886fe16480520a2855e163846e9fe893259f83862049f021568e661a086260fa80b23a2871a30089da85780d5102d1fa46a819601191fa1bf855e16385920e591aa00e8ce610281be07182aa09d80e62b787322a9a77e28a841612e87920e244170118a2a003837e6d488be1f881061a094f9102c3c247e43eb0a283d70118f1a8508f4278980327d78d650f0c04614341970658d250e5d1fa20786fd0e2c55a00c437758b800e52c435f3508d5a144435b4c4800e49943570168a210c1e1ea9cb42fb166a5a10bdc5768e2862d0bbc9d22988f9a9e742cb15d84e5092c0be1a58d0100dc78a00d42332318619085c00e559419f011a02e00c418f2e48a2206341978b48ae20bc404308c8196067847e010899625d870645a81f1067e83e33983ee44e824a82685b5065c0461e88232085800e11f82ca0678196208895e8e29af10b2c23211f8ce601187062a582c9065c04608c847e00393fa0659afa23286565c942cb01187062888ac108cc2163198736a0187ce08ac0460bc87060258daea01800e06a822a2e6a60e1068306823870e420987a100984d08ac0461c18cda0bc8dae003822a288803e8baa6c6067a3922ce422b011800e1c1908208a8a2212f8ae606586b24d34217011821608c841e11d8cda0bc85964418d268b88dae2ff896a8e487062a78ac1092c04624b8c16304891682a4233011821600398360bc87a23b5847650495ce869836684a8561085c04612193fa0b282321138b4a330800e504819685c918e400821609283129438561092ccc285c91928128c460038cea0f584ea8b095cd08cc232003862251742334fe8196121800e0bb82f609283020c4830e5f397263388efe08c42f731497d5092c2ee4fe824a0bb93fa065800e41396e9092c3da065800e092895a181a09e5f397265ee8efe25ca765092c3623ff90065f6a04a86c824a0e542ef0d883da4fe81963308c460bb840a86a8cea401824a89f42ef003830e19583120bac00e147817908cca5e2f693860d683566c0421700395c20c388d1046c8f65ab93cd025c046224809608183223ca8a21025c89236b80963ca811a1db821626e411b224811a2728127011816e05a85de1cc411b3ca889245a804606f8a9e2a985de3e887320ba82329bd80960628126015811a15584b908cce42147a691085c0462e685de1288e4e1ad41f311f80f1078c04675641cf3b597d60738e6a3be8ef65ef972a5f48b368809561073c0464c480321a995f60788d5655881ce5f48efe00b88ca5ca41cf1a995f607882163cf81f2073421757d95620f68e463c6975a0da8c1a5f58f4623d835e2bf8b362c797be865a755078c0464c486f63cf97d607c81ce5f48f4a078870e2f88cfa55896ee9d583da98941f3011841e39e93125f580320da975a60d9562198876622d91fa5ca97be3bc8b361c38141073d7d630b8f4223d8ed6073972a8a49561073cf4223d8f3e4c48ef21c381cd078d3121bd8b563d08f3e3a188f6073d6ee9cfa75503cc0463e740d704494f9017c032011c2f601181f20178f462308f41017c2f6105804636d81f200e983624b886e017a60e3478461017cf2e0bd804607c88fa009821685b88ae154892a1f28d8e0238db68b180d60dd803a07380f28e4870e08c81e22ca806622c866a01785e6532421707ca51a11488663d041b30d8a12d050c6625f595f65f296ee07e8b81035c04618a841660d804615d856d011c0460bd405f07380f20e240470358f323cb805e0dd81f200e81ce105983620b81b23c38f161b688da0508f4621982fa94ba1920ae8045050cf3210581f200e81b23c38f161b688da60d882e15b82ee03c818a0f087da07385820358f2e01783768e489ea36c9ee22e1a52e86482ba050887601141b307c841660d882e15b82ee03c818a0f087da07385820358f2e01783763d08f3e87c8866) (ReplayFast.packedGroup 6 0x5f19f422d782865c988ca7fb8f5e5f3945e00b918232942873bc8efa1c3a2362928461086c3da4c1805e60d8f1a97a8a7225188b65f197263a081933a1874d04dc4b249f8a7260d975504ad3060488ed629e806a85084fe04d87da06497265ba828608693fa1b28822175a05a5a984f604a4287472945d068d5b224b83161df419329e812201788b629c8f2a2364137017851e338972623688b629c412b1c2a3c5048ca7a19d8ce21f68cb60178f4e4c197ba04a945e0c481224fe8192121819a20188561bd8f4223d8466113a14213f90960d98a720f78c3d048ca7a19d8ce21f68f4e04a945e0c4806a21c97ba30d812257c83da0d896ea32097c686e81e68ac8421048ca7a19d8ce21f68f4e04a945e0c4805e01a88723268cb604897ba4c1a14213fa00a6a783665f191de3fa8ff294d8a3a3c89112473972629d81a61d5885639e8e8a3ad918237c86a243c81369cc859d04ac05e01a8a7a21c86763268cb63388f4e04897ba4c18c6a04a844e0dc81a25f18286990821a170428728e930619d8cb629e805e4fe819a29d912a45081921d58e7a89581f65ba41a3802a0fe3c38f1606486d104acf4e5ee8676326887229e806a04a81a2269a1ba6a893fa5d5927e5ba41a3017806a29e887219d8c9a32d8ce23d381225ee93065f182860b081a10a1c06a3d397ba29e97c6017887219d8c9a32d8ce2048930639e82860b0c1fa1c6428728e83da0a1412b29e83da017806a21c86763268cb63388f4e04897ba4c181e604a97c628e81a239e82878959146455911240a8a7610a81a623d880617e41a328e867632d8f461d588f6069a266861412b0798a7a0f68f4e4c1867633887da326887201a805e2699aa25d5836a108901a7d09fee5c9812a88d87562d78193010880d04ac676326806a2699aa25d597ba2b696ea068927e4fe41235ee87da30d8afe2be8b0a5f189a686ea23680296ea07995f2064945e6a881a25d5812204a41930f6a1b240690027d08192a0441a32698c6a329a5f6208a031064ca62100a13901ac06a3d38192062904a1f6806a32e83ce01797be5eba6ce0b08cfd064cce219d806a0628f4e073406b062805e4c1904a22b806a14788125c988ca1d58e861b4406b0a1818a43697ce96c88ae5ee904a33397d65ea8e0601a930601785ae2fc8bee268899e0c084020ff81a206981924ad8a3e1d597d65ea8c4a84e916e381930a4c093063a186ae97786d27b38eba85b8ede34f87120b943035ea8e065ee806a78b87963698ee20c491125c9945e4718eb620890f10a1c18a43697ce96c88ae41297ba01a97aa4c197d639e8f463cf8c1a3c588b278b87963b583020c4887251787569779fea0a1a22e2559b9d22cce7a062904a5ee9306069875516bdf4a10085ad22bc18a5ee904a33397d65ea8e06312806a5f18a3a26688ae436a1a122bc18a5ea97c62668cee2dd904a5f58e0631297ba01a93060178b921478ce25c9a6c622d88ca66e8a721d598361de8e7a5d595f288a8f0a0da8a3504ad6ba5c9971a1f495c25c8812a5c1489f33881ce19d489b614860262b4893024a83d041ccd68ba8b522908c56889404701181051f1c0461f1488f0118ac1038c046038434f011834d08bc04608b47ef01187ed1a3c0461a34323011832117ac04617a45a301185a1014c04601440b301180b121fc046a27487b0118fa51c7c0461c74877011a30906ac04606a402f011802d21cc0464854693011869121bc046337486b01189dd082c04608248670118899204c0463d245bf01185bd1e8c046a244793011957d1e3c0468ce477f011a7f91dcc0461dc477b0119f751d9c0468f347630119b21081c0460814743011a2a91cdc04684747330119b311cac04676146b701198691acc0466e1468301199a119dc0463cd465f0119b7d195c0466f9463b0119a8518bc04678d462b0119e65189c04675446230119999181c0466a445df0119b89176c0466fc45d30119d5d16dc0466c645a70119dd1166c04672f456f0119969158c046667455f0119a05156c04669e45570119825144c046624450f0119eb513ac04679b44c70119a95130c04679a44bf0119b8112ec04667644af0119af9124c046775447f0119a8911ec0466f244530119ce1105c046692440b0119d1d0fac04668843d70119b590f0c04669a43970119bed0e2c0466f143870119ac10dbc04622342770119e41087c0466f441f30119df5071c0466cf41bf0119a5904bc04667c41270119bb9035cb0e17440c70118ce61b68ef23cd40930118e6a397809247e8ce63cd8ef203191829b186da176812e0d640c701191fa03180d62c840c700c91fa049835a06f804607180523d38ea60318b6e6c841c70a8a2d204b41bf049835a39a8e5e47ea5c2176812f3d380c5049c04639780923398f361d38ef200c8e6a47e86f63cf91821c381262a78aa60a682a21248a2a06284ba2b7412701180923978ce63cd874e46091fa0f0804647e80320aea3c900cc126)) (q (ReplayFast.packedGroup 6 0x11b801257d899a0f68b1698940a305193d60108b6202895620b095f673b9462063901a7d0822a4bd418f55896ee9baa56208640a301081464f580a20048b5e80b8659028c65a05193d602894624378041028cc4e02882c257d96ee55882725068cc2461818d09cc1464f58b6280b40a30b982da2bf81464f5956273ba02e518865a0c48afe80b80122cb8ea63ac832e3358a421a69f1a0288c023a18aee0a282722aba22697780a671b42e70b680122d094190b6c04205182164f542c305193d644286a5051c146010418f8398219051d5625bb8146047928e0cb818e57d82877c78001063d5625bb8146047928e0cb8e7e06383da7c781cf004a2ee0f18219051d6ee55881ce57d81460cb84b249f821b19898365d6414708d814677f81cf063823605195620009f1e0cb819a7c880027c789a62d68c625bba342111843e61c9b9283f8f1a5d689124a68661063cb3e2d1818b0cb81577c78011051c2365bb9562869865a055811e1a686ba0cb801205187fa0c48582518972a000881a57d927e5d6415708d96ee062832e335a0ca055a0820048e7e7b69461062d5624a396ed047d59200397c9045c8623ee41130c1863502bc74e0bc40332088095000c04206382f236b8cda831a142000846e44281961bca2e24418d26215a2462ff8c023028d623598e8a6828f0237c8a5632c83e61128032045883100cda0a1d281c214187b202b4003062a0c6063817a0bca142044883a004838e08681ce00091fa23c80323dca3d5000c5f6336a6c683182f220e80128918b7aa018d162ff8c0638e8f423cf843a39e8cb20478a564d780026a9847e2119a61086d236493812aa23861d073c2f236ba0c6336a1423dc870e3498f4610e8121063c2f236b8cda147a1a680b881200e846e06381cd068c70e1d54113044818b3d48189044c012068838e086953a0448a7211b910a85082f2198a4c6869a2d25de973e3b5944605e830a5dd41a300481a24a68041068d53a0448a72336a1420bc86625cf8ed62f294468a08f8a38191fe934418b003801201a835a566a1420bca0c654d8dae50381a2542818a4dd846e8b4910a349a1a6561959239e839a565418b19882f23b5800e1b096b219c8fea22a88a67d091fa3bf95863d99595053c4ee02540130b68f52004944e06284829548041004c18a12096da010954e05397a6004a1a680b979e11b8b621228c82109414f553804205382f23b5828682484890a1c18a120821b2af8041053d77255383de010814e5c588b608697a6474822b3b582f1086d54e0c3818a1208042004a1a65e782da11b8cce3149f56122414f010814e5e98efe086414f553831230e96da053848a2468bdd053d54e010a14205382f1086c7de80b8c56a2d8a92214418b06295e208d804255392e6336a1420bca0c65d18ed6513836684a97a6063a02e00b875647e8e862de418b010818a5e98c56334841e08d92e644182f20639ed236b8eee073c75647e870e2de418b5b681ee553818a5138c3a86c83128ac418b5eb8042319954e0f6841e08d96da01092e60bc8dae062979e0cf8c865c584263bc870e97a927e5d1418b47e869e08a414f3b591ca5d140f70bc8dae17e40970108096073818a00396469718e3603d814e334851e9bd8835053d63258d8b2e58f89620bca5b23b59eca5858b6258e40f7062800e07396320259636278938203d963e0bc8ed693d40f703d851e16a882903dcc56334818a003938202589e20738e36591a5c603d814e12d99e5073c1ce085cc622dca805073c18a00381ce589809658d8cce27893822cf8cda0bc803e36b963a1068a3a3218a76567913e831877a404941e8288375073c0960628c6200396365918cda0bc851e00fa80685e8ed61f6963a2bf89e24e08c3628e8c868ab959e0c4a0c650740977c78e36062800e591a5c6335800e0bc91fa39a84061bf809665d873628889f6024418b5318f5252d414374d834a702413713083c22748629047c0fa1e0839a514406b33d8041013e6ce2cd8b42085404301a91fa0478092010851e14e882e60d8135010c06a0478092339867639a8e5e04a86f63cf91fa04d818a4128042013a3d61eb8d6624a8515013cce6013867504dc06a339867647e805e06281ce3d3880d047c13601a8e6a397812a1bd8f3e3d08ce619d91fa01789024dc8b4e45a85ce2e7841a008811e0c886fe1c184e22088a7e0ae818a41283522268402615411f01a91fa3978e6a04a86f63cf8ce63d08676240811e2d3a3d504dc06a39a8e5e04a86f63d08ce647e91821b68b9a04d890293e845904dc06a8168586024412b12684a2024406b0628069048e60e3cf9ffa1bd406b04897d64128112330812a39e812201a97be073866a57d8b3622786761f68c9a30ba0e65d698365e1814246189a66a8946104ac1223d1a5ea23d904a5ef86a65d68b3622795f60da83a21f641233d38a7a04a95f20f697ba4c1812201a805e5ba81364f4821a5d5836a9ba891e974901a) (ReplayFast.packedGroup 6 0x5c813204d876e45a809104dc1aa04d81320a9819505cc13604c809a36d82222a78b728e381de00482c60e0832205c422304c92ce01181aa386a6c506ac046a018c629774137017813206aa83e088813605542231b7810106ac7ce04c415385f805d04cc30e08181320cba4ba0cb80120c381521fb82da0ce89d606a415304c8222054817f2dc805d054c2220c381320818db60e0825904cc30e081815205f822204c830e0d28316004434b17a81360ce89d206ac4ba17981bd04cc15227a830e17a81aa0cb801204d8132274833b19785e618b43371db8e290cbc2220c482c7336805d06ac1520c3820605fc586216415308882c60c382060d381aa01180aa24a832e7f7a21a2708c5a0548a5e1c8833a05f8e910cbc0460c382060888aa2017831280b9fd90c3c2220c389520b14323155862227586810c3c30e39382220178b722db80128e3a3e636c87663aa82d90c5cce60c4e17a017430f3678e4e08889520b1825b8e382532db805d088c10221b8952040886e0c382520c4825a2a68a820178b52081888e0c58cb205d8436088801e1eb88f90c5c2f20174313040886e0c48952081425315b82521ad431323b805e21a82f2261a3d50c3c6de0f0430b285818d0c1c3ea07889d618942db0f082da13a425b096830613082560f54307097825212f425b0f0847e09684b90c0c39627586550afc2be172810103cd2ce03c42e719296dd0b6c9d618a42c31668542078404728a804600442b320884750a6c6328e2885a0ac82aa0a682a228a80120b082da2749d6d0b6c6328e282b20aa82a275c42c318ca38a0ac829a0a89a290acc632216857a67982c26e88a2a0ac42c318ca38a0ae9b050accb0600442732758011046c2060c88a21043c832043882d040c22a0468f1a0e3937a4d983da487804260d80f60bc93ba23d8dae97a85964e78afe040872e1c393ca09c8bf29894103010822a0e38596046a5ea0bc8dae48780f623d8f1a02893664de93aa1068f5e0408c660de835e991a21d046c04208a93660e3937a48784ca4ea82b204080f60bc8efe04642b308a80a24ec838e4de93660f682b24e0a0fa4e742b308a84ca20893a9093ce02381a54200441233158cd22e4800203d910625e843a1109ffa00f824e0484287318801109cc3e29a2a5d20049f1e4f1422b3d480a1086caaa57a41f77c78041073d40a0039451068c5768e2418f45e859e02541471e989d6168413b05a931d04cc7a60f08ea2181411f15d8859044cb9206e9fd903ec13200440d354f800e5de40a3028800e034940e0108112047950a0d6813a336867600f8ed6004800252980fa4dd8b6280ba806196873a4578e863a0874e0df40fb1b182362d180f904ec0a2003950a23f890606340fb107890e07b84760cd86ba03e8011034c042044811e9dd80a200393760108112047950a0348afe2d48b5a0048002529890e07b813a6dda7c6063413b0108cda19d8dae3b5832e028800e4dd8112047950a0d6901a4089f423f18f66961865a6b2881206840d3044811e01080d204ea542000814504ecbbe04e4147165804104ec0423198112047a2ea05180a2003950a4dd86c20108c660cb8b3e65c9d2a11a94a607b9bda951813a00481ce258865a33484d696483aa508413b028800e54293761b080d20518e020cb8b3e0109d2a11a94a6243813a03a81ee6f6a546319811204789a680ba52504ecfc269c813a004414703480a2003950a4dd86c20108c66044811e95080122d19e8274a846a52981ee6f6a546051832e0738962275865a0ee9a71073c0122d195a679e414701081128ba811d034c0423198112047a2ea1c28096028800e54293761b080423198112047832e2cf814611a94a624381ce2d6870201080a20038112047950a4dd86c21c2832e2cf814611a94a607b809624381ce2d69bda9519e7665c89a631981f603aa52618f8cd2307a032377a23629380d107dc1120478042028800e542937602586c21c2832e2cf814611a94a624381ce2d683ca69c41cf004866612541470259d2a2d68e361999d2d044c0a2003950a0518112506890e07e8b1e39fa35210b8b129528bf2323a211044c1f6028800e5428146073832e2d98111073c0a2003821a4dd950a051a5d6455902a073421b07d80a2003950a0518b72044c01204483c60da818d07dc0a2003950a051890e07e81f673b940e0d8a7360449022004914e7c7a51e0cb41f7051841e16541cf6b79efe063c66260d9535051c0a2003950a39f8042028800e5298146062c46e8828001051c18a0a18145062c0a200393762c9950a07da83a8958189051c0a2003950a4dd86c6455908a43d914633b832e28e8cda236a14219890ba0ac894a229884a213851e3258659028c1464f5818e02895f61a98b7200040a3028811e5bb8e7e028811e5bb81fa55883da0638afe05193d6086941a2dc81cd086c3da330a3521088bea2fca29e33f418f028811e05193d65bb95620108cdaa018d1685e8c06))) (q (q (ReplayFast.packedGroup 6 0x1187a63979f1e00480ee05185a2275a6c61fb40ef0109f1e006810a0008149026c042026801aa0f8a9e2a3813a22840e7006a83d014c09602886ce03f88dd006c01a04281369b1401b05f80e60a980522a9809e006810a26e405305f80e60a580460a9804e28a801201485e203b916a69889ce2769a5d03bc04601380521788a2a004916a7949e4e2749a65014ca2a00480ee056805269c415b27389da69b40ef28a80ee004414736c8a928e340e701380e604cc10a04640e7010821604b804201380e62dba3e604787ed039c012013a02e0289fda38180e504bcdb6183411f01180127f7a3e605140e701180e617f80ef7a080ee69d40e70398b0667940ef2749e7d02fc10a3458041017cdb68f9a38e0e087ed016ca929a8404f01681f61c1804e016a2d2010404f017805a024857a1c182ba0a881a2004804e047812d016c15a016857603b405b042815a016876e04c857a017804e06080aa133a38a02580be0049aaa383812e0a682ba1e440bf0568182133a38a02a857a0108b7202f8a29060c15a36d82c9056c05e013810a010875e1d887060ae8195017d16a042835605680461c1804e01782ba05fc196010405f0e98182240810a0178a21056c58e1bf413302689b904bc04604b80e617c9a6104bc50e6e885f2794404f04c80120138b46040404f0568132004810a04b89b6013412f8e38e4a8e48afe04b8b2e2c5817e2bc8aea0a2a51505fc6865ec415b39a812a04c8afe042815a32b80428b486f280b82a28898a7e194802602a83fa024888617e415b2bf815a29088a2010415b04c81522bf87b62288a4621781f1054c10a19d413785e804104cc0422bfa17d04bcafe8e481aa88d804f004804e2cb8689042ccda01040e76e599e26e88a2a09c40b72d6801102cc472040408b31a801101fc56a4ca4073522800e573405f61c8602022405379e89d67a0404704c805e01480724b580460aa82f501cc05e014813201c80b201f804502cc5661bf407304c805e01c861202c8d9e02d40b301780520c2804501cc05e04c80b201c820e0a885d101cc052017807204c40b3014813202c8046083805e04c82a23a680e5038d50200396e102cc05e285813101cca16011405f01480b2017807204280e20e2823a056813604b80461d88d9e054872a02d822e09285220694153014812e011899204c412f038805e04d807202c810a0e2823a040812e04c413701c80b2042805e038838a08e810204c815201c80b2042805e038838a08e810201485a612489d20b1831200440e304c87060388132054813601481320118592025413704c85221bf40e301c805e02c8132038854614a869226481dd038c07202c810a01780e208e810217b805218b8d9a4c381320bb876204bc2ba1e3410b04ca40e01c805e1c1828a1e34073014813201c8386042882604b410b04c80720e18052042812f01182921c1410b02c805e16d873214a80ba04c80720e1a40e0718052197930e04b85de374867e14090563e5820e08d829204289d212f412f367a3921c18dda145a21d02dc0928e4407304c807208d870501cc132040812e02c805e014865e4c3813201184be2748d9e02d81e61bf888a148873204280723e3a43a177412f0ae84ad017c05204c825a01781ae011405f01780b2014865e07a86b2275817e004405f04c805202c812e04d819e15fa38a02f805d068c57e38d419f0148132011819e09682920c0419f36d801206882360a48b6a195839611ea4028e481d2087867e176413702c8db604b805204c823a040819e06f80460ae81360048b6a8e48452080869619e8275080c23a0ad887d04dc132040805204d804507ac13236d857e05f82520cd41bf04c81af15f81a71be805d067c1320b1835504dc2ba0c140bf15f8e3619b8b72318888102cc05204c819e02c82da02f84160fa82ba146804504bc13215386fd02fc2da06781be02c84ba04b855a04d80be15787aa1f240bf1318ec2014863a3648db625380760b8876a02f8baa29681a60caa3923f8860638f8f8104dc19e02c885e04c412f0b6819e02c805204c812e1e6892604d412f06780b2090855e0b68db606f805218e84ba1318baa02f8a5a069a392181867e363950502fc05218e84c62ea82360578db601d813229990fe3f68fb23eb81ae0fa82ba0a2804611f812e15f892619e80be08084e62c58ab6004860607aa3927c789e50b6c19e02c825b0688131083c5928e241530ae8151067c5560b18a21054c132017a2d296982f104dc0460ae83e9014c2da36c819e8e3820e0548136096897e00483820288e06014425b096819e0b1831256942db21a819f2a4819e054425b1c18131083c1520b18b92288415336c81527f6898e260802207cc3a602441df07c85ee1cc415304d8db20548a92280a21a04ca4028e487c504dcaa6103876e23b88ea0b18312083413304c81360278aa63af8ba6077422328b801104dc13601741ab2b2868a2c297c6003958d05ce17a0044137) (ReplayFast.packedGroup 6 0x1488132746808a1fc80de748883e064816608480ce04de42a98d408b148a44a915808904cc5221f981329128211049c49e19082be033808e1c7408b0af92ce084407b91581a6064807a04988466eb407b069a46203c819221d81aa1e882be091854a14f813605f807a743808a72c407b211816207885d2166807a379878636aa5ae49c90620209fae08241ab064857206aa6e607841ab91881aa3a59d1106ac1922118e9617441a7037a462064887675185b20698de63a59d41037c5be0db8191022cde636aa5ae0378089069dbb674680de1fca46a6878246025854a14f9d4272e8daa96b808b20c808202240d703582829ec40d706480d6069807e74f40d70259d1a68782be14f80d672e41a723d85be20e81a62009425069c8f6238845696d41977599cc21509d21064c1920008195068ccda0518d1605ba21d067cc6603d82f200c8e862b58936250a4dd065c22a54e419353c800e5b4408b02280fa0f4418b08d91a5061c236089418308d8475040c2d2040417f0b3810103ec0fa0404177072810105ccb6e040416f2d88101056c2ba040414b0a78101051c46e040413b09b810104dc1c204040f303c888d04cc55200d40d7035861904bcdaa6fe412b0068855047c01a201411b26f8981004ca3200441132808011042ca06004410727b8011034c9fa00440932878011015ca0e004404b286801100fc9fe00440330068755000c002010402f382802d000c0023c6804a00691fa0bc88062158f3e034837a31985aaa0187da00c803e99180129b18b9a024403333680d29bd80023fe804a0418056086827e00c40d30008f1a3cf801a21588060bc8ed647e8cda0128106015800e0c780129b180d21cb8efe1f6809208697b25158f66475a561024c70e128809218740d30288106336831e0048c4a9b180023c68f3e00688562018ffa23d82f247e804a20e803a1068e3a0348e862d587da02484f213ea87a07340930288e063b58b2e024a85a04040d30418056003971e5158f5e08640933a18b621299e9e1438846794404b0418056000800e0068cda60d8ffa47e80a257580d24b49776789804a3a19f8e17181022a1a6f602441078508001039e0c60104057015804101cc0122dc8101015c0a20158ab2000800e3368072025a14239f8b0a1af8e0a3ad91c2450a51e88a81724204073336801a0158ab20008e7e3c698360bc8ffa8508dae2159e263598e8a37b80721f68f020e68012208831d01cc7f67d840570318ab2000800e1878cda60d80f6850977613e81fa00c81ce0c783629a2801100cc0023c68f3e8878dee0bc8ed6850983601280a2336837a319a4c616aa6f6309a80692c87da0408afe1448c361b2845d00bc24e0254003000804201c801a33691fa0bc8dae21580322e48c5680b88123bf803a03d802e1d586f61c3893637b8186309880a0fd88660fc80e60c789ae0d08055039c28e2de403302882f23b5801a47e8cda1f68032004a6c638180e69318d26345a2e239e8afe23d81062d88ada0409bbea1680ee07b9415041c01200381d60f6836a82493f651540e71f6803200480a230d82f23b5801a47e8cda00380ee03981029bd9412073860a9ba40e70048dae3b5801a47e800e08d84127b48b7aa1684fa187836a247a2921d5971a3bc870d00cc0a20bc8ed6336803e85e831e040803249f928e086403330d801a47e800e13e83da0da891e8a4a0fa00c9719000c04201c800e03981020009f1e831803e04180ee073928e51541070bc8c62441801a2e48efe00e80f600b844226a808503bc36600382f23b5a12a05e40e70628041031c01a47e407301c801a003804233691fa5d2a17a00f81024a3974d01cc04203181020008072006800e4b091fa03d974a23d9f8d031c00201c801a00392c20108cda47e82f203d974a9bd875621588f6028943e3d78c825c181925d340ab2d98011013c042006804e043a21a02a8dc28f79fde3168112126809a1ff831d026c01a00b409354e8f5e511404f01180aa37081128869fde8f7804e9b48eee0d183b6126801a215863219086d21c589aa024a05685aa22e0af8056154817686f8dfd024e6d23bb849a00686d226a8f1686640873c58c25013c0aa370a3de8108675011e842281813e80b8041006c04604b810a006804e046401b011801a021816e248408701180860068102013810a039812a0248a9e2a98a8e02689964c7409b2398c0e06e806682c8aee004809a1b585e217d8561026ccaa65b99722738645011c09a011801a0318f6a22440c7010809a006810aa0f8a9e2a3869e345814a93b8bfe22e409b013804604c405368687c20959af1011c01a011937e011a3e60109f1e011879e00480420068102013809a1be8051026c4ce041849a13480c63558046013810a46086f63db805f7c58f3d011c046010805e02a898604288ee8f58675017c04e026804236d834e126801a04288fa13980468e39ffa017a10e03d843a0ac405f047805d011c04e0268042)) (q (ReplayFast.packedGroup 6 0xb8eb500ec0b601f402b05b807d004c0120008221002c22a00240270f8891a10c400b0318009008c83a067401f20e8391005c04a00d83c601f4003000801600a804201c80b6041803e007a21e0218dea4418f421108181007c03208a8081000cb92304802a0108072009801602d803e185805a019801e008818644182f23d080a206093ea4a68f5206480021448846623402700a804202d8112042804e06380263048b920178091009c02a010807204a8cda00580b602a803e013910600981821a382060fb8509005c02a01080720448106042803e013801602586ea2f1808e45e4027027a42205aa65d005c04200a80aa041810a013881e208808a00580a60efa04201183ae0b58741005c03a041810a00f80b20f4801636e841a8668ec63c08086026401702280161dca7428668ece1d1802601640b30ec803e44140933af8205023c08e65d9902151981d011cb9e011408f08fa595011cb9296a88220d4402b010804e0238a920118db204a898a046802a02980162d580061bd8f3e37c818d023cdb2031812a262811a00a80a60058b56869815a0628e86118404f031804d000c00207f408b00087d1020c002493407f000955501ec0025574077000952901bc002500404b00094f500dc002523400f00086ee1b294f5000c0c60004007460a3d9000c00e002800600086aa010804a001803a0288c56000800e00d807601b814603da80623d807250b95ba312a6b101dc03601b8182001909901bc042869804900dc036012800600e806301087de204870e00c4037010804a33480528318042000800e00d832656e404b003800a010800601b82f20768ed61f680620668049018c042028800600e803233680020038052068806101bc00600086a9012c00200396de2cf8049018d42e84c95b9014c0b2820404b028831a30da8220cf4007010807e01e8076018804a014804200380820609412514806e0019456025881650f836a89a408320880960108076206807a0a191060f2815281687ae9d7407f01d815501ec07a000800e03196dd01ec052000800e56e804201d828601e80b6a01407b1a8804a045803501dc062000800e50b804a20880a20258e1203f8bc603686ea7cd406f02d80bd015d836064404b010805602c80620038049018c052000800e14795ba01087da1f582f1015c04202f816e00d8042000800e015a4c650b405701080be01c8056271a1a61f6405701080be05c800e00240530baa142000800e01496ca2e880ee010405300380e6012c00250b403700080e1002d6de0009551001c52200d800603a807e002804a14c9ce609792ce040404b002800601f80ea14892ce014400b01280560648006002807e04b9c0a018803673680ba123806e73d840a14880f24b38a126bc815e1008076746887a1d682e21f485061eb9d367ff904201690aa749894e3de4077002800601f812e70298de10285221e287ea1f4877674d405701b9cf6001807e148883a04c8875012c00a001807e04b852200d85321149c024b39aea100814d001c00a14880da001804a1ba807a0528056002404b01e800a0be9d2a01280570248d1a010404b001800a367807a148806e03c80362d180822cb813a05d8dda6ea82e5001c00a01e852200180da01b9cf66bc815e00d9cda002820614880f2015804a7499d2a298807616e8a5274c407701d806e73d815e102852203c906241a9fae7ed896606d8d921009d361ef9c09001c6ea002807a01b8206162852203c812e1e2800603780da02480d203e827a043407b148806e00d800a685808a0fa9a1a684864e1b9812e67e92ce673840253d406f00d800a148807a022823201b83ea68684da673406f01e85220028036022823201b9cda11484da6ba406f01b807a148800a00d808a08c853228480530148101022c73e01fc07e14a853272d407f00d9f0e736407b002806e0248522036800901bd1060104007637800661540370028d9e379a051002c06e002807a7c4821200d820601f854263480ca3ab9cc901fc00a0818522084806e01e9f1263b80ca75c808a137807d022c00a084806e01e9f1208198ee0329d7214880de2c68df201fcea275d407b14d85267334037002821201f852200d800a08480ce01b82c2065807a04da44901ec19220f80d500dc00a08485222c680c2833400b148803602292ce36d807a03c800a18382bd01ec52212a80de1fc87ba0498079022c06e00d813e4b68142023808a14892ce36da58296b860e1d4833212a816214d9b067439d42057864e2118895058dcde6ba9cd63b082e20578402211872642a82de7ed90ce9e386e2233403701b85221e2803604f808e960414373c853675e413f04f854a098413f73a853268a408b1148536078406f74b808a47c9cda14b9cb64b69d36023840a148816603c9cf64b38db69609af296b87521e2815e7029d1a21d82e201b840241090aa7ed8f7e06d832a2968ba204f814104cc78a10281920bf88421f89d21022c40a) (ReplayFast.packedGroup 3 0x1b80820518036026817a33181b202b8089003c04211a8c6600080060208056a018022005400700280023c68042015a1420a1801e00da806012894600e4003002808201d800e01080a2831801a03d82f200c812201b812a23d8ed639e817a0128cc600081460e7808a1d391823a18dee01f826a099828603a8011000c00a047801a028910602f82860008e06001a5b9003c042002800e01b8082047812a1bd84620bc80a201d80360da804a0ab807e3a180621d3817a94d8089003c03601d800a33680522cf812a04780821188e7a1bd80a20da804a0039efe0ab902201f91ce))))) (ReplayFast.packedGroup 2 0x22a0108002015800a012800e39e8006000801205ea4c68509106863806e00d8286009839a00a4013001a1a5003cd26001c0023c68f3e0018002003a1420058055003c00e0008e823a180128508181004c00a01a807a028800e))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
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
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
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
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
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
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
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
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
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
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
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
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  intro h16 h56 h64 h78 h87 h92 h96 h118 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31908 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 13 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z688,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z688,Z688⟩,⟨(R u92 Z1395 92),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z161,(zb 33 1 (by decide)),Z161,Z161⟩,⟨Z959,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z959,Z959⟩,⟨Z1575,(zp false [17,23] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨Z2476,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩⟩,⟨⟨Z323,(m.conC 0 (by decide)),Z323,Z323⟩,⟨Z1112,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1112,Z1112⟩,⟨Z1875,(zp false [3,9,24] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2628,(zp false [18,23,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z459,(R (zp true [31,47] [16] 0 0 (by decide)) u96 96),Z459,Z459⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u124 124),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2050,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z2050,Z2050⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z756,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z756,Z756⟩,⟨Z1468,(zp false [3,51] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z189,(zb 38 0 (by decide)),Z189,Z189⟩,⟨Z1002,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R u64 Z1634 64),(zp false [20,23] [40] 1 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z357,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z357,Z357⟩,⟨(R u118 Z1140 118),(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨bk109.1.1.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z500,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z500,Z500⟩,⟨Z1302,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1302,Z1302⟩,⟨(R u56 Z2066 56),(zp false [5,20,33] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R u127 (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 22 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z828 u96 96),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1504,(zp false [6,17] [40] 1 0 (by decide)),Z1504,Z1504⟩,⟨bk45.1.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 44 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1029 92),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1778,(zp false [24,33] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨Z2522,(zp false [17,18,24] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z385,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z385,Z385⟩,⟨Z1162,(zp true [21,28,47] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u118 Z1972 118),(zp false [3,29,30] [] 0 0 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u127 Z2827 127),(zp false [23,39,51] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1330 u28 28),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2100 u120 120),(zp false [5,29,39] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 26 4 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z908,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1531,(zp false [9,30] [40] 1 0 (by decide)),Z1531,Z1531⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z285,(zb 55 0 (by decide)),Z285,Z285⟩,⟨Z1076,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1076,Z1076⟩,⟨Z1840,(zp false [51,57] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨bk113.1.2.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z401,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z401,Z401⟩,⟨Z1209,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u124 124),Z1209,Z1209⟩,⟨Z2018,(zp false [5,6,29] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk49.2.2.2.1.1,(zp false [29,51,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1358,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1358,Z1358⟩,⟨Z2199,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2199,Z2199⟩,(zb 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 13 5 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z695 u16 16),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1412,(zp false [3,17] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z172,(zb 33 5 (by decide)),Z172,Z172⟩,⟨(R Z984 u87 87),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1583,(zp false [17,33] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨(R (R Z2484 u111 111) u128 128),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z331,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z331,Z331⟩,⟨Z1124,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1124,Z1124⟩,⟨Z1880,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1880,Z1880⟩,⟨Z2648,(zp false [18,29,51] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z472,(R (R (zp true [31,59] [16] 1 0 (by decide)) u96 96) u124 124),Z472,Z472⟩,⟨Z1254,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),Z1254,Z1254⟩,⟨Z2054,(zp false [5,17,23] [] 0 0 (by decide)),Z2054,Z2054⟩,bk107.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z772 u111 111),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1477,(zp false [5,9] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.2.1.1.1,(zp false [9,20,29] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z193,(zb 38 4 (by decide)),Z193,Z193⟩,⟨(R u92 Z1017 92),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,33] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z365,(R (R (zp true [13,31] [32] 0 0 (by decide)) u78 78) u96 96),Z365,Z365⟩,⟨Z1150,(R (zp true [21,22,25] [] 0 0 (by decide)) u87 87),Z1150,Z1150⟩,⟨bk109.1.2.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1307,Z1307⟩,⟨Z2077,(zp false [5,20,57] [] 0 0 (by decide)),Z2077,Z2077⟩,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1515 u125 125),(zp false [6,29] [40] 1 0 (by decide)),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,30,33] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z256,(zb 47 2 (by decide)),Z256,Z256⟩,⟨(R u92 Z1033 92),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1782,(zp false [24,57] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z389,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),Z389,Z389⟩,⟨Z1166,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1166,Z1166⟩,⟨(R u118 Z1981 118),(zp false [3,29,54] [] 0 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u56 Z2846 56),(zp false [24,29,39] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1337 92),(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,30,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 29 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z924,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z924,Z924⟩,⟨(R Z1541 u62 62),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 9 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1093,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1093,Z1093⟩,⟨Z1850,(zp false [3,5,20] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z405,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z405,Z405⟩,⟨(R u56 Z1214 56),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2026,(zp false [5,9,23] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R Z2942 u125 125),(zp false [39,51,54] [] 0 0 (by decide)),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z613,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z613,Z613⟩,⟨(R Z1382 u28 28),(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2204,(zp false [6,20,29] [] 0 0 (by decide)),Z2204,Z2204⟩,(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z746 u16 16),(zp true [11,19,41] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1453 92),(zp false [3,24] [40] 1 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,17,18] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z178,(zb 35 3 (by decide)),Z178,Z178⟩,⟨Z989,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z989,Z989⟩,⟨(R Z1594 u63 63),(zp false [17,57] [40] 1 0 (by decide)),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z348,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),Z348,Z348⟩,⟨(R u118 Z1130 118),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u87 87) u124 124),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1884,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1884,Z1884⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [20,23,33] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z481,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z481,Z481⟩,⟨Z1278,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨Z2058,(zp false [5,17,39] [] 0 0 (by decide)),Z2058,Z2058⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 20 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z776 u111 111),(R (R (zp true [11,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1490,(zp false [5,23] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1021,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96) u124 124),Z1021,Z1021⟩,⟨Z1742,(zp false [20,54] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1154,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1154,Z1154⟩,⟨Z1956,(zp false [3,20,39] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u126 (R u118 Z2769 118) 126),(zp false [23,29,30] [] 0 0 (by decide)),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1315,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1315,Z1315⟩,⟨Z2084,(zp false [5,23,33] [] 0 0 (by decide)),Z2084,Z2084⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1519,(zp false [6,54] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.1.2,(zp false [9,39,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z265,(zb 48 0 (by decide)),Z265,Z265⟩,⟨Z1042,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨bk43.1.1.2.2.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z393,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),Z393,Z393⟩,⟨Z1201,(zp true [21,35,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u118 Z1986 118),(zp false [3,33,51] [] 0 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u56 Z2850 56),(zp false [24,39,57] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1345 92),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2155,(zp false [5,39,51] [] 0 0 (by decide)),Z2155,Z2155⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z931,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨Z1550,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1550,Z1550⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨(R Z299 u78 78),(zb 57 4 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1097,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1097,Z1097⟩,⟨Z1860,(zp false [3,5,39] [] 0 0 (by decide)),Z1860,Z1860⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1218,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1218,Z1218⟩,⟨Z2038,(zp false [5,9,57] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,35,41] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1387 92),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zb 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 17 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z750,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z750,Z750⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),(zp false [3,39] [40] 0 0 (by decide)),(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z185,(zb 37 2 (by decide)),Z185,Z185⟩,⟨Z995,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u127 Z1617 127),(zp false [18,30] [40] 1 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z352 u87 87),(zp true [11,28] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u118 Z1134 118),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1888,(zp false [3,17,23] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [20,29,30] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z488,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z488,Z488⟩,⟨Z1286,(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),Z1286,Z1286⟩,⟨Z2062,(zp false [5,18,29] [] 0 0 (by decide)),Z2062,Z2062⟩,(R u126 (R u118 (zu 61 1 [53,45,29] (by decide)) 118) 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 21 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z821,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z821,Z821⟩,⟨Z1497,(zp false [5,39] [40] 1 0 (by decide)),Z1497,Z1497⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 42 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1025,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1768,(zp false [23,39] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z381,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z381,Z381⟩,⟨Z1158,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1158,Z1158⟩,⟨(R Z1966 u54 54),(zp false [3,23,39] [] 0 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u126 (R u118 Z2780 118) 126),(zp false [23,29,54] [] 0 0 (by decide)),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1325,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1325,Z1325⟩,⟨Z2093,(zp false [5,23,57] [] 0 0 (by decide)),Z2093,Z2093⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 25 4 (by decide)),Z88,Z88⟩,⟨Z904,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨Z1524,(zp false [9,18] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z270,(zb 51 1 (by decide)),Z270,Z270⟩,⟨Z1063,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1063,Z1063⟩,⟨bk107.1.1.2.2.2.2,(zp false [30,54] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [17,23,29] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z397,(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),Z397,Z397⟩,⟨(R u56 Z1205 56),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1996,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [29,33,51] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u92 Z597 92),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1349 92),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2177,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 31 4 (by decide)),Z152,Z152⟩,⟨Z936,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z936,Z936⟩,⟨(R (R Z1566 u78 78) u96 96),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z309,(zb 59 2 (by decide)),Z309,Z309⟩,⟨Z1103,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1103,Z1103⟩,⟨Z1866,(zp false [3,6,29] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1222,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u87 87) u124 124),Z1222,Z1222⟩,⟨(R Z2046 u111 111),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u126 (zu 57 1 [56,61,25] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u92 Z1391 92),(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 13 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z692 u16 16),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1397,(zp false [3,6] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z162,(zb 33 2 (by decide)),Z162,Z162⟩,⟨Z960,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z960,Z960⟩,⟨Z1577,(zp false [17,24] [40] 1 0 (by decide)),Z1577,Z1577⟩,⟨Z2479,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩⟩,⟨⟨Z326,(m.conC 1 (by decide)),Z326,Z326⟩,⟨(R Z1119 u54 54),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1876,(zp false [3,9,29] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2645 56),(zp false [18,24,57] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z460,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z460,Z460⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2051,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2051,Z2051⟩,(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 18 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z758,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z758,Z758⟩,⟨Z1471,(zp false [3,54] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,18,24] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z190,(zb 38 1 (by decide)),Z190,Z190⟩,⟨Z1005,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R u64 Z1640 64),(zp false [20,24] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z359,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z359,Z359⟩,⟨(R u118 Z1141 118),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨bk109.1.1.2.1.2,(zp false [3,18,23] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [20,30,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨Z501,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z501,Z501⟩,⟨Z1304,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1304,Z1304⟩,⟨(R u56 Z2068 56),(zp false [5,20,39] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R u127 (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 22 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R (R Z829 u78 78) u96 96),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1506,(zp false [6,18] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,29,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u92 Z1030 92),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1779,(zp false [24,39] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z386,(zp true [19,47] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1163,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1163,Z1163⟩,⟨(R u118 Z1975 118),(zp false [3,29,33] [] 0 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u127 Z2830 127),(zp false [23,39,57] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,19,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1334 92),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2101 u120 120),(zp false [5,29,51] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z920,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z920,Z920⟩,⟨Z1533,(zp false [9,51] [40] 1 0 (by decide)),Z1533,Z1533⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z286,(zb 55 1 (by decide)),Z286,Z286⟩,⟨(R Z1089 u87 87),(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1841,(zp false [54,57] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨Z2575,(zp false [17,24,30] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z402,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z402,Z402⟩,⟨(R u56 Z1210 56),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2020,(zp false [5,6,39] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.2,(zp false [29,51,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1360,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1360,Z1360⟩,⟨Z2201,(zp false [6,17,29] [] 0 0 (by decide)),Z2201,Z2201⟩,(zb 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 14 0 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z696,(zp true [11,14,37] [] 0 0 (by decide)),Z696,Z696⟩,⟨(R u92 Z1441 92),(zp false [3,18] [40] 1 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk107.1.2.2.1.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z173,(zb 35 0 (by decide)),Z173,Z173⟩,⟨(R Z985 u87 87),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1584,(zp false [17,39] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨(R (R Z2485 u111 111) u128 128),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z333,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z333,Z333⟩,⟨(R u118 Z1125 118),(R (zp true [19,22,25] [] 0 0 (by decide)) u87 87),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1881,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1881,Z1881⟩,⟨Z2652,(zp false [18,29,54] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z475,(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),Z475,Z475⟩,⟨Z1255,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),Z1255,Z1255⟩,⟨(R u56 Z2055 56),(zp false [5,17,24] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z773 u111 111),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1487,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1487,Z1487⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,20,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z194,(zb 38 5 (by decide)),Z194,Z194⟩,⟨Z1018,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1018,Z1018⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,39] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z366,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),Z366,Z366⟩,⟨Z1151,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1151,Z1151⟩,⟨Z1939,(zp false [3,20,23] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,51,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1312,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1312,Z1312⟩,⟨Z2079,(zp false [5,23,24] [] 0 0 (by decide)),Z2079,Z2079⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 23 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1516 u125 125),(zp false [6,30] [40] 1 0 (by decide)),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u45 Z2312 45),(zp false [9,30,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z261,(zb 47 3 (by decide)),Z261,Z261⟩,⟨Z1034,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1034,Z1034⟩,⟨Z1784,(zp false [29,30] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z390,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z390,Z390⟩,⟨Z1167,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1167,Z1167⟩,⟨Z1982,(zp false [3,29,57] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R u56 Z2847 56),(zp false [24,29,57] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1341,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1341,Z1341⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,33,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 29 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z926,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨(R Z1543 u62 62),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z296,(zb 57 0 (by decide)),Z296,Z296⟩,⟨(R Z1094 u87 87),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1853,(zp false [3,5,23] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.1.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z406,(zp true [28,41] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1215,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u124 124),Z1215,Z1215⟩,⟨Z2028,(zp false [5,9,24] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2946,(zp false [39,51,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z618,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z618,Z618⟩,⟨(R Z1383 u28 28),(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2205,(zp false [6,23,29] [] 0 0 (by decide)),Z2205,Z2205⟩,(zb 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z747 u16 16),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u92 Z1460 92) u96 96),(zp false [3,29] [40] 1 0 (by decide)),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [9,17,20] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z179,(zb 35 5 (by decide)),Z179,Z179⟩,⟨Z990,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1610,(zp false [18,20] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u118 Z1131 118),(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1885,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [20,23,39] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z483,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z483,Z483⟩,⟨Z1279,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),Z1279,Z1279⟩,⟨(R u56 Z2059 56),(zp false [5,17,51] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z808,(zp true [11,35,41] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1493,(zp false [5,24] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,23,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 41 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1022,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z1754,(zp false [20,57] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1155,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Z1155,Z1155⟩,⟨Z1961,(zp false [3,20,51] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨(R u118 Z2770 118),(zp false [23,29,33] [] 0 0 (by decide)),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1316,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1316,Z1316⟩,⟨Z2086,(zp false [5,23,39] [] 0 0 (by decide)),Z2086,Z2086⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1520,(zp false [6,57] [40] 1 0 (by decide)),Z1520,Z1520⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z267,(zb 48 2 (by decide)),Z267,Z267⟩,⟨Z1044,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1044,Z1044⟩,⟨bk107.1.1.2.1.2.2,(zp false [29,54] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z394,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z394,Z394⟩,⟨Z1202,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1202,Z1202⟩,⟨(R u118 Z1988 118),(zp false [3,39,51] [] 0 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [29,30,39] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u87 87) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1346 92),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2174,(zp false [6,9,23] [] 0 0 (by decide)),Z2174,Z2174⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 31 0 (by decide)),Z139,Z139⟩,⟨Z932,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),Z932,Z932⟩,⟨(R u126 Z1552 126),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩⟩,⟨⟨Z300,(m.conC 2 (by decide)),Z300,Z300⟩,⟨Z1098,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1098,Z1098⟩,⟨Z1862,(zp false [3,5,51] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z429,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z429,Z429⟩,⟨(R u56 Z1219 56),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2041,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2041,Z2041⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1388 92),(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.1.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z752,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z752,Z752⟩,⟨(R (R (R u92 Z1465 92) u96 96) u124 124),(zp false [3,39] [40] 1 0 (by decide)),(R (R (R u92 Z1465 92) u96 96) u124 124),(R (R (R u92 Z1465 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,17,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z186,(zb 37 3 (by decide)),Z186,Z186⟩,⟨Z996,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z996,Z996⟩,⟨(R (R Z1619 u87 87) u96 96),(zp false [18,33] [40] 1 0 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z353,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z353,Z353⟩,⟨(R u118 Z1136 118),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1889,(zp false [3,17,29] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [20,29,33] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z489,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z489,Z489⟩,⟨Z1287,(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),Z1287,Z1287⟩,⟨(R u56 Z2063 56),(zp false [5,20,23] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 21 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R (R Z824 u78 78) u96 96),(zp true [11,41,47] [] 0 0 (by decide)),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1498,(zp false [5,57] [40] 1 0 (by decide)),Z1498,Z1498⟩,⟨bk45.1.2.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 42 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u92 Z1026 92),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1769,(zp false [23,51] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z382,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),Z382,Z382⟩,⟨Z1159,(zp true [21,26,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R Z1967 u54 54),(zp false [3,23,51] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R (R u118 Z2783 118) u120 120),(zp false [23,30,39] [] 0 0 (by decide)),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1326,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1326,Z1326⟩,⟨(R Z2096 u120 120),(zp false [5,24,51] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 26 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z905,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z905,Z905⟩,⟨Z1525,(zp false [9,20] [40] 1 0 (by decide)),Z1525,Z1525⟩,⟨Z2329,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩⟩,⟨⟨Z272,(zb 51 4 (by decide)),Z272,Z272⟩,⟨Z1064,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1064,Z1064⟩,⟨bk107.1.1.2.2.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [17,23,39] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z398,(zp true [25,47] [32] 0 1 (by decide)),Z398,Z398⟩,⟨Z1206,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1206,Z1206⟩,⟨Z2006,(zp false [5,6,17] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 (R Z2863 u54 54) 56),(zp false [29,39,51] [] 0 0 (by decide)),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1350,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1350,Z1350⟩,⟨Z2178,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 31 5 (by decide)),Z158,Z158⟩,⟨Z941,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87) u96 96),Z941,Z941⟩,⟨Z1572,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1572,Z1572⟩,⟨Z2435,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩⟩,⟨⟨Z310,(m.conC 8 (by decide)),Z310,Z310⟩,⟨Z1106,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1106,Z1106⟩,⟨Z1870,(zp false [3,6,39] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1239,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u124 124),Z1239,Z1239⟩,⟨(R Z2047 u111 111),(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1392 92),(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,39,54] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 13 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z693 u16 16),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1398,(zp false [3,9] [40] 1 0 (by decide)),Z1398,Z1398⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z164,(zb 33 3 (by decide)),Z164,Z164⟩,⟨Z962,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87) u124 124),Z962,Z962⟩,⟨Z1578,(zp false [17,29] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨(R (R Z2482 u111 111) u128 128),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z328,(m.conC 7 (by decide)),Z328,Z328⟩,⟨(R Z1121 u54 54),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1877,(zp false [3,9,39] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2646 56),(zp false [18,29,30] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z463,(R (zp true [31,47] [32] 0 0 (by decide)) u96 96),Z463,Z463⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u56 Z2052 56),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,bk43.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 18 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z764,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z764,Z764⟩,⟨Z1474,(zp false [3,57] [40] 1 0 (by decide)),Z1474,Z1474⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z191,(zb 38 2 (by decide)),Z191,Z191⟩,⟨Z1008,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1008,Z1008⟩,⟨(R (R Z1646 u16 16) u28 28),(zp false [20,29] [40] 1 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z360,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z360,Z360⟩,⟨Z1142,(zp true [19,35,41] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [20,33,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨Z505,(zp true [7,11,41] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1305,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1305,Z1305⟩,⟨(R u56 Z2069 56),(zp false [5,20,51] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125) 127)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 22 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1509,(zp false [6,20] [40] 1 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z244,(zb 47 0 (by decide)),Z244,Z244⟩,⟨Z1031,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1780,(zp false [24,51] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z387,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),Z387,Z387⟩,⟨Z1164,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1164,Z1164⟩,⟨Z1976,(zp false [3,29,39] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [23,51,54] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z559,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z559,Z559⟩,⟨(R u92 Z1335 92),(zp true [28,35,41] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,29,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 28 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z921,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z921,Z921⟩,⟨Z1536,(zp false [9,54] [40] 1 0 (by decide)),Z1536,Z1536⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z289,(zb 55 2 (by decide)),Z289,Z289⟩,⟨(R Z1090 u87 87),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1847,(zp false [3,5,6] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z403,(zp true [26,47] [32] 0 1 (by decide)),Z403,Z403⟩,⟨(R u56 Z1211 56),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2021,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2021,Z2021⟩,⟨bk113.2.2.2.1.2.1,(zp false [33,39,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z608 92),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1371,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),Z1371,Z1371⟩,⟨Z2202,(zp false [6,18,29] [] 0 0 (by decide)),Z2202,Z2202⟩,(zb 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 14 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z697 u16 16),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1442 92),(zp false [3,20] [40] 1 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z176,(zb 35 1 (by decide)),Z176,Z176⟩,⟨Z986,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1586,(zp false [17,51] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z335,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z335,Z335⟩,⟨Z1127,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1127,Z1127⟩,⟨Z1882,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1882,Z1882⟩,⟨Z2664,(zp false [20,23,24] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z478,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z478,Z478⟩,⟨Z1275,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),Z1275,Z1275⟩,⟨Z2056,(zp false [5,17,29] [] 0 0 (by decide)),Z2056,Z2056⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨⟨Z35,(zb 20 0 (by decide)),Z35,Z35⟩,⟨(R Z774 u111 111),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1488,(zp false [5,17] [40] 1 0 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1019,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1019,Z1019⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,51] [40] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z369,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z369,Z369⟩,⟨Z1152,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1152,Z1152⟩,⟨Z1943,(zp false [3,20,29] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1313,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1313,Z1313⟩,⟨Z2080,(zp false [5,23,29] [] 0 0 (by decide)),Z2080,Z2080⟩,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1517 u125 125),(zp false [6,51] [40] 0 0 (by decide)),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z262,(m.conC 10 (by decide)),Z262,Z262⟩,⟨(R u92 Z1035 92),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨bk43.1.1.2.1.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z391,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),Z391,Z391⟩,⟨Z1172,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1172,Z1172⟩,⟨(R u118 Z1983 118),(zp false [3,30,39] [] 0 0 (by decide)),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [24,30,57] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1342,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1342,Z1342⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,33,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 29 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z927,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z927,Z927⟩,⟨(R Z1544 u62 62),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩⟩,⟨⟨(R Z297 u78 78),(zb 57 2 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1095,(zp true [14,28,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1856,(zp false [3,5,29] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [28,47] [32] 0 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R u56 Z1216 56),(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2032,(zp false [5,9,29] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,35,37] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(zp true [35,37,38] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2206,(zp false [6,23,39] [] 0 0 (by decide)),Z2206,Z2206⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z748 u16 16),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),(zp false [3,30] [40] 1 0 (by decide)),(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,⟨Z2242,(zp false [9,17,23] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z183,(zb 37 0 (by decide)),Z183,Z183⟩,⟨Z992,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z992,Z992⟩,⟨(R u127 Z1611 127),(zp false [18,24] [40] 1 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1132,(zp true [19,25,41] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1886,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1886,Z1886⟩,⟨(R Z2677 u120 120),(zp false [20,23,51] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z484,(zp true [41,47] [32] 0 1 (by decide)),Z484,Z484⟩,⟨Z1281,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1281,Z1281⟩,⟨Z2060,(zp false [5,17,54] [] 0 0 (by decide)),Z2060,Z2060⟩,(R u126 (R u118 (zu 61 1 [57,53,45] (by decide)) 118) 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z810,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z810,Z810⟩,⟨Z1494,(zp false [5,29] [40] 1 0 (by decide)),Z1494,Z1494⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,23,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 41 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u92 Z1023 92),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1755,(zp false [23,29] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1156,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨(R Z1964 u54 54),(zp false [3,23,29] [] 0 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u126 (R u118 Z2777 118) 126),(zp false [23,29,39] [] 0 0 (by decide)),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1317,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1317,Z1317⟩,⟨Z2088,(zp false [5,23,51] [] 0 0 (by decide)),Z2088,Z2088⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 24 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z883,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z883,Z883⟩,⟨Z1521,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1521,Z1521⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z268,(zb 48 4 (by decide)),Z268,Z268⟩,⟨Z1056,(zp true [14,21,47] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨bk107.1.1.2.2.1.2,(zp false [29,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z395,(R (R (zp true [22,59] [16] 1 0 (by decide)) u87 87) u124 124),Z395,Z395⟩,⟨Z1203,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1203,Z1203⟩,⟨(R u118 Z1989 118),(zp false [3,39,54] [] 0 0 (by decide)),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [29,30,54] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z592,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Z592,Z592⟩,⟨(R u92 Z1347 92),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2175,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 31 1 (by decide)),Z141,Z141⟩,⟨Z933,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z933,Z933⟩,⟨(R u126 Z1554 126),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z304,(zb 59 0 (by decide)),Z304,Z304⟩,⟨Z1100,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1100,Z1100⟩,⟨Z1863,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u56 Z1220 56),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2043 u111 111),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,37,38] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1389 92),(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z753,(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),Z753,Z753⟩,⟨Z1466,(zp false [3,39] [46] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z187,(zb 37 4 (by decide)),Z187,Z187⟩,⟨Z999,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z999,Z999⟩,⟨Z1627,(zp false [18,39] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z354,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z354,Z354⟩,⟨(R u118 Z1137 118),(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨bk45.1.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2681,(zp false [20,29,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z495,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z495,Z495⟩,⟨Z1293,(R (zp true [25,47,59] [] 0 0 (by decide)) u124 124),Z1293,Z1293⟩,⟨Z2064,(zp false [5,20,24] [] 0 0 (by decide)),Z2064,Z2064⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 21 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R (R Z826 u78 78) u96 96),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1500,(zp false [6,9] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨bk45.2.1.1.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1027,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨Z1771,(zp false [24,29] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z383,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z383,Z383⟩,⟨Z1160,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨(R Z1969 u54 54),(zp false [3,24,29] [] 0 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2787,(zp false [23,33,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1327,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1327,Z1327⟩,⟨(R Z2098 u120 120),(zp false [5,29,30] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z906,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1527,(zp false [9,24] [40] 1 0 (by decide)),Z1527,Z1527⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z273,(zb 51 5 (by decide)),Z273,Z273⟩,⟨Z1065,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1065,Z1065⟩,⟨Z1833,(zp false [39,51] [40] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z399,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),Z399,Z399⟩,⟨Z1207,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u96 96),Z1207,Z1207⟩,⟨Z2015,(zp false [5,6,20] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z2893,(zp false [29,39,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z602,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z602,Z602⟩,⟨Z1352,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1352,Z1352⟩,⟨Z2179,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2179,Z2179⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨Z159,(m.conC 11 (by decide)),Z159,Z159⟩,⟨Z957,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z957,Z957⟩,⟨Z1573,(zp false [17,18] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨(R u64 Z2452 64),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z320,(zb 59 3 (by decide)),Z320,Z320⟩,⟨Z1107,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1107,Z1107⟩,⟨Z1873,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u87 87) u124 124),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R Z2048 u111 111),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u126 (zu 57 1 [61,49,25] (by decide)) 126)⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1393 92),(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2225 43),(zp false [6,51,54] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zb 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 13 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z694 u16 16),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1403,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z1403,Z1403⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z165,(zb 33 4 (by decide)),Z165,Z165⟩,⟨(R Z983 u87 87),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1580,(zp false [17,30] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨(R Z2483 u111 111),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z330,(m.conC 6 (by decide)),Z330,Z330⟩,⟨Z1122,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1122,Z1122⟩,⟨Z1879,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1879,Z1879⟩,⟨(R u56 Z2647 56),(zp false [18,29,39] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z471,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z471,Z471⟩,⟨(R (R Z1253 u96 96) u120 120),(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2053,(zp false [5,17,20] [] 0 0 (by decide)),Z2053,Z2053⟩,(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z767,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z767,Z767⟩,⟨Z1475,(zp false [5,6] [40] 1 0 (by decide)),Z1475,Z1475⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z192,(zb 38 3 (by decide)),Z192,Z192⟩,⟨Z1016,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1016,Z1016⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [20,30] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z363,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z363,Z363⟩,⟨Z1149,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [20,33,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1306,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1306,Z1306⟩,⟨Z2076,(zp false [5,20,54] [] 0 0 (by decide)),Z2076,Z2076⟩,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1514 u125 125),(zp false [6,24] [40] 1 0 (by decide)),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨bk45.1.2.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z247,(zb 47 1 (by decide)),Z247,Z247⟩,⟨(R u92 Z1032 92),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1781,(zp false [24,54] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.1.2.1,(zp false [17,18,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z388,(zp true [21,47] [32] 0 1 (by decide)),Z388,Z388⟩,⟨Z1165,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1165,Z1165⟩,⟨(R u118 Z1979 118),(zp false [3,29,51] [] 0 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [23,51,57] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z565,(zp true [7,21,47] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u92 Z1336 92),(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,29,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 29 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z923,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z923,Z923⟩,⟨Z1540,(zp false [9,57] [40] 1 0 (by decide)),Z1540,Z1540⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 55 3 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1091 u87 87),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1849,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1849,Z1849⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z404,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z404,Z404⟩,⟨Z1213,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u87 87) u124 124),Z1213,Z1213⟩,⟨Z2025,(zp false [5,9,17] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨bk113.2.2.2.2.1.2,(zp false [33,51,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1381 u28 28),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2203,(zp false [6,20,23] [] 0 0 (by decide)),Z2203,Z2203⟩,(zb 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 14 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z724,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z724,Z724⟩,⟨(R u92 Z1447 92),(zp false [3,23] [40] 1 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z177,(zb 35 2 (by decide)),Z177,Z177⟩,⟨(R Z988 u87 87),(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1589,(zp false [17,54] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u118 Z1128 118),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1883,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1883,Z1883⟩,⟨Z2670,(zp false [20,23,29] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z480,(R (zp true [37,59] [16] 1 0 (by decide)) u124 124),Z480,Z480⟩,⟨Z1276,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),Z1276,Z1276⟩,⟨(R u56 Z2057 56),(zp false [5,17,33] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z775 u111 111),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1489,(zp false [5,20] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.2.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u92 Z1020 92),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1731,(zp false [20,51] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z372,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z372,Z372⟩,⟨Z1153,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1153,Z1153⟩,⟨Z1950,(zp false [3,20,33] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u126 (R u118 Z2768 118) 126),(zp false [23,24,57] [] 0 0 (by decide)),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1314,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1314,Z1314⟩,⟨Z2082,(zp false [5,23,30] [] 0 0 (by decide)),Z2082,Z2082⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1518 u125 125),(zp false [6,51] [40] 1 0 (by decide)),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨bk109.1.2.2.2.1,(zp false [9,33,51] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z263,(zb 47 5 (by decide)),Z263,Z263⟩,⟨Z1038,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1038,Z1038⟩,⟨bk43.1.1.2.2.1.2,(zp false [29,39] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [17,20,39] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨Z392,(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),Z392,Z392⟩,⟨Z1173,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1173,Z1173⟩,⟨(R u118 Z1985 118),(zp false [3,33,39] [] 0 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [24,39,51] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1344 92),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,33,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 30 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z930,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨(R Z1545 u62 62),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 57 3 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1096,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1096,Z1096⟩,⟨Z1858,(zp false [3,5,33] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨(R u56 Z1217 56),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2034,(zp false [5,9,51] [] 0 0 (by decide)),Z2034,Z2034⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,35,38] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1386,(zp true [35,37,41] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,23,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 17 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z749 u16 16),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(zp false [3,33] [40] 1 0 (by decide)),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z184,(zb 37 1 (by decide)),Z184,Z184⟩,⟨Z993,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨(R u127 Z1614 127),(zp false [18,29] [40] 1 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1133,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1133,Z1133⟩,⟨Z1887,(zp false [3,17,18] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2678 u124 124),(zp false [20,23,57] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z485,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z485,Z485⟩,⟨Z1284,(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),Z1284,Z1284⟩,⟨(R u56 Z2061 56),(zp false [5,17,57] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u126 (R u118 (zu 61 1 [57,53,29] (by decide)) 118) 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 21 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z812,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z812,Z812⟩,⟨Z1495,(zp false [5,33] [40] 1 0 (by decide)),Z1495,Z1495⟩,⟨(R Z2294 u124 124),(zp false [9,23,51] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 41 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u92 Z1024 92),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1756,(zp false [23,33] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z380,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z380,Z380⟩,⟨Z1157,(zp true [21,26,28] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1965,(zp false [3,23,33] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u126 (R u118 Z2778 118) 126),(zp false [23,29,51] [] 0 0 (by decide)),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1324,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1324,Z1324⟩,⟨Z2090,(zp false [5,23,54] [] 0 0 (by decide)),Z2090,Z2090⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 25 1 (by decide)),Z87,Z87⟩,⟨Z894,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1522,(zp false [9,17] [40] 1 0 (by decide)),Z1522,Z1522⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z269,(zb 48 5 (by decide)),Z269,Z269⟩,⟨Z1057,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1057,Z1057⟩,⟨bk107.1.1.2.2.1.1,(zp false [30,51] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [17,23,24] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z396,(R (R (zp true [22,59] [32] 0 1 (by decide)) u87 87) u124 124),Z396,Z396⟩,⟨Z1204,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1204,Z1204⟩,⟨Z1991,(zp false [3,39,57] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨(R u56 Z2859 56),(zp false [29,33,39] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u92 Z594 92),(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1348 92),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2176,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 31 2 (by decide)),Z151,Z151⟩,⟨Z934,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z934,Z934⟩,⟨(R u126 Z1563 126),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z308,(zb 59 1 (by decide)),Z308,Z308⟩,⟨Z1101,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1101,Z1101⟩,⟨Z1864,(zp false [3,6,23] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1221 56),(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2044 u111 111),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u92 Z1390 92),(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z755,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z755,Z755⟩,⟨Z1467,(zp false [3,51] [40] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z188,(zb 37 5 (by decide)),Z188,Z188⟩,⟨Z1001,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R u64 Z1629 64),(zp false [18,51] [40] 1 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2505 49),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z356,(zp true [11,47] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u118 Z1139 118),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨bk45.1.1.2.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z499,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z499,Z499⟩,⟨Z1301,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1301,Z1301⟩,⟨(R u56 Z2065 56),(zp false [5,20,29] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 21 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R (R Z827 u78 78) u96 96),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1503,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1503,Z1503⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 44 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1028,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z1772,(zp false [24,30] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(zp false [17,18,23] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z384,(R (zp true [19,22] [32] 0 0 (by decide)) u87 87),Z384,Z384⟩,⟨Z1161,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1161,Z1161⟩,⟨Z1970,(zp false [3,24,39] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R u56 Z2797 56),(zp false [23,33,51] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1329 u28 28),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2099 u120 120),(zp false [5,29,33] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z907,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨Z1530,(zp false [9,29] [40] 1 0 (by decide)),Z1530,Z1530⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z277,(m.conC 3 (by decide)),Z277,Z277⟩,⟨Z1067,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1067,Z1067⟩,⟨Z1837,(zp false [39,51] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z400,(zp true [26,28] [32] 0 1 (by decide)),Z400,Z400⟩,⟨(R u56 Z1208 56),(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2017,(zp false [5,6,23] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk49.2.2.2.1.2.2,(zp false [29,39,57] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u92 Z603 92),(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1353,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u124 124),Z1353,Z1353⟩,⟨Z2197,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 33 0 (by decide)),Z160,Z160⟩,⟨Z958,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z958,Z958⟩,⟨Z1574,(zp false [17,20] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨(R Z2457 u16 16),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z321,(zb 59 5 (by decide)),Z321,Z321⟩,⟨Z1109,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1109,Z1109⟩,⟨Z1874,(zp false [3,9,17] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2626,(zp false [18,23,30] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z455,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z455,Z455⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (zp true [22,41,59] [] 0 0 (by decide)) u87 87) u124 124),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2049,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2049,Z2049⟩,(R u126 (zu 57 1 [61,41,25] (by decide)) 126)⟩,⟨⟨Z679,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z679,Z679⟩,⟨(R u92 Z1394 92),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zb 13 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
