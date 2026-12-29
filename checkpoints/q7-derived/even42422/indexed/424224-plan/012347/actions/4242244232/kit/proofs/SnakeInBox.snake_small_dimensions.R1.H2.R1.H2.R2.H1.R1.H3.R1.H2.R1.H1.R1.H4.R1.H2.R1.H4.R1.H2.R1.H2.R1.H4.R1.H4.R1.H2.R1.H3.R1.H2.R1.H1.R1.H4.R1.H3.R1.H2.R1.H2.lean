import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s31021 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208167) (lf 3589) (lf 3589)) (node (lf 10069198377856014) (lf 6555858496933912) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8740697631) (lf 8953900354302028) (lf 8740697631) (lf 8740697631)) (node (lf 114335) (lf 11425701448712) (lf 114335) (lf 114335))) (node (node (lf 4758336132710927364) (lf 212315) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 6587435529) (lf 17480549957660) (lf 6587435529) (lf 6587435529)) (node (lf 8036632260609156) (lf 15347297571854) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31332864681) (lf 8596687921632268) (lf 31332864681) (lf 31332864681))) (node (node (lf 9501844199707654) (lf 22591356968) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 62743211) (lf 6768203829113896) (lf 62743211) (lf 62743211)) (node (lf 6020121941324106766) (lf 15352403632164) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33484557013) (lf 41973816) (lf 33484557013) (lf 33484557013))) (node (node (lf 11416121877) (lf 11564209944592) (lf 11416121877) (lf 11416121877)) (node (lf 46745748) (lf 8738942876680246) (lf 46745748) (lf 46745748)) (node (lf 126681) (lf 14527773581362) (lf 126681) (lf 126681)) (node (lf 62049) (lf 6274935689863210) (lf 62049) (lf 62049)))) (node (node (node (lf 99975) (lf 205107) (lf 99975) (lf 99975)) (node (lf 25812086928) (lf 7190826466705432) (lf 25812086928) (lf 25812086928)) (node (lf 34276212407) (lf 15346490689544) (lf 34276212407) (lf 34276212407)) (node (lf 124647) (lf 15961199505416) (lf 124647) (lf 124647))) (node (node (lf 5921439234722948) (lf 209257) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31319216805) (lf 6555859302240286) (lf 31319216805) (lf 31319216805)) (node (lf 14112033289) (lf 14522665423892) (lf 14112033289) (lf 14112033289)) (node (lf 120525) (lf 14312462645260) (lf 120525) (lf 120525))) (node (node (lf 74257) (lf 17480964701228) (lf 74257) (lf 74257)) (node (lf 62750351) (lf 14041347037224) (lf 62750351) (lf 62750351)) (node (lf 10892382737) (lf 14526159816742) (lf 10892382737) (lf 10892382737)) (node (lf 66973415) (lf 11429460593700) (lf 66973415) (lf 66973415))) (node (node (lf 14429703) (lf 6415394811697168) (lf 14429703) (lf 14429703)) (node (lf 25683650215) (lf 7261749530628154) (lf 25683650215) (lf 25683650215)) (node (lf 25473609) (lf 32804497464) (lf 25473609) (lf 25473609)) (node (lf 206089) (lf 15965762910250) (lf 206089) (lf 206089)))) (node (node (node (lf 18098693) (lf 197951) (lf 18098693) (lf 18098693)) (node (lf 44386949) (lf 11840967949340) (lf 44386949) (lf 44386949)) (node (lf 8740698681) (lf 15971274248200) (lf 8740698681) (lf 8740698681)) (node (lf 64344805) (lf 11291505739788) (lf 64344805) (lf 64344805))) (node (node (lf 44906123) (lf 210303) (lf 44906123) (lf 44906123)) (node (lf 45438603) (lf 8949358694788126) (lf 45438603) (lf 45438603)) (node (lf 8177095005538440) (lf 16795911120916) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62770895) (lf 14312731080718) (lf 62770895) (lf 62770895))) (node (node (lf 28089589389) (lf 13770118172736) (lf 28089589389) (lf 28089589389)) (node (lf 17064465) (lf 8949635451745324) (lf 17064465) (lf 17064465)) (node (lf 28105347729) (lf 29975148586) (lf 28105347729) (lf 28105347729)) (node (lf 33484296408) (lf 12254094320676) (lf 33484296408) (lf 33484296408))) (node (node (lf 9857679021582344) (lf 7472300371771408) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 10981929802813464) (lf 7472856570040384) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 6237280849675981850) (lf 15972899016766) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 220435) (lf 23906512946) (lf 220435) (lf 220435)))) (node (node (node (lf 10231303) (lf 216393) (lf 10231303) (lf 10231303)) (node (lf 48057991) (lf 13217241782300) (lf 48057991) (lf 48057991)) (node (lf 50684064) (lf 28356671500) (lf 50684064) (lf 50684064)) (node (lf 61197991) (lf 6696319497816076) (lf 61197991) (lf 61197991))) (node (node (lf 4830535840238408708) (lf 17480959458328) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8199096845) (lf 8951007962242078) (lf 8199096845) (lf 8199096845)) (node (lf 11686719445829644) (lf 32002359406) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 64874163) (lf 11704633152550) (lf 64874163) (lf 64874163))) (node (node (lf 6203464102779016) (lf 17482178690124) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 10770410849977362) (lf 8739903607184428) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32939281045) (lf 15349990849584) (lf 32939281045) (lf 32939281045)) (node (lf 130687) (lf 11704606938150) (lf 130687) (lf 130687))) (node (node (lf 15480339) (lf 17474107523088) (lf 15480339) (lf 15480339)) (node (lf 13081846043802) (lf 17480549974080) (lf 13081846043802) (lf 13081846043802)) (node (lf 113245) (lf 9638996088840) (lf 113245) (lf 113245)) (node (lf 210207) (lf 16381571008572) (lf 210207) (lf 210207))))) (node (node (node (node (lf 5639) (lf 204075) (lf 5639) (lf 5639)) (node (lf 7821947101064334) (lf 6556133374842904) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17062723103) (lf 17482429022286) (lf 17062723103) (lf 17062723103)) (node (lf 58981) (lf 6204150064894984) (lf 58981) (lf 58981))) (node (node (lf 22720877191) (lf 215393) (lf 22720877191) (lf 22720877191)) (node (lf 14103628297) (lf 14183613110300) (lf 14103628297) (lf 14103628297)) (node (lf 27038279) (lf 29967806478) (lf 27038279) (lf 27038279)) (node (lf 16042568028328) (lf 6908250365648908) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 38084235) (lf 17480963652648) (lf 38084235) (lf 38084235)) (node (lf 50160271) (lf 7050091124785192) (lf 50160271) (lf 50160271)) (node (lf 8389164252632262) (lf 16385209064484) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 125669) (lf 31180509240) (lf 125669) (lf 125669))) (node (node (lf 9716662896962052) (lf 19352533008) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 32795871380) (lf 14180665039926) (lf 32795871380) (lf 32795871380)) (node (lf 108183) (lf 16385212734514) (lf 108183) (lf 108183)) (node (lf 199555) (lf 7330466860392490) (lf 199555) (lf 199555)))) (node (node (node (lf 83603) (lf 198969) (lf 83603) (lf 83603)) (node (lf 26147) (lf 8738938850148376) (lf 26147) (lf 26147)) (node (lf 50165431) (lf 15347295998984) (lf 50165431) (lf 50165431)) (node (lf 120483) (lf 16373517940744) (lf 120483) (lf 120483))) (node (node (lf 7048439728771718) (lf 218023) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 15966585310372) (lf 8948396622106654) (lf 15966585310372) (lf 15966585310372)) (node (lf 5912387943877872648) (lf 15348372890644) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 117421) (lf 7331424906542092) (lf 117421) (lf 117421))) (node (node (lf 6581132809) (lf 24470405174) (lf 6581132809) (lf 6581132809)) (node (lf 16380783056014) (lf 8951421621282856) (lf 16380783056014) (lf 16380783056014)) (node (lf 13040392777) (lf 15971282112550) (lf 13040392777) (lf 13040392777)) (node (lf 31779433) (lf 11704337454116) (lf 31779433) (lf 31779433))) (node (node (lf 48050839) (lf 11839102539792) (lf 48050839) (lf 48050839)) (node (lf 16930540709030) (lf 7262024408537146) (lf 16930540709030) (lf 16930540709030)) (node (lf 23368217) (lf 28371355708) (lf 23368217) (lf 23368217)) (node (lf 204045) (lf 12255704933424) (lf 204045) (lf 204045)))) (node (node (node (lf 43324037) (lf 211265) (lf 43324037) (lf 43324037)) (node (lf 8033879178167428) (lf 21231582236) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17071673) (lf 15343538936844) (lf 17071673) (lf 17071673)) (node (lf 117445) (lf 21511567372) (lf 117445) (lf 117445))) (node (node (lf 3896777227) (lf 21915252752) (lf 3896777227) (lf 3896777227)) (node (lf 61691531) (lf 8738527338591262) (lf 61691531) (lf 61691531)) (node (lf 104011) (lf 29975199786) (lf 104011) (lf 104011)) (node (lf 29151793) (lf 21513662484) (lf 29151793) (lf 29151793))) (node (node (lf 23798817423) (lf 25795002403) (lf 23798817423) (lf 23798817423)) (node (lf 46488209) (lf 7472304129867820) (lf 46488209) (lf 46488209)) (node (lf 28105085072) (lf 14527771484202) (lf 28105085072) (lf 28105085072)) (node (lf 130811) (lf 22027464740) (lf 130811) (lf 130811))) (node (node (lf 29167530645) (lf 7191375148781584) (lf 29167530645) (lf 29167530645)) (node (lf 8471737907) (lf 7262025213843520) (lf 8471737907) (lf 8471737907)) (node (lf 128733) (lf 16797532743742) (lf 128733) (lf 128733)) (node (lf 205077) (lf 8175854943239218) (lf 205077) (lf 205077)))) (node (node (node (lf 43848327) (lf 210255) (lf 43848327) (lf 43848327)) (node (lf 86569) (lf 13218583964700) (lf 86569) (lf 86569)) (node (lf 104131) (lf 15350786721804) (lf 104131) (lf 104131)) (node (lf 60657319) (lf 6203875723856908) (lf 60657319) (lf 60657319))) (node (node (lf 27552717445) (lf 33328787484) (lf 27552717445) (lf 27552717445)) (node (lf 46488235) (lf 17475986571294) (lf 46488235) (lf 46488235)) (node (lf 53843653) (lf 14522669618212) (lf 53843653) (lf 53843653)) (node (lf 16271067733) (lf 22858985514) (lf 16271067733) (lf 16271067733))) (node (node (lf 7330465535302792) (lf 28505325652) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 49114803) (lf 8951422158153772) (lf 49114803) (lf 49114803)) (node (lf 8599858840176788) (lf 15352406777904) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34291441343) (lf 12116923801638) (lf 34291441343) (lf 34291441343))) (node (node (lf 49100435) (lf 11840162641944) (lf 49100435) (lf 49100435)) (node (lf 17205014647962) (lf 8950876160432200) (lf 17205014647962) (lf 17205014647962)) (node (lf 24422989) (lf 5991532002289672) (lf 24422989) (lf 24422989)) (node (lf 218399) (lf 16798721298492) (lf 218399) (lf 218399))))) (node (node (node (node (lf 69253) (lf 219437) (lf 69253) (lf 69253)) (node (lf 21650813585) (lf 8737564460603416) (lf 21650813585) (lf 21650813585)) (node (lf 17062194719) (lf 8953901428043860) (lf 17062194719) (lf 17062194719)) (node (lf 58987) (lf 7330049980126216) (lf 58987) (lf 58987))) (node (node (lf 20573393541) (lf 221537) (lf 20573393541) (lf 20573393541)) (node (lf 14107824649) (lf 17482160576540) (lf 14107824649) (lf 14107824649)) (node (lf 52792967) (lf 15352397864974) (lf 52792967) (lf 52792967)) (node (lf 29152811) (lf 8597100238495756) (lf 29152811) (lf 29152811))) (node (node (lf 27824824975) (lf 13426112888876) (lf 27824824975) (lf 27824824975)) (node (lf 44912271) (lf 13216713310248) (lf 44912271) (lf 44912271)) (node (lf 8389164117101710) (lf 14523743888422) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 31780407) (lf 31180509244) (lf 31780407) (lf 31780407))) (node (node (lf 55915157) (lf 8947707548285968) (lf 55915157) (lf 55915157)) (node (lf 7664854567) (lf 17066889363510) (lf 7664854567) (lf 7664854567)) (node (lf 126663) (lf 29980392504) (lf 126663) (lf 126663)) (node (lf 203659) (lf 12254899627050) (lf 203659) (lf 203659)))) (node (node (node (lf 3412485) (lf 207161) (lf 3412485) (lf 3412485)) (node (lf 91811) (lf 8950869717981208) (lf 91811) (lf 91811)) (node (lf 66944699) (lf 28355620872) (lf 66944699) (lf 66944699)) (node (lf 117349) (lf 8388192490790920) (lf 117349) (lf 117349))) (node (node (lf 11278859) (lf 205173) (lf 11278859) (lf 11278859)) (node (lf 15966585309320) (lf 11840981587998) (lf 15966585309320) (lf 15966585309320)) (node (lf 31327621829) (lf 29969381396) (lf 31327621829) (lf 31327621829)) (node (lf 33349227) (lf 8177086793555980) (lf 33349227) (lf 33349227))) (node (node (lf 10876099081) (lf 17480967322678) (lf 10876099081) (lf 10876099081)) (node (lf 8737020457) (lf 6556823253969964) (lf 8737020457) (lf 8737020457)) (node (lf 21273105) (lf 16795915839526) (lf 21273105) (lf 21273105)) (node (lf 6777679273082794040) (lf 8174478674646052) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 48049799) (lf 12526297312272) (lf 48049799) (lf 48049799)) (node (lf 8739122729) (lf 14593518774330) (lf 8739122729) (lf 8739122729)) (node (lf 56994457) (lf 31197024316) (lf 56994457) (lf 56994457)) (node (lf 200975) (lf 15966568214576) (lf 200975) (lf 200975)))) (node (node (node (lf 51714693) (lf 198981) (lf 51714693) (lf 51714693)) (node (lf 10351222039006754) (lf 13216704909340) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 17068593) (lf 15346491738124) (lf 17068593) (lf 17068593)) (node (lf 60132005) (lf 16376747056140) (lf 60132005) (lf 60132005))) (node (node (lf 6047408653) (lf 17068640497680) (lf 6047408653) (lf 6047408653)) (node (lf 8200149547) (lf 7472302250819614) (lf 8200149547) (lf 8200149547)) (node (lf 61709003) (lf 29977296946) (lf 61709003) (lf 61709003)) (node (lf 53809) (lf 6204151675507732) (lf 53809) (lf 53809))) (node (node (lf 28089588361) (lf 17068242825280) (lf 28089588361) (lf 28089588361)) (node (lf 25950509737) (lf 7261747651579948) (lf 25950509737) (lf 25950509737)) (node (lf 108227) (lf 16383600024618) (lf 108227) (lf 108227)) (node (lf 66975475) (lf 13078728570916) (lf 66975475) (lf 66975475))) (node (node (lf 14864921996436) (lf 7262018771392528) (lf 14864921996436) (lf 14864921996436)) (node (lf 8471209515) (lf 8950875086690368) (lf 8471209515) (lf 8471209515)) (node (lf 114331) (lf 16385220598864) (lf 114331) (lf 114331)) (node (lf 213273) (lf 31165806648) (lf 213273) (lf 213273)))) (node (node (node (lf 52252295) (lf 211285) (lf 52252295) (lf 52252295)) (node (lf 14103629349) (lf 14043757704220) (lf 14103629349) (lf 14103629349)) (node (lf 5840189336398889988) (lf 16797519636492) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31773225) (lf 6274519346467852) (lf 31773225) (lf 31773225))) (node (node (lf 7189451020506244) (lf 13426109218846) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 23801973389) (lf 11842323765288) (lf 23801973389) (lf 23801973389)) (node (lf 54893197) (lf 14523743364132) (lf 54893197) (lf 54893197)) (node (lf 25579782195284) (lf 14316510158890) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 4938833749578622995) (lf 33328787552) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 63796915) (lf 6768205708162102) (lf 63796915) (lf 63796915)) (node (lf 61017) (lf 16797529073712) (lf 61017) (lf 61017)) (node (lf 17557083503806) (lf 8175028698899494) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 8194894349) (lf 14039194286104) (lf 8194894349) (lf 8194894349)) (node (lf 8202770973) (lf 17069305282632) (lf 8202770973) (lf 8202770973)) (node (lf 113365) (lf 14315161690120) (lf 113365) (lf 113365)) (node (lf 202021) (lf 8600956045414468) (lf 202021) (lf 202021))))) (node (node (node (node (lf 99973) (lf 207153) (lf 99973) (lf 99973)) (node (lf 21650550928) (lf 7049676660438040) (lf 21650550928) (lf 21650550928)) (node (lf 25954186911) (lf 15343537888264) (lf 25954186911) (lf 25954186911)) (node (lf 124645) (lf 8174887233413128) (lf 124645) (lf 124645))) (node (node (lf 22722978441) (lf 199017) (lf 22722978441) (lf 22722978441)) (node (lf 23800925833) (lf 33317503004) (lf 23800925833) (lf 23800925833)) (node (lf 102985) (lf 29972572180) (lf 102985) (lf 102985)) (node (lf 120491) (lf 15961736376332) (lf 120491) (lf 120491))) (node (node (lf 41754247) (lf 26217594924) (lf 41754247) (lf 41754247)) (node (lf 62740111) (lf 7261747114709032) (lf 62740111) (lf 62740111)) (node (lf 21274189) (lf 28363487270) (lf 21274189) (lf 21274189)) (node (lf 65400551) (lf 15970877886544) (lf 65400551) (lf 65400551))) (node (node (lf 8139287) (lf 7259544870211600) (lf 8139287) (lf 8139287)) (node (lf 5588619561984091158) (lf 7472306008916026) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25473621) (lf 31193878584) (lf 25473621) (lf 25473621)) (node (lf 208131) (lf 13491852308522) (lf 208131) (lf 208131)))) (node (node (node (lf 5511685) (lf 198973) (lf 5511685) (lf 5511685)) (node (lf 5263725831013024772) (lf 8951419473799192) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34275683999) (lf 14525346642952) (lf 34275683999) (lf 34275683999)) (node (lf 30722629) (lf 11015017211916) (lf 30722629) (lf 30722629))) (node (node (lf 44898955) (lf 215971) (lf 44898955) (lf 44898955)) (node (lf 10492233063875594) (lf 6767927609027614) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31327621769) (lf 14527765717012) (lf 31327621769) (lf 31327621769)) (node (lf 66969323) (lf 11289068849166) (lf 66969323) (lf 66969323))) (node (node (lf 9575653213214728) (lf 17068651507770) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 12868113) (lf 8949360573836332) (lf 12868113) (lf 12868113)) (node (lf 25469457) (lf 14523744937002) (lf 25469457) (lf 25469457)) (node (lf 33484826856) (lf 12116655366180) (lf 33484826856) (lf 33484826856))) (node (node (lf 9855475836790792) (lf 12801175221264) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16255315497) (lf 17479744667706) (lf 16255315497) (lf 16255315497)) (node (lf 47691) (lf 14526166108222) (lf 47691) (lf 47691)) (node (lf 216337) (lf 15966568216624) (lf 216337) (lf 216337)))) (node (node (node (lf 6907426824589445) (lf 206149) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 48059047) (lf 17065010286620) (lf 48059047) (lf 48059047)) (node (lf 50691248) (lf 14523468636172) (lf 50691248) (lf 50691248)) (node (lf 27037223) (lf 6203738284902412) (lf 27037223) (lf 27037223))) (node (node (lf 10346576397) (lf 13426107645976) (lf 10346576397) (lf 10346576397)) (node (lf 8199099917) (lf 8950595645378590) (lf 8199099917) (lf 8199099917)) (node (lf 10354461197) (lf 29982015556) (lf 10354461197) (lf 10354461197)) (node (lf 124531) (lf 11704364717092) (lf 124531) (lf 124531))) (node (node (lf 23798817417) (lf 17481641819208) (lf 23798817417) (lf 23798817417)) (node (lf 13217941246096) (lf 14041883908140) (lf 13217941246096) (lf 13217941246096)) (node (lf 15725791765) (lf 15348380230704) (lf 15725791765) (lf 15725791765)) (node (lf 65918651) (lf 7331428127767588) (lf 65918651) (lf 65918651))) (node (node (lf 79387) (lf 14175564766224) (lf 79387) (lf 79387)) (node (lf 25684698779) (lf 14594324080704) (lf 25684698779) (lf 25684698779)) (node (lf 128715) (lf 16798746208360) (lf 128715) (lf 128715)) (node (lf 212253) (lf 14319978842168) (lf 212253) (lf 212253)))) (node (node (node (lf 9804456457) (lf 221525) (lf 9804456457) (lf 9804456457)) (node (lf 7661178377) (lf 14044563013660) (lf 7661178377) (lf 7661178377)) (node (lf 30791801541) (lf 14521858541582) (lf 30791801541) (lf 30791801541)) (node (lf 33481412297) (lf 6907838048785420) (lf 33481412297) (lf 33481412297))) (node (node (lf 73231) (lf 17480961031198) (lf 73231) (lf 73231)) (node (lf 12117892221068) (lf 7260510164118568) (lf 12117892221068) (lf 12117892221068)) (node (lf 7754883078391948) (lf 29973575716) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 125683) (lf 23664293936) (lf 125683) (lf 125683))) (node (node (lf 7400970914441363) (lf 17488084270200) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 47008405) (lf 7190830493237302) (lf 47008405) (lf 47008405)) (node (lf 6165082517612825622) (lf 29977245746) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33354337) (lf 14315952306214) (lf 33354337) (lf 33354337))) (node (node (lf 81439) (lf 17475181230104) (lf 81439) (lf 81439)) (node (lf 21723960603676) (lf 14595934693452) (lf 21723960603676) (lf 21723960603676)) (node (lf 65119) (lf 11288263542792) (lf 65119) (lf 65119)) (lf 200999))))) (node (node (node (node (node (lf 5637) (lf 197931) (lf 5637) (lf 5637)) (node (lf 25677872795) (lf 6766964731039768) (lf 25677872795) (lf 25677872795)) (node (lf 17062723131) (lf 14596203128910) (lf 17062723131) (lf 17062723131)) (node (lf 12391577405141072) (lf 11425702497288) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 4758337232222555140) (lf 207763) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14105727525) (lf 26868748316) (lf 14105727525) (lf 14105727525)) (node (lf 8036632797480068) (lf 15348102881294) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 33481396905) (lf 6274931663331340) (lf 33481396905) (lf 33481396905))) (node (node (lf 9505142734590982) (lf 26216546344) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 50160295) (lf 7260785042027560) (lf 50160295) (lf 50160295)) (node (lf 6020685853485732878) (lf 15971281588260) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 65399525) (lf 25543343160) (lf 65399525) (lf 65399525))) (node (node (lf 11416119813) (lf 11839088900112) (lf 11416119813) (lf 11416119813)) (node (lf 64054436) (lf 8950049110786102) (lf 64054436) (lf 64054436)) (node (lf 111255) (lf 15971285258290) (lf 111255) (lf 111255)) (node (lf 62017) (lf 12117459623978) (lf 62017) (lf 62017)))) (node (node (node (lf 75403) (lf 210231) (lf 75403) (lf 75403)) (node (lf 18979) (lf 7261195211407384) (lf 18979) (lf 18979)) (node (lf 50691743) (lf 14522125405192) (lf 50691743) (lf 50691743)) (node (lf 118467) (lf 13074970474504) (lf 118467) (lf 118467))) (node (node (lf 7047339141565572) (lf 205711) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31317117577) (lf 6766965536346142) (lf 31317117577) (lf 31317117577)) (node (lf 14114132489) (lf 14523470733332) (lf 14114132489) (lf 14114132489)) (node (lf 120493) (lf 15961736378380) (lf 120493) (lf 120493))) (node (node (lf 2285640201) (lf 12806293058614) (lf 2285640201) (lf 2285640201)) (node (lf 13080367549582) (lf 14178785991720) (lf 13080367549582) (lf 13080367549582)) (node (lf 25469519) (lf 15350793537574) (lf 25469519) (lf 25469519)) (node (lf 66973367) (lf 8174203796737060) (lf 66973367) (lf 66973367))) (node (node (lf 40185491) (lf 6767238535206928) (lf 40185491) (lf 40185491)) (node (lf 33199842983) (lf 13768885047354) (lf 33199842983) (lf 33199842983)) (node (lf 31769177) (lf 32807643192) (lf 31769177) (lf 31769177)) (node (lf 198925) (lf 16378081343530) (lf 198925) (lf 198925)))) (node (node (node (lf 18106885) (lf 201023) (lf 18106885) (lf 18106885)) (node (lf 60117669) (lf 12528165338140) (lf 60117669) (lf 60117669)) (node (lf 8740698673) (lf 15972884860936) (lf 8740698673) (lf 8740698673)) (node (lf 61196997) (lf 11703822603276) (lf 61196997) (lf 61196997))) (node (node (lf 53302923) (lf 211867) (lf 53302923) (lf 53302923)) (node (lf 61692587) (lf 6768202486936606) (lf 61692587) (lf 61692587)) (node (lf 8177644761352328) (lf 29973626916) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 66969295) (lf 15962004813838) (lf 66969295) (lf 66969295))) (node (node (lf 21647138441) (lf 14044996081728) (lf 21647138441) (lf 21647138441)) (node (lf 10700453749739536) (lf 7050091661656108) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 28105611464) (lf 14525355555882) (lf 28105611464) (lf 28105611464)) (node (lf 128635) (lf 6697284791723044) (lf 128635) (lf 128635))) (node (node (lf 21649239701) (lf 13213492084752) (lf 21649239701) (lf 21649239701)) (node (lf 10985779033828392) (lf 13769690353728) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 114397) (lf 16383605267518) (lf 114397) (lf 114397)) (node (lf 198933) (lf 13080607617074) (lf 198933) (lf 198933)))) (node (node (node (lf 18632199) (lf 211277) (lf 18632199) (lf 18632199)) (node (lf 60649127) (lf 23110637596) (lf 60649127) (lf 60649127)) (node (lf 35395) (lf 29967284236) (lf 35395) (lf 35395)) (node (lf 64872167) (lf 7329638200133644) (lf 64872167) (lf 64872167))) (node (node (lf 23257750155) (lf 26222821404) (lf 23257750155) (lf 23257750155)) (node (lf 10559441249522724) (lf 14589760677918) (lf 10559441249522724) (lf 10559441249522724)) (node (lf 11687544482993164) (lf 32807665780) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 65922739) (lf 22322116646) (lf 65922739) (lf 65922739))) (node (node (lf 7329364009621640) (lf 27700019278) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 10774259678340642) (lf 8951009841290284) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8600134121530564) (lf 14526162438192) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33355327) (lf 6696735304340518) (lf 33355327) (lf 33355327))) (node (node (lf 41760403) (lf 8953892301238288) (lf 41760403) (lf 41760403)) (node (lf 17205419664554) (lf 8953898743689280) (lf 17205419664554) (lf 17205419664554)) (node (lf 25475669) (lf 7327988395808776) (lf 25475669) (lf 25475669)) (node (lf 213279) (lf 15970863194172) (lf 213279) (lf 213279))))) (node (node (node (node (lf 9735) (lf 207147) (lf 9735) (lf 9735)) (node (lf 7824008820896918) (lf 6767239608948760) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8471211551) (lf 8953900622737486) (lf 8471211551) (lf 8471211551)) (node (lf 51747) (lf 6274518809596936) (lf 51747) (lf 51747))) (node (node (lf 22722974343) (lf 217441) (lf 22722974343) (lf 22722974343)) (node (lf 7663276553) (lf 14595931543580) (lf 7663276553) (lf 7663276553)) (node (lf 19172871) (lf 29967808526) (lf 19172871) (lf 19172871)) (node (lf 17073763356840) (lf 7330462833860620) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 38084231) (lf 12804950881324) (lf 38084231) (lf 38084231)) (node (lf 62750385) (lf 7190828614189096) (lf 62750385) (lf 62750385)) (node (lf 7825252091006094) (lf 14522670142502) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 125653) (lf 25543343164) (lf 125653) (lf 125653))) (node (node (lf 40184467) (lf 17061789054992) (lf 40184467) (lf 40184467)) (node (lf 64047252) (lf 8951011183467574) (lf 64047252) (lf 64047252)) (node (lf 114375) (lf 55343160) (lf 114375) (lf 114375)) (node (lf 199939) (lf 8174891796815914) (lf 199939) (lf 199939)))) (node (node (node (lf 99987) (lf 201017) (lf 99987) (lf 99987)) (node (lf 84643) (lf 8950045084254232) (lf 84643) (lf 84643)) (node (lf 25684700831) (lf 15348101308424) (lf 25684700831) (lf 25684700831)) (node (lf 124611) (lf 7331424369671176) (lf 124611) (lf 124611))) (node (node (lf 7048439728771716) (lf 199029) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8174891678910600) (lf 6415396690745374) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5912387943877871624) (lf 28358766612) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 105133) (lf 8176262159829004) (lf 105133) (lf 105133))) (node (node (lf 10876100105) (lf 26220216374) (lf 10876100105) (lf 10876100105)) (node (lf 16380783053966) (lf 17065010315304) (lf 16380783053966) (lf 16380783053966)) (node (lf 21273161) (lf 15972892725286) (lf 21273161) (lf 21273161)) (node (lf 31779385) (lf 11704338502692) (lf 31779385) (lf 31779385))) (node (node (lf 41758355) (lf 8737563386861584) (lf 41758355) (lf 41758355)) (node (lf 16930540709014) (lf 8739768047278138) (lf 16930540709014) (lf 16930540709014)) (node (lf 31765017) (lf 28374507580) (lf 31765017) (lf 31765017)) (node (lf 206093) (lf 8175030041076784) (lf 206093) (lf 206093)))) (node (node (node (lf 51712645) (lf 213313) (lf 51712645) (lf 51712645)) (node (lf 85543) (lf 17475986537500) (lf 85543) (lf 85543)) (node (lf 8740172337) (lf 15344344246284) (lf 8740172337) (lf 8740172337)) (node (lf 117413) (lf 13490529011724) (lf 117413) (lf 117413))) (node (node (lf 10342373899) (lf 13216054804496) (lf 10342373899) (lf 10342373899)) (node (lf 8245948021818506) (lf 8949633572697118) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20748875) (lf 28366159920) (lf 20748875) (lf 20748875)) (node (lf 56913) (lf 21513664532) (lf 56913) (lf 56913))) (node (node (lf 28093784719) (lf 25812582464) (lf 28093784719) (lf 28093784719)) (node (lf 50684585) (lf 13217250181164) (lf 50684585) (lf 50684585)) (node (lf 43603) (lf 15352405205034) (lf 43603) (lf 43603)) (node (lf 128755) (lf 13078728568868) (lf 128755) (lf 128755))) (node (node (lf 29167530633) (lf 7261743893483536) (lf 29167530633) (lf 29167530633)) (node (lf 8471737899) (lf 7473131447949376) (lf 8471737899) (lf 8471737899)) (node (lf 113307) (lf 15971289976900) (lf 113307) (lf 113307)) (node (lf 206101) (lf 8177091893829682) (lf 206101) (lf 206101)))) (node (node (node (lf 52236935) (lf 213327) (lf 52236935) (lf 52236935)) (node (lf 6587436581) (lf 14592978742300) (lf 6587436581) (lf 6587436581)) (node (lf 100933) (lf 15352397340684) (lf 100933) (lf 100933)) (node (lf 8671741968485542) (lf 11426238319628) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27560059533) (lf 33337176092) (lf 27560059533) (lf 27560059533)) (node (lf 23264578189) (lf 8953894180286494) (lf 23264578189) (lf 23264578189)) (node (lf 53843597) (lf 15347303339044) (lf 53843597) (lf 53843597)) (node (lf 25579782202468) (lf 22858987562) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 7330465535301768) (lf 17070935568468) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 48064147) (lf 17065547186220) (lf 48064147) (lf 48064147)) (node (lf 8600133718083732) (lf 15972895346736) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34290392767) (lf 8174891259944998) (lf 34290392767) (lf 34290392767))) (node (node (lf 49100427) (lf 12527360030744) (lf 49100427) (lf 49100427)) (node (lf 8809174868251802) (lf 14183080959048) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24422941) (lf 7328538151626760) (lf 24422941) (lf 24422941)) (node (lf 220447) (lf 16799526607932) (lf 220447) (lf 220447))))) (node (node (node (node (lf 71301) (lf 198961) (lf 71301) (lf 71301)) (node (lf 25946308249) (lf 8948670694709272) (lf 25946308249) (lf 25946308249)) (node (lf 11197297584796726) (lf 17488066179168) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 58947) (lf 12112896221192) (lf 58947) (lf 58947))) (node (node (lf 22720877189) (lf 202083) (lf 22720877189) (lf 22720877189)) (node (lf 23800925861) (lf 28479367196) (lf 23800925861) (lf 23800925861)) (node (lf 60661447) (lf 15972886433806) (lf 60661447) (lf 60661447)) (node (lf 122603) (lf 12250873095180) (lf 122603) (lf 122603))) (node (node (lf 54338191) (lf 23110637603) (lf 54338191) (lf 54338191)) (node (lf 62740135) (lf 8738940997632040) (lf 62740135) (lf 62740135)) (node (lf 107089) (lf 15348377609254) (lf 107089) (lf 107089)) (node (lf 33353271) (lf 31985818684) (lf 33353271) (lf 33353271))) (node (node (lf 55913093) (lf 6766963657297936) (lf 55913093) (lf 55913093)) (node (lf 8470687271) (lf 17479207796790) (lf 8470687271) (lf 8470687271)) (node (lf 102039) (lf 28371355704) (lf 102039) (lf 102039)) (node (lf 205711) (lf 7330604299346986) (lf 205711) (lf 205711)))) (node (node (node (lf 5509637) (lf 208185) (lf 5509637) (lf 5509637)) (node (lf 84517) (lf 7473263518194712) (lf 84517) (lf 84517)) (node (lf 34275686047) (lf 29966233608) (lf 34275686047) (lf 34275686047)) (node (lf 30724709) (lf 8599298724896776) (lf 30724709) (lf 30724709))) (node (node (lf 11279883) (lf 209269) (lf 11279883) (lf 11279883)) (node (lf 87595) (lf 8737565265909790) (lf 87595) (lf 87595)) (node (lf 28104297097) (lf 14525349788692) (lf 28104297097) (lf 28104297097)) (node (lf 33349199) (lf 8388193027661836) (lf 33349199) (lf 33349199))) (node (node (lf 10884489741) (lf 13426116558906) (lf 10884489741) (lf 10884489741)) (node (lf 6588486161) (lf 6767929488075820) (lf 6588486161) (lf 6588486161)) (node (lf 25469513) (lf 16797526452262) (lf 25469513) (lf 25469513)) (node (lf 33485089513) (lf 8385584908751908) (lf 33485089513) (lf 33485089513))) (node (node (lf 78361) (lf 8949356815739920) (lf 78361) (lf 78361)) (node (lf 8739122713) (lf 8740317803096122) (lf 8739122713) (lf 8739122713)) (node (lf 65385161) (lf 31999188028) (lf 65385161) (lf 65385161)) (node (lf 203023) (lf 16791205081136) (lf 203023) (lf 203023)))) (node (node (node (lf 43330181) (lf 200005) (lf 43330181) (lf 43330181)) (node (lf 10351220159693830) (lf 13766462820380) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 11263474171670576) (lf 15346760174604) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 118375) (lf 16789063919628) (lf 118375) (lf 118375))) (node (node (lf 10342375949) (lf 17476662393872) (lf 10342375949) (lf 10342375949)) (node (lf 6588487181) (lf 13215371132958) (lf 6588487181) (lf 6588487181)) (node (lf 53843595) (lf 58540088) (lf 53843595) (lf 53843595)) (node (lf 27566641) (lf 11702191019028) (lf 27566641) (lf 27566641))) (node (node (lf 23798817421) (lf 17068653080640) (lf 23798817421) (lf 23798817421)) (node (lf 23801975441) (lf 13767005999148) (lf 23801975441) (lf 23801975441)) (node (lf 124627) (lf 16385210637354) (lf 124627) (lf 124627)) (node (lf 66975467) (lf 14315683870756) (lf 66975467) (lf 66975467))) (node (node (lf 14863981684872) (lf 14038125811728) (lf 14863981684872) (lf 14863981684872)) (node (lf 5660817894048293914) (lf 14182007217216) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108235) (lf 16795926849616) (lf 108235) (lf 108235)) (node (lf 214297) (lf 31972685880) (lf 214297) (lf 214297)))) (node (node (node (lf 6977933276680327) (lf 212309) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7663276583) (lf 24989692956) (lf 7663276583) (lf 7663276583)) (node (lf 5840189336935760900) (lf 14519711049742) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27562537) (lf 11701116228620) (lf 27562537) (lf 27562537))) (node (node (lf 14041896524426) (lf 26213924894) (lf 14041896524426) (lf 14041896524426)) (node (lf 46488229) (lf 8737566608087080) (lf 46488229) (lf 46488229)) (node (lf 58038981) (lf 28362960932) (lf 58038981) (lf 58038981)) (node (lf 65399539) (lf 15965777612842) (lf 65399539) (lf 65399539))) (node (node (lf 40708755) (lf 33337176160) (lf 40708755) (lf 40708755)) (node (lf 63792787) (lf 12806275494966) (lf 63792787) (lf 63792787)) (node (lf 45591) (lf 28366630962) (lf 45591) (lf 45591)) (node (lf 17556546632894) (lf 22295900198) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 9998687764228108) (lf 14588952197144) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8740166173) (lf 17481623715912) (lf 8740166173) (lf 8740166173)) (node (lf 113357) (lf 5851894024521736) (lf 113357) (lf 113357)) (lf 204069)))) (node (node (node (node (lf 71303) (lf 197939) (lf 71303) (lf 71303)) (node (lf 25812090008) (lf 12802248963096) (lf 25812090008) (lf 25812090008)) (node (lf 34276212411) (lf 14519709476872) (lf 34276212411) (lf 34276212411)) (node (lf 117443) (lf 7330599735944200) (lf 117443) (lf 117443))) (node (node (lf 27017945737) (lf 201065) (lf 27017945737) (lf 27017945737)) (node (lf 31319216807) (lf 34124382236) (lf 31319216807) (lf 31319216807)) (node (lf 9816541705) (lf 14521860114452) (lf 9816541705) (lf 9816541705)) (node (lf 62772907) (lf 16786373242892) (lf 62772907) (lf 62772907))) (node (node (lf 54337159) (lf 17065558470700) (lf 54337159) (lf 54337159)) (node (lf 50155151) (lf 13766469128232) (lf 50155151) (lf 50155151)) (node (lf 10892384785) (lf 29974100006) (lf 10892384785) (lf 10892384785)) (node (lf 65400503) (lf 5992772710976548) (lf 65400503) (lf 65400503))) (node (node (lf 14430743) (lf 11564224630800) (lf 14430743) (lf 14430743)) (node (lf 5588619149531696150) (lf 13219129229370) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 23374409) (lf 31197024312) (lf 23374409) (lf 23374409)) (node (lf 209815) (lf 13079533877290) (lf 209815) (lf 209815)))) (node (node (node (lf 9705989) (lf 199997) (lf 9705989) (lf 9705989)) (node (lf 10280713976038404) (lf 17062862831640) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 66944671) (lf 15349980363784) (lf 66944671) (lf 66944671)) (node (lf 30722597) (lf 5991532539160588) (lf 30722597) (lf 30722597))) (node (node (lf 53287563) (lf 199555) (lf 53287563) (lf 53287563)) (node (lf 5372024290913567754) (lf 7260508821941278) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31329718921) (lf 15971277393940) (lf 31329718921) (lf 31329718921)) (node (lf 62772943) (lf 11426507803662) (lf 62772943) (lf 62772943))) (node (node (lf 19499129481) (lf 17479754382394) (lf 19499129481) (lf 19499129481)) (node (lf 8737018385) (lf 6768204365984812) (lf 8737018385) (lf 8737018385)) (node (lf 28105874121) (lf 28364533802) (lf 28105874121) (lf 28105874121)) (node (lf 33484826840) (lf 7330466055086116) (lf 33484826840) (lf 33484826840))) (node (node (lf 9857674860046344) (lf 8949631693648912) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16255315481) (lf 8953897938382906) (lf 16255315481) (lf 16255315481)) (node (lf 63069) (lf 15350799829054) (lf 63069) (lf 63069)) (node (lf 218385) (lf 16378886649904) (lf 218385) (lf 218385)))) (node (node (node (lf 69127) (lf 209221) (lf 69127) (lf 69127)) (node (lf 44387975) (lf 17477328719900) (lf 44387975) (lf 44387975)) (node (lf 50691232) (lf 15348102357004) (lf 50691232) (lf 50691232)) (node (lf 62771943) (lf 6274107029604364) (lf 62771943) (lf 62771943))) (node (node (lf 4829408839209325572) (lf 20426278424) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8200149541) (lf 14040004859934) (lf 8200149541) (lf 8200149541)) (node (lf 10891856397) (lf 27959273040) (lf 10891856397) (lf 10891856397)) (node (lf 31255155) (lf 12116681580580) (lf 31255155) (lf 31255155))) (node (node (lf 28093784713) (lf 27423195212) (lf 28093784713) (lf 28093784713)) (node (lf 91699) (lf 8739766168229932) (lf 91699) (lf 91699)) (node (lf 6128983214411523140) (lf 29976719408) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 128757) (lf 8175853064191012) (lf 128757) (lf 128757))) (node (node (lf 8141339) (lf 14587881629712) (lf 8141339) (lf 8141339)) (node (lf 25684694683) (lf 8740318608402496) (lf 25684694683) (lf 25684694683)) (node (lf 104091) (lf 11013942417416) (lf 104091) (lf 104091)) (node (lf 215325) (lf 14319173532732) (lf 215325) (lf 215325)))) (node (node (node (lf 9808650761) (lf 210263) (lf 9808650761) (lf 9808650761)) (node (lf 14107824679) (lf 14594320924700) (lf 14107824679) (lf 14107824679)) (node (lf 8036632798268098) (lf 15346492262414) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33481412265) (lf 7330050516997132) (lf 33481412265) (lf 33481412265))) (node (node (lf 10611335695) (lf 12804414010408) (lf 10611335695) (lf 10611335695)) (node (lf 46487207) (lf 7471616398224424) (lf 46487207) (lf 46487207)) (node (lf 106063) (lf 14525353983012) (lf 106063) (lf 106063)) (node (lf 65399525) (lf 13080364874800) (lf 65399525) (lf 65399525))) (node (node (lf 76309) (lf 10464695169040) (lf 76309) (lf 76309)) (node (lf 64317093) (lf 7261199237939254) (lf 64317093) (lf 64317093)) (node (lf 111315) (lf 14525357653042) (lf 111315) (lf 111315)) (node (lf 65121) (lf 15965226039334) (lf 65121) (lf 65121))) (node (node (lf 10069194215795726) (lf 6766277536267288) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 21723960596508) (lf 8951426453121100) (lf 21723960596508) (lf 21723960596508)) (node (lf 48671) (lf 7329637663262728) (lf 48671) (lf 48671)) (lf 202023))))) (node (node (node (node (node (lf 9733) (lf 199979) (lf 9733) (lf 9733)) (node (lf 21650812559) (lf 7470652178059288) (lf 21650812559) (lf 21650812559)) (node (lf 8740695583) (lf 8951426721556558) (lf 8740695583) (lf 8740695583)) (node (lf 52837) (lf 7329775102217224) (lf 52837) (lf 52837))) (node (node (lf 4758337233296296964) (lf 211297) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 7661177353) (lf 17069305270300) (lf 7661177353) (lf 7661177353)) (node (lf 101959) (lf 14523737596942) (lf 101959) (lf 101959)) (node (lf 17073763371208) (lf 12113433092108) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 9505144613639174) (lf 17065021599784) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 46485135) (lf 12804396446760) (lf 46485135) (lf 46485135)) (node (lf 6020685853485730830) (lf 15972892200996) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65399509) (lf 26348652600) (lf 65399509) (lf 65399509))) (node (node (lf 9712814068605956) (lf 12801165244432) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 64054420) (lf 13768348176438) (lf 64054420) (lf 64054420)) (node (lf 108231) (lf 15972895871026) (lf 108231) (lf 108231)) (node (lf 31769153) (lf 12117460672554) (lf 31769153) (lf 31769153)))) (node (node (node (lf 83595) (lf 214327) (lf 83595) (lf 83595)) (node (lf 20003) (lf 7472301445513240) (lf 20003) (lf 20003)) (node (lf 66945727) (lf 15346759126024) (lf 66945727) (lf 66945727)) (node (lf 124651) (lf 14311925774344) (lf 124651) (lf 124651))) (node (node (lf 7048438653193348) (lf 209263) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31319216777) (lf 7259546749259806) (lf 31319216777) (lf 31319216777)) (node (lf 5912387943877872708) (lf 15348104454164) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61708973) (lf 16374054811660) (lf 61708973) (lf 61708973))) (node (node (lf 6581132813) (lf 13425310200886) (lf 6581132813) (lf 6581132813)) (node (lf 16380783056038) (lf 8951009304419368) (lf 16380783056038) (lf 16380783056038)) (node (lf 13040393745) (lf 14527770435622) (lf 13040393745) (lf 13040393745)) (node (lf 8953906156129462) (lf 6204153822991396) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 41759383) (lf 7048713514014736) (lf 41759383) (lf 41759383)) (node (lf 25683644055) (lf 8739493169369146) (lf 25683644055) (lf 25683644055)) (node (lf 25473561) (lf 28369779772) (lf 25473561) (lf 25473561)) (node (lf 199949) (lf 16790399776810) (lf 199949) (lf 199949)))) (node (node (node (lf 37032581) (lf 203071) (lf 37032581) (lf 37032581)) (node (lf 45435525) (lf 13215362726940) (lf 45435525) (lf 45435525)) (node (lf 17071677) (lf 16383591111688) (lf 17071677) (lf 17071677)) (node (lf 61196965) (lf 12116139466764) (lf 61196965) (lf 61196965))) (node (node (lf 7118946179815563) (lf 219519) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 49108619) (lf 7471889933956126) (lf 49108619) (lf 49108619)) (node (lf 8177645701663880) (lf 29974151206) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17486886587598) (lf 16374323247118) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 23794622089) (lf 14182435036224) (lf 23794622089) (lf 23794622089)) (node (lf 46488233) (lf 7190829151060012) (lf 46488233) (lf 46488233)) (node (lf 28105611408) (lf 15349989276714) (lf 28105611408) (lf 28105611408)) (node (lf 33355323) (lf 7330603494040612) (lf 33355323) (lf 33355323))) (node (node (lf 21649239689) (lf 8738937776406544) (lf 21649239689) (lf 21649239689)) (node (lf 10985779033821208) (lf 8739493974675520) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 113363) (lf 16385215880254) (lf 113363) (lf 113363)) (node (lf 199957) (lf 15966836652082) (lf 199957) (lf 199957)))) (node (node (node (lf 37556871) (lf 212301) (lf 37556871) (lf 37556871)) (node (lf 31052353159) (lf 17065547159580) (lf 31052353159) (lf 31052353159)) (node (lf 101059) (lf 14525347691532) (lf 101059) (lf 101059)) (node (lf 62770855) (lf 8174063136557068) (lf 62770855) (lf 62770855))) (node (node (lf 27552717451) (lf 42778652) (lf 27552717451) (lf 27552717451)) (node (lf 10558616212359180) (lf 8951420279105566) (lf 10558616212359180) (lf 10558616212359180)) (node (lf 11687544482990092) (lf 14522132745252) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 8813030826419378) (lf 12117486886954) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7330463521249416) (lf 17482447125582) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 10774259140674578) (lf 14591639726124) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 7755433910044820) (lf 15350796159024) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33349183) (lf 8174478943081510) (lf 33349183) (lf 33349183))) (node (node (lf 41760395) (lf 10878086297624) (lf 41760395) (lf 41760395)) (node (lf 17205419664538) (lf 7262026287585352) (lf 17205419664538) (lf 17205419664538)) (node (lf 25475661) (lf 9776435043336) (lf 25475661) (lf 25475661)) (node (lf 215327) (lf 16383181627452) (lf 215327) (lf 215327))))) (node (node (node (node (lf 9739) (lf 208171) (lf 9739) (lf 9739)) (node (lf 7824008820894862) (lf 7470927055968280) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17062196791) (lf 17070915895380) (lf 17062196791) (lf 17062196791)) (node (lf 54887) (lf 11700580406280) (lf 54887) (lf 54887))) (node (node (lf 27017941639) (lf 218465) (lf 27017941639) (lf 27017941639)) (node (lf 14107828777) (lf 27405621276) (lf 14107828777) (lf 14107828777)) (node (lf 54366919) (lf 14525348215822) (lf 54366919) (lf 54366919)) (node (lf 17073762832552) (lf 8174887770284044) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 27821153927) (lf 13425307579436) (lf 27821153927) (lf 27821153927)) (node (lf 62743183) (lf 7261197358891048) (lf 62743183) (lf 62743183)) (node (lf 8389164252632206) (lf 15347303863334) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 126583) (lf 26348652604) (lf 126583) (lf 126583))) (node (node (lf 55913107) (lf 17474107488272) (lf 55913107) (lf 55913107)) (node (lf 93751) (lf 14592981903414) (lf 93751) (lf 93751)) (node (lf 126687) (lf 58488888) (lf 126687) (lf 126687)) (node (lf 201607) (lf 8385998030921770) (lf 201607) (lf 201607)))) (node (node (node (lf 6836920372497540) (lf 202041) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 85667) (lf 8950594840072216) (lf 85667) (lf 85667)) (node (lf 34275686071) (lf 14523736024072) (lf 34275686071) (lf 34275686071)) (node (lf 100003) (lf 7331836686534664) (lf 100003) (lf 100003))) (node (node (lf 71179) (lf 200053) (lf 71179) (lf 71179)) (node (lf 15965644998792) (lf 6767240414255134) (lf 15965644998792) (lf 15965644998792)) (node (lf 31327621831) (lf 29969379348) (lf 31327621831) (lf 31327621831)) (node (lf 31466821804) (lf 8387368393934860) (lf 31466821804) (lf 31466821804))) (node (node (lf 10884489743) (lf 17066900647990) (lf 10884489743) (lf 10884489743)) (node (lf 16380781481102) (lf 17477328748584) (lf 16380781481102) (lf 16380781481102)) (node (lf 25469517) (lf 16383598976038) (lf 25469517) (lf 25469517)) (node (lf 16271069753) (lf 6696735035905060) (lf 16271069753) (lf 16271069753))) (node (node (lf 48049811) (lf 8948669620967440) (lf 48049811) (lf 48049811)) (node (lf 16929599868054) (lf 14181201910842) (lf 16929599868054) (lf 16929599868054)) (node (lf 56994505) (lf 29985120316) (lf 56994505) (lf 56994505)) (node (lf 208141) (lf 23638077488) (lf 208141) (lf 208141)))) (node (node (node (lf 39131781) (lf 215361) (lf 39131781) (lf 39131781)) (node (lf 7392742919) (lf 12529507520540) (lf 7392742919) (lf 7392742919)) (node (lf 17070649) (lf 29972568076) (lf 17070649) (lf 17070649)) (node (lf 64342725) (lf 14315162738700) (lf 64342725) (lf 64342725))) (node (node (lf 3896777221) (lf 21915287568) (lf 3896777221) (lf 3896777221)) (node (lf 88621) (lf 7190827272011806) (lf 88621) (lf 88621)) (node (lf 28088907) (lf 29976772656) (lf 28088907) (lf 28088907)) (node (lf 56881) (lf 13078214245396) (lf 56881) (lf 56881))) (node (node (lf 21647137417) (lf 25795003968) (lf 21647137417) (lf 21647137417)) (node (lf 46486161) (lf 8738941534502956) (lf 46486161) (lf 46486161)) (node (lf 42515) (lf 15971283161130) (lf 42515) (lf 42515)) (node (lf 128747) (lf 15964957601828) (lf 128747) (lf 128747))) (node (node (lf 11015690987656) (lf 13763247902736) (lf 11015690987656) (lf 11015690987656)) (node (lf 16525326907) (lf 14044568262720) (lf 16525326907) (lf 16525326907)) (node (lf 114379) (lf 15971293122640) (lf 114379) (lf 114379)) (node (lf 208149) (lf 25517652024) (lf 208149) (lf 208149)))) (node (node (node (lf 43851399) (lf 216399) (lf 43851399) (lf 43851399)) (node (lf 7661178405) (lf 24452819996) (lf 7661178405) (lf 7661178405)) (node (lf 11428729413) (lf 15972885909516) (lf 11428729413) (lf 11428729413)) (node (lf 119401) (lf 11426239368204) (lf 119401) (lf 119401))) (node (node (lf 11839114384516) (lf 34142485532) (lf 11839114384516) (lf 11839114384516)) (node (lf 45438629) (lf 6556135522326568) (lf 45438629) (lf 45438629)) (node (lf 54893253) (lf 14523474927652) (lf 54893253) (lf 54893253)) (node (lf 13096848487663700) (lf 13079559568426) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 75283) (lf 17483244043348) (lf 75283) (lf 75283)) (node (lf 63794867) (lf 17477865619500) (lf 63794867) (lf 63794867)) (node (lf 45651) (lf 16383601597488) (lf 45651) (lf 45651)) (node (lf 17557085609182) (lf 12254361707558) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 12803069781130) (lf 12802238986264) (lf 12803069781130) (lf 12803069781130)) (node (lf 8740173357) (lf 14595397822536) (lf 8740173357) (lf 8740173357)) (node (lf 24418845) (lf 11703821554696) (lf 24418845) (lf 24418845)) (node (lf 198949) (lf 8176268870715454) (lf 198949) (lf 198949))))) (node (node (node (node (lf 75397) (lf 201009) (lf 75397) (lf 75397)) (node (lf 25946308241) (lf 12527371054104) (lf 25946308241) (lf 25946308241)) (node (lf 25954186935) (lf 15343269451784) (lf 25954186935) (lf 25954186935)) (node (lf 6381115388755739682) (lf 12112897269768) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 22722974341) (lf 207203) (lf 22722974341) (lf 22722974341)) (node (lf 22726658697) (lf 17070915889180) (lf 22726658697) (lf 22726658697)) (node (lf 54365831) (lf 16383592684558) (lf 54365831) (lf 54365831)) (node (lf 128747) (lf 7330600272815116) (lf 128747) (lf 128747))) (node (node (lf 41754251) (lf 23128227884) (lf 41754251) (lf 41754251)) (node (lf 50157199) (lf 8950047231737896) (lf 50157199) (lf 50157199)) (node (lf 10892384841) (lf 28363485222) (lf 10892384841) (lf 10892384841)) (node (lf 65400563) (lf 32791128124) (lf 65400563) (lf 65400563))) (node (node (lf 14588969297028) (lf 7048438636105744) (lf 14588969297028) (lf 14588969297028)) (node (lf 15988453943) (lf 8953897401511990) (lf 15988453943) (lf 15988453943)) (node (lf 126615) (lf 29981968440) (lf 126615) (lf 126615)) (node (lf 206083) (lf 8175029235770410) (lf 206083) (lf 206083)))) (node (node (node (lf 9703941) (lf 210235) (lf 9703941) (lf 9703941)) (node (lf 10276865685341188) (lf 14176638508056) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 50163359) (lf 28355622920) (lf 50163359) (lf 50163359)) (node (lf 27576901) (lf 6202226456402956) (lf 27576901) (lf 27576901))) (node (node (lf 37558923) (lf 203659) (lf 37558923) (lf 37558923)) (node (lf 10488934528992266) (lf 8948671500015646) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 31325522569) (lf 15349983509524) (lf 31325522569) (lf 31325522569)) (node (lf 12886153764588622) (lf 8600948529221644) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 10884489737) (lf 26221264954) (lf 10884489737) (lf 10884489737)) (node (lf 12868137) (lf 12530055408684) (lf 12868137) (lf 12868137)) (node (lf 13040390673) (lf 14523476500522) (lf 13040390673) (lf 13040390673)) (node (lf 33484559065) (lf 6274934884556836) (lf 33484559065) (lf 33484559065))) (node (node (lf 7656975881) (lf 6768200607888400) (lf 7656975881) (lf 7656975881)) (node (lf 16257413687) (lf 8951424037201978) (lf 16257413687) (lf 16257413687)) (node (lf 56988313) (lf 32002333756) (lf 56988313) (lf 56988313)) (node (lf 206095) (lf 13492657616944) (lf 206095) (lf 206095)))) (node (node (node (lf 51718789) (lf 202053) (lf 51718789) (lf 51718789)) (node (lf 5299825683971458054) (lf 14591099686940) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25954181793) (lf 14522663326732) (lf 25954181793) (lf 25954181793)) (node (lf 27577895) (lf 5851894561392652) (lf 27577895) (lf 27577895))) (node (node (lf 10346570253) (lf 17480957361168) (lf 10346570253) (lf 10346570253)) (node (lf 8199099941) (lf 8738939655454750) (lf 8199099941) (lf 8199099941)) (node (lf 61710027) (lf 58540092) (lf 61710027) (lf 61710027)) (node (lf 41521) (lf 12114507882516) (lf 41521) (lf 41521))) (node (node (lf 28093784717) (lf 17480559688768) (lf 28093784717) (lf 28093784717)) (node (lf 25950509713) (lf 8739491290320940) (lf 25950509713) (lf 25950509713)) (node (lf 108179) (lf 16795916888106) (lf 108179) (lf 108179)) (node (lf 66975419) (lf 15964957603876) (lf 66975419) (lf 66975419))) (node (node (lf 14864921996424) (lf 8739762410133520) (lf 14864921996424) (lf 14864921996424)) (node (lf 5660817893911712794) (lf 8739906291539008) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 128723) (lf 16386429344872) (lf 128723) (lf 128723)) (node (lf 217369) (lf 32779565112) (lf 217369) (lf 217369)))) (node (node (node (lf 70153) (lf 214357) (lf 70153) (lf 70153)) (node (lf 6587436553) (lf 17067426214940) (lf 6587436553) (lf 6587436553)) (node (lf 28642218693) (lf 28361956366) (lf 28642218693) (lf 28642218693)) (node (lf 16267907625) (lf 11701117277196) (lf 16267907625) (lf 16267907625))) (node (node (lf 14041895736452) (lf 17068644167710) (lf 14041895736452) (lf 14041895736452)) (node (lf 46488205) (lf 8948672842192936) (lf 46488205) (lf 46488205)) (node (lf 53840525) (lf 29973573668) (lf 53840525) (lf 53840525)) (node (lf 65399539) (lf 16790411339818) (lf 65399539) (lf 65399539))) (node (node (lf 47000211) (lf 34134096992) (lf 47000211) (lf 47000211)) (node (lf 32664022707) (lf 8738530559816758) (lf 32664022707) (lf 32664022707)) (node (lf 60999) (lf 29977243698) (lf 60999) (lf 60999)) (node (lf 8989227831901374) (lf 15965226037286) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 9998691925767188) (lf 20426274840) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 11122667829090332) (lf 8953899817431112) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 49759) (lf 6203737748031496) (lf 49759) (lf 49759)) (lf 207141)))) (node (node (node (node (lf 75399) (lf 199987) (lf 75399) (lf 75399)) (node (lf 25812090000) (lf 8738526533284888) (lf 25812090000) (lf 25812090000)) (node (lf 50691767) (lf 28361953288) (lf 50691767) (lf 50691767)) (node (lf 117411) (lf 18269368328) (lf 117411) (lf 117411))) (node (node (lf 27022140041) (lf 204137) (lf 27022140041) (lf 27022140041)) (node (lf 31317118601) (lf 17488066179100) (lf 31317118601) (lf 31317118601)) (node (lf 14112034313) (lf 14522128550932) (lf 14112034313) (lf 14112034313)) (node (lf 65918635) (lf 13075507345420) (lf 65918635) (lf 65918635))) (node (node (lf 54345359) (lf 17068647837740) (lf 54345359) (lf 54345359)) (node (lf 62750375) (lf 8739490753450024) (lf 62750375) (lf 62750375)) (node (lf 13040393801) (lf 14525354507302) (lf 13040393801) (lf 13040393801)) (node (lf 66973427) (lf 6203878945082404) (lf 66973427) (lf 66973427))) (node (node (lf 14429715) (lf 8737288508952592) (lf 14429715) (lf 14429715)) (node (lf 5588619561984085014) (lf 8738943413551162) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31765077) (lf 31999188024) (lf 31765077) (lf 31765077)) (node (lf 198921) (lf 13491852310570) (lf 198921) (lf 198921)))) (node (node (node (lf 18094597) (lf 203069) (lf 18094597) (lf 18094597)) (node (lf 10280714512909316) (lf 17475181264920) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8950050334534814) (lf 14527762571272) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 26511909) (lf 6202638773266444) (lf 26511909) (lf 26511909))) (node (node (lf 40705675) (lf 201607) (lf 40705675) (lf 40705675)) (node (lf 10492234942923786) (lf 12528176360478) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8177645701663940) (lf 15972888006676) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288291535) (lf 12113702576142) (lf 34288291535) (lf 34288291535))) (node (node (lf 21647138445) (lf 17480968371258) (lf 21647138445) (lf 21647138445)) (node (lf 17064489) (lf 12804933317676) (lf 17064489) (lf 17064489)) (node (lf 28105874065) (lf 29975146538) (lf 28105874065) (lf 28105874065)) (node (lf 17144231350488) (lf 8174890991509540) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9857679021583380) (lf 7050087903559696) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8739115545) (lf 7191381591232576) (lf 8739115545) (lf 8739115545)) (node (lf 63051) (lf 15352410447934) (lf 63051) (lf 63051)) (node (lf 220433) (lf 16791205083184) (lf 220433) (lf 220433)))) (node (node (node (lf 3936775) (lf 213321) (lf 3936775) (lf 3936775)) (node (lf 60641959) (lf 12530044393500) (lf 60641959) (lf 60641959)) (node (lf 25953919136) (lf 15348370793484) (lf 25953919136) (lf 25953919136)) (node (lf 64869095) (lf 11288799365132) (lf 64869095) (lf 64869095))) (node (node (lf 4830534739116168196) (lf 20426294808) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 6588484109) (lf 8950870523287582) (lf 6588484109) (lf 6588484109)) (node (lf 11687544482993220) (lf 29985161296) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 30729779) (lf 22053681188) (lf 30729779) (lf 30729779))) (node (node (lf 28097979017) (lf 27431583820) (lf 28097979017) (lf 28097979017)) (node (lf 7933290003) (lf 8950872402335788) (lf 7933290003) (lf 7933290003)) (node (lf 6128138514200037396) (lf 28366108720) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125661) (lf 8600951750447140) (lf 125661) (lf 125661))) (node (node (lf 15481371) (lf 8951418400057360) (lf 15481371) (lf 15481371)) (node (lf 25145726619) (lf 8951424842508352) (lf 25145726619) (lf 25145726619)) (node (lf 128667) (lf 5990982246471688) (lf 128667) (lf 128667)) (node (lf 217373) (lf 15968447265852) (lf 217373) (lf 217373)))) (node (node (node (lf 9808654857) (lf 213335) (lf 9808654857) (lf 9808654857)) (node (lf 14103629321) (lf 25795002396) (lf 14103629321) (lf 14103629321)) (node (lf 7473132551373956) (lf 15346760698894) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 31333388969) (lf 8174475453420556) (lf 31333388969) (lf 31333388969))) (node (node (lf 10611334667) (lf 13425306530856) (lf 10611334667) (lf 10611334667)) (node (lf 50160299) (lf 12529518537768) (lf 50160299) (lf 50160299)) (node (lf 14919441935) (lf 15349987703844) (lf 14919441935) (lf 14919441935)) (node (lf 65399509) (lf 14317315465264) (lf 65399509) (lf 65399509))) (node (node (lf 11415071251) (lf 7188076613873680) (lf 11415071251) (lf 11415071251)) (node (lf 64317077) (lf 7472305472045110) (lf 64317077) (lf 64317077)) (node (lf 114393) (lf 15349991373874) (lf 114393) (lf 114393)) (node (lf 65089) (lf 16377544472614) (lf 65089) (lf 65089))) (node (node (lf 10069198377858070) (lf 10878103600152) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 97855) (lf 17069842153548) (lf 97855) (lf 97855)) (node (lf 114383) (lf 8174062599686152) (lf 114383) (lf 114383)) (lf 204071))))) (node (node (node (node (node (lf 17925) (lf 203051) (lf 17925) (lf 17925)) (node (lf 25677872791) (lf 11565298372632) (lf 25677872791) (lf 25677872791)) (node (lf 17062723127) (lf 17070110589006) (lf 17062723127) (lf 17062723127)) (node (lf 54885) (lf 8174200038640648) (lf 54885) (lf 54885))) (node (node (lf 20573393543) (lf 213345) (lf 20573393543) (lf 20573393543)) (node (lf 14107824677) (lf 17481623703580) (lf 14107824677) (lf 14107824677)) (node (lf 20746823) (lf 28357193742) (lf 20746823) (lf 20746823)) (node (lf 17073763371176) (lf 12113434140684) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 21378702987) (lf 17477338463272) (lf 21378702987) (lf 21378702987)) (node (lf 62743207) (lf 8949634914874408) (lf 62743207) (lf 62743207)) (node (lf 32132931215) (lf 16383598451748) (lf 32132931215) (lf 32132931215)) (node (lf 64342741) (lf 27959271480) (lf 64342741) (lf 64342741))) (node (node (lf 9716662359303172) (lf 13213483677712) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 32795871380) (lf 14043226085430) (lf 32795871380) (lf 32795871380)) (node (lf 126675) (lf 16383602121778) (lf 126675) (lf 126675)) (node (lf 49729) (lf 6908254392180778) (lf 49729) (lf 49729)))) (node (node (node (lf 99979) (lf 219447) (lf 99979) (lf 99979)) (node (lf 22051) (lf 13214565826584) (lf 22051) (lf 22051)) (node (lf 34276212383) (lf 14522662278152) (lf 34276212383) (lf 34276212383)) (node (lf 120515) (lf 15961199507464) (lf 120515) (lf 120515))) (node (node (lf 7048439726935172) (lf 216433) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 12117354301576) (lf 11566103679006) (lf 12117354301576) (lf 12117354301576)) (node (lf 5911824443228325896) (lf 14523739169812) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 117453) (lf 16786373244940) (lf 117453) (lf 117453))) (node (node (lf 10876100109) (lf 13426115510326) (lf 10876100109) (lf 10876100109)) (node (lf 16378902432910) (lf 8740315387177000) (lf 16378902432910) (lf 16378902432910)) (node (lf 21274129) (lf 15352404156454) (lf 21274129) (lf 21274129)) (node (lf 127609) (lf 6274522567693348) (lf 127609) (lf 127609))) (node (node (lf 40185479) (lf 7259819748120592) (lf 40185479) (lf 40185479)) (node (lf 13081309170838) (lf 8950599403475002) (lf 13081309170838) (lf 13081309170838)) (node (lf 31765065) (lf 29980392508) (lf 31765065) (lf 31765065)) (node (lf 203021) (lf 8175853869497386) (lf 203021) (lf 203021)))) (node (node (node (lf 39129733) (lf 209815) (lf 39129733) (lf 39129733)) (node (lf 60119717) (lf 14589757504540) (lf 60119717) (lf 60119717)) (node (lf 8740696625) (lf 16385201724424) (lf 8740696625) (lf 8740696625)) (node (lf 125669) (lf 21511565324) (lf 125669) (lf 125669))) (node (node (lf 72205) (lf 221567) (lf 72205) (lf 72205)) (node (lf 61699755) (lf 12803054269470) (lf 61699755) (lf 61699755)) (node (lf 8177645701662856) (lf 28364587050) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 56937) (lf 11703824700436) (lf 56937) (lf 56937))) (node (node (lf 28089589385) (lf 14594751899712) (lf 28089589385) (lf 28089589385)) (node (lf 50684589) (lf 7261197895761964) (lf 50684589) (lf 50684589)) (node (lf 28105609360) (lf 14526160865322) (lf 28105609360) (lf 28105609360)) (node (lf 32298555) (lf 8175028430464036) (lf 32298555) (lf 32298555))) (node (node (lf 21649238665) (lf 8950044010512400) (lf 21649238665) (lf 21649238665)) (node (lf 95803) (lf 8950600208781376) (lf 95803) (lf 95803)) (node (lf 113355) (lf 16795922131006) (lf 113355) (lf 113355)) (node (lf 202005) (lf 16379155085362) (lf 202005) (lf 202005)))) (node (node (node (lf 39654023) (lf 216397) (lf 39654023) (lf 39654023)) (node (lf 8104935117636742) (lf 17477865592860) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 102083) (lf 15349981412364) (lf 102083) (lf 102083)) (node (lf 64868007) (lf 8385169370662924) (lf 64868007) (lf 64868007))) (node (node (lf 23257750149) (lf 51167260) (lf 23257750149) (lf 23257750149)) (node (lf 23801976461) (lf 17063668138014) (lf 23801976461) (lf 23801976461)) (node (lf 54893259) (lf 15346766466084) (lf 54893259) (lf 54893259)) (node (lf 125557) (lf 12254925841450) (lf 125557) (lf 125557))) (node (node (lf 7330465535302796) (lf 28496937044) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 10774259677545490) (lf 8740315924047916) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8600134121530516) (lf 14527773057072) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6885977045520137278) (lf 12116922753062) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 49102491) (lf 11565283686424) (lf 49102491) (lf 49102491)) (node (lf 17205419660442) (lf 14045642004552) (lf 17205419660442) (lf 17205419660442)) (node (lf 25475613) (lf 7328125834763272) (lf 25475613) (lf 25475613)) (node (lf 217375) (lf 16386402865212) (lf 217375) (lf 217375))))) (node (node (node (node (lf 4650039322884967428) (lf 211245) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7824008685366414) (lf 11840176281624) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062196767) (lf 17483234328660) (lf 17062196767) (lf 17062196767)) (node (lf 58983) (lf 6696731277808648) (lf 58983) (lf 58983))) (node (node (lf 27022135943) (lf 220075) (lf 27022135943) (lf 27022135943)) (node (lf 14105727497) (lf 17069842143260) (lf 14105727497) (lf 14105727497)) (node (lf 60658375) (lf 15349981936654) (lf 60658375) (lf 60658375)) (node (lf 120427) (lf 8385994004389900) (lf 120427) (lf 120427))) (node (node (lf 41755279) (lf 13217267744812) (lf 41755279) (lf 41755279)) (node (lf 50157223) (lf 7472303592996904) (lf 50157223) (lf 50157223)) (node (lf 8389164252630158) (lf 15348109172774) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33354359) (lf 27959271484) (lf 33354359) (lf 33354359))) (node (node (lf 40184453) (lf 6062589015505936) (lf 40184453) (lf 40184453)) (node (lf 8470687283) (lf 8951423500331062) (lf 8470687283) (lf 8470687283)) (node (lf 114327) (lf 28369779768) (lf 114327) (lf 114327)) (node (lf 201987) (lf 8597104265027626) (lf 201987) (lf 201987)))) (node (node (node (lf 68101) (lf 205113) (lf 68101) (lf 68101)) (node (lf 87715) (lf 14039199553560) (lf 87715) (lf 87715)) (node (lf 50165407) (lf 15348369744904) (lf 50165407) (lf 50165407)) (node (lf 8530729332999330) (lf 8177086256685064) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 3938827) (lf 202101) (lf 3938827) (lf 3938827)) (node (lf 15966585310344) (lf 7259821627168798) (lf 15966585310344) (lf 15966585310344)) (node (lf 31325523593) (lf 28358768660) (lf 31325523593) (lf 31325523593)) (node (lf 122479) (lf 8598474628040716) (lf 122479) (lf 122479))) (node (node (lf 6581131785) (lf 17068650459190) (lf 6581131785) (lf 6581131785)) (node (lf 90673) (lf 8953895522463784) (lf 90673) (lf 90673)) (node (lf 13040392721) (lf 16385209588774) (lf 13040392721) (lf 13040392721)) (node (lf 31773241) (lf 7330053738222628) (lf 31773241) (lf 31773241))) (node (node (lf 48053911) (lf 6767925729979408) (lf 48053911) (lf 48053911)) (node (lf 16930540702870) (lf 8951011720338490) (lf 16930540702870) (lf 16930540702870)) (node (lf 65385173) (lf 31193878588) (lf 65385173) (lf 65385173)) (node (lf 197903) (lf 13492657614896) (lf 197903) (lf 197903)))) (node (node (node (lf 43326085) (lf 222127) (lf 43326085) (lf 43326085)) (node (lf 10347921624810502) (lf 12804386476060) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 17070641) (lf 14521858017292) (lf 17070641) (lf 17070641)) (node (lf 64342693) (lf 15964430192652) (lf 64342693) (lf 64342693))) (node (node (lf 6044260869) (lf 26210254864) (lf 6044260869) (lf 6044260869)) (node (lf 6588487205) (lf 7261196016713758) (lf 6588487205) (lf 6588487205)) (node (lf 54368971) (lf 28366684210) (lf 54368971) (lf 54368971)) (node (lf 53841) (lf 14315164835860) (lf 53841) (lf 53841))) (node (node (lf 23794621065) (lf 26222837824) (lf 23794621065) (lf 23794621065)) (node (lf 50684561) (lf 8950047768608812) (lf 50684561) (lf 50684561)) (node (lf 109267) (lf 15972893773866) (lf 109267) (lf 109267)) (node (lf 128699) (lf 16789594468388) (lf 128699) (lf 128699))) (node (node (lf 7610840062175368) (lf 8950593766330384) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8202774059) (lf 8739768852584512) (lf 8202774059) (lf 8202774059)) (node (lf 128735) (lf 16383609986128) (lf 128735) (lf 128735)) (node (lf 211225) (lf 27938289720) (lf 211225) (lf 211225)))) (node (node (node (lf 43855495) (lf 221519) (lf 43855495) (lf 43855495)) (node (lf 5513169417) (lf 17066889341980) (lf 5513169417) (lf 5513169417)) (node (lf 5840188786643076100) (lf 16385202773004) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 31773257) (lf 6204150601765900) (lf 31773257) (lf 31773257))) (node (node (lf 14038137640068) (lf 13216058474526) (lf 14038137640068) (lf 14038137640068)) (node (lf 45438605) (lf 6767241756432424) (lf 45438605) (lf 45438605)) (node (lf 28105345677) (lf 15348108648484) (lf 28105345677) (lf 28105345677)) (node (lf 25579378755668) (lf 13491876431914) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 13380115) (lf 17483252431956) (lf 13380115) (lf 13380115)) (node (lf 49112723) (lf 8953896059334700) (lf 49112723) (lf 49112723)) (node (lf 45639) (lf 16385212210224) (lf 45639) (lf 45639)) (node (lf 17557085600958) (lf 7330603762476070) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 8194897421) (lf 13214557419544) (lf 8194897421) (lf 8194897421)) (node (lf 8740173341) (lf 8951425916250184) (lf 8740173341) (lf 8740173341)) (node (lf 58043085) (lf 21510518792) (lf 58043085) (lf 58043085)) (node (lf 199973) (lf 8388200543854660) (lf 199973) (lf 199973))))) (node (node (node (node (lf 83589) (lf 203057) (lf 83589) (lf 83589)) (node (lf 25946305169) (lf 6768201681630232) (lf 25946305169) (lf 25946305169)) (node (lf 50691771) (lf 14518904167432) (lf 50691771) (lf 50691771)) (node (lf 118501) (lf 7330462296989704) (lf 118501) (lf 118501))) (node (node (lf 27017941637) (lf 209251) (lf 27017941637) (lf 27017941637)) (node (lf 31317118629) (lf 17483234322460) (lf 31317118629) (lf 31317118629)) (node (lf 60657287) (lf 16385203297294) (lf 60657287) (lf 60657287)) (node (lf 120523) (lf 18806239244) (lf 120523) (lf 120523))) (node (node (lf 54337163) (lf 23110649388) (lf 54337163) (lf 54337163)) (node (lf 62750379) (lf 7191378370007080) (lf 62750379) (lf 62750379)) (node (lf 13040393805) (lf 29974097958) (lf 13040393805) (lf 13040393805)) (node (lf 66974455) (lf 16381584137284) (lf 66974455) (lf 66974455))) (node (node (lf 77335) (lf 7189176125509648) (lf 77335) (lf 77335)) (node (lf 8470160935) (lf 7261199774810170) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 28374507576) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 207763) (lf 22832771114) (lf 207763) (lf 207763)))) (node (node (node (lf 18092549) (lf 212283) (lf 18092549) (lf 18092549)) (node (lf 10280714513697314) (lf 14588955371544) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 66944695) (lf 29966235656) (lf 66944695) (lf 66944695)) (node (lf 27576869) (lf 9776971914252) (lf 27576869) (lf 27576869))) (node (node (lf 40704651) (lf 214393) (lf 40704651) (lf 40704651)) (node (lf 10492234943190562) (lf 6556821374921758) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 31329723081) (lf 14526155098132) (lf 31329723081) (lf 31329723081)) (node (lf 34288293583) (lf 21512091662) (lf 34288293583) (lf 34288293583))) (node (node (lf 9575653213215756) (lf 17067437518906) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 17064493) (lf 8738254339730476) (lf 17064493) (lf 17064493)) (node (lf 21271057) (lf 15348110221354) (lf 21271057) (lf 21271057)) (node (lf 17144231350488) (lf 12116654317604) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 7656974857) (lf 7190413076100112) (lf 7656974857) (lf 7656974857)) (node (lf 7664849433) (lf 17067426234426) (lf 7664849433) (lf 7664849433)) (node (lf 65385113) (lf 32804497468) (lf 65385113) (lf 65385113)) (node (lf 211217) (lf 14317294483504) (lf 211217) (lf 211217)))) (node (node (node (lf 51726981) (lf 204101) (lf 51726981) (lf 51726981)) (node (lf 10351222038742022) (lf 22573764636) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25953919136) (lf 15347297047564) (lf 25953919136) (lf 25953919136)) (node (lf 29150759) (lf 5992632050796556) (lf 29150759) (lf 29150759))) (node (node (lf 10342373893) (lf 13216056901656) (lf 10342373893) (lf 10342373893)) (node (lf 6051088909) (lf 8950045889560606) (lf 6051088909) (lf 6051088909)) (node (lf 105037) (lf 29980442686) (lf 105037) (lf 105037)) (node (lf 25303558692912) (lf 7331425980283924) (lf 25303558692912) (lf 25303558692912))) (node (node (lf 28097979021) (lf 17480969944128) (lf 28097979021) (lf 28097979021)) (node (lf 25950507665) (lf 8950597524426796) (lf 25950507665) (lf 25950507665)) (node (lf 109141) (lf 14523746509872) (lf 109141) (lf 109141)) (node (lf 65922747) (lf 16377276037156) (lf 65922747) (lf 65922747))) (node (node (lf 14864921995400) (lf 8950868644239376) (lf 14864921995400) (lf 14864921995400)) (node (lf 25684698795) (lf 8951012525644864) (lf 25684698795) (lf 25684698795)) (node (lf 108187) (lf 16386432490600) (lf 108187) (lf 108187)) (node (lf 211229) (lf 14319173532728) (lf 211229) (lf 211229)))) (node (node (node (lf 5509489161) (lf 217429) (lf 5509489161) (lf 5509489161)) (node (lf 14105727527) (lf 17479744648220) (lf 14105727527) (lf 14105727527)) (node (lf 27567426181) (lf 29972569102) (lf 27567426181) (lf 27567426181)) (node (lf 6489412817325690920) (lf 6696731814679564) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 14041896524420) (lf 17476666063902) (lf 14041896524420) (lf 14041896524420)) (node (lf 45435533) (lf 6556822717099048) (lf 45435533) (lf 45435533)) (node (lf 58038925) (lf 28362962980) (lf 58038925) (lf 58038925)) (node (lf 64349909) (lf 23664291888) (lf 64349909) (lf 64349909))) (node (node (lf 47003283) (lf 34142485600) (lf 47003283) (lf 47003283)) (node (lf 8527424342803602) (lf 8949636793922614) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 36375) (lf 28366633010) (lf 36375) (lf 36375)) (node (lf 65145) (lf 13078997006374) (lf 65145) (lf 65145))) (node (node (lf 9998691925767180) (lf 17062862796824) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 21723960603692) (lf 14183617829964) (lf 21723960603692) (lf 21723960603692)) (node (lf 48719) (lf 11288262494216) (lf 48719) (lf 48719)) (lf 197927)))) (node (node (node (node (lf 83591) (lf 202035) (lf 83591) (lf 83591)) (node (lf 13215790084240) (lf 8949632767390744) (lf 13215790084240) (lf 13215790084240)) (node (lf 25954184863) (lf 29972566024) (lf 25954184863) (lf 25954184863)) (node (lf 120551) (lf 14311925772296) (lf 120551) (lf 120551))) (node (node (lf 27022144137) (lf 207209) (lf 27022144137) (lf 27022144137)) (node (lf 23800924809) (lf 6415121812836382) (lf 23800924809) (lf 23800924809)) (node (lf 10890807817) (lf 15346762271764) (lf 10890807817) (lf 10890807817)) (node (lf 61707947) (lf 13487825778700) (lf 61707947) (lf 61707947))) (node (node (lf 7258857692533894) (lf 17477875334188) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 62738063) (lf 7262021992618024) (lf 62738063) (lf 62738063)) (node (lf 21274185) (lf 15349988228134) (lf 21274185) (lf 21274185)) (node (lf 64874167) (lf 11429459545124) (lf 64874167) (lf 64874167))) (node (node (lf 14433815) (lf 8948394743058448) (lf 14433815) (lf 14433815)) (node (lf 5588619561848556566) (lf 8950049647657018) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 23374361) (lf 32002333752) (lf 23374361) (lf 23374361)) (node (lf 201993) (lf 14316489177130) (lf 201993) (lf 201993)))) (node (node (node (lf 9710085) (lf 205117) (lf 9710085) (lf 9710085)) (node (lf 45437605) (lf 8953893374980120) (lf 45437605) (lf 45437605)) (node (lf 98881) (lf 15352396292104) (lf 98881) (lf 98881)) (node (lf 119525) (lf 10189288777740) (lf 119525) (lf 119525))) (node (node (lf 44899979) (lf 213919) (lf 44899979) (lf 44899979)) (node (lf 49109675) (lf 8738252460682270) (lf 49109675) (lf 49109675)) (node (lf 7614145052117128) (lf 16383594257428) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 66969319) (lf 19074674702) (lf 66969319) (lf 66969319))) (node (node (lf 23794622093) (lf 13769707917376) (lf 23794622093) (lf 23794622093)) (node (lf 12866065) (lf 8738529217639468) (lf 12866065) (lf 12866065)) (node (lf 28105872017) (lf 28364535850) (lf 28105872017) (lf 28105872017)) (node (lf 33484820696) (lf 8385997225615396) (lf 33484820696) (lf 33484820696))) (node (node (lf 9857679021583368) (lf 7190825392963600) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16257413657) (lf 7261750335934528) (lf 16257413657) (lf 16257413657)) (node (lf 38427) (lf 15971288404030) (lf 38427) (lf 38427)) (node (lf 214291) (lf 8600953361059888) (lf 214291) (lf 214291)))) (node (node (node (lf 10228231) (lf 214345) (lf 10228231) (lf 10228231)) (node (lf 24606232199) (lf 12804923349020) (lf 24606232199) (lf 24606232199)) (node (lf 25953919136) (lf 29967282188) (lf 25953919136) (lf 25953919136)) (node (lf 61198023) (lf 11288800413708) (lf 61198023) (lf 61198023))) (node (node (lf 4830535838627795972) (lf 26212352024) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8200149517) (lf 14177443814430) (lf 8200149517) (lf 8200149517)) (node (lf 5984022775292528652) (lf 31999213678) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 64349875) (lf 14315704852516) (lf 64349875) (lf 64349875))) (node (node (lf 28097987217) (lf 17069861826636) (lf 28097987217) (lf 28097987217)) (node (lf 15450533427) (lf 14179322862636) (lf 15450533427) (lf 15450533427)) (node (lf 6128983214411523092) (lf 29976721456) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65661148) (lf 6204154091426854) (lf 65661148) (lf 65661148))) (node (node (lf 15482395) (lf 17061789089808) (lf 15482395) (lf 15482395)) (node (lf 33737762475) (lf 17068231540800) (lf 33737762475) (lf 33737762475)) (node (lf 8811378329097370) (lf 6202088480577544) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 220445) (lf 14319978842172) (lf 220445) (lf 220445)))) (node (node (node (lf 4757210232804084740) (lf 214359) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 7663276581) (lf 17068231524380) (lf 7663276581) (lf 7663276581)) (node (lf 8036082504795268) (lf 14522663851022) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 33481411241) (lf 8385581687526412) (lf 33481411241) (lf 33481411241))) (node (node (lf 10611334663) (lf 13216730873896) (lf 10611334663) (lf 10611334663)) (node (lf 46487183) (lf 8949360036965416) (lf 46487183) (lf 46487183)) (node (lf 6020685853485732934) (lf 15350793013284) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 127733) (lf 23932729394) (lf 127733) (lf 127733))) (node (node (lf 11416119827) (lf 8947295231422480) (lf 11416119827) (lf 11416119827)) (node (lf 64309909) (lf 13218592358454) (lf 64309909) (lf 64309909)) (node (lf 111303) (lf 14526162962482) (lf 111303) (lf 111303)) (node (lf 33342017) (lf 8177090283216934) (lf 33342017) (lf 33342017))) (node (node (lf 10069198377858062) (lf 8947708622027800) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8740697655) (lf 17482160586828) (lf 8740697655) (lf 8740697655)) (node (lf 130783) (lf 6203875186985992) (lf 130783) (lf 130783)) (lf 207143))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83ac8ca24160e78359bc61fc9c2e712889682b9c6602b80a67169bd60f88ab21fd907a3c8915e3958de182ee0ae70da0ba838c98e029870982ec4521fc9c2e7128896176a0ba70860df32d8d0d836c8c62398dde458d0ae451916182ec79e82ea06781987ed835c09e17b898d833c63a715498f115898d82bdc4a82b85da83360d345e9029833e0ae32787f270b845612486fe1bd8026017809e6f59c3e70d9bc60f8889683384561e39139833c4520b787ea41c907a3c48f2240d8f8e3e5830a1c7876e71595da20b95dd82bcc9e1fc9c2e1159c22113a0ae12486fe1bd809e6f59c3e70d9c4a6f188961e7a09982bdc22712a0ce1e7a0ad833c5ee6f19c4a708844e1fc9c2e1bf9bd6227a099832d1763fb60c73c88ff5830d01a44bcc2a3cd912d82ec7f282e9c2d82fcfee45d90250d8c3621d760bb82e85ee6f160bb05885a615a60833fc8dc745e90091fccdc68208dc682fa0ba1fc60bf113a05182ee05282cc79671247f31798dc614984561fc8026263cc9612447f326385e6371852681a9c5a82c9c6670f84561fc809e1248c8a7178e5a6f58ab231c80822318de24588f2642b88e66f889ae0a981dd824e0921fb47f36f1898e6f585e6371852681a9c5a82c9c662ac8c7270f9c4a22083e232587f241e8f224578de23938e5a717a0b73308d0d82ccdc6149898e6f585e670f8456327849202786f66f19c3671283e20b787921c788821b090363c490721fa85b2814c5f67084dc73719c493e5c2de1b04dc73e59c563719c66814879282bc6f670d60537028f96715a0527089c3e2208726112860217f9c626f38cae03084ae3fd8f22422a0a73b28825827cf2641060531799c3e3e59c562209c0a1c98dc67198c9e112898e6f584561e5a09a6f1809e12484d215086f67179c3632a82de814609b0f8816216c87ea824c56a819e09641c60531b0903a3c68ff21284f977128dc67198c9e702844a2639bd61799c3e1158f9617e9c2216c9bc6027849215086f67179c3632a82de1c8879e1b0903a3c68ff2134a05a41dc6126f34f97814a09e8198dc67199c0a1799c3e1bd9c361c8879e599885259d4dc7702898e6f585e61158f967128dc67178542322a06a1249c5a017809e2aca0926f14ddb8258f45371dc3e3968c662639bd613d8caa41d8cee24ca0a637891623c990ae4578f2241e8dda70d8dce371a09982ac8ca02b8ca223f609b1798c963568d263639c61371c98e6f589ae3719c5a23180822394dc7179898e6f5845623280ae32889022f7a09a3718ebd829caae2ac9c5a828c8ca02b8ca224050771799c3e3968c663769c362639bd611591363c690764568de23758aae2ac8db271688ca02b8ca28268905827c5fa708609b712871a27a9bc60f8a0521fc87f61e385b21bb9c22011913b34c85953e5dc0a2639bd670f8f9613485427178c663968caa8268aae2ac9c5a23280ae328890224c8cee44e8f26417a0521e1609b7028f961509c5e32a9c3e39684d2112a09e31991563784f972639bd61799c3e81a9c5a31c8ab28269c5e396a0a23784f2f3cb8f95828c4f632a844a455a09f3c48fee128609b2639bd6179a06a7168ab2020845632284920279bc6712a0930f8a091825d17640160937128c722319c3e8148e56378915e4588f223c9907a42b87f623985b226b9c22823cd323564ddb112898e6f585e670f82de36e87221b290363c49156823a06a7168c722ac8e56376608f70f87221128dba2639bd60b786ca40e8f1a3fc84d21509c5e32a84a1263c5e611580a6325849215086f21bf9c5e70d9c66319898d822cff2821d17a40e60831819c5581fc45200580b61b2871a133498f36e84522639c3d81ec2a66f8498f13485261509c0a71787223968dd64558f123fb9036263a07700586c981cc5f67024f574418f5581bcf4e42ad16a42a606b11580ae3288491819c8aa6f860631c89c3d817d16a3f84d3f34f818616551273c8912630a605b11380c212960573dba04f4618fc143fcaf23f2917243f53974e58a6e295a04d4e5e0568138a324e560572988a4e5f25faf8159fae2229f9d815c8922269fb5814dc4a2269c3d813d3a228f9391812c0be32a84a5430c55e1538c8a3424d1b45490c1345cd1a30b8d15804cbfa8045ac705c85ce07658cb6b29ac62cb4eb363298ce2cb4eaf3ac8eae31760470d5841e0f28059810c8961e0498f32a84a9260c98e2bf898180fc8ca2b08c9a241603b2da83a580dcb6a0ea603345f90e580bcbd62ae83e643aa02b45c8fb5809cbce0f98c06808cfb245f910d807cbfa246899e29d8a15806ce9e805c57e1f360132468a1d803ceaa3b8600b6ff9c2613d9c31462cfc24618f9d1f1cb6e0ea43af3f4911e462439b0eb8b060e647c31f18bba1f043570d583c610760073208d09800cd427ffcd4e3175ffb7fe94e61f694c57fec7de1f996797fbcbf60ed9fed7fdcd463548c5d7fcc3ce1055fef2029feb0cf83f905dc16e05d8bbd7f9c44e1e5856d) (ReplayFast.packedGroup 6 0x11a8906719614b1bea14941fd14641f617337f8e923af616f059857182bccae82b616b38d8b663418e79859c00e6fd85f617e9c0a71584da841616345d8fda11d615f2f88ebd84bcfee401a12d856c00e6fd85aa1119fe615a9c62059861a6f3615730684ad854e0963f650b344190b1853c00e6fd85c2712614b31d9c65851e0ca3f661430039bf6111861683d856d84fc1ea84ec9d627b8bbd84ac00e6fd85c284a9bc584dc5c216a9bc6708a12b05c8d3284a613303084ad84bc79615b856a306801212b612b1738595849c922016611f2318ab2238603f059a03d846c03a1bb60cf059a0cd7f9cd227f9610f0f8a0bd833c00e6fd85b6111857280f8d221e5a0ce7184907323800e6fd805e021807e01d9c5a6f59bc62328ac224160f31118c7611b60bf057824a06d60b33f8916a41e87ed80fc4461678569459c4da70f513b70b84fe70f4f371b18f1b1c79c3d3a0c0e21334c1702aa03d1fccf36459400f0038c1614b9c5e1fc8da270b4e7339c8b023a04f130f583d20164ed31138796221a099377c0b6016400f44e9c0a708844e0038c161349c3e3778ed270d87221288ff23c6900a40e9c4a1e7a112308856d3b4cc16134913a708844e70287f23779c3e3b49c561c984a23fb8f1241c9c2e223800e82ca1193b4c6f661f845630587f21578c8a82f8cb6349a10e3b4a0623564ed32ec8e963b48c5e36288ce1908a1582fdc621fc8d9a70b60af1138fee40184a681dc01215c4f4b45e8f49377cc1611f8c161209c4a7028cae7188c1a44e9c22113800e377856e15ca0b2059a0f27154f233bb8785377c7f270b9c3e2258dde3059c0a44e9c2211384d2401900a3c48f1a4148ff21e1849e0048f2270d86f63959c65377d13a70f8c1a7028cae71887267159c22113800e3778f124018572059a0f1818cbe63af4ddf1fc9c2e70f8c167029c4a225a0be6f58dde00384d240990721a1a0ae09083e20769bc53d4cf1241c87ed377cf52307a06270d80261fc9c0a0038c161349c2e70f855e32286f21bd9bd67129c66225a11e4018f12409907245586863d48c0a32b9c6281d9bce0928dde6f160af1fc9c2e225800e1fd607744e9c2200387f270b816a1909bc671583e282b4f531fc9c2e70fa06270d8c16712889644e800e134a11e4018f1241c86f26f5a0767029c228169bce05a8f51847e076056913a7029c22113800e30584d215a857282c8c1a3489c56816a103718a0f31909bcd81de06270d815a009913a1fc9c22113800e70b8fee3fc8f123c69072455900a15c8c0e3088c961bc86f670f9bd67129c662258f52377e0f23776063056913a708844e003a0623fc8f1a402856a1e79c49818c15a3c8913a8184f2344e9c0a708844e0038c161348c1a3078572402900e3c68f2270f8ff240f872281d849d818dc0a708844e30584d281884a183dcd2271860bf1bca06270d513b1fc9c2e70f913a2259c4944ee102715a0f68409c568439c3e115a11e1c89c361eb913a70f844a0038c1613487f270b817205f9bc66f3824a1a1a0be1ed611f8409c56843800e1fc9c2e847817205f9bc60b29bce092934620e9341847c44a8409c5670f8c16134862a6f387b63fb8f12847610370f8c16134a1263c48fee8406127409a11e0038c1613487f270b817205f9bc66f3a1230928685847d072843845634c8596003878e846c7ee71261170f487c9844c44a1c886c5843c47e30547b784180c271587b6129610b3fb917640986853c5cf1600760fb45a907940dc44a12884a61cb80c2715862a6f3400f1668c161fc9c2e1159c4a16f85a26f19c2205c8d32165878e0039c661bf86f66f59c3e70d82de40da0fa70250371148c1613487221b0903a3c68ff284184a271587b732b862e718400f1669c4a1fc9c2e1689c2216f9bc670f817234c8456165878e30584d20038f123fb90361ed9c361eb9c56840e1068409c09841c44a1c984a21278cae0309c6218c9bcd840cc161fc9c2e83ec52e1899c5e3649c611edc45236ea0fa1b1400f1fc9c2e225987a05c8d3283f9c5a31c88c6115809e165878e0038c16134987e41490a207a89ae27b89d683988e66f58aae1bc8e9e70d8bbe0b987b60ca9c560d9871e1e0400f30584d2000800a00380826f586fe1bc9c6670d9c3e31c8dba1b3903640e8f123c691563fc8dd63969c5e14b9c0a1c8849d83fc09e27a81e983ec71e1c89c5683dc61e70260f32ab8ab2716a0ef232890727a8905839c8c631c8ab223949e72d68acd274c9e62748bbd305c7f270b8456305859a32584920279bc616f9c4982ed17640d60af22187961fa4c173059c3d3c9d03e45a900d305dc4a82b9c661fc9c2e225a0d66f18f263038c1631c9c5a81a85da708816215c90063c490723d49bd61bca0b93d4dbc671283e21fd4f27325a0d66f187f270b9c4a225a0ae719a0ba839898e17686f27089bd611381620f880721fd907241e907e3c48f223c990064578f5215c81c230889ae3778aae2ac9c5a)) (q (ReplayFast.packedGroup 6 0x6f39c0a356872e03089ea12b9bc67128fee17087922228f513f8d03624187b671580e270d800e6fd9c221e88fe26f3860a70290061cb900e45a8ff5401c7b671580e270d87a244e4ff730484464014fe31ed9c560389c3670887a25769c620039bf640d8446059857a403900a45a917a70f8ff64218eca3f855db40d890630287b671580e270d800e6fd8446180860e1869c227029bce1e8872e030816612ba08215e50371ed9c560389c360039bf61118c1a3c69c0a1cb903671886021869c226f387a203084ae3fc917a402913b8569c4940dc0e270d87b67159036422c79271250370039bf61118f1a7028c1a0389c361ed9c561cb8d2270885fe6f380c212b8ff245e903a30886c53c6c5f6183a0f670849071ed9c560389c362418f1a1ed9c560389c360039bf611190367188602183861a7089c0a6f387a2030816615e900e45a8ff6459849d40dcc1e1ed9c560389c360039bf61118cae70285f61829c226f387a2059857a403916a401d03e1b14fe31ed9c560389c361c7a1662249c221e88825241c9061ed9c560389c360039bf61119c4a1e48fe216a85c27089bc617f85f61809bce7029c62030872e12b8fee3fd917645a8fda422859a11da07a6f584d21ac4fe30389c360039bf61ed9c561e4844611e8fda45d8fee401856e5779c2270285fe1cba1326f34dc312b801215e47b71ed800e6fd913a37087b70039bf611187b67028606187863a18d9c2e7089c626f3859e85f900e45a8fe285d47b771287b6708800e6fd85aa1ed9c220039bf685da17a3f69bce45d864282b9c611edc0e270d800e6fd85fa18b9c2e7188cae40d8fee45d8fda717a175038c00e6fd844670f80e270b84fe814987a3f691763fb95da702a076715a0b2708862a1ed9bcd82ce07671595da702a05261e8fda45d9c3e0039bf60389c2e13fa0ae85ea10181dd5da702a05261e8fda45d90063fb9c3e0039bf60389c2e13f84461c9a106128849e7088c1a81d60a72d98e75576d5da715a05261e8fda45d90060039bf6111861e18e86368609c21814c0e270b800e6fd9c5f16d9c49576dc3e0389c2e22395da118a05270886226f39c5e8249bc5717dc3e0039bf60389c2e13f9c5d824cd3205c85de16560530389c2e0039bf6167987a3f69176401a05218f9bce8339c49814dc2e3669c61717c5ba092987a1a1987f8348fdd576dc3e0039bf60389c2e1e395da715888e71285b682c987b70f800e6fd80e270b84fe85d55db1e387ae70f800e6fd9c4a0389c2e708859e22584fe57650770608bbd038c46261e80e284d9c49038c0e217e9c2241d800e6fd86061849c0a85e9bcd61ed076038800e6fd878e1eb9c2271285aa85d8fda45d900685050770388dc370f800e6fd84da1819c0907bcc8e3af40e37128dc2038a14e6f1800e6fd987a61f85aa70887ba1efa13a81e80e28539bc641d9c3e0039bf61118172078805e0289c5a31e85f68599c0a3fb84da85841e7079802607b40e337086d20385bd721fa0a5577c5f68569c21504e0fa3f840e30388696038887e370878e5049c4a576e0b285d54131e3907670f84620039bf6136850e7029c5e33084ce17d869e0088036708a052403900645a91763f8907221f878e0039bf61119c4a1fa81da6f180760f8847a8529bd5038dc5641d9c3e118800e6fd987a61f94125769c4a2209666577876e1c987721439416702969a7178b6e33084ce18380e20379c622cb8e2e3b2969d81ccb6e0e9605370f800e6fd84461369c0a1829bce0598569576c6d237054133709c5641d9c3e5049c0a1c986d270f88925995413134a12e7088dc21e3800e6fd844614d9c5e31b860e7188d2215b900e45a8fe211b4dc3715907670f846237084d2712888284da1763f691763fb869659d87968244dc38149c5641d9c3e118800e6fd844657684da81c9c0a708860a6f38166712888284d8796504856a1db900a183917a718908682947471188dc21d1a11a133612b3708e75576dc5641d846284a9c22712a1361e595d984ac46284ba12a71260537158462712a136814a18e708a12e81cdc3e0039bf6136a071863c46284d9c3e22090760039bf6111987a61f879657684da1439c0a7178cc21829bce059856a183900a718917a421a18e1c6a0a5863d5da1189662133877200e80e2037967e1bb8b6e862cdc22cb60531a58462712a13670f9c56220907659d8796708a052134a12f85d8fda45d8fee84b605370f9076118a05284dc00e84d9bf5814c8820039bf6577967613687968149c09861cc7e3308536343612f8599c3d824e166708507741d85d2708507770f800e6fd859a8249c0a136a12e85e907582bcd2282b609370f800e6fd9c4a166844618286066f39c56059a091860dc626f3a17f348a16d85dc00e6fd844685d60932208796824617b030844685e84a63028c1a11ba15285b617b1118fee3fc917645e8fda402846e303a16d84bc00e6fd84da16684467158726712a12e45d8fda85de0f2) (ReplayFast.packedGroup 6 0x23288f5240c8ca2404dcb2a98dc90bccaaa0bc44931158491133c45a1334ad72a78ad52b2ca9e2b24ad32a78ad123ec8ca23e48ff23288fd285cbfa28545971178595286cbfa2864a132fe8a11287cbfa2874a232fe8a213bacbfe3ba4edb2ff8ed93b8cbfe3b846ef11886ed106cc02106441330084117fccc027fc441730084153b7cbfe3b74ee72ff8ee5863c85686360af38ea0ad824c45e8244d3f1178d3d0d5cc020d5626f3368e71107cc02107626b1fea231899c3f62df8a01898c91a29f89893c8c3362d28bea0dfa0fa3c8625f3bd969d896c08a05062570ad8151894cc4234350833909081893ce92209624b6f09cda13e9d450f2cc020f262472578b2d890c76e0cd913988fcdce39c50bb42e90c988ecc8a344620b2ff8eaa88262373738e75439d0e625262332fd83320fe622f2f583027164e9b3a68e9631750bf45c90bd868c0fa1dea1a188acc5e40e8e2a39b61ff87f88a53efd09e3ef61a32f583020dc918a716503f45a903d3e9cfa65a5614b45f90ca2714ac75a28a9e37e89da2b14fa7868941687295de2fa8bce2d2a22a2d78b665a496860c080fa2998ce63c8911245c90be3e9a14988ae1ca3bd969e889ce2e87a61a3868a1ca888ce2e887cb6e87a61a3868969d886ce3639f621737f8e7181ecc022468a7e81e4acf2d88acd209cc0221c8825884c1d20164abb2a58ab9883c1a60fb620b2188edd881cbd60c09139880c0f609c61ff3ec909587ec90e25447532f68751578d5e20de96ca0bd8fed87dcbe286f61f32db8e7587bce3687acdfe39d61e71158705878ce2e39d61df2368949876cbe62f8968a2369691871c70687187093cac01e4418f292b3ce162b361d731f8c5d874c3320de5feb2fd88227fa61cf2a582f62af61cb8709695871c0a612461c33c096993ded09e3de50d346190d186fce9e86ecdfe3af4ae73a79bd50e0c08a07643730e08ae60dc509b83d90992b8cae62b8873977dca9e77d4f1b2a78f19453d15245361b72c18b2a39d61b33bc969d279ca9e2f88e1627961af3bea1a186ac21e11061a72cf95e12b3ca9e2f88acd866c34a300842210483aa0e8820e866600b7b5852280261a33bd9695867c3025a48fef37f8fed866c31604361970c083e980acbda0698fa680a83e5864c3260c68059863cc020d783ce10761832c98b221d5475306983e51d3c74e2ca8751834ce466fd500b402a0d21a161772e48b961f2412304da035043c1220438059210cbfe3a48e462108edd41bd17e41b61672a588da2ad50474619045857cd7257a50f746190f62bc55eb38e8e4231750db45490d9579ce1685755e30c08379577d5e257a8f025794eaf30088667fc4acf0c88acd1baceae21487ca1f386ea57761633308d11856ce963af615738d8e75853c69e22c614b254a1432bb837557ad5ea5785c5703c837557adc563bd95e984bcc0284b61370f1805984ccb4229a8c0584bc8327fc4fef2a78fed846c2268074fd74278fd5841cbba3af61033f28732412d17241260fb444a0f745c8fa5833ce3238a8c5d6f1ce9e3af515f45a915d3a9c3362058ea53f0dbc63f04ea72d28bea0ef81560fe4ea33a98ea231760b301181e982bcaa63a88dc9715ce2e2ff8dfe3a49c563b6607b0888a1581dca9e2f78acd814ca9e2b35df723a8ac5719de062259df5718ca9e2b1511b4479119717cd262415c5b0ee87de0fa518b3ec8fa1401c3b60cc90060fe41574628379054c1520088155715ce7639c8b6670fccb670dcc7e3445c2f35c8d7e3175c231b487c1702ce2e6fdcbfe3a48edd6f5c6d21f25bcf2db83a16f1d18644243cb0f2820e104513b2cf8a9644e5183461918161ec2460f955df1638c5d576c69e22f516725590e743990bb45f90b943ad17243a513b2af837a422d0e645f8fa1421ceaa38b8bfe20d8edd420ccb63b6504339d903b3798df63174fd34478fd13ecd17e3ec50370ed9fee401c3ea3fdcfc24618fad3fbcbe22d78acd3f8ce2e3d4ce0a3cdcb5e39d4f232d28c0511cc08611c4f1b2f788ea2b24e833348cce2cb48273918edd15ec45a3348e8112bc4ae70b800e6fd9c5e15e47b702681e915ec57a12b9c2e1ed9c560389c360039bf670f871e13f888e85d8fda3f7917645e90824158f222094dc331f8d0d318cc82343490731f8d5915ec7b671580e24229c3512bc7b671580e270d800e6fd84462419c6631d8dba15e87a270885fe17d86026f39c0a71880c21cb8cae12b8fee3fc917645e8fda40e86ca002916611d457b0389c362419c6636e800e6fd87b671584463189c223709c0a1828f1a6f3816615e900e45a903e3cd4dc33189c220389c362419c6636e800e6fd87b671584461cb86c641091463fe90123d49bce1869c623488cae3704f5305980c28558579318c0e270d89067198dba0039bf61ed9c5611185fe17d86026f39c0a718872e0308cae1b1a08a12b49071ed9c560389c360039bf611190362418c623028c7a7168fe217f85f61748d32))) (q (q (ReplayFast.packedGroup 6 0x444a04e83d820e556833289780ea0dd420f0c9921e488820d0a4e0fe0749d9e45d969250596962d28fa64879222530a0da444a0f60a49be20dd81120cb833255683ca864429350596960749e0e45d969283f94c2836911242f910a8138b4a2fa8fa603a836a897955a2f88b5e3829dae5a199b671888d60a490f62528e1a3368e790a4d6863828b5e24ea0460a49e3183fd6963c0a0fd863c6d60bc60ff0bd91765a48fee5a651775a594162d2a18e45d9e0e2f18c06443a03283f51775a5969a45da18e2f194162d281d23e99be2301813a44391125a1a03242fa0f62af83763738aee45b51775a6a18e5a58bc65058b4a0748fa6487922203a8c06443a0322af8aba37388d645d96862509e3233d8cfe87690673a68ebd1fccfa61348dd61e187f2419625f0ed911e0fd818e07c82c586cc99e284618f5058302530616f2df8a01783c1d278361333859c61461cad682a871530ace923b848732f6830286988da46143633ca8c29038c0e20038705083e1b20d788723918362450820e86441d3074a1c9422d08a0dd44bf12c875d0d8c4be0d860ff3958abd81fce923b6604b26589fd088c6f214b8759074d69681f82be0ad822207494c25058b4a836911242fa0f68128b5e3e982f659d8bde3828ad2235a09a5a1a0aa2558cda15860db2f3a27581fd69653081d281f82225058b4a89d911242fa0f6836a04b8128375836d41653081d281fa27644490be2d282222d78fa60bd96762e38bde3828ad22359dae5a1a0aa253870e242890e038968e0a18a1576bc13a3419dae2624223088969524dcb5e39c8293718a05233f8291088c1d20888b5e3e98dfa8268e7233f8fee2f88935826cd0639c604b3e994162bb83365998e0a2f8a16a8129685088d4c207482225058b4a2f3a27644490be80bcb5e2f78a8229e96865a3890e80b604b2d78e363829c6239e88d63368949088d4165a58b4a08849370a49c6123acb2239f429302a88fd088d4c207488ea505a07e89d910e42d968a03a8fa681296860888292826890a24d890e5a38a1626489b9826e09a89d42233e981d203a94c281f941689d910e42da04a5a188ea10d968a836890a24d890e5a3822228582ca264818e26f60db3e981d2530a07e505a2768129686826d11242f8b5e3828e72336894a2358be2718604b2d78d062628b2237e8e7923ad4c2074a07e03a8fa650588ea5a18b52812607f2f39695812d69603a8fa607488ea5a18436811941689d911242f8bde2d7a02f3829c62235894a336a02d811c90a243968e088899e285602f37e8e7123ac8ea45d56772d782f6382a051461d08a2ae41d35a581d253094165a483022f58b3e3e9a276443911280c90be83d8abe0dd8dce2bb8336599a16a5a1916f89b8951074d4c250596922f58b3e03a81d25a291860af96765a294165a483022f58b3e3e9910e80c8aba2af916e2368dce5a1a0272d98d062619daf2c88e79461d4c250583022f58b3e3e991862aea03244396773019695461c8d623691765a141d353094165a483022f58b3e0748a8229e969610d96865a3a276243910e80c8abe37396760cd966638d918559dc3022f58b3e89d910e80c8abe373910a2fa8a9643d8e1a461e25e2f98c027028e9239d84062bd89ce2ef41d3074969545fcd6627f41d303a94c250596920c08bd62cf8a963e98bea89d8436442910e444a03283d8aba23591765a1893645f818e074827a44783ba59da18e599833686990f61ca8e265a788660d5832a76b517f3e980ea10d821e1a682c945ece9a3b65177341898145bcfa645b8562341917332188f545bc486120a0e93e9cfa65304f231db8f21035c0d62cb48f323c9c6145acbee89950072fd9005456cc72836515317ba0fd452c45a81f5147113a099450cc02811512b2a5a02d447cbea80951072faa13111ccc7a11c5103112a16d3e5c4523e5509f13ea0490ffcbf60ff449f112849d1b2c4521b246c711486c51b3c4521b346c311486c1129c44a12944a311284a115cc44e15c456b113856915dc44e15d456f113856d237c8c623748e323188e1239c8c6239446f111846d11ec44611e4a032fb8a012afca962af4ab72a58ab50fdcbf60fd44032fd84013b3cbf23b34a0b2fb8a0927fcbee27f4a072fb8a0511dc44611d446b11184690b8d09e0b84f774478f753c7d16a3c74f8f45a8f8d3cfd16a3cf505b45a90593c5d17a3c550fb45e9159429d17a4294f8b45e8f893f7d17a3f750cf45490cd3dcd1523dc4f3345c8f31432d17245b4b8345f8b8142dd17e432506b4619069423d08e452505f42391413e4d08e42d4f6b4418f693d0d1063d04f83451905d3dfd1463e44f5f45d8f5d30ad12a30a4b834408b812bcd0fa2bc42e33e082e13cccf7e0b8401f3cc801d3c7cf1e007627f32a84ab11284a989ec33e0fecbf60fe62772d28c072fa8c0577dcb5a2f79df589cc34a10550832ff9081886cb6e88647473338745839c082839617f113a17d803cbfe80348f7) (ReplayFast.packedGroup 6 0x890908a57780f25a98d0688540c70c0a3325b6842a4d4966a48a922e48992323738e7233696ae59e80c61db95de33d8d065a98a6e03c91665ac8cfe3a6a061031c81a3a283ba3898bf20cd83022f58a960de8f9e3e8904646090f63eca0321cc873a3b383e62ae86ba1af80c632c8d62066819231c83615abcc7e82355e32f58ef64d6942659c8a720c083368bf910e444a03283d8abe8698376373876e03c8e725778d065ab4ea737f84320908bd63a9941e558966a0c0a2b20eda3263f18fca80ca0f62ae95e20dd876e8cb95dd3a9d4163bd8ea6509541739c8c7e8d04ea7090a2b239ca2ea0c08bd631fa33e1fea34259c956a5a083b60fe8ea63f18fca813876e80ca0f644295de0dd8c065058a665ab63433a48e2e3af8eda2f98fa58cfdc0a22c967255a96821ab8ea61db95dd8bace9e4219bc659c956a2e58be631f83b635696ba34c8a5a1f3a2fe1fea2e98cecdfe0d78e3620f875e39c8e762d98cc222c8c7e14d8d118cdc6ae22c63332139c09823ce9e0f388326f187ce2f9a08d8cbd22a48c8e7231f8cf65058e9a5a98ebe236a32b2f996b18c9d6867fa967a42196d98c8c7921fb631f5a38a0983ec37a83ea2fd8c6e0f60dd6317034a2598c4c8d22ef630f1fe88b18c2c82e22c62ff2f18c058b9d4c6074a2fe8b963073c08ef65b763033c096cd8bfcef6533884a70262fb18388b18bdccb63a862f313080598bbccb63208c5d8bad10a813a2798b9cf0253262e33bb96d98b7c3ce2b9604712c8551340e04633eccfa3408c5d8b6c4b615362d76fda15f8578ee18b4cc8e8b3cd2631762cb1fea2c71a588b18b0c5f61f062bf1b48eaa1f2567707d967628162bb3418e7d811c0ea0dba0458adc1f60fd541703a836e505a02578cc3be78c62b30cd83324d0842a55562af8ab941a2d296c98abcb3e2cc941d3c8c0ee3c862ab32488fd8a9c3f68528fc58a8c3b67fa629f0ed83f92adcab60da89c9826e09a0fd629b32688f58a5c16a07662933aa8ee98a3c2f60e9628b2468a118a1cb7a27162830ed83e989bce2a372439f2c08b2a0e748fb02888f9899cb2a0e8604b243a049870cc922405697107822b08a823201641d35a581d2870569f3f08c05074d6963bd969e88881d1898d082344625f3a4a23f38b8ed9876c1320ea61cf2bf8b260e961cb33f8c5d328cca283a619f04fa039863ca5e301616b2ca83a9811e0462ae61430d283a983fe0fe2af61372aea0ff80c910e301609b2bb8a01811c8d62615693189858a153968b12080595a1c8160efa27959dcb7e0fd54c32468a89505c8d62ae534735f8d7240e4fa73498d5926fcfb20f9494f83ea0d9074d6968708fa65a48be250594c207493465a58a7283691124438b4a37e8b5e59d9c6223589be5a29df65a180f225349bf06989bd80bce92766ce4621b8edd599c3361dda1a53e9d69687094165a58b4a53083022f381d24d18a72836910e80c8aba2358abe373911283d90be76694163e9a02685a80ea59983360dd5d9b5a180f22558cda76651672368bd24598ab9253d0be83d894d78cc81e88c5e1302888fd422d08a2af495725589522aca141783ce9221d8edd76bce72767cd0633f88fd766d4162cf90ea88f8abd6f8c86666dceaa3b7569b3b78eda1fe8d5e1008a065a3d0da3f3555b373a1cd488c8ea26149bf2f68fb242d83e62df89bd487c09a076517721a84bd38fce3e1b68dc945bc58a1f3516b2148ae543bc3ce107435b0d6a18d253cb5e3fb8dfa0bd9c620dd88d62bb894d439c08a07880360514db72468a152b1c09623e49bb3238e7924ec16a07a472b0cc83b60fd41d38729696074872a3e949373fd83f51caca6629196865a3813a2d98d0689844132368aba26e836b43390ed0a4cbd223690e62ae420f25290ba26e41d35a58f0250596962d2820e0748fa648792225a6829224e911283d836a03a8112049828e0dd832e0cc955a0f2a136104436b5a582920da96925a694162d2820e24e911242f8fa680b872a37e8be224d47f32ed8a211cacdfa826436b5a694c22f394162d2820e24e911242f910e80c8fa62af8aba37388d68099686236968a29e968e243916e505820e5a6893a443a0322d294c22f38aba3e98abe37388d68099686236968a074921e48889421ca87f20cb836a0cd9e125998cf638d82221c186da80047f33e9969a5058b4a083893a444a0f6443a0325308bce2af8dce2ae88d68099686236968a29e968e2438c722a5910a434a04e2fa81d20de90f62b18db65568e1a5a78e261fc4e1b21d9c091cacfa65a694162d2820e24e910e80c94c22f38abe3738aba235a0265a188da5a28a7a5a3890e31c8a9644290d28138bea0749d920da90f636d8ac6556872a1c687f11cad6661ca8e2676688765a74ac70ed8ac6063911d24ee2762f08bc624e96912b1d16a07c869a0b0493b2d7a2762f28ac50a4d69a50582f686794c1083e0fe45d969250596962d29e0e0748fa676782925a6877659994c2836910a)) (q (ReplayFast.packedGroup 6 0x74a9f255d2c71659fc2ea1bb564f2ac964d49bdbf63a4a15d492c87e1aa842e03151fb1439ed941ede861e59e4d002ce928be8ee1001dbf63908e923b888428e68d26492a2c641c800618984ce41e802200d8d4e18381ea72b40073a48ee28de9c0a3a48ee26fd8e428b18dc28e68d2641c800a49280061ad8e3a2c88b021f08d8659f91fa338926e49c95ea7ff8ce63249dda5d251fb6fda39a3a48ee2349a2c641c800a1ad91fa47da3aa57a5ddb261897a2a282a21a79cad59fdef679185aa7b2525b09f82ae285400b3a48ee2001a39a6fd878e4969eb28be8009496c6b63848c961c1524b3a48ee200188b2180924a1ad8e923b8a39a22c86021f09c0a7a5967d492c60e002c00a7b187927b0507b39084ce35c9079001dbf63909c0a00192478b18dc1001ce923b88d26001872e8e686b66fd8e4238e9c0a210924a22ca3ae1808d5a1f092461e887928e49f2e397925a4979ffd492ce923b88d26001872e8e686b66fd8e4238e884241c88b622c87061808e121f08d5a49187a21e4a3928d89e55491d2464929ffd486c4e213b9e71001c8b277680063a48ee2349a39a6fd8e427028602486a35e1a5a3957ade36a5ba521b31f8c967ad40073a48ee221f88b2180921a31f8c9632480067d3521b6fd8e923b88d261ad87c28e68e4238e9c0a356921a8e48696370521b485921a7ff639737084927addf4e7ad85aa7ee5eb31178d368e585957a5cf0259e5ddb7768e923b8a39a22c8d266fd869641c95de13d84e27a55ddb3a48ee28e688b234986026fd9dda1a5869e41c9ea279685b27308d9e7ac89e207963af121a3ab3848705776c8b21ad87c21a5a36277663a72788a89776ddda16a9e158d8c4e21198e923b88d261ad9bf62c39c0a2ff87021c18e123858eba8d7a3620ca84267f695ea01388d28e8c3da2ef5fdb4828f02480507b00f804257a5073325a35e1244c0f024898d001c0067ad400b1e787a27bb40077ee9fda31e879e1fb800a41e9072817a09611e800615d400b3088c0e1e787ee41ea05e40f847a00286cd8e7c6a222c639b1a388b18e5c04e57a60ff2cca0fd8e4e3921e887927d063937ee879e7d3638f30182728e2cf7a448513b2cc91398e1ce921808ee18e0c1a609c5253494925984fc6aa22c536f16688ba72b842a05d83da84f530b4c281b2068936d720c30206654e372185aa720530b4c281aa538637f3a48ee21f0a37b18088b18ddc63210763732f88e0f3838c92718602380883ed494cf02494636f13e9e398dacf025b95d2b2c88b023248d4e0798a8a25e939674a85ae7a2636748a8f0248d608f84e81da82383d98d8c05201595e98d7c02e00c95e9392ccba392635b3b88ee63908ea18d5c0a21cdc16a077445311284521cd6353852910d8d3c9be3f1634b3f181a62f689bd8d1c3ce10c4b932e48b961f3633f31f85558ccd5ea3b9632f084821601663270498112016494f253a1a58c1cea28b5492b20c83ce1f2421b24a821a28563032f99bc58bad81207d93c18b9cb322f38fc68138fb280c910a0f98aba26d8c057ffcd267ff419b2cc8bd629781a6301911e4438b7e852401f066801d44fcf4244f62e32838a898acc08a0774a072658a0589aceee51e62433bb93c183ece9e1f2517f2958996243917d055c3022cf83b605554870cd8332521608f2119f1f0878419792c3b688c5ceb3128d592adcbd22368ab5055c33e055a27972cc81a20895915add6b65dc5caf72b9cea72c9f0a1709cdd73ac59e16e85b673a5cb316a85ae7435caf72b9e7272c85b27925caf7c79cae16f9e557c7c5a61689cbd754df7a74885b27c7587b3bb97715adc81657456af5b98ef25bb56ab0cc815688c42d308982d1256c96e2568b2d578ccbe32e8b2d559ca161908a11504ceee5c947f711b94121fd54230cd837948bc8da2ae4e1f3878e225c9522720ba015453cdc640a513b3f0a2fd43ddd663b29d51422cef25594fbf29781a64474fab89a88b13e7c3320ed8b3e0c08bd64228abe43890f28138fbe61e83f5104cb3610440c703196ca8c096ca3bd96d2340cdfe50540c707480c634088423a9e306064e2e25b5401f06981922378f920074daf02781d9340c0c68aba2e6340941e3c09421340c1d23e7842a36b8ea648983022f58f028c18a7248e923659b8e922139bf68bf83361db8ee22c08b2238e910e44495de80ca0f60dd80f25aa8d263404daf0c08bd643d966a5b593520cd8eee599913a5b68faa3738e523a4884e4538ee23578ebe22c8be619796b22988dad43dcf0259b93560cd8a7283e4f9f0748432090a2b23e790f6489d66a1dd96d543dc3022f58f02559966e0ed876e57786ae22c87fa0fe8fc6813a0324428abe37390f53e7c3022f5837a44e8f9e83d8dce813911243d95620eda232460c7fa85350f73018f028c18a5a3a4a0625ad4ea74d087764d540c78b9a2ae07480c68ce80c610c8d631a786bf20e88b1031cbd63a9842a8cc95e2507966a4d483020cd80c6) (ReplayFast.packedGroup 6 0x17a98d958bc5ea63156073c698a258f962e5819a1262eccb62fe8bfe3498d89581d9d62fe8ba22e78bfe62e99fa68299de1a299f21f387965838d665815a0b3578bfa300865e194864a05a80da7a0823d62ec59a67598ba36699dd62ec6067b08cae673563332b84a558bd6323c6962e62856333c68c0258c9f22682868e36899dd58ccf1a58c98b97b2cd22453562f3009eca6618c0258b84321a8829a158563310b998558bda0a2fe8b163008afa661843207582aa0a69a022629842251963658c8a2e58b58bb3c698a217a99de67c99ea22598ba1589ee204c8c027c8c43a66158bb2fe8c02588961a661843a07582aa62e96157b8cc027b2c4366615ec3181861618499ce68498f6816a08285f5e8f0308caa1295e8309e998562eca2e680563f3c685de6284f1b1769e8211f8ba22e78c0217b98ae7b280ea6318f1a0bd86f20e387d262e9ec21e7954250083322d283763e88fb252796130ed8bce0f94f1b17b98c67b298ae7a0847e1668b162c68b1e3008afa584887e3c6843209086aa0a198b6624816645386863068d2240b9026637a0c6825a05a15a98a61e5863a3ac4f1b11f9e8217b9eca631961221f9896122836610b98be3c698d662f8bfa2a28a8e26b89da24c897263498da0208c6a23790ae3e08e5e1e24f1b63196122fe9e8e1a398b67b78f1a7b88a4a297963d7b8cbfa5918a365904f1b2898b9a2e18afa3c689f24858da66365edf2fe933229193357a3c14a03298927a385e662d5e8f0969e8d584cbfa300843610e81360ad82b262f98d662d8896588961a28e96117b2c5ee11f9eca7b6cb9e2e18ebd7b2d8c660a98ae2e88b9e2c78afa1bd86fe0e998be1f498ba625836e1e794017b1c3a610d5ec363198ae2e88b9e1f498ba1e796097a5cba22e79e957accb328bf5e971b487d17a3c87e1668bfe4cf93361a1902e4168ef21e2505f41790017a2c0ca08f5e872c58b1a2c78afa62d98de1858eb1453d14e1a15e8317b989979ac07611a5bff6ff9b366ad850667a5e572db8e7d6ffdbfe6b5850e6775bff13f851a6825bfb2d98b6e05341bb01e88de81b81b9453d14e15c57cb058857159dcb2a3b6863a3b7473702282761cd52c729692c54dbca3228f97cd4b1ca4629997c948eca12288828e2a452372d78be237e9c61485c96a32180962404ab72cd8ab526ecc7e26e417b0b9817a0164adf2b78aee3018fc20fe520b36ea11147dc096321896a23f507b34c8c961768d59175c5d602781e9002c29a0ad89f1001c0062f980091c4c6ee1c44007001800b41e800a3138c3622c868e35651d74759e9a79184f26fe51d747584da1429c0d475dc421379ee9001ce922ff907a00288d26fd8b0e2ef8c363b88d560019eb21eea37d001cd5641e800a00c8c360018f6f8b18491001cd5641e800a00c804e00188b607682a622c40073a48bfe41e800a2349bf62c38bbe3af88ca015800638e8b2a2c08ee2702884227c8a2647d9cb672b86ee19788b657986fa0af8f6d468c76e8814f6f0f3a3460e980ea3db8f0246892d64758bc62cc81a28e34f6f357925647991ce467833e06882723dba04e434967636192c547dd07a0029c0a48e8f0248c507b0018462115845e47d907a48d921672d9209491cbe22f9a0e9485c02e01289ea078507b117845600b804a84f92161669bf63909c0a1a88dc241e51f711784561168c3a0019bf63908b222c09c0a47d92361aa85f222e829a0aa897e34285567959bfe7f65237491a33670292360019bf63908dc25778ce2795524711784621f08c52115805200b804a30e80066fd8b0e2ca8e922ff9cb64918d5a4db82a6823524700b804a2f981e947ddbf63909c0a49191f5482dc0a8d951f747d920a117845600b804a1a8921717c8d56077520b1178456118800670291fa72da36547ec02e01281d947dc45e115802e0128462001907a16681da72d507b0019e563688006795845e11887c211591f647e9e6a7a0907a1a3921547dc45e11887c200191f6577920a7a1868e7d4520b702920a11880063979f857a1c45e11887961a39f0147ede56116846213891f9795c45e11887c2115845a7a39ee27e29f927ca85aa1e5921647d84d61a39f55002c00a22c54a733894a5793ccde5295bff6ff850613b851e6f95bff79385121389bfd793e36e6fa5d2b74a9eaa75185ba7dc5d2b74a9d1a16d9cc974ac5c216f9e79002c68e002524b3c094d9002d26e353800a49b9d2a6fd8b028dc924a22d400b002926e74a8e926fd8b0231f80062c88ee27938c963248d861a58a8a577897a4e59ede7e584e27a25e4f8e1926e3a49bf638e88423848ebe2e48c965d25d2b49b9bf63908e3a3a48ee27ff9d29749c69e0795cb772d9d267c885c27385d2716a85ae7495cb77939e8216c9cb574ac69e74a5ddb7769ea616b9d4174ac8426fd8e3a3a48b023258c8e3af8c7e324a3862e480062c88ee23618a8a25e93965d29d29776c5b216a9cc573ddf3e73d85c27975d2b325859a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a3954217c847e7a19ee21e78d9a3689aa662e9a9d7b8cbfe5828ef65835e8721f9abe69b816262598d36ac879e8198569625cb9e2e1987f1bd8ebd550d542160909e1a3801216685da61f99de6b0989679a587f21f987e2fe8c0267e9e6a3f7902a84886866478242097823e032987561fc87e18a862e3669a1264b9e6a61fa12160cc72252655c32e18afa1bc86f68145543427868e8c3509f60c95421a298ae42755432e88b9e57087fa8059541570df22166909e1a49fda66b998618485fa18198ee664a17a662509f60c9f22004818e16685f215f909e187862e18a9e867ca95c222599f26459ee263455c367795c28519e697cad9ea6449a2e7b8de6a7a2e14660a509f427983162bd8ae6af88826ad58337ca9ee27c88012063859a300868a17c857e16098327f69e8a10d5a4f11884b212d9a4e59f5e8b1188b1e2be81320e9854e0ba831e12c84b61bb9a4f315805960ccbfa30099866669e6a3f7902a1a1824209798327a29a4d7ffdfda66b5f873598a4667082be6e85ee37ff9f2a7b89ffe7c89f86823cdfe1c15f872ff97c23bb97bd7b8c0120639f227b89fda1a985f21178d327ff8bfa2ff8ef65eb8d565e88bca7e18f025f15f874ab87021c182f63738e0a40e97ba33da0fe1588a3a04e978d5e0cb425e05ee37ff9f22004859a6619e6a3f9907e66a99a21668b1a2c7a3221fb99ae1e79f867b899917ffcba22e79f967f69ffe7e187ca1a4909e80fcc0280f956f204880e201956d80fcbfe300a03e5bb8802560603f2ff8c021ff880a565509f4279ac17ffdf22004818e2c68b1e1d5875a181861e17c5fe7226889e6ad5fdb30084397e1cba22e78bfe3009f8621e5f237c89ed97e5d9aa22699a57e2d9aa66688966695f237c88ba22e79f897e4cf5606d5e876da9e866b75f8b1bd9f8715f87d17c8c47e7c89f2b5888bfe58a8b9e2e18ef286e96257c8c47e7c88c027ca87de66a843a1a49f576c688a26af5f4f0a1810e16081897cacbfe7c9d4ae3bf94b57c8c47e2ff960a3bf960d7b8c61e1d655432ff8c025508bfe3009ee2551881e58a5ee32ff8c0220088065545edf2c68bfe2c78c0221e86361d65ec3208881a5615e8302f9631570cbfe300887a187871a5709a1d6c4c8165cf5a4f300824210e983d60ccc02090824a10e98ed581c87a18187593c6c7a21c786c5305cc020ac8439155c72612840135818f1a1668012305983201a846a3f68fde832a09640a855669398de62e9ec26365a4f3c696060048c1660c859a01a846a3f6a0ca8258fde40a85de15558e302f84a9427c89e6d3455703a865e111859a17c9e826c49ee262e85567b78d2662e8bfa2ff8d8a32998e24278da669389e266282aa2a25edf62e80ea2fe8b162be9f267b781d609e828226299ba4b1936e5915edf7b79f217c9c24209a9f233008bfa05a823e02d8d262ff8d8a32984a669389e28b85ee32fe8bfe3009b6a69780be12784a61c68c1a15b878e1e59b8a21e887e1a1824209a9f296c4cbfa3009b1205a80da08f824218f86361a19b6a2219b896c4cbfe3009f226da992e094a03e1a1878e1e7879621f9b126e2874221e5e836a09aa662e9a9e4279a1a18e863e6a2990222182521a15833305801219796063c69ee217c859a60c9aa66239e82166960264ba17a697808a2fe9f266eb8da67cae3a66e85f27034853a05289726e8825a7b756032fe8c0258058332fe8c0262e98326a798867c996026495f2762ea17a7c89a5560ccc6e11b8fda8259f26614986e7ca983285ea03e612879618e98757cacda612b89e20a0a2e17c9cbfa3009f227ca9f26580c16a5805f2b2fe89e20a88a897c9cda66a5992285e9a4d7c8cd262fe8bfe3328d897b8cc16581859a17798de62e98da31b846e3f6a0ca7b0dec218998a57b0ccaa12980c218c98917a1c8966cf5e830a699c1638da566829925634da361879b4d62bc8862239b1958bcd2215c560309d9e89305cd9a004cb162c68b1e2be9602305801217385fa3ac40135818c16580801217a9e85004d62e3f6a096832859a62b8d2285f857200496325c5d716184860663e5717647860a68f4c17580960616698b66b0971669b8c163f6a0ca82598d26b7863a1909a1e85e9905634cd2285f8572641801218d963268758973f6a0ca18a861e18b99066879ade60ac0c258c56032e88b9e1fea016581960260a85ce58b8fda832989617d85fe6299892030849d625c5ce17d98a61c998bd60ad6025c5c5de62d55c3128849e32b80c26b7863264155772fe8bfe3009716570881a55d57172fe8bfe20788165c5563f207953d580d606166960262d9abe69b87963058fda832a0967f99ade15b856a306801205984a6641863e6874c171118b162c68b1e2be847211aa0f2632807e6b889ea305994958bc446166847211a846e01a807e31b8c7658f85ea634982a6259e8263856032ff8c021a2868e62b962e1e595435809542204960d7a0cac248558af17a98ad682c0c2129563f) (ReplayFast.packedGroup 6 0x69598866cd80d21338cca3649ee150ed8ba3669b3d1b5c97205246c362585ee176801213086c20d684d2166851a14584e650e96ae8c3985e1b5988e22c46d750e989617b801264f954200498961b5859a13086c217b851a50e84d2176851613996ae0d6a30e617887e45183e21e7975657086f669992166918ab2535877254a588f62e8636857988d617da566369b8265e863618e83e201c99267b8a0be376a17d5abd8526869f226a7543b0049896139851614685da13086c20d686f250e87728c38b9e2e8835a48980121348bfe62b97561e796ad50ec6f20049896139851614685da13086c22e78ba20d692261348bfe300943a5ba957e5ca881e62b879e5d5543b1bc801262584e6145851a17684c21b08b9e2e8835a4898bfe300876e50e87fa1c79cb222b985e0e3947d50ec0122e78ba20d6922613498ae5d5879e53a8c0256483b650e57576be985e6c2975668958af6a298526869a9e5d5c636857543b004876e0bd8bfe3009776564976e50e9fea0c89766355a2e65d5589717b85da00484c21b0835a21f859a69b98b605898961bc98d1625c5ee62d85da69b801213086c2123848a0d6887e2c58b1a2c78afa65291460f8879e6ac95c21bd9ae2625952a2ac98ca355a0e9625ce566ad584b18788b13c9cdf231746d71b584e613a98651b5da2e14598491b0c4d26af9b1a14685161399b6261b9f2268d44c31af835b0048bfe30098ae62586d63c99ac221e871a0d69eda64184c21bd86fe187863a1b059077b68c022ff887a1349bfe7e48c821318d0d0d6d8963008bfe62b8f266b0887a6af86d67e28012166835a7e4861e18d99053c9d89662b80123c9996a0d6995165ac01262b98963c984d265a9bfe7e484c6370596b65a801262b98963c9871a1b584c2187863a1d0909e1b0c59a66a9932668999267082de1e78d221b0856d65ad8ae1b599ad3c9cbfe300887a3c999fd0d6c6d67e298ae130835a66b44c31b59b46004435b2c68afa130861e18d8e7612284562e88b9a1bf835a65a805a17b8189654d89662b80126ff9f923c999521d0a08d654db2213f99f91b5c6d6654596b2ff8afa68746d71b5995b7f99f553c9c4d22ff8c0221e996a6b046d7166801262b98963c984d22ff8c0265686d621e996b6c884e61459f291b5c0122c68b1e6b284621b599ce6c8875e13f851613099fa61d95c21bd86f283c92164a39b9265a8ab26dd5acb2c68bfe2c78afa1d6845a1309ad60e983166b25ad72c78b1a1d684c21168ba22ff8afa0e3835a6b2e0f2687d2ae4a78ef287b92a5673c0122c78afa11887421b599ce57086f61bc9a660e9993e4859a1e691db2a1399a45656c59a00498ae6258f262ff8b1e3008afa6af9ac221e995a11887421b59f9257086f61bc9ae20e9994a4859aca687cab24a39e95656cc022ff9ac221e8b1a2c7875a7b7861e641c63a6419a6e6f59add3c9cbfe300995a6af9ac26ad9ad621e84f6148871a687985618d861e18e87420e3990669b9ade6ac8f26652595b2ff8c02621838e67f887a1c69a5618d861e18e87427b8995a1469b626c29a9e65e8f26649595b6c6995a6449a7a6ba8f270b7a17e1e786c33c986c1695da5668b84ee6cd5a57139851a69559ff6c8851a6e058972e88b9e15f87d262599fd7a5df4e7f65e871db81556d1db4666659ff2e78ba215f87d21b884627a5878e00484d21668b1a2be9bfe17c9f927a18c7e8818cc213380220108c5e3478d0e39d8e0a83b995267f998631e808611e8fda825856e69b85026146207580a15f62ea0fe193a14733084cd83fc0d2032864d7a1cb9e2e8857e1f49e9600484d22c68b1e2be9bfe7e48c7e33084ce03483a61be9e8562bcba22e787fa80598ae80f87fa499a0fd84fc5828bc60ff2c68b1e1d7875611684c61b69ff583ccba22e68b1e3008afa10d843a7d383a60c7805a160821207181897d3cba22e6829a7d3548b300948a56893f60c09931499cbfe30092664ab881e47859ff2c58b1a2c78afa67f98ca13f9b29819c1f663b603f2ff8c0280fa0667b09b136c495ad819e03e2ff8c0255c97065b8c81e5b85f936739ab667784da68759cf7e499ce13f9a2d7e4c4e613599e97cada3e61d9f2333080d2133593f65684e664f5ee36eb851a6cf5e8739d8d0d6f5e17e404907e1fb87961e79ac21d09ab16d1d98a13999a56bccb1a2c7875d699db461399a65658c28623058876bc99626215af314785166cd5963146851e6195953300843562fcba22e79bd5629c0720f89f91623cd9a623554362f84e6629509f1bf9ed940bc24602e80fd0ebc3ae3b34013004a39a427401300495426549a82058859a427868e2e7818e17c9e8621f8bfa2e19b1a3558ebe1bd86fe6bc99620b7902e09082662a29b5940bd14e1a18c22348902e6da903e18e86ca1c89a35654c012427868e2e7954206385f211f8b867b89f220f88ebe1bd86fe6545f232c68bfe2be94b652b8ef287a94b17b8c59a4278b9e2e89226004818e)) (q (ReplayFast.packedGroup 6 0x68b535f4d786961a78bfa2ff8c026a29b4e63385b2577956a4d696c607d97164d8d1de6c8535f1a5869e2fe8bfe30085fa17f85f66479a3e6c891de4cf964a499c1f655451df13d84da13c9b8267e985661d4c1712f888a0048bfa2ff81d25eb8c1647785fa180991e6e299ce27e869a49999ad477cc162228bfe2fe97ae5f0801207491de4d78a464d882be6a598d616c9b594d8da1e664535f2228bfe2fe97ae30095ae4e39fda81951df305801222281d24d799ce64091de624535f2ff8bfa5eb97c20a982ae29199b9477cbfe2fe97ae5f0869a4e399ce2929a366484c17004888a07484be2e88b9e2ff8b8618485fe6a29b4e1f385aa5cf99fa1e7987e6be44bf22280122e88b9e2ff87fa12f93620748c1647785fe4d751df2228bfe4d88bfa30597ae30095ae12f91de4e39fda58f51df4d991de2228bfe4d88bfa30597ae5f08012074869a291926663b51df22284be4d88c164778bfe2fe97ae5f0801207499ce1a6962a291926666299ba0ae983e13c99a5499cb9a2e182a60af98d66d685c24999a014d9c88a12f93623058bfe00481d21fe8ba22e7935f1f39a825cf87e254051df2ff8bfa5eb860e18285f66409aa667389fa66482be6a54c1712f95764d887fa2228bfa2e88b9e300935e567936680f95721f287ce1b7860217f858a30593f6477869a551876e3599b3d477cc0210f9585305c88a30091e247780122c58b1e305831e01680e6045810e1ac4c172c78afa0e98c160e853671fe9af14d7d3621fe888a2c68b1e1d787fa2e88b9e80f87ce18085fe20896fe2fe96f63598a46670992e6e881f60af935d4d8d3623bd936555dc60e17d8eca6a9536756f93621a784be0048bfe300936618285f66a09902689959655a87e252553671a787fa2ff9af25ad95764d98a4a57c86962ff85fe6a59a7a686872657f84f213d98521309a9d4d9d376205936558fe06617f999155dcbfa2ff95765d755bf4d895be58f96b72c68bfe3008afa61b563f56f8ba22e787fa1f385f617f98be4d8869e57ccb1a2ff8afa57c8f0287a972957cda2657c55bf3bd9361561d9a61c999894d8c69e12f87fa2fe8ba22e78c0256198be1f3860217f85f658f936256f957a3599a5e1c99b3d4d8cbfa20897124d88d6607d992d58fcbfa2ff8c0257493c2604972607d95f363e872664455871a787fa2fe8bfe300958657493c25ad98125c981f66bc860a17d9901561c7fa2fe8c02561958e56f881a359957a6bc860e17d9aa5561c69e1fe8bfa20788224dc975a5b98d6607d9af2183860a64b44bf1fe80122fe8ba22e78bfe15987ce12f95861a795f21e5963e69197724dc975a59e882207d96e66459891691cba22e787fa15987ce57c87962c68bfe2be8ef63c0a1ea5dd56833bd9681661d986263989968dcbfa8e959171829af158fcbfe30095963bd958d57cd5f264595861a78bfa2ff9b1a58f98f668be2ea689cb1a2ff8afa68981f63c0a1ea4f15a272fe8b1a2ff8afa3c0a1ea60558f72c68bfe3008afa574986f3c0a1ea575563f2e88b9e1fe85661f384be58f860e3b29b69552cbfa3008d66552563f1fe80123009af268d872661b963e57b55f32e88b9e1fe85661f384be0048bfa2ff861a1829b6a6bc9a366c6872661b95fe35995f161bc4f213684f661b99f26159b61561cba22e787fa15987ce2c68b1e80f875e004888a0748ba22e787fa15987ce12f860e182989256187966da98f63b299cf2fe8bfe30095ae5eb81f64e358f72fe8bfe63d99ce5eb58f72fe8c022078d6656755872fe8bfe300973e56197365cb81f67e19369624d91616a85b263d898e62444bf1fe8b1a2c7869612fa03d687d89a16c99a967fc8aa67059eb1508491673c9fa66a82be6d6597b2c78afa876596b17d87cd656c63a157595366699aa16d9985652c4b6039593f0a7a315649dad216d9b59641c59e67c58db00b81e9634d9aa63b998a664998616aa179632e0926a285aa67e898f027898d62bc5a262b58c732298b7027849162be0926a258a315395dd625d60662d98c616d98a1581d60667785be67c560716e85c26af488b6569f9621f8c167e5887e2228b9e2e1985e58186fa3af560721f8ba22e7960617e87d1623c3be88c5887300843a619c13210d58573229855617cb1e3008afa7b15857151984302484915d5c53a7c856072c68bfe2c78c0258156af3fa8f4203f488b2229b4e2269b21222c88a2249b19570cc3e356526741ea06a27c435b15286b1004c35a00486161a386922fe8d562a29fda6708d9666e46db661998a13699a5004c35a1a386927ff8b1e2c6835a1a395c280f875e11684c61d586da1a480121348bfa2c58afa355a1ee3709ff62a288ca499897a4e59fad570cba22e7a015550c0d254accca133543b01ca10d130cbfa25c828e2a3435b2c68afa87a835a00484d21309bfe7e48cc21b080d21af84cd1b0c6c250e99de142985550ec51613f98411b0dab667a850261944c300484d213098961b0943a) (ReplayFast.packedGroup 6 0x37f85e61c14afb1668dfe1c1a1c62b0c54239c4a4b20b88b5290cf063c08eee4bb929e28ec84a001495311f87051b0cac2240419333da1c9049c12612f88b22e180122c68bfe3008afa064956a558a1ea42241931fe81920048b862c68bfe2be94c65338ef287a94c9064cc021b0824212f812623084320ed80122e18b1a2ff8afa87a8ace0648bfa28e8ef25b096ce29281f62cc895128ecbfa2ff96c65b796d229281f62d18953305a2fd1b0c88a0048b861b08b9e04984be23046c300486c22e195de04989524d4842e65e49530048b860498b1a2ff8b1e2be89520ea842e4d68ef287a9355254c0121b08b8657784be2fe8bfe30080ea04f813228e934a4d6934e4c7890e2d093062f383b6301910a444a04e42f9fea2549342336a04528ecbfa28e8c825af8a425a94c832928a6a5a84a3b2fe93524d38a3a4d24c173f083fd2e7cb9e57980c52e8d672555881e5984b8704984be625898e2b2c73e22c498f2638aca6a085b66754acb1689905263dabe67785aa69b473f20ba0911b0c4be7e484be1b0812612f9bfe1af97551b6c2b605241e30088036078412712f888a00481d21b69896049935e654829a1b0412712f801222281d21b68c02049843a654412712f801222281d21b698961cf81265888bfa5868aca291898d2b2c4be004888a07486da62582aa65440a30288c9283b473f12f801222281d21b698962b29abe67785aa1cf9a6d2b2c4be004888a07486da6258aca67c85a21cf99d52b2c4be004888a07486da62585b61679a821cfe09221498bd049c4be004888a07486da65484be004888a07486da1cf81262b298862c78afa7f683a92b2cc0210f99511cfcbfe300887a80f9331049c88a12f801207486da0498c162b284622fe8bfe1b78ba21fe87ae1cf805a4a292ae4d8854e18e8d66477473f1b6801222281d212f8c8204c888a12f801207486da32081ca2b286b62fe8b1a2c78afa15384960ea83a60aa86fa2638eb24279152389833e1cf904e39d8fd22e1a2a253e4c833008c81049cb1e3008afa02681260e98c8310d99512e8caca1b886de30584621b6801222281d212f8ba22e793321f38172163924e0168c8204984ba153524f2ff8c024ab91e2208924d320c05a317809a04987163208561305c6da12f8113044a2d92b2c6da004888a07484be2b28c16187854e4d793630a699514d7c6da004888a07484be7f699514ccd9fa6d385b66b051532fe96f65bf8a2e5bc509f2fe8c0256795a628b95993accbfa2ff97c25eb8a2e5e84b873bc97aa28b979d263d92668046db26386da42798866174acb004888a0748ba22e78b1a2c787d22b28b861d5a03e6d395766a24b872c68bfe2c78c0221e84b21d64acb2e78ba21f4801222281d212f8b1a2ff8b1e3008c163ac875a21e46db26384d2004888a07484be66699aa1b685a2664a0921e399a62b286f21bf99a230599c6187862e18a8dba66299c263ba11282298292b2c4be666801222281d266a86da168999205c915266999b28248bfa2e18afa2b285d627899ba4cc86f66688c16187862e18a885266299c263b872227e96f54ccc88a2be8b1e0e8948a64c801207484be66699aa16899921b6a0922ff870a67187ae1b48ab266b97ba20896f9305cba22e787ca3054eb3004888a07484be2e88b9e2ff8c021f48c1612c8879305cb1a2c7875680f9ac262b9b4d263c01222281d212f8c96124809e029809261786db66699aa16f989912fc88a0048c1612f85fa1858eb21b6935e1a781d24cc9b6a6a985b226398dd4d7c4be185935e67f93654d7ceb212f85fa30580124d988aa2fe93624d7536700484be17e8eb222281d27f6936366499aa16c93651b6c4be18485fa181936222a98d212f936222a86061b6536312f861617e8c1622280124d881d13acc4be18585fa305888a00486960748eb24d8d332477db6a6a985aa6844eb3477869612f8616305888a15093623ac9bae3978ef65ef4eb31a58eb14d8cb1a2be8e7d477c69612f861630593326cf4eb34cc8c1512fc01222291de0748c1612f8eb26e293332228bfa2e78b863af8dfe3bb8d665ea4eb36d38b162c68b1e2be86026a2958616c869a3ac98ba68d9b823679b79477cc1612f80122fe8c021a593326c893624779a3e18385f66e29586359955d4d8d5de55295861809b894ccc6961a784be3058012551958618085fe17d9b8a6479a3e4d88bfa4cc81f63bd96454cccd664cc55876d38ba22e79a8a1f398ca55dc5b263355471a5801257793622fe9a3e1839b8a4d7cd663bd96bd305c4be0048ba22e78bfe305869e1a5935e5519b4e6c8957656187ce63295de5b691de6899715561db221a5869e0048bfe17f85f66479a3e68991de59655776d38ba22e78bfe300955255a91de632996a68f55474d7818e30586961a780122fe8bfe22a85fa18498f65519902624935a81996c5551c0122ff9a265b699aa4d9d99216a99854d7cc161a784be004935e22a861263b98f62fe8bfe))) (q (q (ReplayFast.packedGroup 6 0x29c8f21640cb5e81d437f1db837d100c4020ff8aee85b46eb21499021ba4a1f29f8a1d64ccc9611f8d5964bca7e0b259272a8a3114deca6629c9379648c24675152bf11892bd647c11a80e59170898a7a42bc99e2864f7f3df90ad644caaa2a986ed5b3c99e5b38a21641c4b649c4d7719186521318d763175903131865544dd0a644d58fb2678a768a258f7218a2d563bc82e16358df2f2a18d635c99607da099634c7e25cd58cf3a4959d5dfca465df58cb1a481d1631cb0285a516f3c4916e01658bf1f881d162bc3022af56f705d81e9495c7e25bd49b326c9255626e0522b58b5a82a577b2998a5a5de477f324a0e91dac76a1df94291b0c0aa1b042f30c582f1280c2c20b581f22898a014aec8124ae589313a9e81621c8822239df161dd0ce7854a1f2468a1d61bc46211787c1461cbe246151171f996f5346cd1a445585f218a00d614c0da133583f026832960ac58286457cb07185f15d0ca6629197410f4c0ca01642f30f482f15d2e1c227c571704a831e0e648fb27788f95bec08e0ca56f72f681b20fb47a71ad87a556fd5be0ff56f331b84795bbd3d211f93cd5b8c1a20fb4a2b28aa0495b3cb0a2ef56c3361959d5adc8225b856933aa88628a487ce1809691497c91a29f925d3c9ce123c956a3295a1dd58fcb0e3b648cf233a125163ce9e1f3a01a1638d5957cca6206a89c556fe05609b559f3918ed9566c13a342cc7e34255872659255560c812202972555dce1237c9c2d55bd56e5cd88125dc556f200881e5f0555f3a084cd1a8c6a22304ca302b8ca123dcc9223d55574208dc1552c97234542d329f82d1551c47e1c554c35d28705314cc7e1584c3b30e8c5235654a730c9ce94dbcd321654b73115845e17c49cb1588cfa4db49c32708b72272548b522881e2059725522d77220896e54ecc47e17c518738591854dbc5621538cc2801536703281414d8d47223694594d7cc9e17898b54d5c7421bb534f0cca2b54d2cc8e3248ad54d0c8368035333195a13e194531f4dd81f65d7498326194c226052d703481494b2ca1a288891a2a45187461a0514b0c82a1b488b28b0874d461cb5a46152bf11587014aec80a20096ed47ad56e47a95954acc67a19b95dd2ddcb768a152a711f854d33ad4a633a9e4d071c1c607380594a7cdc231f95c14a3c60e1818ee90bcc6de0bc528b7488ab271e42f30d182f14a1cb0289952730d380e5248c922652526b118845a1d652637da9f7a2ac9da947ac80247a525f262897e321a0e9496ca622968a324ec52572a58bd22e0524f1c5870236f86ed48bc85e7fc4db729f8db5287c2263618a1d489cbd248b51eb1ff880656051e72f6a20d459cb3645942932cd82912e7cd322e7435b0ae8359478c80e7b051df16997c93ccca464db485b216a2bd2a6cbce8a042e32a682e1326ca9a3cc46c332686c1476c53264f485732d8dc1175c1721754473215a2dd111c44611c51c72cc8bc684d51530d2915146cce9e579519f1b8a0ad454c42684b484f29789ca2139eb144ec3ce3008e9e2f98bbd0f2c4220d283aa0f2810d433dc66220888677b509f04e8a85422ca222a14fd30898a213dbc132344453f14f8491305ddda73d4b1b1a386bd290c6aa23048d32f28a2e265a3527ac484f43391150fadd5e3949d55002cc5e2328a420fa8f0e3bd800a4a992ae48d9c0a37fa2223a4928e1fe91b2471884e21d91e1213c3020eda2328b98ebe2f99285002cc5e23288d22338fd221392f24b791da2c691f20ed8c162898a722968a4600291aa4b092ca2308be649689f1305deb2442a04e3db87fa22d8c1622c4f6f88ca27a47092623accb6e87b4c1722a84be305927a86f8be62e78b912c6d1da37f92de00c80562c6842610a91c20ca91aa0c087161c2819a3ac86ee4b0883e3558f6d2c6cdfe39c88b6230883e20c86ee1c18b1a413c5428714fc315098c5305c3be37f8e727ac910a8139686498a1ee3f08b664708d128b2a231213cc16001884e20d87fa3a488422ff925e4b5927247a833e41390870ef8af9413c8d22a880560138a5a4af8be68e84fd323292365798e924bc4fc32db8aa22338e360d48b2d3acdbc60668be64b0400b23288d22338a262998a7229692b246a800a4b04c8321380052bed13a0fe400b2d9897e2f980090facc5e0fa8af92e7c5d235643eb2328a424b992364b48dfe01591ce2f58b9e4a78c164bb8c8210b8b6e109919e87b91e649583b67fa8fc63ec8eb249a86ee1c282f60fa87521f892ba3559231320d29e232923600c80560ca8c823acce9e86f8b962f992263564c834a78dfe1c5870a39c80561bba1ee2d98d1215086bd305cdfe232923600c8056210908688886ee0ca87092e7c87e3be92ee702a22221d84352becc5e29092e623280320158afa4a78efa4bb92364b4a22246f91ce0ca8302765889a7644b872dba1e12d1c86e7024afb31788c22be8a424b9868e22d80563568be686f8b1f20e86ed2bec8c23178a424b98afa48c8b1b) (ReplayFast.packedGroup 6 0x50794c65a9c7660cda22e462d18a869510301b91013cdd562776967a3a49df638b9c0a8888dfe1fe941e5318f36878988e5b28b663f183025a9a032489a32a3af5df75b59def3c19de728e81d1776c8360748f065b59dcf38ba209770deea1419ecd764dac27015d5f38b8ee68bd8edd66ec3b62cf99b9649c04e01583da649516703e83024594f232978f2166ccbd666c5d570ed96a9748cbca3014c873219e11040c3660405cf71e386ed73ac7221285c873969161719c29e0795bd7022829e8a551630209161626c082847551f3ce81090eac2de0ea515783291554bec03607652f714da1614a7c36e77440af41780ae719859a325853e6f685b26f7453f024853d02bc0ae417d05e76c85c2775505f16c85ae76e40af719859a02b8ca24a78e4e4be85b27868c964bd80a61bf849278a86f213485261508c7277f9c86771905e72c52f74be85b203a9d96721839a4bd513f33b913e04252fb02b8ca277792fa77a8c72325929e3939c661669c8654780a612486f213485261509dce7709de6417ccaa1c88942417551f7219dd603a9d8e0e6951d4beddd603a98994a7c0ea4be9dd64a79dea626c6fe763839a721951f0f8836e6f5529f4be9dd21669c664be929e7798e5a4ea52fb16c859a719929e4ea951e788505f638905e33b529f150929d4bdc36e4be81aa06c92f54bed2fa06893e102bce1602b551f3979c8502bdc66166989a02b93ab4ea81a206a951d02bcb5e73a8ad281a80ae76b5ceb32580a62b08491626dc66626859a0298c9612485427219cb23969dea16c9e2972cdde616c9e21721ddd216c9e01626cbe26265c676ff9c8671953ab4ea81b24c55c8772185be1699dd5721dc921689c85719dbfe7729c8a16c9df16ffc59a0795bd74bd81aa4f847c704c87c56ebc22a4505ba304f8559426d09a22944034358fc610052232d992216e4cb6638da2b9055c80a1d98155200cbd60c088021f790056e2ce9638f5b830c08ab9274ca9e3fb923602a89d28aa5ad73819ad56decbe686f58af2f598ad640ce0a6405b77022814600d81dd6d8cbd60c083e56d3c85e43b43c72db83c54a1ccda4a15b472db9b3f87a9b3738c8e2a7fd4667199a20104ac12a0e95b2b37e9ad56c8d03a87859c704c83a53eac3b63ea510331a99c5306c3ce3aa88661f34b27832a0968168c1a4404b172c58afe2c98b0a578854a2578d116c6c8667025b0b21d823a3ba8bb22ee8a222c9841d6bec13e80d43470d183166f35af372b85f207452874a198c60bd80ea459507734f8d3241d85956bacdfe3818ef68d095695bac2460dd532720288025ba52b3118845e1f5466b4ac81d219a86724c95ae381b81c1035c34e0355adf116845e1935ad72d78be26215ad30798be605d5acb00a86ed6b1c4f26f74deb3978de96b0c50a13c9e416adccb63498009555def21369ea544dce925554deb3959fd11b8cdea1b8a26d238c06631989422ac88e244d8ced20dc8360015aa720ba2c54eed8be1f453b710c88b54e0c84a8e6441b4ed8ef64ee9aa628e938105ec17a1065ab32968c056a7c3ce6a75aa73c393b56a7c85e806534738b934681f58873af8e7239d8cba3a6411b0d3811a80d437b0cd87760de587757aa07d381ce0631f8e71105c41686a841d433d876433988678058bf20b85954d2c7de62f4ee738b8ee52d6d34a2b5a05227a8b5a784516331c9161240cc862405a971668d59458cab2847916237857c75f18f063c08eee5f05a8b15e84ce0378b2d11dde8a11d5a83176985569eddf21359dc569bc29e0229ac5699c0261608491697cc6e11d43ab1c883a9695c4da11d47378d5873625f54231d99421233cb6a233805a046897d635cbca297a2753dfd0d281383b6635430f0c38f7e239515b36e9159693c2de0c25a4768f89822a4491f247898568fcb662a449ab26a8a215f1d7c63be8f0e60957c75f197bd68dd5ce3bb95d1545cbc62f28bce5455a2f15e84ce3308985689c456116854d24dc3b624d9611687c42e2905a1b68496563bd965d684cf023bb9659680e38a09b59b721983ce66da00e2caa3750eae0ca82e98e230786c90e8c56a82084a105ecb6e0ea83a2032808e05e59ff6cc8e566ec4557139855534ecd3a16559fb20f88b534acd3234a87cd67cc0720f881b5677c15e06f59d779b9e9a13b9e3d4d8d36251859cf2658a3607d8bda06983b68a959c725088dd670c2424de8a6e5e143c786683c60f259bb0c096a966cc30240159af3bd97b94aecef65c1526b0d48e3649a4e03380881e20097ad380d72e204975d248cd665cf48f33808b5e23c411f047892147ad2ba47a52272cd9225255cb5225559ab0ba9a4d21ccb3e21c49272498a21669ccf239b4aeb2ba8ecd668cdfa77d599b2d78dfa85548eb2bf88e9664cf0e4e2598b3c38ef64e359873c397a965ec8628a4596b0648561654c58a06257c73bd97c5652c926285547f3bd947d63ee01e18698f95dfca665df41131a681110dfc0ee0df593f)) (q (ReplayFast.packedGroup 6 0x2c486b61d687d23c8994202396af0ca838e6634f232aa82f64934ac701f89026a380863fa8f423d586c6136849661380be63d8106663984e24f9a9263d818e02184662a79a7e1708ac60af861210698fe23699dd2b1c5f262849033fa8f4269598aa3c88a9e24096ae61389662768ac55abc0761b184da2a78aaa02f98f65ab80fe65083660ca58f709198f53c8c6c6136809602a984e65080be0db96ae3c898f709798fe1849a69240da5662a80761369a92240809602a984e65080be09896ad240da9262a8fea3d089023679a99240ca9e4858902613893202f98f5695ca9e028407f01f84da2a79a5d1b1c4da2a786c63fc8fde6959a5f31e9a8e02898aa79a85c269f5a571b18ff23f7807f695805f017806a01f984e6508c0b73d998d1b1da861c984da2a786c682e8fda697a27e12a9a9a3029a56021806a6a392166135a5f1368a9e00080be6959a5e6138c7a6a692166a346c769f9a861c98b0e2c484961d784da2eb8baa2a98aaa1f386ee69c84a21e48c1e1b143d30228aa22aa816a0f45cf72a78aaa710c38e0ca5c33659836e61c5be3657836e61a5b83611836e64e56af137806a0db96ae6955adf0ea8f3967fd9fe3979b4165acb3685957cf5f38a6229693995f3d39229c97cd3b5cb223b58a11641cd227a0a08215c58f7098810562bc2ea0ca528b4a29d11626c6726f856cf1e187ee1c69cf540bceaa63d4f23018902d0decb560de4bcb2f28f21045c11664156b72cf9b813f0cb3e62b4bdf31c9899178c5e23f048f32f788f1272d96a27246eb6b786e94ccdade4cc401f231801d213cbca2134bfb2fe96cd104cbd2104481320496b55b8c83a5d5569f38c8cc2795500b2f3969d0c3c7e65b841bb022a295042c36e042401b31c8ab206e801a0c3456f348900a15b5c277a68e527a75c0f7a684fa78f59d76759c26802851a1459c0d709d9d67009ece1479ee9675d9d670984ea13b9c41709d9d670984fa7d859d713984f613c9c314d4ddc24d499d613984f679e5dc377d9dc213f850e7b55df778f9e3a1469e454d4c4d6138935177bc0261655b0b30ca2511fccd860d2887608e9b0a1078b221fc5be3068826d434cb2a6f8486721983ce8828b2a1054a2f3f1a2a10ebc82238983ae8a84a2b2d08a2a4348a2d779c84a3b95ddb1fea29d74dcce687e5d230c0942172cdf467c685b67995c9f7cf9f1216d9e5d6bac4220d29ae9715c4220d281216e2c8ca2f8a1316bac8767c759fb0ee8bce83681a21f8a021282c1f63a28a4e2824a2f4428a2d576c42a21195d922fc69e22f569f5a7a29d2bac6163b74a0b3f5918e3f390da359881e2ba8a091f1c4221f14b633ec911528bca2e7484ad33828b622b4566b10a99fa59a4c4f3168c363139ad73118009680cc4e3158c5a31199cf30d800966cc3b68d2a29d640da0230156db1f896e15b1c1b206893ad5afdd363979d695aec2aa07956b35ac8e523959f627a685ba74c56b35ac96ba3979e9e16e9d355aedeba16e9d695acdf7e3979f655a0cc8e317567b18a88b159cdcb2727566b37f8a422308e0639c94a61ab956350994c7879a1c544bc44a32b912d4d6dbf213a9e411f1c34a1f153531369f61490cdf26e24ad30c88ad148fc322640522f0d2842248b50c743189c548ac09a82c832945dc84622d435f0d78e3645d4ff72438d6607da31e8ad4f5307c95bd3cdcb527154ea72f5a1952a6d9ba22699b10fece2a800437f0ed8a9a3fd83f90d1cf363a983463bd837e37fa1f238a8e322c88f52381a1b68858eb22db922a10b84262b383463cd924248f96d2533956a4d696726218c5e800833e2e38d265ae99ce06696c60bd8a1281c923325c8a913d4cf520d1522b0df8f366b5922a59e834548ac8b62308f361c6922a48f9682779522b3bd83470df8f3648a92325b69aea59a9dda3a98b6e5318dfe87aa21686d94a63818b2238c9ab6621a0022e39352230834622d904e20b86ed4d4d6b2109842e55893520cf83b68a899ce3f196be3ec8a121d48a920bd897280e5ddb3cda1ae5b65aeb0df8f366b5ceb23a948bf20e88bd5b5d856003437f3cd837e07496d63be96d967ac8da7d756d73d4837f21f837e0318f3638599ea490923e5b559eb3bd887e0df80c63cd922a48c8e165b5dad63a9437f5b5837e3cd922a22d88c21c68ea65a0cdfe39c8e06529904e20b942759f86ee1c5802a67a504f41387050dfc8c25b5871a3cd8ea65098dfe39c94a65a08b4a87d8fee0df967e57785421c156833cd8ea623096d68ab837e1a595dd529ce9681894a50dfc8c21a794261db833622d87fa230884617e882e6ba96825a19e027748fca1e7a0f6412837e1cc8e264d656d7776966a21f9de666696d5779cf363a95ddb59e9dda3cd8ea66668ef65b45ddb21f8aae5b5c0c65b254273bd94255b2c83a22d567b3cd8ef659c541f10b93053d4cf0e0744f373cd8f0e7794f3777b96d638b8f363d496c93cdddee5b58e923cd882659a8c820749dda59ea222) (ReplayFast.packedGroup 6 0x613415b01799d2835801b1b0805e6748526024815a0259a6a69f98aa16f84562a88a9e2aa8b0e2c49a761b1848e1f6921601f9a8e01e87f61399a1633097565b88d121d5933222b893225c86f61bc84766a49aaa650836609989b60f880191fdc5262a787da4859a8e69d86c205698aa69f805e6748bae2ea8b0e2c488e265083e252a8ab26aa86f669c87d252787921fd9a85238c05e67485260248c091fdd6e2685875a60c47db01799d214980922a78aaa5ab809669a9a766a6851a1b098aa69f8b0e2bd99420f88e7e39794b11b1c09669a805e6749856577851a6a646c3149809669a9a7e62a85be01799d22c38af611f852a1519a766a686c265083e21b186f66aa8e7a39694c91b1da1669d8b0e2c49a721d6872252e46c36a69a1669d805e6748b0e2c48af61bf86f26aa8e7a69c875a396872259b45270259a6a69f98aa16f805e674852611f8345149d8aa61380620259a6a097815a21f9a7e16f805e6748a9e2aa8b0e2bd85261229a7614587da1bf86f26aa9a721b09a9a39e8e5a663933a10b83291b0c09669a851601799d212384561b18e4e01f9aa21b09a16330809669a85161b18e4e36e8d1224c87f63ce9052041878602d871a85147f782e914a0418f4240c86851f6d84e0259a6a69d851669f98aa16f805e6748b122bd99420e983e20db96ed1b0c09669a86c283298911b0c0be0259a6a145805e6748f3a41480fe1e1836e1c886c265046c70259a6a215a0b66a89a168429891149c09669a95de1459a7511dc2864d9446f2a082c9056da7e62a847665083e20259a6a16f805e674845669d8896074847e528851a1399a9a6858cc211b815911dc05e674810b2ea86fe2e28ebd02eca9e2c28af6261898a2778ca1025c05e67485e6025984e01799d22eb8baa2c48af602e86fe327994204284924d7802269f98aa1bd83e269c87d269d83a60db93d24f393da13c85221f687926859a9a4f79a8620ea145042c096613805e67480ba1bf994201984d214985426859a766a680be32a84766a389420428f3a83284aa1c886f669c447702f805e67486fe65080662a7a0a224c86f60429ade69c40bb025805e6748a9e2c28af66aa80ba11d84d214985426859a766a68c6639686c6328a0a227689891b1da9a32a984e02f805e6749a8e2508cee44ca0ca12a87221b0c6f269c447701799d20299aaa6138b0a2c38af681a84926a39a763229a9a39e8986396852211d40bb69d80966139942019805e6748a9e2c48af60db83a602e84d214985426859a9a02f8caa3198e5a2389a8e828893244f40bb025984e0db805e6748baa2e98a9e2c28b0e81a9a8e2ac940a13c9a16182860e4a39aa228894723599465025c05e6748096325853d025c05e17999d101fccb611b406b2a780b9017da7601f9a1669f86c669a889616d84fe01a805e3f7902a025868511bcaa62a88c7e8b3409769a809663f863e056cd9a6a84097090824a094825a62a984e6a4808a034853a1b5405f1b19a6a13f9a7e16d805e11a406b017998e01f9a1601a984e03486c669a84fe69f85b66a68c6e11b8fea3d5845a2a88a9e2aa87f602586c2259877e028805a6a489ae62a815a09981bd1fdc06a61386c669a9a7e16d9a9a1199a8e1fd888317c83451fdc07e68580d21b19a6a13f9a7e16d8c6e11b8fe63e0808a0a69cf665087f624c81460d980851fdc6c669a84fe69f85b631b846e3fa90b201f9a161168aa62a88d922f79aa26aa8cca8b4406b6a686c669a84fe69f85b61198a9e03a8562577806a02e85f11fbc0a26a346c701f9a162eb8baa2e98b0a2c38b12183928e18286066a88a2263f9a8610787ce1b1869e1fd88821fb9595220ceca4c747f72eb8baa01f9a1618187ce6a1860e6a89a7e2a98aaa2bd879269c86ee3639a9a87ba1851fbc07e685860e6a886063b29a851b1da7e01f9a161819a862208bae2ea87ce2c4860a10798fe2c28ba61838a226a88b0e4a386c61fb8eca56b47ef380881e66389fa07d9a920af938d1b1c9225cb40bb24c89422519a8e23e9a9101ac06a13f846a3fa8f4201f9a1636480ba6a8863e63f40bb02e825204146c30258a9e87044772509639021ce5e228878901fc6c61368a9e01f8fea3d0808631e8c7631b9a8e6aa9a9a028921662a984e01d80be63d810603f89320db86c265040871b1847618484da01f8fea3d089026a380861fd98aa2b1872269c846211d83d261380be3c8816a1b18aa61c68aaa1bb9a7e12584662c48af669a854e225932a27881de02699420e9882e0db940511dc07e2b1872269c8aa61c68aaa1bb9a7e1e38fe641f847669a889616d87ed11dc4da01f89026a3808663f84766a886161b14ac701f8fda83286c61368ac54cad84e6a38b0a2bd9a9225f893e09a93293c8c2420a0810624f9a912b1c4a21278cae0309aa219098fd1fdd98e2b184661fd8aaa1c5808e2a79c411fdc4661368ac669f85c23c89a721be99420f8889a1fd4f231258bae2ea8a9e2aa8b0e))))) (q (q (ReplayFast.packedGroup 6 0x3e58c26308871a1c8871e15d900e3c780b668c845a332863e133818a18e805a12099f5056e09615a407b01e9b65042e09e404856901ec5a6058962e403a09640988a2040807a657408301d84fe11a407b40fa05e169816211380720b78f961b3871a1c8871e3048c2611e8f1e02d80821348079020e12202098f2672863667d41033649b5d020c07a14b9a3101ee14668c406b2258b122bd83a601a914660d406b169825e145940215b836e65f40671698345005c002169805e31c88c605884562a78b122bd807e00584d214b847e01a80660bd8ab20e9941a0db9b82622983a32b962e031900e1d9a0c6128406714b84d200085a60588066348962e406807a60d98461bc912e36e985901ec5a6058825e01e406711f852e0008bae2ea8b0e2c4997e6d99a5a08886f21f49b0e1e7806501ed9067b2889668c406b6189b3a6419a29005c45601f8002169805e31c807a2318162322844e2a78aaa01a808261899566c59b3a09780a61bc8d2258b9ae6403879e36e903e3cf91261b38ca60058d1224c81020ca40830178002169845601f806a058808202e825e04286f2657997e2259ec9042c05e115807e000806a169808202e825e01e81622eb8baa1f4810a2259b666bb962e6418dba4039a3240f8f3e330914a70d8932041410b32284562a98aa22c38b127b29b666c3879e4538d1e3178cc21d69a5a1c895ed02ec0021698162622983661a8d2258b86f2225914e403985a092903e1e78dba60b8f1a844987218d9845020c45601f85a631c81623228516139988a60d984658b86f2330900e6168d0e4578dba3938dd501acdce2ac8af62c482f60e985a60588a9e1c2806a0f88ed252a93e602098626ce825e58b8dda67c40832a7851670c84e61db98461d094d501acaf62c483a62a79b1661a9be21459409017cc7200081621158092615854616685e601f805e2ac806a02089b60219b666d5962e552900e393915e37840872ac807a00081620f880863e48bde24c80ba67c8f4e3d18f8e825831258b83666e7a25666f40bb090a0fe05240870588f5a3e6901a82f831258b99be64a836611d408301e816283990a23e4a0963d6962e07083e26d9406b373807a6ae83e201a9ae2839406b2c38af626d806a6b3405f115807e61585e6166854631c88c60008162113805e26d80826b69aba6519ace34886f225c9aae70d879e36e8ca68308575020d85616685463738002058844e0208d2258b900e021995e6d586f225c9aee70d8dba3299125021c0020589856166962e404907e403905a15180921158aa62aa80861bc995665c889625c954a70d8e4e330993a13996cd021c002058818e2eb8ba62a88aaa2c38b1202180d25d5805a1d5809718d8189021d62e403a0c64068d2211380863078dba6b99a226c08896139897245384a609080b60524087449912e3299a4a25c9c35020c45601f85462c38af66e7806b39d9549017c45601f9856179859a151809231c807a2358002058818e2e98b8a01a80821bc805e27c897270d8cc20218f4e3d1903e825962e6ce9b0e696879e482408706f8242054814a0e380ca665824a63a408301e816265f99463488572403901642a8f5623781be24c8242092814a03298e5017c45601f9856166854631c807a00081622eb8baa1bc87d2017879e6c38d2215c900e40590aa3d588de06f893209081520e3999d017c59a31c8dce01e81622e98b0a017893225c88de28490a23e497528258f5a15d81be3488a4e6e7405f2c38af6017406b115807e1668c722318c8a113995e6d986f23489aee15c8dba40390aa44988de3298932344405f39d8d15000c05e674810a00040671c89661006c9ae3284003006805e674a0d617b800269f809669a8b0e2c49a7622580661bd9a7201a985614a9a9a685875a1c88dfe397970101ad94201799d201986f669c82de2ea8bae1f4800200685ee69f809669a9a7622581d22a780a26a3808283584d22c48af661383a60db942e1f88dfe0c294523e18e5e0ea9a9a14b9a15019da7e0259a6a69d88960068a9e0289a8e01799d283585ee00099422c48af66aa80662ac8c72512806a0e9400301799d22ea8b8a61f800101ac4d2006805e67484560f4985614a98fe6a69a163969e8e4558de1019da760068a9e1fb9aaa0259a6a01799d2115801a0db984e0f498fe663829a2a78ab2106825a6a4836617b89e261590e66a6893272140036509a7205680021349a7621f801a01799d2115836e61383d214a854663f9a166a687227a38ffa3e08e5e1e1400305684d201a994269c82de69d887e0199a161c887824149056832a0ba3e286ca6938c1e00084a9019c15a134806a69c994269d809669a805e674852a14b984e6a680666938f2e418808501ac15a01799d211f994269f8baa2eb87d269c9a760068b122bd83461f885261c89a1614a852e61383a66a680ba0db806a50c452701799d211f84d269d887e69f809669a8f9682e90521e1a042397836e6a69856) (ReplayFast.packedGroup 3 0x2a98aa28b4407b67b807a1e880960409b4a18e9b65040db160259a321c884562a98aa23259b663498c5e32981023fca08637191de30886ca0b7995d025db16169816258b900e83180960569a31006c01a690415b139872232b84a1040c4e673a409705885a658b901601e87a2056848e12280963308101025c4560588566113818e2eb8ba62a98aa22a78aaa3178d4a1df995e6d29b5201c82de2318f2a02d8096016415b05685a6577851a1459b5e6159869056c52e040410b2ea963d01edb161698162159844e0638bae2e98aa22aa807a0568fda020995e01c82de04286ce)) (q (ReplayFast.packedGroup 2 0x660806a005921665b407b1598bae2ea86b601e879e1f481020568223366997d056c07a1e78bae2ea85661ad87d204099564af870a16981620258ca632d8cca65d993a14687220e841031698566197818e0f894be17c847e52785a6058856a451901619d98a501ec07a11986b61c04097) (ReplayFast.packedGroup 1 0x1ac162169997e58b900e817807a65385662a799560208d9264d99761bd852e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,66945726),(2,16661580728482),(3,14315832778760),(4,114349),(5,2152852715370353811981),(6,3826487816120207398),(7,472901975265379155712518),(23,2152852715373050759693),(25,23098316301),(26,295140775948935104064893233165),(30,7434079851271693),(31,32139224738),(32,10277760248334861),(33,20281916443408716431429512161567504869901),(37,16868410238626),(40,55675533),(43,7189315729775117),(46,151112038590674140954041953294856),(49,7470928281763884),(53,4439367835569164935),(56,16795505303560),(66,66968787),(67,3500503712831706249),(68,22725862023),(69,13629179370631),(70,27019784839),(71,13835337014407),(72,13834129845393),(73,114340),(74,7611458537465989),(84,13766483845257),(85,2995145783654937),(93,8811378329066123),(94,1177662016856293062292118),(100,4494115958587740834),(102,3418735590516753),(110,11839114910345),(113,3500891359399975558),(116,25814925356),(120,14041896524423),(121,27425579149),(123,65653468),(131,491976252532953694112836),(134,14321487258247),(136,16383594226196),(138,6836922119429764),(164,1876493624525753364),(180,7297001301549704),(184,15238272583739411),(188,49099411),(195,5119330611738457105),(209,88108),(213,25543124622),(214,8212346883627145),(215,33468273311),(216,276136600307031751799606276),(218,174925),(220,19248976242696),(222,19257708261908),(223,1749582213826227220),(224,11839114384521),(230,21515020424),(231,16995225774216),(234,7009610039469812233),(235,4476813809827357),(241,8774262013637265),(242,3897947000169374865),(244,14521590422153),(250,4403689498477889548),(253,19657937923086),(254,8777913284789410),(255,19662099985422),(256,14642206966562318),(260,2996179539890708),(261,6768477522702486),(262,28491950096),(263,13078081645710),(273,20075359784997),(276,10915271776421398),(282,20072003291652),(283,3700035867360434312),(284,49114783),(292,15691170269828),(295,20210784423430),(296,20217230544935),(297,20217226874374),(299,27952979976),(303,114353),(304,16041623494281),(307,15829951401606),(335,15691842407049),(341,10351223251427879),(348,20492642702858),(350,26757124263),(355,15695471015578),(357,16105367230090),(373,27425327757),(376,31319214733),(409,4902736166918562316),(410,13217269096497),(424,25949459104),(431,50687664),(437,4204719950711295108),(438,3772057729416629380),(440,33619830459),(442,2199276666274933978254),(443,16655125669522),(452,4404040660652468370),(458,19657938711054),(461,1996002546301737705101),(463,25954178701),(465,16998722261159),(467,25549431974),(468,9997656972077073),(474,6414017346175545),(489,5662827526694663706),(493,14041897835146),(496,25550480554),(497,17133874262673),(508,34279866009),(512,2995146320525849),(516,6768205724679711),(521,34291150495),(525,66945723),(528,66945719),(531,3418735600738828),(533,33348768424),(534,34274635418),(537,17549285473944),(540,1533938094002418198),(544,12117487982636),(546,114241),(559,25952075921),(563,984109663875323186975876),(564,6677218499084),(569,11406619798702596),(570,65392839),(572,33480354509),(573,28507738309),(575,15695473642116),(577,31468132524),(583,8178677567555720),(585,16386294125710),(586,17205822317727),(589,1748489366777371660),(590,14041896262276),(595,1750392832129249814),(596,32795876009),(597,1551520861901215186039304),(598,4439755275993715350),(608,4186954324373479560),(611,15348110280749),(618,16386830994574),(620,3848347209169083053069),(622,33484819160),(623,14678209252042764),(624,22825623914508),(626,1159216066543118690894984),(628,8813234024190106),(633,55939732),(639,11759150178276422),(640,1578896606172082413016134),(641,11759150178277902),(642,10106652781723153),(644,16383207118022),(645,14321487285390),(646,16383207117966),(647,34279887505),(648,16383071587470),(650,7572182309449),(651,28604362407453),(654,130753),(656,25949454481),(658,50689696),(678,2995146723179033),(685,4087239075467788),(686,11969020535539732),(687,11970670340647444),(688,17143945319077),(690,25950246541),(691,109209),(692,33476151449),(693,16797136160916),(695,1750639124755791386),(696,10913279717174822),(697,25550483098),(698,17557085609649),(700,7498148007314492438),(702,1750392832935080982),(709,16042291978889),(710,50687661),(711,8527906588944018),(713,13689750181400079),(721,66974391),(726,16797136136333),(728,14677183296715290),(732,23667754636),(733,22831396067852),(736,7516303143849202714),(737,34290919577),(740,29712021162),(743,30655210155),(744,2346093590880569814060),(754,3418182885061137),(766,4511988654049408142),(769,24202299093072),(771,23129574025),(773,7330053753970733),(774,34274628767),(778,66968766),(782,53565603),(787,124099),(788,15760426879112),(792,17075374771368),(800,66945695),(801,16039071025805),(806,14816060118673427),(808,28507736741),(826,13766475698716),(830,4367733621030212258),(832,66974380),(834,33347194056),(837,33347178664),(838,181065),(842,31591069338),(846,17273598334602),(847,27295045803),(856,50687633),(861,586198708991077369472697486),(875,11841933744778),(877,14252096430734),(880,33347194024),(881,201515),(882,17212950832818),(887,6836920372496391),(890,16798722586681),(897,127717),(899,30793642197),(902,66974367),(903,17479206497888),(911,33618519735),(914,8953906156130998),(924,65399016),(928,8142874722520726),(934,17279518606498),(936,8989294401258658),(937,9998210889430041),(939,17548607307414),(940,65367705),(947,13449173917031486),(948,2220813917628941),(949,8989016565060799),(950,34291182830),(951,34291182782),(952,34291178686),(953,34290916542),(954,17557085609150),(964,6838640511356036),(965,7081983121665035268),(969,16867739141282),(970,7298155903778819076),(972,27432886863),(973,9856644067895313),(976,207625),(978,201485),(980,1320385537884763464204),(981,207629),(983,199439),(986,207631),(987,4205462953214157449),(988,217873),(989,219921),(990,221969),(991,7442766773364734481),(992,204601),(999,4087232486191633),(1001,32137910444),(1002,10076016906877465),(1004,213789),(1007,1750498175462418449),(1008,23380213643801),(1012,16383071587473),(1013,221983),(1015,201509),(1016,66974421),(1019,65383060),(1021,1172812185147399482385),(1025,1659510221278818836),(1026,1750498386051349014),(1035,17554119161506),(1037,1659615777616837140),(1038,8777776389260450),(1040,4494256695679222946),(1041,211767),(1042,215863),(1043,4403726886988241058),(1047,11704364718605),(1049,8600822928737442),(1050,211771),(1051,213819),(1052,8989020045529253),(1053,4511425704493668523),(1054,53565093),(1055,204605),(1056,34291176167),(1057,1750392832942423574),(1058,4294794424961043598),(1059,208751),(1062,9891283660206128),(1063,7367717403566729),(1065,201541),(1066,203589),(1067,16383207119502),(1069,213837),(1070,170825),(1071,215881),(1072,4475677003494018184),(1073,14502294250099724),(1074,215929),(1075,25547587649),(1076,34274623127),(1078,217935),(1082,215893),(1083,13081841052814),(1085,4294758270175584268),(1086,201589),(1087,5174290599591316502),(1088,22279223282185),(1089,24202299085329),(1093,9997661808900634),(1094,220001),(1095,1750498381620848652),(1098,1588262417285523468),(1101,34290651816),(1102,14458657797791),(1104,1792762621681473227908),(1105,2255999497677325),(1107,978832084474884268042),(1108,25953123993),(1110,4122354189100548),(1112,8262059592213),(1113,960764735757178124825),(1114,49114778),(1115,2309344500427554098308),(1116,16040145817797),(1117,50675871),(1118,4602343361617167522),(1119,22969371630153),(1120,50668095),(1121,55941268),(1122,10033394724647446),(1127,34289608379),(1128,2092664683809223190),(1132,109243),(1137,6677218756628),(1141,8174203805159465),(1142,12185801661065),(1144,6768202503454263),(1145,9997661133616145),(1146,8949636802314815),(1149,31326309001),(1150,23128252557),(1157,31328406153),(1158,6203733590430247),(1159,11839786261130),(1160,17142341011592),(1161,23376050819604),(1162,7473128781458061),(1163,25140474513),(1164,16039743135881),(1165,65383108),(1166,4294724056216865929),(1167,33476156057),(1168,124599),(1169,30659676804),(1170,24459373596),(1171,12806293366930),(1172,33333790262),(1173,9997661003594266),(1174,27686642253),(1175,1996074709655453241476),(1176,4402421487757457456),(1177,2345768484110763827727),(1178,33468270233),(1179,17554119163042),(1180,6977933679333511),(1185,2282375887980882598473),(1186,2254039801739206746124),(1191,5992344015088137),(1193,12117891959944),(1196,17205419656858),(1198,8950049103183926),(1199,83604),(1200,50689719),(1201,14183645102673),(1202,8388132922269838),(1205,7048441742037636),(1213,16042292241063),(1214,11839114382980),(1218,7190413071374861),(1225,4474127646628019743),(1232,34288009915),(1233,17556951106722),(1234,13217241003549),(1235,10068163423646225),(1236,15966584522793),(1237,8527768477060754),(1238,2996169743511343652),(1240,2346562741221358864920),(1241,5921439236297348),(1243,25009673866),(1246,7050087910122048),(1248,66945709),(1253,14183645126737),(1258,8739762410117645),(1260,12117892223628),(1261,13288401875088),(1262,1182753373286037198025866),(1284,17479206486070),(1285,34290919596),(1287,3482841708711917584),(1288,9857680237408788),(1289,1154493683242808130757292),(1294,4830008420404043277),(1311,8953893373395480),(1313,12528158519831),(1314,8949636786060831),(1321,64087724),(1328,16800081865892),(1329,16798200715432),(1336,3068228997557279244),(1349,28507685469),(1351,6992122648472062980),(1354,16448426692230),(1360,16448426692233),(1361,32794563220),(1365,3752846776486359593),(1366,11979542804607061),(1367,2051487103507484191878),(1368,1154493683242808130230440),(1369,14321487285439),(1371,8950049639792159),(1373,17556412662946),(1376,8949350357302815),(1377,7516303142908893722),(1382,8741766830563977),(1383,34291178679),(1391,738988346639628114956),(1392,31064168620),(1398,50675345),(1399,23129511976),(1400,8213862748890262),(1401,128213),(1402,8989020060222626),(1404,11687544079538705),(1408,29968112265),(1409,15348108646925),(1412,9999031630833676),(1419,20493313791498),(1420,20218434833926),(1427,2291221236860564295701),(1433,9859950664497689),(1434,17137102569105),(1436,8174478147244077),(1437,34291142295),(1438,25950246543),(1439,16655125669525),(1440,8636832742474914),(1441,38401764895),(1442,3500750830217794694),(1443,171807),(1444,617715662867071795068473478),(1445,1792762621682012202116),(1446,1206513730503195102030862),(1447,33480855193),(1448,5912387944550011462),(1449,2995146326817305),(1450,1587452352362197524),(1452,4403688127314588205),(1453,11969020128410137),(1454,14389796225677),(1455,8600948530538508),(1456,34291162807),(1457,4582844745842440717),(1458,50687648),(1461,8212275476602888),(1462,5119330199421596689),(1466,2584130318511991168525),(1468,20080191621636),(1469,2309849960703174187652),(1470,14588969297033),(1477,22724817541),(1488,7261749535613498),(1490,2032968233056112547972),(1493,31320526473),(1502,7191381596742208),(1503,7261750340919872),(1504,3826102565609973824),(1521,66711744),(1522,917765533638774783287942),(1523,14045654590024),(1546,3843904562168146566),(1551,14588969297037),(1552,15691170269833),(1554,25950246567),(1556,15829951401615),(1557,31317904009),(1559,66968763),(1561,6767034683171465),(1563,49903267),(1565,8988401584932002),(1566,17479743356986),(1569,4494185913276007586),(1571,19662107328025),(1572,20218437193225),(1573,15348108695597),(1574,9575652813709838),(1579,14592593963652),(1581,15691170269837),(1582,62771935),(1583,8246431608559242),(1585,33193800328),(1586,13217934114860),(1587,66968759),(1588,3465315412704778781),(1589,24202295128593),(1590,14041901505162),(1591,24202298038801),(1592,10351222039006729),(1595,15695471802010),(1598,27836912305),(1600,896327513966534466572),(1601,2001149307240846345),(1604,28368792755),(1605,31998188177),(1607,13833189533831),(1608,4184273421175365129),(1609,8811378325157022),(1611,3736064664379398280),(1612,31460512421),(1615,3419213677212177),(1618,15902170780814),(1620,7120114410920075),(1622,8425033529643656),(1624,13286519414409),(1626,11970670339856969),(1630,34290130107),(1633,8739906291548750),(1634,17480554693136),(1636,8738937776423440),(1638,65383095),(1640,33476156105),(1641,8777846451187913),(1642,3356987761412609156),(1643,8951424834906176),(1644,1389292250501490705),(1645,34274629279),(1646,2994939759442457),(1648,13769686417425),(1649,7611458537466001),(1651,16661580711586),(1653,15966584508457),(1658,3537020408855556144),(1660,4830008073718340106),(1662,1750215465683399185),(1663,16798746210932),(1664,195),(1666,20217226874383),(1668,34135405096),(1670,34156400680),(1671,25949450897),(1673,23666706056),(1675,1995876162727504056454),(1677,17488074555422),(1679,17140329846928),(1681,4493762392988131464),(1689,15691036052107),(1691,23801436809),(1694,6203878411358757),(1696,31317641865),(1698,2273100658525699920039),(1701,31466821677),(1703,49109663),(1705,50689705),(1708,24202299093069),(1709,16662252603554),(1712,5851883828957705),(1713,5638853451076135),(1714,16655125669509),(1716,4511425012187601547),(1717,16661580187298),(1722,34267280017),(1724,6767516929038400),(1726,13835339641494),(1730,33349817000),(1732,2346201817042747686455),(1734,34290890399),(1736,4602448639852381346),(1738,17141807285410),(1741,17144352430754),(1743,17140191681186),(1745,17137233380505),(1747,25140472974),(1752,9998206727893516),(1757,7191376240384649),(1758,65379003),(1762,56732355),(1764,33472999081),(1768,8176609665829017),(1771,1792762621681474276484),(1777,64075963),(1779,17132664728724),(1781,12186470390409),(1789,66972862),(1790,8775843361131652),(1791,27418237485),(1794,66974398),(1795,4185192337487710217),(1800,25550483114),(1801,8600951751733284),(1803,8988677133927586),(1805,31333126312),(1807,32139219112),(1813,27019522705),(1814,9998692604721684),(1815,32139221164),(1816,16797136956100),(1817,14042574953097),(1824,3418735590519313),(1831,3753199043803634218),(1835,12117487982637),(1836,4293630999095958058),(1837,6274522591290413),(1864,5047133657292880409),(1865,14044723763341),(1866,8174891000975405),(1869,5911824444034404872),(1876,4401717386933198893),(1877,1587452352362983956),(1879,4602448570858699938),(1892,2996169743513440806),(1894,66974903),(1895,8776947720344196),(1899,8777703634588292),(1907,66974395),(1910,19679414073878),(1913,34290916545),(1915,16105367230085),(1923,66972831),(1932,19670831480345),(1938,19662099986969),(1941,33484820633),(1946,20072003291661),(1952,20218434833929),(1953,1533409089457764889),(1955,20217629527567),(1964,47270111824),(1965,17067442467894),(1970,1024948944659158147082),(1993,17477312729116),(2042,19670830431770),(2043,19662508932637),(2045,16661034392226),(2046,12804933321277),(2048,16661037286562),(2051,34288008379),(2052,16383207117454),(2053,17205419661978),(2054,25550477978),(2055,27836912270),(2057,8777703231672968),(2058,9892103855810577),(2059,130743),(2060,213845),(2067,211743),(2069,147217),(2070,10351220562611727),(2071,203557),(2074,26486067365),(2076,17131724417160),(2078,14252096437905),(2079,66972910),(2084,48846477),(2085,199467),(2088,28506688165),(2089,33484826825),(2090,27432946341),(2091,34289608370),(2095,4829585862192536068),(2097,203559),(2098,199463),(2099,8777913827689634),(2100,66944183),(2101,44124813),(2102,24202295917081),(2103,17074569463976),(2104,16791488254117),(2106,15696548432516),(2109,215833),(2110,25550480538),(2111,16378902418055),(2112,5174288396266005526),(2113,64075931),(2117,17205419664531),(2118,27836912273),(2120,5478632319866641933),(2122,17143962644659),(2126,8811376985584781),(2128,14864923570824),(2129,16036109831814),(2130,14678216110543884),(2131,50691217),(2132,153381),(2133,33484288183),(2134,64087772),(2140,66974428),(2141,29712021170),(2144,26759229106),(2146,4385324640052536982),(2148,7507624615810182),(2151,13835337804948),(2152,1533796807164049945),(2153,9857472864203286),(2156,16383207119558),(2157,65398935),(2158,65663708),(2159,65386683),(2163,26749511816),(2164,9857679023157780),(2165,8530729736176802),(2168,34290919640),(2169,64054435),(2170,65400024),(2171,65384631),(2172,33484826777),(2173,65383099),(2175,10032021148561456),(2178,66972859),(2180,1894291770786889143430),(2181,127720),(2182,33481125529),(2183,65399961),(2184,66974361),(2185,66974424),(2186,2300843185038520583330),(2187,9998211568384537),(2188,19662099985433),(2189,33484812405),(2190,16042560671909),(2191,34291184366),(2192,17474106212368),(2193,2273154701721233337481),(2194,4185190698962670092),(2195,66940575),(2197,7367300252774537),(2198,5921439235773062),(2199,66974446),(2200,8989226084438184),(2202,17475179954200),(2204,13078217176217),(2205,24202299088921),(2206,19662106279450),(2210,16383207118025),(2211,14863981678613),(2213,11839114910340),(2214,16864779538629),(2216,19670830431773),(2218,27432946308),(2220,14038137640073),(2221,10068163423644689),(2225,50691241),(2229,8989225404431522),(2232,16452059996303),(2233,5173551107811849236),(2235,4422058708291650722),(2240,64068283),(2241,8987851014896802),(2242,50689712),(2246,14818671324571656),(2249,3500750621911618697),(2251,6836920374337156),(2252,4602061611485199522),(2253,25953915537),(2254,33470901919),(2255,8069338562644104),(2257,12872191914128),(2259,10104240880494604),(2262,8988400770710690),(2272,4902736442195976712),(2278,50691245),(2279,25953917609),(2283,60122281)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31021,get4 s31021 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31021 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67d84fe6c740b767b84fe6c540971409869020c45e2a98aa2161968101ec016000807a1178aa62a88d323258c5d01eccc201e85161479b3101eccc201e9882146986101ec4d2005800230b80921248aa22aa845e03485820164067005800201984d201e9836145995501ec45e2a88aaa02480d20168c9669940671178aa62a899361419976330805f34ca1d5006c05e0069955017c05e0058632000405f01e83e201980820178016000845e01f87160258cca6728506694408316f805e01c801a643a0be3d3a05e79a99e5019c01a357805e01c85be00580021178082135846a3f7902a3fa8f563f6a0ca3d78066643408716f8345020c5be63ca0be3d3a0c601f9a0613b9e8d01ec01a6c54067057824a0309a0a82f81be848849e080820632c9fee2658a325a389fd017c01a6c5801a0179b1e6558016000865e2a785be0f888861768632074990e22b824a50780c5017c01618b8001006c016000845e34d801a019805e16f8da26d740672a98aa232d8c8a317405f0058002189801a005800234d845e2a98aa20178c5e121848e3228066577405f0178346005857e000405f005800218b8016000863232d8ca630b801a1178bae2a98aa22aa8b0e2c4875e10786ee017847e70b807a6889a3268e871e1e4966101ecaa62aa86ee01e87262e8407b6bd9b4a65987220f894b9017caa62aa8b0e2c4875e1bb870a37380660058002577848a01e95de1178aa22aa805e1608ddd01ecaa62aa8b0e2c4875e1bb9a2268c9a3a1c7879257b4067139851a694405f2c48bae1078a9e1298ff23fea0ca3d28f82409805e22387261a1949a57d87823e7953d017db4a659943a646401b005800234d845e1978aaa006859a1c580660258ca633285524d4807a017924d01ec70200580021e386d21eb807a02099ee64d99ca67d83e21c9949901ecfda3f9a0ca41f80861559b4a01e9965021da3264e807b22583e21fa405f2c38b12017401b005800234d845e19787161898066006807716e85be67b40672a98aa28bb405f189862e1d7401b154935257740170068462005805e01f8da265d405f0568076017801a11880162a98aa22a786f6019847e1238d2601f8c5e33280860f880b66ec9a5213994aa2ac807a6e540b72bd8b0e39e851a52c8e5a67f40872bd8b0e39e8a9e6db80866d79b52396851a59340872a7807b2768ca101dc01a118801601f8da26cc407301d807264d406b14699e5017c01a1188016017997201f8da665d405f006846200585a61598b0e2bd807e0179b566e683e204086f66cb8e7a6e9851a39694ca11f94b1017c01a118801601f805e0f88069017c46201f805e01acda66d7405f058807209985a606d8f5640c818e0d1846201f8d26159865e2a98aa217c848e3178cca3699b3269488961398685006c01601e85a6159865e063801a6c0834617c845601f8da66c1401b01e994e0059aee3b49af60f880721698162063805e67c8f4e42a856601a801a26b89da6bf80866c1910261682b666740874af807d006c566197801a6c1807e11585f230e401b831a05e00696f2678401b3498aa62a884563258c5e3329a2213b9e8e006406b349865e2a98aa24c1919217c847e123807e31793026c18cca13b9a21017c24a006c642642401701e80163669b0d005c15a01785a605885661978a9e1bd806611f848a01a80166559b3a68a9b4201c83e258b900e405a0c63d5989267c81c2618826626b80863289b25005c05e056806a019847e2a98aaa225801665f9a5a3b483e21399b8645182de5284017017815a01a86f616981621598a9e58b90163d58d9202d993a6989a5201c83e2005801a07040b7169805e056806a225816258b8d92403a0c6019848a11f86f61598aa62aa8cae13998921289eca58c871a090826602d86ee1e39146660997602e86d665c406b1bd85a605885662a79a326d99b6e6c584e601a99066d7986a00592166d442df1e38b1d056c5a61598103197818e220405f01e805e6bb810205685a60589b666c599ee58ba152020415b1bd9b6d040c05e11685662a98aa22a7806a0409b5e330852e32280163179b523288d4a81a4103373871501acd926d9405f01e805e22599566b988966ce83e201c888622585a605885661978a9e58b900e405a05e3d599f282f81c2099825e19d89ae79a806a1bd8ca26189b426c9852a024808501ad9f618d98f1017c07a01a8cc2017997e3649975017ced2451878e040805e3649b05040caa62aa815901ac07a01a81021e39145056db0e4d59b85040c3e23b4807216981620179b0e6bd962e4058f5682f8636642405f0f88ed201c85a605885662a98a9e2aa86ee1d09b1e6e1962e40390168178f5602099f20708d9267d825e26b9b7e1bd98723289b8e0179b7101ac07a16981622a98aaa653997e58ba09640981021bb806a1d0879665941031598bae2ea87ce20b807a65386d21598bae2ea87ce169865e06381d26bc847e133995618d80d26399836145a121) (ReplayFast.packedGroup 6 0x2978fbe67e82f60d195462b18bca3bd96512c7c0e22c4835625080f228e8ac627f8816296855503cc83a1d740e32c497622c78c82607a33a5c6881a59a946e106835625081a63818dfe4b492ce2988bee351a0ce87a8b6668f97da03c80e2054830a5518e9637286e65be4bef0d181e61f886727249d3a22a9d0d2c7d2d24b3835625095c62c7971a5a18fc63f38fb243689460d18dfe3518e06833a1ea2bf8b665f68a3a6078e8a0eb917e35798061a388c210c82262f7ca222f4cb8e2e2cbb23af4b1f51b835625088426079e323f18fb22518b1a0d14b132f48a3a2a849470ee92550d5c9ae25183562f792ce4b48b6e0fecbe637f8d4e621435726b89462e28bde26b894651b95260d591765718b125f683fa2e84b135d883322c498062a7981e78c8fca83d8b1e1068f360bd8dfe35588c222d94a639c870a353883a5094b1f2a7981e3a28b1d2c4c3320ee8a3e28e981e3fd8b121064bdf26b89462f4d81a3bb8a3a6074bab20d8eee60743570d589ae2518b8b2f988366078eee86f981912bcd560d1435726b89462e295c610a89ae2518c826078eee60683fa2e897da12b89ae2518c826078eee60692ce211823a0d58dfe1d78d5622c94a639c86ee353904d0fed2d24b38e320fe4ba32d9a1e912bc41a6018a4e51b893203c8a8e21184ae8b181512e2c9ae25195265d883f210c8a3a6078e8a2c498062c7cd62645971a35783ad2c4ce8a35983ae358971927ec83e22c49470df89fa1e9ca3a3bd952d0dfc7a60df898a88889b50dfc7a6251894228e837d1e3c1363db437f0df89fe10991750dfcaa22db878e3aca21e8858dfe3558ac62ca8e2a0d188160cf94c21f8837e615a28d2c2c3ba5b647a725087a62628a9e26d47a725189421e9884220e875e2a847a728e8a522a88be62b18d5637f8ebe0d18e861f887a61068a7267e47a72a88dfe0ee8bce1e3869e59a88b227f87fa5a190063f182f641b87a61c24ac73bd971d2a8cf023bd98212a7cbe685c4a533bd947127ecf0e53d43d707289a60f58212654498b27e898927fcef657249fb3bf99ad1d7cdfe86d875d251c94625049f3072a211277d9b6306498b3c397b9251cbe6251898a26dcf0e3c097b5262e1be3c39731251cbe63bd8f02251976a85c9765251e1be20d98211d7ce3687b8dfe39c88b21d78b6638192f5121d1223de8485250c9425fd8ef65fc49432508945259d0d23ab494728e9795250cf0e5fc49231389c01240cb6605147f71389ee5086c21a26781e91fbdc9e1fd85aa1fb47f71fd9ea507ac02200d81e923ec29a23048e371e9bbe0db9d09237ce961bb48af2e38b9606248977da9d1216c9f0d223c296193488714b8cc261447f772785a279d47ef7cf859e7db47eb1f687ea16a85b677247eb76d85a276c47db76e9dd61679df11f5c6de845459705c85951f4c49222c802662f47b718b88b11e8c17262f47970cc8fc243888b28139dd91dfcbd265a475b1d69e927cb859e7d6475b1d69f0616d9e511d6c5aa1689e6d1d5cbe23a58dee3af474300b80520ca92bd1c6c3b60cc918a6d8471301298d91b3cbee56146cb75486ca75385a67d246cb16f85a2740402b011802a07a46c78338e751b0ca5623689c105ec84605e46872f88ad519dce3686d875d199cd9a3b342ef0bb83d918acf025754587011802a07645773bc94e515bc8da29491c515acd7e3909979155c3322d29009149d33e3bd933513fc3ce1f344ab3bd933d129ca72296932d128cc2e30fa3310d3c34e647449f3a7916d05ec4260d2817a89c448f0c0a02a86944870688665120c13a809447b3aa87d511de1fe0c3446b4c9957e1ff9591113cf325e943a362b87050c4c1761ed430b0648e710b7ca5a4fa422316b85b267b420330b95c1070cde637241bf1b98dc906dcc8a1508d11056cc8a1508d0d048cbe627c41032d9897d031da028c18d8902edf523669f8d019c06670140b7159818e16b98ca6bc409710b835204840872f39105020c24670140670199ef501ec5f201ddcae0d14073325a33d01adc2a13e9f71019c512790405f2dba155006c85e5a5401700680162278069005c01a0888016000801a019807601e8072020846a3f6a0ca3f9907e3f7902a0d18aa62aa857e8488da2366992a6ea9b66188862a01783e26969b8632987ea12887921c686ee6c3408301e801a3669a0d01dc07601ec01600085da021801a01acd9a6d94067005800201a807a01984d613999e501ac59a01984ea13584e613499e63039861019c06601a85be68c406b01a8016000807b176834501ac06667284fe68a405f1178aa62a8805d019c07a0198cc2020806a681408313f85066cc406701e80762eb8066134801a00580022ea8b0e2c486221878eea10780b613380d202e808203183e202599ed020caa62aa857e0208711031d4ba533882252040bb67d850261c40b72c4801600086222eb861e107801a2c38baa3ba807a019871602087021b480b616f83e252f94ce520881e)) (q (ReplayFast.packedGroup 6 0x39c43733be837e0458e1a3c3981e87d97722b397fe2f68fee0bd9c5a3ec90963eda0f63eb90461f7923602a8dfa2d7947a87b972650887fe1d98ae2229837213a9dae59646831d9877a57e437f04589ae386837e668868219bcfee0bd99a22b3999a35583461f98f0e51e97725f997261d987fe2d4866e42694211a0cc020f38e9e2744663116845e191437f0df981d164cd56600457f15f82f227f456b680a32d11dcb96841446f21b870507ec3b60ee9591045c1fa045887e5f143cb680a0cd08cc80e20196e5062c1b24e941577f19ea61389ef1045c1fa0f28f0e3be81563c38efa08c97721f783ba2db92ee4ba86820908bd62228dfe87ba21e885a1b65c98b0e2c88e3238a87fe7fd83460688b0a11d8fae3ed8fba1d8a04e43a8f725969fee04a8cfe0648d065748e9a5f98a6e626827207c80ea045a14281c91420bd8316101922601697fe6b489a6164818908ccb6e090887e37fa1ee86f823286d97262f9843a5749bce20282f657497fe0cf99b10fbc61e15343cb07e8efa3c38bd605583ca8878e2a38c8eb25dc93c24ba92ee5c987de0f19ff61ff95d20d19fee40da04e0bd90922d083ee59643cb8878e2a38c8eb22dba1be0bc92ea4bb97262f983ca7fd9fee5ff83b60d18b623f14157055977251ea22e2008fb683d856a5c9a1ee0d78b66198415786f8b962f9815645a9725055d7fe51e887e055846e57497e6217830e2d9858e2ca89b90f2d3c24ba92ee0f295d121cc31e21c46e33a786e127fc69204c9a2629442330d59a0208c8e9e21783ce4ac834a0bc8dfe127831e1c5809281c480357488025dc4873122871521bd55a1c048671a293b11fcc3ce217a01519ec23a0d546635dc947a5f9a1a2596456b2cf9d2111bc3361d988710c3c3ce217841507ee02e3c3830e07e87f22198bd65c895ce0ed9fee3f1a04e3ec909211b976e1f79c5a0bd8d565fe91e64ef9722573880a4b992e215a96561d8867a229456b5518b4255da07d11bc1fa4b992e20c389fe15a9ff50c3cf0e0c343ef198886d0c3c7f207e8a9a11a83461f988662f5972257383b67fb90363f1a04e0bd8fb242491160fb830e5fe818e4ef8e9235392e64b8866e2298762595869a04ca2d62d0a07e35f863a190846e4304b432c08b2a6714adb2f98e923538ebe350957661d4a9b0d18f0e07e87f25c895ce0ed9fee3f18fb244597fa4b992e228dcd4e40b49ff37c919d1fcc86607e8bd63c39a0221d92e23a4a2d63549e0e2c88b026ba93be1fc980e21d8a4e1a097224b89a020d283461f981a2277976e27f83ba2c284763ee87623dc965609b812a07c811645049ff5c887fe5db412b0c78129219c86607e89fe2b687fa2a68a352b6e0d221981fa2b689fe0558a373c395cd219e24e07e8a3621f88652c4c3024714a3728d8ada5a989fd2b6cf0e5c84aa37659e1a2ac9e2928dcf0e5db4a2b81f8d4657a4a0321d865127fcf0e51d49b728d8c0d251de022289df1250d42a1d8940d1c3c32a1c348bf6809c2d21bc76222947c73a8a23d1e9c50a79c472f7e09ee61cb9f99106cb8637d87c62db8e2e39f9c5689841fb88881f90c1d7425d1974228f975907ece1a07e41ff2d98e6d07ec1fa0c1841a07f43073c39c0a1fe8a9a3a4945e2f9a1b907ec41a07e81ff3c393f907ec41a21f8436702a25e38b8f0e77394361f78f0e46d91ba0ed8bf63a48bd62a5886e361862e50a946a7fb833e40d899628c8fc60bf83065a68b823ec81fa07f8e8e2518f2a4058572775441b70287fa2a68e2e3c3a20a21b958e5a995790d5c34a6d342d30b4808626d8f0660642d302197b63c097b105ec4d67a940871e98356021817a20d8aa2885a1be31f8b9663b40e310b80e105ec0860d5882e2ea981a86f8b9e2e440e32dba1ea290a2160808e061e398c5021c0e20218c820b48eee3bd981a4b392d205e42d360792de4b6817a2a8408702189fe0218ec222f835625082d210681a602180e22078ef64b392d23bb981a6d18bed27fcef65d848bf27f95c50b4c0e2025c42e30240870388a3a0d589422c4976a02580865f78b6a60795ca10681a64b692de2a882d25c788166cf8bed0b4cb6a87b40871068a3a6078bda021910a443a04e3ec8bca2c28b1a5b4409728e981e2508a5a2f6842e1a780960b497de2d08c06442a04e22f8bc9025c69e10b8a3a60795ca2508a5a2fa8bda602899628a809604d971e2f2833e2058fc63f38ade40290b64368ada2808b820638b7528aca3a60289426078a5a2a197de77e8d9a28a42d304d82d1303c1a62f689963df90c5302c69e2304bcb57296865c74b130ed83ba56240e3038835620d8e9e2f283ce20c87ce2c48b9e2a84b130388baa60683562c48bcb0388bb610c8a492edc82e8534b9f22c8e062e74b1f4b28a892c4c8320f38e061634ac72ec8bb61f24a5311f81125f240e303887a71e99525038ca520388a3a3bd9769294c0e22b18a3a2944ac70388b120d589422c78c822d283ba37f966a8ce841a) (ReplayFast.packedGroup 6 0x15c80b53d5cc7e2c58f5515cc1163c38efa3f79535137cf0e3be919a28a93c102dc0b6380435b1ac8d523f340b702d820b7be9eae1369fa502dc0b609086b231f8d960828b163d58ef1082c5ea020820a137824672f420b17a80820308ea20909c1a05985720d689f608283f23cc435b09083593d5c2ba25c89ce3d540830209cd90d6cd562a240b731f9a023f3835a3829eae7d1829e02d9d490d6da0231f8fce1a483463658fda0d68ee13f7cf3644d4fdb3ab829e3054fcf1ac91964e18a2a6624fbf25ca25523ec8fa1404fbb0089a2d31bcc6e7dc9f5a1489c29140c50279c9c2a1449f713dfc63a22c4d7718d88b1237c8de35d9c293a8cf7e3a84f9b3308dc13e5c0d60174f9330a97c53e3c0224be4f8b0a786b1222c84610c425309488893e1c2821934d7735d9f6d3dfcf7e75082467604f7f098825671b4e6b38c9e55146dabe6ae8f7d13adef61469ee5139c4ee1399fa1035ce6639a80d5135c4d679c40d789180d501ac06a13b84ea71345177b485167014f7f0e59df1328cf7e13a8ca13dfdc2a13c9f59135c4da1359f59371cc663719e71343c0be3434f737be9fa613c9c513dbcece0ae8e013d9c8aa3d8ddc66b19e013d7dcda74b84f26f04f5b1c9872d3d5ca222a34b9b2e695e13d3ddba77184da780440f10384353b8c2be3b84f4b5288f0e52b4e7b33f8d3601982b239e428b0a28ecd3d1c5fa30a4f3f7369c060989ef13cecd4a3cd8d3734d81165888f025894f3789786167024d4b35281165888ef658a4f3310e8ee13cbcffa3e087853c8def27e784f67f1467719d94c13c7cb660544d3b18085fa4d08d393c6c4f27134eff0a7808a4b54ef35559f9d3baca9233c9a453abceae7124ee37719bde1379db93b4ca6e5f34ecf3b39d927b94ecf3b384de6b09e913b3dbf21369c39382defa7ab84de7144e033808e0a7e884da7aa4eaf7a984de7bc4ea37129bc20939bc93a3cdee3a3824e76184e275c4e8f72f84e27514e7b76e9dc61389e21382ce0a380450b1429eaa6fc85227a4450b39e850a1439c4d39edfa21449c39382c4f61389e9113edc4e6489d85019c4fa01944a3633860612884cd13ece0a13884fa6fc4e5b13d84fa70e4e0b7aa9c4e1379ef5380def6790850e7b94df77ee9eee13e9c4534ecd3a3b84def736824e75d4de318b926d377df727d688b213d863a7b44ddb10d9df1372d24a5374dc71379c29222c88a7434daf7d69ed21c89f51369c52a09a4d770959d79352df265284d3f04f84310e5c3960e28b2d34dd4b25288f0a52b4d1b680845e18b9d5d077cd1a077414f00d8026053400f097800d346c08a153450714184d613b9ea9141de421419ef5322cc8a8374c2378884ee771426b65688b1097c26a0979d41237cc22712825a6f247bf1ef88dd343c0620414cd73359179033c0ce050838a230401700598c133fd1365f1400f6f0826600342530949bc20929bc933bcafe2884253094825e71b4cb30979c51052d03a8338e7e2bf8cd5035c14a0548b6e0354ca714b864d147c51e13a9ef5328c4e670e45171459ee531ec26a7874c776db9b522ac995d31bcc6e71385167e84c6f147851a70e45031409bf21479ea9140c5061409c4d319d35a14084d67014c270a69df1308c26a0949d81307c27a23046eb31f845e0349756188808a8248f121ba4c1b25c8bed304c63a0314c0f17a9c65302d5e63284beb0ab85ea0794963258a0a90aec9720ae46d702282a21b54b2729c8be914fcc96179853d111cb263f684452fbccb6151a2392faca5a2fa42bb0ae8a912faca664e44bcb5e697b223697852ead5825f088225bf4b87022936515ccd223d98f628318dc658c85721348b7716686b12d8cf325f58a565fb4b5329593a52d1d79a1ffca624e1423308c97721ff97252d0c8be1858b712c3d522236950d2c2d5ba57288da56c4ae306a95212b4c68e2304a9b71c9c962ac9ca5268c9a234f98be2b149ff74b9e9216b9f2d274c11606881b24df49cb7ab9d4a16b9f4523cc8f26ca49a71419db9203c47e203494b11da019250c286195493f70a9f6e24f9f69229c69a04c92a6254887255199aa0c5858227f486f12e886d222dc2a0919d7921ec1ba05a8dae153418b068818921bc47e154480b0098809203c3a2551480b2699749047c11e6eb41c338a81c106ec27606e48072f596b5198c66235d480368989c91f9d86e45b47df31f9ab50eac4f20ea41173c181151a9c87649b43731a98345045c37221f81165f147673859545045c1160dc82d21a0ce92579466f55183450dcc1160dc8f0e19b999a1f78b4619bc87e1d987e62f88ace10d8802560a1be21e866e1a09e0519bcbe286f8fee0c9923637f8e723be866e76748033be95d11f9c7661f7cefa60747673f8a2225c6946e1d987e61f79dce5d847e721fa22210d9e010c8ce0a0c846831a089410c8e1b60c8477b118a1e5006c3ce21792b2006476334689490c8ce0a0c8437f82b88bd0c8d23e0c88ad281c91f6))) (q (q (ReplayFast.packedGroup 6 0x7581ba04180b6151913604180b61519856004a0d602481d65f1864e658936603388c20e38b160059ab9041c1d604181bb06e9f763639f7106ecd9a3689fcd058c06a1474107041864a02d81d6058810613981ba115864e34d8e9242090c23198282680828a0d182133669f461699d4906ec10605882420759ed27dd9c2a06e9d0e44d84d27a08ffe3d08d0e24c8d0a32ea07d06ec162075855a3e19f6d041c16207597c61938106230829606e410702d81d65f181621938c1e09084567b49f7670a9d0e02f8062084821668084e67a08ffe3d088c27d6810603f829624c84e9058c40a08b8ec202d8a7613481d632584563a4a07e4208e3a3008d9a0029f467529fa60b68d1e05885a6228914d319e07e38e8b222c08e921159a0225fa0023024c037b49f0a7dd9c2a32b9e82348855a00290027db8d424238a8a27d8d69102c22e02d9a0217b8c96115a07e10281e508bc1d602d8a2a1938c0208b8d9a0b6ccb2752422f02d81d628a8a761938c0200384d232584567b49f0a7dd9c2a743844a02f81627a080626418ffe1668c6635089da7da88c63ca82da08b8c46328cc56002422f115822e33e8df2529422f1158a8e08b82365a24c6728a81aa0688c65300c09e17ba29529dc1d644d84e6686493f0ad88c1147c51e701464b0758649145dc7e74f8ab275344eb24f836e828a19276a44e7328851508fc4e613a400f0039c2a74382627db41d7075869e08f49ab89a947508fc23e68080b632584565f186128d6423f02d81d61a7853e17997c681f869a2c08b2241ca06a3ce8fde35089aa2618a863dc8d963c841d702d81d6150869608f440b35095e908fc53e1798c9611597c630a8e9281f86122c08b2238e8e426808c0280089aa3028f2e2609396077dfc63639fc9075c1d602d85e60d1853e325845612486b2008802600c84be14181de184a35a28a88b63d78f7206881aa3638d963198cd639a823e7e88f1a7bd423f3458dc232e8a76256840a08f4e6b68c986a13c9b15335cf3e7f196d613c9f9d319d3aa3bb9521077cf6619641d702da0d6179845668086965f18ada079416b05a807906ec55a077416b0758c6502dc16a06e807a02d864e09d854d319c7da0d147373428b222c08735300d5ea335464b212864928acc6628a416b06e80b6193816a355887a01e4bc7101855b3658daa7dd44077db81df3669fc905ac0b606e807a193816a07741bb02d869a06e435f3818e263509ad608cc30a0648149088ce2613041bb101861230a840618480b61a283461a597c638981ba27282223f38eca3658c1615689ce3508bc63d3843a5f1835e44e8f0e08c4bc74aa92ae0648fd9156ca8a2a4823a3418f4e6e8843d06ec40602d868a2f180b606e85592f1da021a286965f18e263f9440702d868a0d18e6a0888bc619686963fa8ff607b89ce401843a2f98c021018bbe3ad8e71088c00208898c1401cbe62738d062a38a222bf8b2239d8eb62fe840610e4ff702d868a0d18e6a3cc4feb02d868a0d18e6a3d341ef2c78f2e2e381ed39acbea39a41ef2ec81ed39acfbe02d868a2f186963899a023fa844239a84c13fada021a28fe733d84c1389cde65294bc719680b61a283461a597c621d8bc63894f2f3568d2e2c74e2710e8f4d2f1c6965f19a021a2a07e38e8e42130d1fa80081e502dc4c22f1807a02d8667307864d130cbc601e818e13080b6193864a07c884a20e882e2119a1a1498f2e3558d5214987fa129965a57e9642553960a3898a625a18e8a0ef8fd656f918e19944a71298ef6484920e57f960e5549b2a0cf83be2be96513cbc07a0d181e601e89e21fb86723659f75303d9ee6ae859e0004bc702d869e13080b63cb8bc614185ea6f59de619684aa22a8c0e2789e1d3cbcf2e2f1c0b61a3834627284c21419de612a8f4e22a865a07c8fce3b2965a2f18fdb36385af7aa9d4616b9f412f1d20e4cf92120d1865e31f9b2a5948b322f1990206894b53f3dea27cd85ae74e4f2f3cb8beb2788be93cbc0b61308506393887e8978fbe22a84aa7129fb67e79ef27f29e821c98f2d12ac4aa4cd8a4e2988a6e591964263e963512aca7212a4fbf7878d96789450728e9a19130c4c21414b173708d1625d95e1130cb161304f4f4179c912c5cece0acc2b23d344c31308e01136cb923af44c33b38f4e136820a1308d963bc44c331f8b163d589721308fbe70d8cba0e544db68c99ee1369b153ccc9ca3658c15371cf0251f4c673bd8f024f14b4740e988528ae2424ef46d70a6857369e9db902dc0b6352a25e34d40b702d850701e82ba83f84d713782ba1b5817b05e8daa1359ed105edf6e05e9ef1137c5067b4921a7dc42bb3718c667b4428b3548a2902dc2ba3ce80b60a2861230a8f3a1ac8d561378f6e3bc44df3559a021378f0e3be8a625ff435b40e90650aecf3a02d828a3ce8e023ce86b2355835a3bc82ba2a2823a3cc435b680835a29c8b4502dcf3a02d9d7675c84da75f40b702d8e01137cd5213740b7) (ReplayFast.packedGroup 6 0x32d9c3e36298fa2468fa61a38d4a0058c7e3e986921a380b61798d2632d8d8a1868f6e6808ef22858b8e2988a724ad8359020c0162159a1a020814a5f140835f1869e686885628a861a0538e0214fa24a0618e5a0209d75061dc4e0919d85053e0d6380404f013824a05341830a18c2277c417f19088b1052c23e37740630459295013c14a71b401701380620059a0234c845e81f95ea31f81b9053dd7a0939f6d018c0163d1804f013806206e414b743825a75040bb0969d6d018c0621a780b9018c04e885806202e8a2a1a5801641e8be6082853e32585d20d1804e1249a1a00985fa8928df64db92c20689bc63728f721bd8d8e3d69ef5018c0ba1a58016680804e34c845e0188e0268640bb0059a020138d3211797c6018ce0601840b766293863be93c1018c14a39c404f0058d321178c7e05385da06181b62f9821209788b262f804e0188e2608c4063005814e06181b62f9821234c85da22c98be6a080b628a83d6005814e6a0818631f81b62f9821209785da22c80b628a820a34c98be05f82ca2a090c23108046230883a10b89da00989ae1bb82621c2832a2ab80ba06082663669c527f080627f5426770a9f6a7de80630189159098c5da3ad82623669b6a6d99075098dabe6ae9075097c5da34c87d1084c5da31f8d325f1823a33d849286f9ded082e092835a1be6a997c506dc01641e814d061c01605385da0d19a821198c7e34c856619785421788906171849281a90222f9802617e911a4db8e9e86f91b23af97c668680861bd869e4b08f5e2688a2a06881223728a261cb9eb21dc9531060dd0e054cd9a752414f0608d56084814e054818624f8bc5061c212054825d060c016084814e05481b631f8d320d18d5a62582d62f988b262f883a01181860608bbe3ad87be1c141b705c85de02281b60764153053869e005821205385fe6809a6e31f8d321748906152845e3d585fa0828e263178cf20548b6e6ca88b6485838a0488ba62e6420b005821215285fe3d59a1a3bc8d96082424b099824a76041b734c98be25088b9053c21231f801634c845e5f1814e1748d5609882b23418cf62f18a860a381b50acc262084814e00585d23528bc60ad8571098c2120538d5600585d2097d2322f1414f5f1821231f801608e8cf633c8e3232f8d4a0978262887814d098c66a1468151097d7c60058c7e08e8cf635282120ac86b1085db6a3659b59053c5720a18436053936e2178655084c216153825e08582ba084801634c845e098835e3558bc631f88c20a59a028338dfe39d8afe25b8bde2a1435f005821208582ba0978aca2f1826231f8d320d18d5a6258be627689ce48d82d634c88c222c842e62f802601181820ca8bbe3ad87150b5d9ee6ae85ba63042632b2852659e8251097c2160ae854e352423b34c845e08bce2600242170848c7e0058d3211785d217f89066808e26317819233c8cbe085822e2738a221a78a8d08bc0161a785fe42b8ece17e84aa1499b567f29d827ed8ea23b2a092275964a44e9265085c0161178d3208485d23899a0206486b23528e0a3658ee23ab421308482ba1539a19084d7c61a58ece68640ff03f82127db825e7124213098826670a40ff743825e6f040b734c873e62f817e094403334f8a91005c01688580b6005803214f82163258456151985635188c203f828619340ff680a0ce87aa21e3c74033005a25e085803203f869615740ff00c80b611f80fd06dda023a6903a8338ebe39d8b8e33b40ff06d824200c80b6150801608584d221f8e4e0d1822e0849ed27dd9c2a7439f5a0189e8202f8ffa3ff8f823d080fe0db9daa1bc9f521c8878508bc21602d854219941b700c801634180b6150851e00c801634180b615084562f1835e2a44033005a21600c81b608588c22238bc506dc03202d801606d8d56351a0d632584561398526003896268f8eea87a821f38a800906dc0b60858016325849202988c237f88b286d884681c843100cc0b683582160058c9611585e6124a06a37f8032029923686d808681c8c7606d821e0af8aa1087cdfe5318e260878b0238d9886509882e2e4421f37fa1b612fa1ea2568afe68f8a8e2738a2208e86124ed41b71798dfe0b6820206d81632d981022c8a1e901ac06a0589ed1085c0168858016085864e1018d5608b8d06147821e0898a85087c0b60858016193840608b85463418cf61478d4617b8c961159a020b5a0ce40ea1f20878435147cd562a48bc508bc40635180b60858016325845608b809283f9bfa37f84eb68086c5101c216193801602d84566158e2608b8d0633d84060899a028008a862f144073258456156800a3508a92101422f085801689784e63524217005a21600580b632585e614fa25e0858e261508d4a37f8492029822d102c1163be8f0e54d42db2f98b8a048422f531a1b681c82da087822e19642db10d8f6108bc85e21a9425085c01602d8216150a215085c0b617986b1075e07e3908e3a3258456041cd460024017)) (q (ReplayFast.packedGroup 6 0x5800e00f80ca68085ea3a4816a35f86163b78e3a130416b1a6803d057c9e205340cb00f800e3a480c20058d8635f8f361a6861a18086161a281463b780320d18e4638e8fce0328c1637b89fe224872629c96fd032da022a2a0021189cb627f871e49440bb4a88f024a5403f003801635f8016349800e3a4815e154803e02e800e3a48d560058d26057816a1909c0a032887905ac0ba2f9803e0038bfe3a48d560d18016349815e353817e303817684e8646218887603380ba00f800e3a48016349815e05a80c905fda021178de105acd4e0038016346854e04ec29a05a40bb0058d260038e920578552005800e361817e34980c23a4803e057813a717859a17780ba1909c0a1cd8edd02ec4d219188760678d0605188de04f843e78780ba77c419f32193967bc9fbe7a99d821119f3d05fc13a08280160038d263a4815e05f80c9064c1163c18f0e54c417f00f80160038d8604e80c2341854e0a68946787977e113415f1158c9664c8be63af8df2002413b00f89e2003801604e814f3618a8904ec016349803e27899320a8854d01cc40e2cb403f030800e0058d8635f813a01c81460538a8a00f804e1908031053cd7e3618d26353814e00c80c61178079053da0218b807a1158ad9051c1463c09991051d3863c193bd01cc0160038d8635f80c23498072051803201e845e0318c7e082414721d86420b398660b24073005800e35f8d86349814601e845e18b80c6353909e01c4147005800e6808456325847e2b68fa5050d44e1dd96fd04ec0160039c0a18b807a1158c9622f847e38940ff2a1895a08440cf16183d9032c5521538cb656640c328e800d020ce2e07f403f01e86320134033349845632580c5003c032885803e005800e3498cb6020803231f80c2032854601e845e08e800a1608c563a581c21b9a325032c03e005800e3498cb6362822602080c20b2854e29e993100fc0160038d2632d8d8a08980c200c808200f808a04c829a15182a203285de19180ce2c88e662f49565033c0320058d2602080c232d80ca3558d068aa92360038d8a08986466808c7e1d0835a40e8b8e39d8afe55940cb31f834608e87d900fcc7e1539a2617b822d003c0c200c8016003803e23088b2211862e01ea2161158e063498cb60128c561f7404b317a0ce379a1f210c403f00ca2160058d2632d808200c80c2003803e3419a020128d5632d8221012ce06012403f349826a1539a2617b8e266808191003c0c200c80820058d2602d80ce18c803e01e8456325800e03280921518e72379800a3318e7e7958901003cd260038a0e8b88d8a2a389da32d8b6624740cf02d80c200c8016349803e094804e0338d523558b7248c9a3e2a28d82328a229033c0c202d803e09480320208016381a21632d8d062fb823a01e403f030803202080163498e068858cb6341803e35585ee1539a02012db762dba2b201281b500fc0160208032030a21632d8e063498e263e9800a278802e3169a2600c8e260d18e0602d80c202080163498cb63418546064823a1fb803e118814619c8a6e29c926a36b9709030c016186803202080161a5869a1a280c20338e260d180b618586023498e063e9814e03f845614f800a3a88d822a340ff38180b63498fce27f88926708c162a38d8200292aa3bd9295033c08200c868a389801618585427178be637fa1be19d40c302080321a2869a005a2163898cb668084c100cc03203380fe5f140335f180ce05088c204e80320ad820900cc21e5f180ce020814222c88462308a2a01380c23558031030c0ce0878a2a01397c6020817e22c801618b8c9604e887e13483463e989ae27686727b49d7a7d69d0e7c29f727da844a32a815e030819e8168e5e2318c6a3fc8ffa4298f163e088e61e287860be8dae1bc9da9087c0ce05f8c9604e801617b8fa62788209061cf26529417f04e80ce1548081052c18641d413b05080ce5f180820058cb634288b2230813e04e8889050c0ce020801615780723498cb63628d0a8078fa615385ee094992e28a40cf5f18696020c082033814a03fc17e0054083033814a020801608fa2168358c961158d2632d8d8a089823628380b603f8092050821e887423f35282ba03286321358079033c082033a21508ccdfa028420b0828daa3679f71084da022a1a0ce07f420b7db8da27f1417b4b18b61033c0ce05280820058d2631f8cb670f8d8a2d9a11a29f8db63e99a022e38bb23af835a37e802e1158b72497829a230817a35241878d18bbd033c082885818605280820058d2662e8cb670f8d8a246a01e03384e60058d26020814a06198ba32d8d8a70f891a8078c7e0338fa62c68b66149825217786461fe884620b84a6481920206dc21e41040cf31f92326808a162e38ba62ec835a3af802e03380d5061c08288580b60528016061a0d60948c1a01341870058d2632d8d8a70fa01e352814a0ae923205e414f2d998fa0538e7d052c082052a215053ce32362414b02080163498c7e) (ReplayFast.packedGroup 6 0x680810a5f1814609488de0a289e207b410b680800e14e853631f8cc200c845a34187c602d810a094410f00e800e14e853631f8cc200c845a349808232897c602d81b60d688de2f99a3d00ec00e14d88b218e861e212884600e406b01a9c2900ec00e14d852e01e9a02230853a3308032116803a28a88de27881ee2c78d463c98bd1042c8de03fc9e22a4403b680800e31f8cc200c845a0128d4235181e500cc03200e800e18382ae0a98fbd013d03a2f4403b0138032835803a032cbfe0038a3a3a49676032810a633a25e81f8d3633f8b0214080d255740cb3a48a3a0038d2618e80827028ede31f8d363919542140403b032804e00c800e03f81ba003804e00c80ca03fa0d618e803a0038cca3498d8a18e8032032862601380fe8358e260438d4a14080d2022952a6fe9a0238d89ba198410f18e86be22e952a0aa821903fc45a3308c7e3448f9a2d98e26680a00287b81ea85140cb00c804e835800e680803e03280fe23e9a1903fc03e88540cb3528502309829a2699e2100fcd4635480de3e6403b5f19a1a22e829a140403300c800e00e803e1818c2900fc03a00c804e003803e5f180ca35240df1168cc23448b6606d40cb88586920d185f61818e063308d122d980c627f89ca3f388923b28d9630582be87b9706851876e0469455031cb6614f849281aa1ee3ee403f1a7803b003803200e8c2a187807a32598ce680804e116828a00f403b00e804e5f18032003a216030ce06680845a3308d122d981b63518d3287b803d00ec8b200c804e003861e20e807a325803a355803f01e8492008a14606e403b22c800e187807a325804e20e803a30f84ce0088d46124403b22c800e187807a20e882e21288c210b803200e8cc206e403b3258d5a013800e15e8032680845a1338c5e008803a03480de2a987560ca82ca0048f261c28bd21d18a222a180fe2568c6e686403300c860e0034033003804e030862601e8c963328d26116863a02080325f180c670f803d031cdb62d99a022e38b45030cf7e003404f1a6804d01adc1a1679bf1013c0c2003804e01aa07e333845a6808e3a800828a0d18e9259d959e30aa25e0428bfe1878a0221880c6043807a03281322c88b021588d0a63183a60aa809a0c4924625f40cb10d87d9031cc9632394c1030ca3a0134083332845a3618c1101ac06a013407330d8ca101ace920038cca349845a12c8d86189863a031803230c8d523238d4e01e8ebe2e4802a1bba3ad013c04e2f180c25f18072003804e01a834612e80ca04e8d32020407300384ba01a80c25f18e26680845a01c40cb5f180ca01e8e0608e40cb1169a02389a002325852e14a8c5e3a682ca34b8c0a03240c3030804e053410f043800d053c8c20aa8bc504ec52e88540c3013806a0d1800e0308d3272b810f14b81b9032d22223a9089030c00e612800e11684ba01a9a020d19cae3258186317407340e8309013c06a00384ba1168d2618e88b25f18e26673800e12e8d26362845a01a863a189804e01e88b25f18e260d1903a3178bd201c8a16020c2aa1f640732bf8b2226e406b00384ba12d845a01a9a0207180825f18d5201c408301a800e12e9a02073800e1168d467fd87561a8842e3c9880d01cce9a7fd86e6070406b00384ba116847e01e8d321879a0222c97c640e8d523a6a1b63afa0ce2e5841e019853a87c84360b0406740e8e71013c52e32584ba1168d2636997c600fce723798009005c04e25c8251003c03e030806a835800e33f8d36137806617a8f89003c01600380c201a8f3601c815e386816901cc0ca030803e01aa0d60038f3613780723a480163498d8635f9a0240e8ebe02089ee2a18209032c00e3cd801600f8cb631f806a83580c23499a020328e267178c5e117807204e82b9032da0201a8d560058cb631f803e835818e030800e3498d8603286d60ae40cb01c8f4a0d681162f89616588961a234961d01ac00e3a4803e030801601a810e03286b23ce8d863f78f361868d562a281463a38155032c01600380c200f8e9201a810e0328e79043cd2617990722ba40cb01a8f36003406301891c901cd1fe3c3920101ac00e00f80c200580720438cfe34d84de01a8c96024849235580ca051814e013410f0038e2e01c80c20439e0e05ac43a7878daa77c410f005800e2a7814e01cc03e030807233f8d3601a818200f80c201c8cfe34d84de325806a0248492176845605a800e3a480163499a020b395ea3b788762d0957682b8ebe10d86e622b810d01cc01600380ca381816a005800e2ff80c200f8e2e7028a9e0b29a020b380723e98b724d18e7101ccc7e32d9c3e717878e25d895e2dc807e01c416b00f80c2003801605a8cfe34d84de01a8c96024828e0ad849235585da361864621d8a8604d8c22376416b0038a9e005800e702816a3e98c9618b807905ac016003803e05a8d263548b727028d862d08de6084416b3498c7e32d9c3e2a0896e6808fa62dc9b21032cd8635f864218c803201e403f)))) (q (q (q (ReplayFast.packedGroup 6 0x7aa21688784220328a5a4a141ff2f38a6a121910507bc846034842622d41df83894c1073db9235241833bd8f025ca415f21188b104ecef606040df3bd9375034c13a073815e037811607780fe0518e9235595e60349c820b441df04e815e0738e1a037c1162f397c603780b635581ea63581a6297910e3ec90b627189c22df88d66d89236262415f045813a05781de07380d635481e368086a5077c15e04e97c5057ce1a07881ce04e8d5635481de262a1f6666815d077c11607a8dfe0c081de2d9a1ee4ae833629691c625388d61db848235241eb3bd97a1078c13a04580fe04e811638680dd030c2fe03041df3bd97a215b978d073c13a07381de27797c5077c13a0f3885e0c38b2a2c18dfe86f8e6e075cbe631f858d073c11604e81d200387e203681c70458e1a070cef65cf4177297a381055c6b61c2413b320884605d8bce0558f023bda2c6576813a28a965e64f9729050c76a05040cf05b80cd06ecb365a840c30f080c1019c342019404f173804d06dc2423b4419f0868f8d00cc08600c41871a28a51060cf025dd417f122871602685f105dcdc6055c84637fa2168cea2c622c8c7e055868e05ace26558415f37f87562f88b5e6e294c21159885055c8320f38e9e1f39b7a2e7414f28a91aa4698e063558d46053413b3bd8f020038bce11ca33a20f89fa5dd8a2a19787e229c96de89da39e448965e3de8139053d3ae6caa0ce021a1ea0c08b6615b939d04ec0ee8e0859104cca5a355946104ac1f22f381a229c9901047c7e2003410f0d2a19e0c5831e08a811d042cef656b40ff3c09451037cef651540db3c09739035cf024a840d33c0979d032d28249f83c5031d6fe04594d9030c6ba32640935698116524401b04a8019020cd864b2407f0b793e101ccb325e0406b0ed8af9019ce221dc849a1ce404f05c8d39012e29a45c8e71010cbf60cf8e2243f9685008d1ea008403f0ed81f68ada056626403b2cf83020dd4033568811652340230089b125c1402320491e255c40172188479003c00e005860a008800e005803218f862218d8d7600e807a3e482762e1845a0f4808a580803e0d48f96886403f09d8b865a7985100ec0320088092003801635d80da013a2166fea1ee2214023003801618f863600f8f92008800e01084c600c803a835803e005863e6338d4a1408c7e3448b6638d86221168e76379800a351834619a806a1e98759008c03a003801618f8021010c03200ea0d6003801618d803e036845a614a14630b8c46140926e352403b0038016188863e01e803a13198ce00f80325f18d4a3258c6e3448b6687b403b005800e188807a325845a18d80326148c4649b80da851803e00c8c6e3524033005800e18f803214e81b900cc016003863e18d803e3e4800e005863618f8ee600f80321888042158807a34180fe02d9a0200e90ce6709c4a31e9f6d00ec016003862201e8e0600c84ba18d845a0128c4a00e404b12e845a0d6903a833804a2e5a1b687c8415010c13a003403f0038d7600540330038016188803e6808636116803249b8c963144033003801600c8d765f1403f09d852a01e4033003801688584b218f8622221807a008c2822f14017003803e183845a005853268080d2128804200897c5005c03e00585ea010800e1839a02181803230a86b25f184ba0884017010800e00f860e181801600c8c2a5f180b63a880663ce86b21798509019c60e680845a12e868a0198d4207b4043003803e680860600580321a3869601080720038efe4768b6a11681e627a89e225e8cd215ea0028608dbe5294073003803e183804214f868e0d185f600585ae36389c9010c03e1a580428358016142804228e803e1a5868e003860e005803212a81e627881dd010ca3a00f8696003860e0058032885850628a84fa0109bc21489d2d010cd8e7628246714403f005803e01ca0d6008804234d804e140407300c80220108146094803e013c00e5f180ca32598423518082075403f003803e14a84ba008803211680425f1804e01e8072680a07e38e803901cd7c61168d26020807230c8039013c6261878c29010c00e00588b218e81b900fc02200c800e116803e5f1814623782522788a8a3619a020a281ed00fc022005803228e8a2a2378252278856209a85ee07b403b7fd84c1008e216005c03a31f800e3308032370801668080221ac8d46037402300380161838cc200e8c7e344868e00c845a6808dc2389a00207b80c60d185f60798f31005c03a0038cc23708c7e344803211680220109a021f180b6005804e23780d21ba808a5d5a25a08586521d2805e00f80d619a9ab9013da0227881ee2c78d4601340433308dc231f845a3498ca2037402300e800e3308dc231f8d1211686be15ea1465d5802201080c204092463a6807e08c8ebd030c00e00e80321afa146010807e278803e078407f01f8cc20308dc101fe1460108cc23708c7e3448b661168d2601f98ba8339a8900ec03a003853a14d8032116810e) (ReplayFast.packedGroup 6 0x3f2a1ea80c90be83d8b66541877e295922625582f603e954652b407f03d8836036401f00486aa07b8f026878a4222c842a1fe801e0158e1606186821de81fa371814e355a2322d285560cc91863f18fca28982f60c9831a3eca0f6584837606380ea15a82c9007cb1a0048a4210a81fe28e801e061808635586aa22c87fa68781ee01f94863bd94ee05a908507fca3a0364187385877a2f892362d78d522329885044ce161de847e1d981125308212315982a06141ef07b91b201541ef3bd88363c080f654e407f4f293d64f68d560cf83be01f8af9071d38203641b780c8fb26d889b2201415f0eda34e79241332958ce645940df51e97267a19659004c68e0578011030c1b62c98b524e640130048dfe1de868e2308432019e21e04c8e2a313401f07f9495004c01e2c6801204a8a3a28a80da053821a07181fa2fd881689e8fc62b484322b380860158a962f598263a283ae2828b823578d9a365980e2648d5607b97f9010c33e89e877284040130048a3a053801f1a3815d004ca3a28a800e0fc812a00480da2b484322b380863c08a962ce8bd661e868e2c6948a38794120cf96860108fc63f2890a80c90ca41280c20378d460078dce37c8eba3ad8abe6499ff60bd83e2019821e21b9a19087c7721ce8e6212584ee4d485ee742406737380123368e4a3988772686847e200924e2aa8395007cd563548ace21ca0ea0199a1a00787721ce873212586b6675838e1c24067004847e551895253083920e19912862401f3368b3a6868d166c2877201989325308e621cc845217b85da374879e739801e7cc421b0609721085e15a530417f4c680564f0408f11f83a205f808e0fb42131c582ea1c141ff3bd949107bd2ca0698f51079cd467fda0ce669414f0539a3504ec13a077d87a5db41d751d8e8a4b892e6573881e66e83ae0218d5e3598e161d5980e2f49ff60898925074d6e65639e8650d41c75dd8ef65db419b53b857653a416b3bd8a5a54841574fa8ef64fc410f37189a9036c0da54e8ef654c40db3c08eee54d40832648081034c2f60558731030c33a03040570068056036883605383b63a780d209080862cc8bce29c8f023bd9eb24bc910a4439122043a04e3ec90b63de8dc64b082f2060a27a0cf87fa8ad83f622c981607ca2c68e6865e686834607f81a25fa961209c8b6a807891a0bd80ea60081e60d395f221387e626488d64b280b23228985036c05603480862cc801a066813a036884200187fa05a9eb5066c11e0d1805603480862cc801a28e8b1a0538182205816b0cf8a72402414f3bd862904cdb3687c405703d8055041e1f239c8c7e833405704c8dfe885877a8878c7e38c8e2a041814e0ed81323aca21e38aa216015967e0bd8b2237f8bd203480862cc81de0d1a2c634181a2047911e0c18a26559414f02180d204ca21601582f6066a21e38a8e3231f8dfe1de8a3a0068ef60028d4256e40573ac8dfe8878e2a5308e3286d877a1c2a0721bb98560159ff504cc0d2090801a10c8dfe88588c25b28c7e1a3869605a412b20ba399043d11283d910e3ec910a81383b60c083321ca96ea6d840d304380d204a883628a412b2ed80d1043c0d203dcdfe885a1be11d882e07540df118845611b40db3c09591034ca3a034813a037801a3bd959649d927a0eda21637f80da2f48e261f780f6043943e038cb6e0fe80e1043c01a565918215540f72898a46299975e8a2974d034c3ba04783460218ef63c080d20368a2a1aa9a1e371830235598028b98fa9036cef60368b6e68791aa4699b3d036cef6036814e4bf40db1d08ef60218b321aa88b21fe80da2d980f60c09e4a15583321e58fc63f28a26373a03283d8e7620183762c888d603a810103dd1c26cf40db1aa88b21fe8ef60218bce036830279285568b98a6635597d1036c6aa22c87fa3bd8b3204c945a8858d567ac8ade33693621d840d3021801a575932247b8d560349a1e56e93fe2968b11035ce2650940d347ca21631f956a3558d462c2a0ce2e8401b00689de03440cb1be834d006c01a03281ee04580d9034c01a07b97c5006c01a87d81c5006c1c66c68ef607b81165ee81ee3bd81162cc92aa4ab801a07180d609081ee03481166a78356217810e074866a04a401b3bd81ee04580d207180d629c8bce2cc8c0644490be3a78b6e5e3801a19e97ad006c2f24ab834a03d801a58a41c703281ee07140f703d9d35035c0d23bd81ee04580d66c6922e4e340d70348ef603281ee045936a5cf8e9210640cb03281ee04580d60328dfe1de40cb0348ace03241774d2800d032cf0207b800e4d280ca09081ee034834a2f3811608497b65f18d565e781a60858b3206698de2da82f6448a19e3de8d3644d867e05d80ea26088d621342175e797b601c99c2301910e42d86c25e24213885a21e31f8d460f240cb07b800e4d280d20329c56051a22266240cb355800e07b80d204580ca88897b65e7978a2969eb2082c56e44383e242d86c1032d7c602d898a)) (q (ReplayFast.packedGroup 6 0xac83450a2c28a0d1431b16696f50c5c59a24e43131668711067c59a067420316682010c3c59a161430b16690750c1c59a19a42eb16696b90b7c59a24142db1668fa50b3c59a62f42c31668c3909bc59a6154237166a295086c2360d141f73518345079c59a7fe41df3548345076ce963ad8045066c82a708408f1bd86f2023404735481e500dcf8e076824e05c87cd000c00200d85a216799ed00ddaba16a99d9009c02600d8505009c18e01d807e004834672b8d3238183ca887807e00483460638e0601d826272b8d3222c98be01180260ca8dfe1c5403701f80364d480120d1807e063984a72b4037004834601f818e72b984a00d417f00483465b18ae205f403700d80120d1800e170807e16f9e3a0638c7e6769cae34c96063568be622c9e6e20b84f241d9bea3ad897225a82d9060c21a060941100dc0120d1800e170807e16f9e3a0638c7e72b8d323458d5a2f980120d1800e17085be01f818e72b8d3201d88b22309e6e0b098be13c8036009880a1b69be9055c15674185a2738415716f85b27c040a7029812307785be1689bb9029c0a616f85b20c140a723885a2066407f00480a632798b661086fe0ba807e07d812222a9c8e6ed836e71c412304880a637f86f605541f704880a637f86f605580120298c9e0ba88aa37f98421bf839a28e810d066dce60db9c7501fc00e004834616c81220ba80a6327984237f86f61bf807e6f69bd270588aa0f8800670787c21e4819901fc0120d185b204882ea0298dfe1bd86fe01f81f64a79d8d01fc0120d185b204880a6327984237f86fe09b839a7639dd20f893ee4fa93ce1dc807e4f5426f04882ea0298dfe1bd81f722a815700187c203441230298dfe0b7883604880120d18bb628a81a2036412300480a61bf82de4b082ea3278602124802662d98423858dfe1bda06a1198bb63a7892a20d856619780120d18d3217f85ca20b8d5a0b3901e4088ac60558a2a05380da04883b28138f768738056289826e28881f65c49fea60442df0b780a50c1df060db9da10bfdd1a16c9f15077c1de6ef42fb32080d10bac0a68c282df37f81ef28e80d1077c5b270440d3004813a0d140a7004a06a0d18c9683584925318026029868603488b2021808e1eb936d034cc9600494c60b7834681aa0d612480a6009936e1a1808603480d622a800600381de01f94a607b41df004834603687e207740d722a8012885875e03542df004a06a3258492029868683583463a780860b780d222a84d90b7c01232594c61ee85fa8c0858d0b3ce9e00493ba83e40d32a88a9a16c9dde7638ab277a408f1b2808e49885161699da62ac9f39023c08e0349289075ce9e07542cb13c9e81079da02079410768081050b0da0223c42bb6808a350adda0222942b3680857d0abda022b6428b68082890a8da0227c428f68083090a1da021274283680926d09dda0275742736808f2509ada0240b42676809885098da026ca425f68088cd096da0255d42536809691093da023c4424b6809345091da023a6423f68095e908eda0280042376809ff5016da02016413b036811e04e423313d9ca908bc50e1389cd508ac22a14387f508ade4213d9e91089c2260158ce633897e1089c4d233a8ce6542422300487a1087d77e5e18a3e5e941ff4de99c24e141fb79985c273f41872a49c9905ac01274940e349680e22918a4e4e940e349693a229c97ed005c45e118801501dc45e1158b7201d40df1709e6100ada0201f801237fa2161de8e265058c7e6ca805602180f653081ee615830a34185423508d3223d80e2037802a48a8185037c0de3bd816a0bd8b0e47140e3680a21601f8dfe0048e2603d94c231f81ee1de9b2a01598560c28d423418086505a1b6038a07203082f64718ef62c341ef53094c66b28491075c83213f41d30048d59071c89e00341871bb8709055c8b62ed843104adc221b486261d341135e6811654640fb045951101fc07e21080fa0158eb203640fb2b3807d037c00e00483461a1805602181561b2808e23880d31689c762ac9cf1023c5be16c9da22ac9f0d01fc84220e8d621d788b6036801a10c401f41794e23d3401300486aa0349a1e22c801e37f81860239545007c0d204a8b1a28e80121aa88b21fe8a4210a9a1e01f801e37f8d5606187422f48d52351808603e83ba04480de574957a55395b62fc8e8a0cd876e06d8fa286940df0ee8bf60379e4a3a28fc606d970e7a19641044c3ba28e93fa46f947a50a945e8a8a0ce3a28fc687a86ce0eb8afe51a8d5e3f440d301f801e00486aa6878a4222c842a1fe80d251d95ce2fd83b67928fc635597fa28e812a2c698265db97220758e8a1db81b659581120b440d300486aa22c87fa290842a687807e0078a3a2c6814e0438e1e50483327928b5607187763f282d2755904a38580d1071c79639599b903ec1d2582407f00780121aa807e0718dfe355a21659a818668788b21de951a3548d46336949202193ea47394e61fe988e8338fc6) (ReplayFast.packedGroup 6 0x45800e3af84ae3a787e207081e5012c11607a8111008c7fa39d8e0638d83ca34a802100ec3020ed8bf604597c600e8fc68b98fb280c81b65f080626d892263f08e8a06c978637397362d986e2011403b0c083b62fd81165f19e4a1fe803a3eca03206d8ea66d892263f08e861e68ec606c8dce5cf92aa5e38ebe2d9a17684a804500ede4a26b8b3e0d98bd62ab81165f1910e00e804a6ac83f210d97c255b8baa2f28eca04a9e2d00ec3323e8803a4439e4a04597c603a80a263580ee0738ba903ad7c62d983663e8833200e80ea443872a07c9e4a0fc84360408a26836a1ee2ea41032d982c606383b62cf83026d8912a3ed88d643a81023f08b2288d41233a78325047c6c242e81b900ac02a3f340e38038ede349823d037ce4e05140d7274930e06a94f1033c92e49c408f02389fd028c0a24e340c313d85226f940bf02f846a56a88165c040bf11a973902dc0ce84e406f01b82d616f85c267640af18b8275029cdfe08540a30288ec202d40a33bd93120098eee3bd8be600493be047a1be3bd9371027c08651281164f9408f03885b2101402b00a9e5a17081f901bc16a0b5402b3f385b207e402702b802622a8006027802a004808e0b0801201b80da3bd834605f409f1a78025023c02600a801200387e21a7801205e91b24c2406f062951a06a9311009c0a202780c200a8026004800e16f85b20bf8d8e7c6402702780c200a801201e8c9608080a201e802614b801209b807609184d230295e6021808e003807a00485be16c80a60559f1a7af8cae01b408f0238079029c5be16c9f05028c09e030807a32582da004406f004812221f87226388ffa3e087821e180a639586fe1b2402b00a807e1a5801201b802a01f81620b680c202b809e0f480d6054826e14b8d067379d1e6ef9cd236582ca02f9d163ff8f6a2a48a86090829627d9c6a059820501bc02a11581620048202091807e0b680c202b809e02888aa302800e03584d214b8d0a24c826e04883d20549d1e2259cd20b2806e3fc86ca43e8e5631c91623759c7a36e86f2055406f054826e0f486fe03786f601b4153366815273f406f2259c7a7419bbe734806e0ea80be547415336685a275240df09b86fe0eb80a605440d705680d5028c012058802a01f82da030809e028815a1a580dd056c15a1689d463649d49056dcfe3649cf9037c01202780a205882da035dd1a3639d1d028c012080802a05688b100ac1d21a5801205882da02780c20288d8e08080de370802a004816207480ae22a82da30a80c202780a20808d8e0378dc207e8eca038875e00497261c79cb637f80f603541fb3f39cee16a9cc1074c09e0308079058cc7e32580c202b809e004807a03788aa381800636380a2183869608a9a19030c16221188b202b81fa2f48d3228e81d2058884610a809e00482de0f68e7209885fe18080c22c790f5098d53a0069825074c0ae058842a34c809e00482624ea907a6a58c7e32381d1098cd320e5801107ecd320fb801105ec012015818905ad8b216d989d058c0ae05a843234c845e027801241e9a9631f8c8e07e817a1ed816204193a9058c0120589d2907ecd320049a963238c7e41e809e17f83f638181d24ea86022c780c27598d8e75841d30f083da1709c263958e5e7ae416b34c816a074417b5ac801105acc8e3258c321a788b220e87061eb94c102bc8c21a5801202b8d326a5907a02788b631f801217e862e74a8026058cd8e0f540a302889c902bc8c2004816232582da01f809e15086ae02b9ca23639671058c012027801d028c1fa16c85aa733409f004809e6ff829a0a788c1027c012028a0d632582da004809e6ff81628cd409f0049bfe1ab809e0c585d6329a215028c0126ff80a21cfa14d028c16a02888b2058c84a20b80d1028c0126ff831238182620fd82da028800e0f18bea0a9827e286801208b816205e43c700488c20ba87ee3658daa72c85aa79f42331eca139038c3c674b40c328980e280480c108bdde278785aa76f422b08a822e17085b210184f678d422f0f1822e08c40e72bf8b0603940df16b80de16c83f9101de5273985c27cb43fb16a9cc90fdcd2e2f483ef3239a950f6c3da75a8e5674c43db39496bd0f5dd4a73385b674743d37399d0a1689d2d0f1dce616a9cb90f0cdea7e88e527ea40df0379cf90e6c08a02683990dad2260da86c10b3c89a003412b21481290adc2ce00442531188dbe002401700582510acc2b20ad43bf53f801a5ef43af1bf826e23843a75bf801a53443a34e1801a4c343973819a950e2c9da2a4438329597850ddcf0e53c436f29687fd03eca5a29180fa2968a465e4424b092a1e10d7d73604594e5079c1e663494f90d1cb5e2f88e0e09841db076834500dc59a00d435b16685950d5c59a3404047011834505dc59a05d40670198345004c0120d1435316683810d3c59a47e414b16681490d2c59a38940cf16680cd0d0c59a487433b25283450adc2b60d1432b21983450c9c7f20d142b3))) (q (q (ReplayFast.packedGroup 6 0x2b991b2021804a45490ee0cb869604380da06091a2686404b10c80060098be66f1803200087ae22c86de46c87ba17f86fa1178e9e20d804a1a5860217d8bfa01380ca0a188ee04b80b1013c0363458a8e00c801228a80da686805606882260289efd012c02600c800200481720d4803600989e21cf88b21a5804e17d88b682489ea27589ee00c8e9e6f19a1a0128d163188cbe25f81262bd8b6a052405729c8a4e29b97d500dc0f6001403301fa2c620b800500aceaa038401f8c28007001807e07b80f20098be60294007004801e22c800604e834a1d78dfe2b094c1007c012009802a1178a3a007402b009800200a8456009805e004402b004884a04e401f0178139000c08200084ae1fa869e12b8002020801e278822e27a8d4200a8be60d3803286f81d646c9bc6036814e28a808637382720158f9e293810e027839a08d806d00cc30e0d3813a37f9236025402b28e8081007c01e000c08212b8be6000807a22a800600a813a1d780a500ac002020807a22a800612b802a0238be686f81d646c819a036814e060805620898261a5877268440030208be60169bc63a7812612b809a00c800208c88b100ccd4e35080822f9805a6f184ae02682521be846246c819a20d81d686f8e9e27589e222a82a600d808a10ca1ce036814e0608a2a015833e00c809e3608a11027d80e3bb9811026c7021f088aa002405b0208be6026805a22a8216001809d016c4ae016809a02081262f9800202e8ebe02d8dfe0be405b0268be601680bb3ad8215016c4ae0a98002020842a0728126016a13a0bb8701026c0822f988420268ebe027cdfe034409b490808212b89ea3508be62ee8eb6084877a1c5823a026809e60f9c6202e8b0608d843220f841d02ec2a209e829a13280e5027c77a210810603440971c5810660f40832f9806201dcdfe0318ebd018c07600f8f0201840770ab97c501bc99e652401f00784ad00fd2a204591d100cca4e00f40170059bfe0d382b9005c9de00c811610e806e02080d601d82f202597166be813e0468b2a0938015025c3062dd9c89020c43a01b82b901dc11607f80d6061406f115845e0074033110806e25980760248a7204593f606880820c091b200c40832f3a276444a0f62d2811644783b221695720de835656a4077045806e01d944e29c80960278b3204580765138bce46b806e301910e44890b63de82ba510989a26d95f207c80825114097045944e3f880fd01dc06e0688442045809603780ba0bd83025ec8be23858075037cb3e2d597b23f897bd02ec0960ed806e0458eaa02e8fae3eda04e83d9e4a4d3a1d21fe97a670296c205097bd02ec09601883b601b81161d482ba5e640970cc83b601b81a22f38b4a02583e624d911e3ed82568c640970c08eaa5799dce0b440772798ad62d681fe0e29c9901bc06e04580de0d5938901bc8364c381164c49dce3c29315002c6fe002807a34c806e62580763238eb63ae830a09a858a00682b622c400b1bf8c8e0268eb63ae80960809a960028d322638319025ceb61bf80960d0817205b898e000a139025cd423ad86fe323805a117835a09a801a02582221f580ed016c1ca27889ea26380021fba13a0b980ee025809a006a22206480ba016825e067821d03bd5e660f400b2a980021178d3200240eb38480ea38597b503ac3be03b80ea56a94fe0ed97c635c97c639197020cf8b225ef8c2a1fe8afa2898a5a291979e86c998503bd7c64a8823e03ad7c63a48eda4a88259031ce92006404b01291d603189226fb40c71449c0d030c2be2a440ab349837e36240a375884e2731402300894f9019c376044405f350834a37f828d012d1d614380c1011ca5a0e0403b3c094f9008cf0253f401b10280223bd801a540402353e801b5f18dfe00680625f1805e019805e045801a01897c607d81de0f280228299785008c11600697c6008809201880a201780465ec80ea00383de01281a60e8818e513830200e841204c92262de8d4a438837241a80aa048973502ac1f601881165f099320a387062208e9638f86b615980c620687a9011cb5e48d8be23fb804602a88fe0768ebd03ac01a01780625f180ea2d981f607784e903ac116006944e0c080a2012836a5e1405f006811605d973600880925f180a239c83ce31f9a962178d2900ec0a2008801a02481160128a560db8a325e197a62f4a079006c022045801a042402304597c6008803a2628ef62d78dfa48d8be24aa8c92099403b5f1811600897b248d8fee02a8dfa00e804602888fd011cc9248d403b045803a51397c600897b201899a2012804646c956d011cbda3fb82f637e8b5e05781b21d5804500ec11600897b20c897c5008d7c637f811600e8022513806203a804a5f1806601780c604597c2885a1b603b82f628b81b22f583b626f40ef81c826e1c5402303a804a00e83b60fc81165f18a5a3bd9eb24aa94564428b6e8138dfe01792ba89e847600840eb03a97c500ed7c600e804a03acdfe028cbe6) (ReplayFast.packedGroup 5 0x393801a3a48ebe2f882d23c0801e5e6801256980020ed944e0c08b3a80b96fe05096aa1c687fa20581b20ce835d004c00200e8e4e0068e923af8be20b48f02007944e0028bd22f080125e6929620983a681e96665e98fa226590b627181b2009401f000800a3c0801e0249c560009296006803a0038016009c1de07840170008015007c0020068bd2002801e009891a3618a21009c002003801a3c09296009828a61781e5009c0020028f025e6803a5e989b64e181360ed8bf62da801a3a48ebe2f880124a58e4e0b48b3a2a5a02e5bf8e220cf80263f18af289e890a1fe82823248c7e26140270008e4e80b96fe3888d7e5e989b64e189960ed92963a48ebe2f090b627181b207782b202a828234d86b61fe8041007c00200e83b6003800a0068e923af8bc22f88f02004979a4a58e4e0b481f200797a626580263578a0643590de42d86ce3f589c60ff81b21fe879a077802a0d740272658e923af8bc230a828a1fe81b28528401007c00200e8f024a5801a2f4800a0038d868a2828a29f801700581e5004c0025e6836e28c8a1e5e9400b0028f020008026007801200882d2002951601c800e5e7978a5de820a301403300080e9002c00a3a495e6000804a0048bca5ec88f600c979a00780222f697be5e18cde0119296002800e00d8aee245891201383e20f781ae06c8196104899a0a280025ef97862d38aba43c8cde4a692924a58d6e35e8272342821a7f88db282b8dd20d886b60b8404f000979a0118d867f79e2e75682aa2a4404b00080122f297b223d803200780225e680465e192965ef800a3a48d5e30a8eda2c88e420128ab60da8dce0bd83022f4944e0a28d0a3b5923a0e782ea0fa404b000800a357801200780225e6929606c828900dc2920f8811d00cc002004979a00780222f697be5e18cde2d380465e9899624380262f2820d009c682002401f002a25e37fa2223f88e2e3a4877a0d58e7238187de4208d1206f866e60f80ae0ca40133c381160028f0600780123f89531007c0020198a565414013000802600788f60b3811601995262368011009c00200788f60b381c6045806667a9525007c11654140137ec80c2782400b0008019001c0023a48fe22f880ea3af4003000869e00740030018a4a001802600c8e9e2f99bc600d892a10c8026000845e3508e9e004812609c8702002838e0e183920c788aa17f87ca2eb824e3a080cd00dc0060098be66f18dce00c800220d80361ee87ae22c85fe)) (q (ReplayFast.packedGroup 3 0x197be2d9801a0058249001c002006800e3a480127668d8600780225e783be00c95aa5c097aa03e80060ed833e0b48afa23487fa02f81b20ce401f000801a00380160028b6609240170008e92118802e014845600fa22237f95e61c34013000800e0068e9230aa23e56787fa008979e0ef9702296800656a833e01a82d1003cf020008012006800e4a58016079825a0a2401700092963848269004c00200e8e4e0068e923af8be20b48bc20038f024a5979a007944e0c08012051801611081a607781f608f9bf61fe815e02488260e9896605083360d783ba1234013000803a) (ReplayFast.packedGroup 1 0xa0018002018400b00080062f98075001c002006800a0018b6688940070648002002800e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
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
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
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
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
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
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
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
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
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
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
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
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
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
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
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
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3410:=zb 8 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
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
  intro h16 h56 h64 h78 h87 h90 h92 h94 h112 h118 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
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
  have good : Claims4 f s31021 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z749 u16 16),(zp true [11,19,28] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,(zp true [37,59,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z163,(zb 44 1 (by decide)),Z163,Z163⟩,⟨Z1001,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1781,(zp false [6,20] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨Z2670,(zp false [5,20,57] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨(R Z321 u23 23),(R (zp true [19,47] [16] 1 0 (by decide)) u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1178 87),(zp true [19,28,31] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,(zp false [17,39] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2986,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),Z2986,Z2986⟩⟩,⟨⟨Z472,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [26,31,59] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.2.1.1.1.1,(zp false [24,39] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 (R u56 Z3281 56) 64),(zp false [20,23,24] [] 0 0 (by decide)),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 24 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z829 u78 78) u112 112),(zp true [11,31,37] [] 0 0 (by decide)),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1605,(zp false [3,17] [46] 0 1 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z188,(zb 51 5 (by decide)),Z188,Z188⟩,⟨Z1028,(zp true [14,19,28] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1853,(zp false [9,20] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z353,(zp true [21,62] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u87 Z1194 87),(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2056,(zp false [18,33] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,21,26] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1397,(zp true [28,35,38] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3357,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 30 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u90 Z923 90),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1626,(zp false [3,51] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1071 87),(zp true [14,26,62] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1886,(zp false [9,57] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u87 Z2832 87),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z383,(zp true [31,35] [32] 0 1 (by decide)),Z383,Z383⟩,⟨(R u56 Z1221 56),(zp true [21,28,62] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2088,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2088,Z2088⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,31,41] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1434 u26 26),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2312 45),(zp false [30,51] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3410,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3410,Z3410⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 35 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u87 Z979 87),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk113.2.1.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z272,(zp true [11,62] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1112,(zp true [14,38,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R Z1966 u54 54),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z400,(zp true [37,62] [32] 0 1 (by decide)),Z400,Z400⟩,⟨(R Z1275 u26 26),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2201,(zp false [23,30] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z3211,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R Z1513 u94 94),(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2329,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2329,Z2329⟩,⟨Z3460,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z772,(zp true [11,21,28] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1582,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1582,Z1582⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z173,(zb 47 2 (by decide)),Z173,Z173⟩,⟨Z1005,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R Z2677 u120 120),(zp false [5,23,33] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u87 Z329 87),(zp true [19,62] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1182 87),(zp true [19,31,35] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2043,(zp false [17,54] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z485 u26 26),(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.1.2.2.1.1,(zp false [24,54] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3318,(zp false [20,23,39] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 27 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,31,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u87 Z1609 87),(zp false [3,20] [46] 0 1 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z192,(m.conC 9 (by decide)),Z192,Z192⟩,⟨(R Z1037 u92 92),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1862,(zp false [9,24] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨(R u126 (R u118 Z2778 118) 126),(zp false [5,30,39] [] 0 0 (by decide)),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z359,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),Z359,Z359⟩,⟨(R u87 Z1198 87),(zp true [19,41,62] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2060,(zp false [18,51] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R u64 Z3063 64),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1408 u92 92),(zp true [28,37,38] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3376,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 31 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z932,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Z932,Z932⟩,⟨(R u64 Z1632 64),(zp false [5,6] [46] 0 1 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z249,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z249,Z249⟩,⟨(R u87 Z1084 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1890,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1890,Z1890⟩,⟨(R u56 Z2847 56),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z387,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),Z387,Z387⟩,⟨(R u87 Z1230 87),(zp true [21,31,41] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [20,39] [40] 1 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z604,(zp true [7,35,37] [] 0 0 (by decide)),Z604,Z604⟩,⟨Z1467,(zp true [31,37,38] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.2.1.1.1.1,(zp false [30,57] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3417,(zp false [24,30,51] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 38 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z989,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,33] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z286,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z286,Z286⟩,⟨(R u118 Z1125 118),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1975 118),(zp false [17,20] [40] 1 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2960,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z2960,Z2960⟩⟩,⟨⟨Z404,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z404,Z404⟩,⟨(R u90 Z1281 90),(zp true [21,41,62] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2205,(zp false [23,39] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z3252,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3252,Z3252⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1517 u94 94),(zp true [35,37,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.1.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3465,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 21 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z808,(zp true [11,21,59] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1591,(zp true [41,59,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z178,(zb 47 5 (by decide)),Z178,Z178⟩,⟨Z1009,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,39] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.2.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z335,(zp true [21,31] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R u87 Z1186 87),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,(zp false [18,24] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,14,62] [] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1362,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3322,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 27 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,37,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1613 87),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2522,(zp false [3,39,54] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 57 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1041 u92 92),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1875,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1875,Z1875⟩,⟨(R u56 Z2789 56),(zp false [5,39,51] [] 0 0 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z366,(zp true [26,62] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1212,(zp true [21,26,28] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨(R u56 Z2065 56),(zp false [18,57] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3076,(zp false [17,20,51] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1418,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z1418,Z1418⟩,⟨bk107.2.1.2.1.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3384,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 33 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z958 u23 23),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u64 Z1643 64),(zp false [5,17] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z261,(zp true [7,59] [32] 0 1 (by decide)),Z261,Z261⟩,⟨Z1097,(zp true [14,31,41] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk109.1.1.2.2.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [9,20,23] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z392,(zp true [31,59] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1238,(zp true [21,35,38] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,37,38] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1477,(zp true [31,37,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.1.1.2,(zp false [39,54] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3433,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z993,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1755,(zp false [5,57] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨(R u56 Z2646 56),(zp false [5,20,24] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z296,(zp true [14,31] [32] 0 1 (by decide)),Z296,Z296⟩,⟨Z1133,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),Z1133,Z1133⟩,⟨(R u118 Z1985 118),(zp false [17,24] [40] 1 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z429,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z429,Z429⟩,⟨(R u90 Z1287 90),(zp true [26,28,31] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.2.1.1.1.1,(zp false [23,57] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z3261 u128 128),(zp false [18,24,51] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z688,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1527,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1527,Z1527⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3491,(zp false [33,51,57] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R Z825 u78 78) u112 112),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1601,(zp false [3,6] [46] 0 1 (by decide)),Z1601,Z1601⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z184,(zb 51 0 (by decide)),Z184,Z184⟩,⟨Z1021,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1021,Z1021⟩,⟨Z1837,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1837,Z1837⟩,⟨(R u118 bk113.2.2.1.1.1 118),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1190 87),(zp true [19,35,38] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2052 56),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,19,38] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1383,(zp true [28,31,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3327,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 29 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z906,(zp true [11,41,62] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1617,(zp false [3,30] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 8 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1065 u23 23),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1882,(zp false [9,39] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u87 Z2828 87),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [28,59] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1217 56),(zp true [21,26,62] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2069 56),(zp false [20,24] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,28,47] [] 0 0 (by decide)) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1422,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z1422,Z1422⟩,⟨bk45.1.2.2.2.1,(zp false [30,33] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3395,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z87,(zb 33 4 (by decide)),Z87,Z87⟩,⟨(R u87 Z967 87),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(zp false [5,23] [40] 1 0 (by decide)),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨bk49.2.1.1.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z267,(zp true [11,31] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1103,(zp true [14,35,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1950,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z1950,Z1950⟩,⟨Z2893,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩,⟨⟨Z396,(zp true [35,62] [32] 0 1 (by decide)),Z396,Z396⟩,⟨(R Z1253 u120 120),(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2175,(zp false [23,24] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨bk109.2.2.1.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z618,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z618,Z618⟩,⟨Z1504,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1504,Z1504⟩,⟨bk109.1.2.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3452,(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,(zb 41 5 (by decide)),Z159,Z159⟩,⟨Z997,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1774,(zp false [6,17] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨Z2662,(zp false [5,20,33] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z300,(zp true [14,62] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R Z1142 u94 94),(zp true [19,26,38] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1991,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1991,Z1991⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z455,(zp true [59,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u90 Z1341 90),(zp true [26,31,37] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2225 43),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3270 64),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z724,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨(R (R Z1542 u26 26) u62 62),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z753,(zp true [11,19,31] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1576,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1576,Z1576⟩,⟨(R Z2457 u16 16),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z164,(m.conC 4 (by decide)),Z164,Z164⟩,⟨Z1002,(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),Z1002,Z1002⟩,⟨Z1782,(zp false [6,23] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨Z2674,(zp false [5,23,24] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R Z323 u23 23),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1179 87),(zp true [19,28,38] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,(zp false [17,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u90 Z2987 90),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z477,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z477,Z477⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [26,31,62] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(zp false [24,51] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 (R u56 Z3282 56) 64),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 26 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,31,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u87 Z1606 87),(zp false [3,18] [40] 1 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z189,(m.conC 3 (by decide)),Z189,Z189⟩,⟨Z1031,(zp true [14,19,31] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1856,(zp false [9,23] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R u126 (R u118 Z2769 118) 126),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z354,(zp true [26,28] [16] 1 0 (by decide)),Z354,Z354⟩,⟨(R u87 Z1195 87),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2057 56),(zp false [18,33] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,21,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1401,(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),Z1401,Z1401⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3372,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 30 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u90 Z924 90),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1627,(zp false [3,51] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 6 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1072 87),(zp true [14,28,31] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1887,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1887,Z1887⟩,⟨(R u87 Z2833 87),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z384,(zp true [31,37] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R Z1222 u23 23),(zp true [21,31,35] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [20,30] [40] 1 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3105,(zp false [17,24,30] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z592,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z592,Z592⟩,⟨(R Z1435 u26 26),(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk109.1.2.2.2.2.2,(zp false [30,54] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3412,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 37 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u87 Z980 87),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z276,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z276,Z276⟩,⟨(R Z1117 u54 54),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z1967 u54 54),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z401,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z401,Z401⟩,⟨(R Z1276 u26 26),(zp true [21,38,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2202,(zp false [23,33] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R u64 Z3215 64),(zp false [18,20,30] [] 0 0 (by decide)),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,59,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1514 u94 94),(zp true [31,59,62] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3462,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z773,(zp true [11,21,31] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1584,(zp true [38,59,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.1.1,(zp false [3,20,24] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z175,(zb 47 3 (by decide)),Z175,Z175⟩,⟨Z1006,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R Z2679 u120 120),(zp false [5,23,39] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u87 Z332 87),(zp true [21,28] [16] 1 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),(zp true [19,31,37] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2044,(zp false [18,20] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [26,38,62] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3319,(zp false [20,23,51] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 27 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,31,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1610,(zp false [3,23] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z193,(zb 57 0 (by decide)),Z193,Z193⟩,⟨Z1038,(zp true [14,21,26] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1863,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1863,Z1863⟩,⟨(R u126 (R u118 Z2780 118) 126),(zp false [5,33,51] [] 0 0 (by decide)),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z360,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z360,Z360⟩,⟨(R u87 Z1199 87),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2061 56),(zp false [18,51] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u64 Z3065 64),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21,59] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1409 u92 92),(zp true [28,37,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.2.1.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3378,(zp false [23,24,51] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 31 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z936,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1636,(zp false [5,9] [46] 0 1 (by decide)),Z1636,Z1636⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z256,(zp true [7,31] [16] 1 0 (by decide)),Z256,Z256⟩,⟨Z1093,(zp true [14,28,62] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z388,(R (zp true [31,47] [16] 1 0 (by decide)) u112 112),Z388,Z388⟩,⟨(R u87 Z1232 87),(R (zp true [21,31,47] [] 0 0 (by decide)) u112 112),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,39] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z609,(zp true [7,35,38] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1468,(zp true [31,37,41] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.1.2,(zp false [33,51] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3418,(zp false [24,39,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 38 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z990,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1731,(zp false [5,39] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨Z2626,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z289,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z289,Z289⟩,⟨Z1127,(zp true [14,59,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R u118 Z1979 118),(zp false [17,20] [46] 0 1 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z405,(zp true [41,59] [32] 0 1 (by decide)),Z405,Z405⟩,⟨(R u90 Z1283 90),(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2206,(zp false [23,51] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z3255,(zp false [18,23,51] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1518,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1518,Z1518⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3467,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 23 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z809,(zp true [11,21,62] [] 0 0 (by decide)),Z809,Z809⟩,⟨(R Z1594 u23 23),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z179,(zb 48 2 (by decide)),Z179,Z179⟩,⟨Z1016,(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),Z1016,Z1016⟩,⟨bk107.1.1.2.2.2.2,(zp false [6,51] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u118 bk113.2.2.1.2.1 118),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨(R u87 Z336 87),(R (zp true [21,47] [16] 0 0 (by decide)) u112 112),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),(zp true [19,31,59] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,(zp false [18,24] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z505 90),(zp true [7,19,31] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1365,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3324,(zp false [20,24,39] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 27 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z883,(zp true [11,38,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1614,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1614,Z1614⟩,⟨bk49.1.2.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 57 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1042,(zp true [14,21,59] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1876,(zp false [9,30] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨(R u56 Z2795 56),(zp false [5,39,54] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z369,(zp true [28,31] [32] 0 1 (by decide)),Z369,Z369⟩,⟨Z1213,(zp true [21,26,31] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R u56 Z2066 56),(zp false [18,57] [46] 0 1 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3080,(zp false [17,20,54] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z565,(zp true [7,26,62] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1419,(zp true [28,41,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3385,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 33 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z959 u23 23),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1646 u16 16),(zp false [5,18] [46] 0 1 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2575,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z262,(zp true [7,62] [16] 1 0 (by decide)),Z262,Z262⟩,⟨Z1098,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1098,Z1098⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2859 56),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z393,(zp true [31,59] [32] 0 1 (by decide)),Z393,Z393⟩,⟨Z1239,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1239,Z1239⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1489,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨bk109.1.2.1.2.2.2,(zp false [39,57] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3434,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,(zb 41 1 (by decide)),Z139,Z139⟩,⟨Z994,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Z994,Z994⟩,⟨Z1756,(zp false [6,9] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨(R u56 Z2647 56),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u118 Z1134 118),(zp true [19,21,59] [] 0 0 (by decide)),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1986 118),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u126 Z2973 126),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1290 90),(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1533,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1533,Z1533⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp false [3,17,18] [] 0 0 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 24 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z826 u78 78) u112 112),(R (zp true [11,28,47] [] 0 0 (by decide)) u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1602,(zp false [3,9] [40] 1 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z185,(zb 51 1 (by decide)),Z185,Z185⟩,⟨Z1022,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1022,Z1022⟩,⟨Z1841,(zp false [9,17] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z345 87),(zp true [21,59] [16] 1 0 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1191 87),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2053,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2053,Z2053⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1384,(R (zp true [28,31,47] [] 0 0 (by decide)) u112 112),Z1384,Z1384⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3328,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 29 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z907 u26 26),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u87 Z1618 87),(zp false [3,30] [46] 0 1 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1067,(zp true [14,26,38] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1883,(zp false [9,51] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨(R u87 Z2829 87),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z380,(zp true [28,62] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1218,(zp true [21,28,31] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2076,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2076,Z2076⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [17,23,39] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,28,62] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1423,(zp true [28,59,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.2.1.1.1.1,(zp false [30,33] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3397,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,(zb 33 5 (by decide)),Z88,Z88⟩,⟨(R u87 Z968 87),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(zp false [5,23] [46] 0 1 (by decide)),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z268,(R (zp true [11,47] [16] 0 0 (by decide)) u112 112),Z268,Z268⟩,⟨Z1106,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1106,Z1106⟩,⟨Z1956,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),Z1956,Z1956⟩,⟨bk49.2.2.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨Z397,(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),Z397,Z397⟩,⟨Z1254,(zp true [21,37,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2176,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z2176,Z2176⟩,⟨(R u126 (R u118 Z3189 118) 126),(zp false [17,30,51] [] 0 0 (by decide)),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1506,(zp true [31,41,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3454,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,(zb 42 0 (by decide)),Z160,Z160⟩,⟨Z998,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1778,(zp false [6,17] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨Z2663,(zp false [5,20,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z309,(zp true [19,28] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R u87 Z1175 87),(zp true [19,26,41] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,(zp false [17,30] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u126 Z2983 126),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z459,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R u90 Z1342 90),(zp true [26,31,38] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [24,30] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,14,31] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [37,41,62] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,17,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z755,(zp true [11,19,41] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1578,(zp true [38,41,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z165,(zb 47 0 (by decide)),Z165,Z165⟩,⟨Z1003,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1003,Z1003⟩,⟨Z1784,(zp false [6,24] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2675 u120 120),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z326 u23 23),(zp true [19,59] [16] 1 0 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1180 87),(R (zp true [19,28,47] [] 0 0 (by decide)) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,(zp false [17,51] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u90 Z2988 90),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z480 u26 26),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(zp false [24,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3283 64),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 26 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,31,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u87 Z1607 87),(zp false [3,18] [46] 0 1 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z190,(zb 54 5 (by decide)),Z190,Z190⟩,⟨Z1034,(zp true [14,19,38] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1858,(zp false [9,23] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R u118 Z2770 118),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z356,(zp true [26,28] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u87 Z1196 87),(zp true [19,38,62] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2058,(zp false [18,39] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨Z3047,(zp false [17,20,23] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,21,35] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1403,(zp true [28,35,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3373,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 30 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u90 Z926 90),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u64 Z1629 64),(zp false [3,54] [40] 1 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z244,(zb 62 4 (by decide)),Z244,Z244⟩,⟨(R u87 Z1082 87),(zp true [14,28,41] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1888,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1888,Z1888⟩,⟨(R Z2834 u120 120),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z385,(zp true [31,38] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R u87 Z1228 87),(zp true [21,31,37] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [20,30] [46] 0 1 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,24,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z596,(zp true [7,31,59] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R Z1439 u26 26),(zp true [31,35,59] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk109.1.2.2.2.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3413,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 37 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z982,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,30] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z277,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),Z277,Z277⟩,⟨(R Z1118 u54 54),(zp true [14,41,62] [] 0 0 (by decide)),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R Z1969 u54 54),(zp false [17,18] [40] 1 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2942,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨Z402,(zp true [38,62] [32] 0 1 (by decide)),Z402,Z402⟩,⟨(R Z1278 u26 26),(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2203,(zp false [23,33] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u64 Z3220 64),(zp false [18,20,51] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1515 u94 94),(zp true [35,37,38] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3463,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 5 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z775,(zp true [11,21,41] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1585,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1585,Z1585⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z176,(zb 47 4 (by decide)),Z176,Z176⟩,⟨Z1007,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1007,Z1007⟩,⟨bk107.1.1.2.1.2.2,(zp false [6,30] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2680 u120 120),(zp false [5,23,51] [] 0 0 (by decide)),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z333,(zp true [21,28] [32] 0 1 (by decide)),Z333,Z333⟩,⟨(R u87 Z1184 87),(zp true [19,31,38] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,(zp false [18,20] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2999,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z495 90),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1360,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1360,Z1360⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3320,(zp false [20,23,54] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 27 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1611,(zp false [3,24] [40] 1 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z194,(zb 57 1 (by decide)),Z194,Z194⟩,⟨(R Z1039 u92 92),(zp true [14,21,31] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1869,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1869,Z1869⟩,⟨(R (R u118 Z2783 118) u120 120),(zp false [5,33,54] [] 0 0 (by decide)),(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z363,(zp true [26,59] [16] 1 0 (by decide)),Z363,Z363⟩,⟨(R u87 Z1200 87),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 Z2063 56),(zp false [18,54] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3067,(zp false [17,20,30] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,21,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1410 u92 92),(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3380,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 31 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z944,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z944,Z944⟩,⟨(R u64 Z1638 64),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z258,(R (zp true [7,47] [16] 1 0 (by decide)) u112 112),Z258,Z258⟩,⟨Z1095,(zp true [14,31,37] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z390,(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),Z390,Z390⟩,⟨(R u87 Z1233 87),(zp true [21,31,59] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [20,51] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1470,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1470,Z1470⟩,⟨bk109.2.1.1.2.1,(zp false [39,51] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3420,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 38 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z991,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z991,Z991⟩,⟨Z1742,(zp false [5,51] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨Z2628,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u118 Z1128 118),(zp true [19,21,28] [] 0 0 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1981 118),(zp false [17,23] [40] 1 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z2970 u26 26),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z406,(zp true [41,62] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R u90 Z1284 90),(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.1.2.2.2.2.1,(zp false [23,54] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z3258 u128 128),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1521,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1521,Z1521⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3488,(zp false [30,33,51] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 23 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z811,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z811,Z811⟩,⟨Z1599,(zp false [3,5] [46] 0 1 (by decide)),Z1599,Z1599⟩,⟨(R u49 Z2505 49),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z181,(zb 48 4 (by decide)),Z181,Z181⟩,⟨Z1018,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,54] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [5,24,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨(R u87 Z340 87),(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),(zp true [19,31,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2050,Z2050⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,19,35] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1367,(zp true [26,59,62] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3325,(zp false [20,24,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 28 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z904 u26 26),(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u87 Z1615 87),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1063 u23 23),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1879,(zp false [9,30] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨(R Z2813 u23 23),(zp false [5,51,57] [] 0 0 (by decide)),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z372,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),Z372,Z372⟩,⟨(R u56 Z1214 56),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2067,(zp false [20,23] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨Z3092,(zp false [17,23,24] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z573,(zp true [7,28,31] [] 0 0 (by decide)),Z573,Z573⟩,⟨Z1420,(zp true [28,41,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3388,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 33 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z960,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1659,(zp false [5,20] [40] 1 0 (by decide)),Z1659,Z1659⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z263,(zp true [7,62] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1100,(zp true [14,31,59] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z394,(zp true [31,62] [16] 1 0 (by decide)),Z394,Z394⟩,⟨Z1241,(zp true [21,35,59] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,37,59] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1492,(zp true [31,38,59] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk109.1.2.2.1.1,(zp false [51,54] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3436,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,(zb 41 2 (by decide)),Z141,Z141⟩,⟨Z995,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1768,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1768,Z1768⟩,⟨Z2648,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z298 u78 78),(zp true [14,59] [32] 0 1 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u118 Z1137 118),(zp true [19,21,62] [] 0 0 (by decide)),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1988 118),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u90 Z2976 90),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1293,(zp true [26,28,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3263,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1540 u26 26),(zp true [35,59,62] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 24 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R Z827 u78 78) u112 112),(zp true [11,28,59] [] 0 0 (by decide)),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u87 Z1603 87),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z186,(zb 51 3 (by decide)),Z186,Z186⟩,⟨Z1025,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1847,(zp false [9,18] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z346 87),(zp true [21,59] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),(zp true [19,35,59] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2054,(zp false [18,30] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk107.2.2.2.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,19,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1385,(zp true [28,31,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3351,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 29 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z908 u26 26),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1621,(zp false [3,39] [40] 1 0 (by decide)),Z1621,Z1621⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,9,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1068 u23 23),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,(zp false [9,51] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨Z2830,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z381,(zp true [28,62] [32] 0 1 (by decide)),Z381,Z381⟩,⟨(R u56 Z1219 56),(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2079,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2079,Z2079⟩,⟨(R Z3102 u92 92),(zp false [17,23,51] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [7,31,35] [] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,(zp true [31,35,37] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.1.2.1.2.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3399,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 35 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u87 Z969 87),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [5,24] [46] 0 1 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z269,(R (zp true [11,47] [32] 0 0 (by decide)) u112 112),Z269,Z269⟩,⟨Z1107,(zp true [14,37,62] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨(R Z1964 u54 54),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z398,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z398,Z398⟩,⟨Z1266,(zp true [21,37,62] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2177,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2177,Z2177⟩,⟨(R u126 (R u118 Z3201 118) 126),(zp false [17,51,57] [] 0 0 (by decide)),(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,41,62] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1509,(zp true [31,41,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.2.1.2.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3455,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,(zb 42 1 (by decide)),Z161,Z161⟩,⟨Z999,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),Z999,Z999⟩,⟨Z1779,(zp false [6,18] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨Z2664,(zp false [5,20,51] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z315,(zp true [19,28] [32] 0 1 (by decide)),Z315,Z315⟩,⟨(R u87 Z1176 87),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2006,(zp false [17,30] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R u126 Z2984 126),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z463,(zp true [7,11,37] [] 0 0 (by decide)),Z463,Z463⟩,⟨(R u90 Z1343 90),(zp true [26,31,41] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.1.2.2.2.2.2,(zp false [24,30] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,17,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.1,(zb 20 2 (by decide)),bk1.1.1.1.1.1,bk1.1.1.1.1.1⟩,⟨Z756,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z756,Z756⟩,⟨Z1579,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1579,Z1579⟩,⟨bk49.1.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z172,(zb 47 1 (by decide)),Z172,Z172⟩,⟨Z1004,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2676 u120 120),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z328,(zp true [19,62] [16] 1 0 (by decide)),Z328,Z328⟩,⟨(R u87 Z1181 87),(zp true [19,28,62] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2032,(zp false [17,54] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u126 Z2989 126),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [24,54] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 (R u56 Z3284 56) 64),(zp false [20,23,33] [] 0 0 (by decide)),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 26 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1608,(zp false [3,20] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z191,(zb 55 3 (by decide)),Z191,Z191⟩,⟨(R Z1036 u92 92),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1859,(zp false [9,24] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨(R u126 (R u118 Z2777 118) 126),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z357,(zp true [26,31] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R u87 Z1197 87),(zp true [19,41,59] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2059 56),(zp false [18,39] [46] 0 1 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3052,(zp false [17,20,24] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,21,38] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1407 u92 92),(zp true [28,35,62] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3375,(zp false [20,30,51] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u90 Z927 90),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1630,(zp false [3,54] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z247,(zb 62 5 (by decide)),Z247,Z247⟩,⟨(R u87 Z1083 87),(R (zp true [14,28,47] [] 0 0 (by decide)) u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1889,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1889,Z1889⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z386,(zp true [31,41] [32] 0 1 (by decide)),Z386,Z386⟩,⟨(R u87 Z1229 87),(zp true [21,31,38] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [20,33] [40] 1 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨bk45.2.2.1.2.2.1,(zp false [17,24,51] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z602,(zp true [7,31,62] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1466,(zp true [31,35,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.2.2.1,(zp false [30,57] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3415,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 37 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z986,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z285,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),Z285,Z285⟩,⟨Z1124,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1124,Z1124⟩,⟨(R u118 Z1972 118),(zp false [17,18] [46] 0 1 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2946,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨Z403,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),Z403,Z403⟩,⟨(R Z1279 u26 26),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2204,(zp false [23,39] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z3237,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3237,Z3237⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1516 u94 94),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3464,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 21 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),Z776,Z776⟩,⟨Z1588,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1588,Z1588⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z177,(m.conC 10 (by decide)),Z177,Z177⟩,⟨Z1008,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,30] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2681,(zp false [5,23,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z334 87),(zp true [21,31] [16] 1 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1185 87),(zp true [19,31,41] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,(zp false [18,23] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u90 Z499 90),(zp true [7,14,21] [] 0 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1361,(zp true [26,41,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3321,(zp false [20,23,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,(zb 27 3 (by decide)),Z35,Z35⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u87 Z1612 87),(zp false [3,24] [46] 0 1 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2521 113),(zp false [3,39,51] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 57 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1040 u92 92),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1873,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1873,Z1873⟩,⟨Z2787,(zp false [5,33,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z365,(zp true [26,59] [32] 0 1 (by decide)),Z365,Z365⟩,⟨Z1201,(zp true [19,59,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2064,(zp false [18,54] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨(R u64 Z3070 64),(zp false [17,20,39] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,26,31] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1411 u92 92),(zp true [28,38,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3382,(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 11 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z957 u23 23),(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u64 Z1640 64),(zp false [5,17] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z259,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z259,Z259⟩,⟨Z1096,(zp true [14,31,38] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk109.1.1.2.1.1,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z391,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),Z391,Z391⟩,⟨(R u87 Z1235 87),(zp true [21,31,62] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z613,(zp true [7,35,62] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1471,(zp true [31,37,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.1.2.2.2,(zp false [39,54] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3432,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z992,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1754,(zp false [5,54] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨(R u56 Z2645 56),(zp false [5,20,23] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z295 u78 78),(zp true [14,31] [16] 1 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u118 Z1131 118),(zp true [19,21,31] [] 0 0 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1982,(zp false [17,23] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [41,62] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1286 90),(zp true [21,59,62] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3260 u128 128),(zp false [18,24,39] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z679,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z679,Z679⟩,⟨Z1522,(zp true [35,41,62] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3489,(zp false [33,39,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 23 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z820,(zp true [11,28,31] [] 0 0 (by decide)),Z820,Z820⟩,⟨(R u87 Z1600 87),(zp false [3,6] [40] 1 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk113.1.1.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z182,(zb 48 5 (by decide)),Z182,Z182⟩,⟨Z1019,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨bk107.1.2.1.1.1,(zp false [6,54] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨(R u87 Z342 87),(R (zp true [21,47] [32] 0 0 (by decide)) u112 112),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1189 87),(zp true [19,35,37] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2051,Z2051⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z512,(zp true [7,19,37] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1371,(zp true [28,31,38] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3326,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 28 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z905 u26 26),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u87 Z1616 87),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 59 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1064 u23 23),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1880,(zp false [9,33] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2827,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z377 u16 16),(zp true [28,59] [16] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1216 56),(zp true [21,26,59] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2068 56),(zp false [20,23] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3099 u128 128),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z579,(zp true [7,28,37] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1421,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z1421,Z1421⟩,⟨bk107.2.2.1.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3392,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z962 u23 23),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1672 u92 92) u94 94),(zp false [5,20] [46] 0 1 (by decide)),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z265,(zp true [11,31] [16] 1 0 (by decide)),Z265,Z265⟩,⟨Z1101,(zp true [14,31,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1943,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1943,Z1943⟩,⟨(R u56 (R Z2863 u54 54) 56),(zp false [9,30,39] [] 0 0 (by decide)),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z395,(zp true [31,62] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1244,(zp true [21,35,62] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2155,(zp false [23,24] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,37,62] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1503,(zp true [31,38,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.1.2.1.2.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3451,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,(zb 41 3 (by decide)),Z158,Z158⟩,⟨Z996,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1770,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1770,Z1770⟩,⟨Z2652,(zp false [5,20,30] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R Z299 u78 78),(zp true [14,62] [16] 1 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u118 Z1140 118),(zp true [19,26,28] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1989 118),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u126 Z2978 126),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1306,(zp true [26,28,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 24 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z828 u112 112),(zp true [11,28,62] [] 0 0 (by decide)),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1604,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z187,(zb 51 4 (by decide)),Z187,Z187⟩,⟨Z1027,(zp true [14,19,26] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1850,(zp false [9,18] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z348,(zp true [21,62] [16] 1 0 (by decide)),Z348,Z348⟩,⟨(R u87 Z1193 87),(zp true [19,37,38] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2055 56),(zp false [18,30] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,19,62] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1386,(zp true [28,31,62] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk43.2.1.2.1.1,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3353,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 29 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u90 Z920 90),(zp true [11,59,62] [] 0 0 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1625,(zp false [3,39] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 7 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1070 87),(zp true [14,26,59] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1885,(zp false [9,54] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u87 Z2831 87),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z382,(zp true [31,35] [16] 1 0 (by decide)),Z382,Z382⟩,⟨(R u56 Z1220 56),(zp true [21,28,59] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2082,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [17,23,54] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,31,37] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1432,(zp true [31,35,38] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.1.2.1.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3405,(zp false [23,51,57] [] 0 0 (by decide)),Z3405,Z3405⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 35 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z970,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨(R (R Z1676 u92 92) u128 128),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z270,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z270,Z270⟩,⟨Z1109,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1109,Z1109⟩,⟨Z1965,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z399,(zp true [37,59] [32] 0 1 (by decide)),Z399,Z399⟩,⟨Z1267,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1267,Z1267⟩,⟨Z2178,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2178,Z2178⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(zp false [18,20,23] [] 0 0 (by decide)),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1510,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Z1510,Z1510⟩,⟨(R u109 Z2328 109),(zp false [3,5,23] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,(zb 42 2 (by decide)),Z162,Z162⟩,⟨Z1000,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨Z1780,(zp false [6,20] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨Z2669,(zp false [5,20,54] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z318,(zp true [19,31] [16] 1 0 (by decide)),Z318,Z318⟩,⟨(R u87 Z1177 87),(zp true [19,26,62] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,(zp false [17,33] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z466,(zp true [7,11,62] [] 0 0 (by decide)),Z466,Z466⟩,⟨(R u90 Z1353 90),(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [24,33] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3274 64),(zp false [18,39,51] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [11,14,62] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,18,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 18 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
