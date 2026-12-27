import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s31068 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954846689523687448) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 7600896311467144855576) (lf 57727112224777) (lf 57727112224777)) (node (lf 1745107) (lf 8265096220299510841420) (lf 1745107) (lf 1745107)) (node (lf 1693418338862825560) (lf 114361827065936) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 110511187370117) (lf 138551552344104) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819308711) (lf 1144016568389681180) (lf 12819308711) (lf 12819308711)) (node (lf 1827037) (lf 7674593206973476683784) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 8560226092389193351210) (lf 3293449) (lf 3293449))) (node (node (lf 15944596496403) (lf 1008922877850550356) (lf 15944596496403) (lf 15944596496403)) (node (lf 46734143692805) (lf 9298059819944828796958) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 855787292689154060) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 10671579283) (lf 1144016568389681168) (lf 10671579283) (lf 10671579283)) (node (lf 44535388921925) (lf 1144024264971190316) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 801728704534691860) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 1204363) (lf 102265520603164) (lf 1204363) (lf 1204363)) (node (lf 1958059) (lf 9298077831044803428376) (lf 1958059) (lf 1958059)) (node (lf 729111) (lf 950349690858405902) (lf 729111) (lf 729111)) (node (lf 16980599019) (lf 1099005863165591656) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403045515) (lf 107214866481210) (lf 10403045515) (lf 10403045515)) (node (lf 34638576115755) (lf 1008918473160097820) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 7674701293364533772296) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 8707908139066776682552) (lf 3408153) (lf 3408153))) (node (node (lf 954846693886673028) (lf 918817891967762448) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412670170696942895236) (lf 123151745122344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549)) (lf 3375437)) (node (node (lf 10551960982613777399830) (lf 1135020364117164048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130306960629901) (lf 1008908577555349562) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958125) (lf 8560226080294565445652) (lf 1958125) (lf 1958125)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 107212987236382) (lf 9463472261) (lf 9463472261)) (node (lf 11289920815357025861650) (lf 918821190502694940) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728663) (lf 140753058463827) (lf 1728663) (lf 1728663)) (node (lf 9445872513900345131228) (lf 7674674287159932289060) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13691363466) (lf 112161125400640) (lf 13691363466) (lf 13691363466)) (node (lf 1564735) (lf 900806791724859422) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 8707502790911056789516) (lf 1040479) (lf 1040479)) (node (lf 3178789) (lf 7674728344649111994430) (lf 3178789) (lf 3178789))) (node (node (lf 1237127) (lf 139646432673808) (lf 1237127) (lf 1237127)) (node (lf 44535120437257) (lf 927851479636181032) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 6272631653468280750094) (lf 15638257831) (lf 15638257831)) (lf 3490133)) (node (node (lf 15033704606) (lf 1008889885857382424) (lf 15033704606) (lf 15033704606)) (node (lf 8191291231262545068174) (lf 9371954898024021098554) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153052362330144976) (lf 828753601639153702) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 13086457872))) (node (node (node (lf 10134560903) (lf 1134993975837745182) (lf 10134560903) (lf 10134560903)) (node (lf 12685090981) (lf 102258474057756) (lf 12685090981) (lf 12685090981)) (node (lf 15101272277) (lf 846758102933078024) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 8781713118765142343716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13892837519) (lf 954873085252239432) (lf 13892837519) (lf 13892837519)) (node (lf 175926223028280) (lf 7379535385880762466334) (lf 175926223028280) (lf 175926223028280)) (node (lf 141302345375905) (lf 6789140486433576091660) (lf 141302345375905) (lf 141302345375905)) (lf 3195187)) (node (node (lf 101715631349909) (lf 138546786926608) (lf 101715631349909) (lf 101715631349909)) (node (lf 128107668906121) (lf 954865381221548076) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 1062952875682791438) (lf 16846250155) (lf 16846250155)) (lf 3195235)) (node (node (lf 125355399856260) (lf 83567179005976) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632502259728) (lf 1144027563506122816) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 139104664461525) (lf 936846589766008882) (lf 139104664461525) (lf 139104664461525)) (lf 123158389325840)))) (node (node (node (node (lf 90119) (lf 1134990677302861848) (lf 90119) (lf 90119)) (node (lf 90068884532266470469812234) (lf 9371783742546483036184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1744981) (lf 9372081008709192351820) (lf 1744981) (lf 1744981)) (node (lf 1693418338057388088) (lf 134153036365940) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 900803497552822404) (lf 4496818220) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855785096216887446) (lf 116553870213148) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810587) (lf 7674647250169005228040) (lf 1810587) (lf 1810587)) (node (lf 3326223) (lf 7010591508201761865778) (lf 3326223) (lf 3326223))) (node (node (lf 46730922074117) (lf 1135030264486920288) (lf 46730922074117) (lf 46730922074117)) (node (lf 97926681115943859833552900) (lf 9371873817837565493278) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1062952875548573708) (lf 1990819) (lf 1990819)) (lf 3260741)) (node (node (lf 12550627467) (lf 116553870213136) (lf 12550627467) (lf 12550627467)) (node (lf 44535388872717) (lf 954876376337989676) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718443) (lf 882793497827508244) (lf 17114718443) (lf 17114718443)) (lf 3342709))) (node (node (node (lf 1597587) (lf 109964249595932) (lf 1597587) (lf 1597587)) (node (lf 1564815) (lf 9371873814539030609944) (lf 1564815) (lf 1564815)) (node (lf 778263) (lf 122606553661476) (lf 778263) (lf 778263)) (node (lf 17114816699) (lf 140753327358060) (lf 17114816699) (lf 17114816699))) (node (node (lf 1155085) (lf 927848738104918074) (lf 1155085) (lf 1155085)) (node (lf 138001528627387) (lf 1008919572671741980) (lf 138001528627387) (lf 138001528627387)) (node (lf 8389369933) (lf 8781587002582412951560) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 1062953978281427006) (lf 3375389) (lf 3375389))) (node (node (lf 1677910023) (lf 1143997876691730448) (lf 1677910023) (lf 1677910023)) (node (lf 6912860231) (lf 900822184887795752) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 6051198666989325418510) (lf 16443613413) (lf 16443613413)) (lf 3490125)) (node (node (lf 105014166282395) (lf 1144030862041055248) (lf 105014166282395) (lf 105014166282395)) (node (lf 8707854109071898132620) (lf 8265042167208377647162) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105583) (lf 765702107344224292) (lf 2105583) (lf 2105583)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 89620801388574) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 1134993975837704220) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002143725928598) (lf 846753704886501384) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9335178535360133824700) (lf 855787294299766820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 43431850270727) (lf 116553870213155) (lf 43431850270727) (lf 43431850270727)) (node (lf 69823216705567) (lf 1134993975837786142) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 846758103201513484) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 1153035866970128452) (lf 3309861) (lf 3309861))) (node (node (lf 31337759301641) (lf 86865713807376) (lf 31337759301641) (lf 31337759301641)) (node (lf 99135164195684672269221896) (lf 1135019264605519912) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 7674584203072756809742) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 319523) (lf 711652306961285144) (lf 319523) (lf 319523)) (node (lf 1712209) (lf 954873077803057216) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 140748629737510) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 102265520603152))) (node (node (node (lf 1122313) (lf 13086588968) (lf 1122313) (lf 1122313)) (node (lf 16443187365) (lf 113254932512796) (lf 16443187365) (lf 16443187365)) (node (lf 15101272217) (lf 765699906710355976) (lf 15101272217) (lf 15101272217)) (node (lf 17249050849) (lf 1098981674312433702) (lf 17249050849) (lf 17249050849))) (node (node (lf 44531361898505) (lf 927853686511222860) (lf 44531361898505) (lf 44531361898505)) (node (lf 21475369016) (lf 8264979101420431556638) (lf 21475369016) (lf 21475369016)) (node (lf 9445746397716005126304) (lf 8781388846397831544844) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3326259)) (node (node (lf 6789122479188201341064) (lf 109955994976272) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8560262138234951729288) (lf 109955995140140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478765) (lf 8707800029585975410702) (lf 68726792478765) (lf 68726792478765)) (lf 3342691)) (node (node (lf 10847144904496058220550) (lf 1143997876691861528) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027448525) (lf 1135030259721961536) (lf 14027448525) (lf 14027448525)) (node (lf 1135041812513980628) (lf 1098976176351641650) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 139648916504592)))) (node (node (node (node (lf 1138821) (lf 1143997876691820568) (lf 1138821) (lf 1138821)) (node (lf 1053944578863022218) (lf 954846689523925016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102762974726248130400632852) (lf 9372081013107238862932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615731) (lf 1044942876427747396) (lf 8389615731) (lf 8389615731))) (node (node (lf 1006739467) (lf 116553870049315) (lf 1006739467) (lf 1006739467)) (node (lf 1107989973884518550) (lf 918844280247222300) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2056395) (lf 1153022668803866632) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 1044938479991849016) (lf 3457297) (lf 3457297))) (node (node (lf 10182981044251920580612) (lf 1144052854756982908) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125908377215173) (lf 9298167906335885885470) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 1153025967607234572) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 1279072873654468628) (lf 918844280247222288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100344827939109294114947084) (lf 1144030862041055276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958119) (lf 1071944682177413140) (lf 1958119) (lf 1958119)) (lf 3424633))) (node (node (node (lf 1409359877) (lf 116559171977244) (lf 1409359877) (lf 1409359877)) (node (lf 16040419495) (lf 9298167903037351002136) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038938879508502) (lf 122607895838776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14020088513050675347548) (lf 7674593222366639472676) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 24740957921293) (lf 1008913531397734458) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393259) (lf 1135023662652096540) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305037) (lf 1153055654153191432) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 140750643232836) (lf 3490077) (lf 3490077))) (node (node (lf 10268893331) (lf 102258473926672) (lf 10268893331) (lf 10268893331)) (node (lf 13490512007) (lf 1144016568389681192) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 801728704132038670) (lf 16443547813) (lf 16443547813)) (lf 3457359)) (node (node (lf 8191210140627843104918) (lf 83565568294936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 61028331806791) (lf 8265060181606887161914) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941737) (lf 855774099891798052) (lf 1941737) (lf 1941737)) (lf 3441023))) (node (node (node (lf 13221666949) (lf 918841536971112478) (lf 13221666949) (lf 13221666949)) (node (lf 12416606373) (lf 4295295004) (lf 12416606373) (lf 12416606373)) (node (lf 729173) (lf 1152998479547695112) (lf 729173) (lf 729173)) (node (lf 14093884496544902398014) (lf 1062952877159186468) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9961593089371192508422) (lf 123156241842240) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 17114325179) (lf 900806791724892190) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 801728703997820940) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 8781695128555888640080) (lf 3227943) (lf 3227943))) (node (node (lf 10330573028832560988180) (lf 954849988058529808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128106595147973) (lf 1135023662652096552) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 9002749776382260445198) (lf 15638257865) (lf 15638257865)) (lf 3318163)) (node (node (lf 1368227) (lf 7526983234382605828120) (lf 1368227) (lf 1368227)) (node (lf 53331750412361) (lf 927853678659469376) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566579) (lf 882798996190953514) (lf 8389566579) (lf 8389566579)) (lf 13086752784))) (node (node (node (lf 13745036271621) (lf 10939269160) (lf 13745036271621) (lf 13745036271621)) (node (lf 16443220117) (lf 139646432804892) (lf 16443220117) (lf 16443220117)) (node (lf 761883) (lf 1062937482117349384) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 1153049059096592422) (lf 3195139) (lf 3195139))) (node (node (lf 1225023080250851340) (lf 1135019269370642508) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 614467) (lf 918821190502973470) (lf 614467) (lf 614467)) (node (lf 876647) (lf 846770197829599244) (lf 876647) (lf 876647)) (lf 3244351)) (node (node (lf 7969822190145161576584) (lf 139646432804880) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 5302231115) (lf 123151745286188) (lf 5302231115) (lf 5302231115)) (node (lf 16980484331) (lf 8707908115977032499214) (lf 16980484331) (lf 16980484331)) (lf 3342697)) (node (node (lf 31338833174565) (lf 918817891967926296) (lf 31338833174565) (lf 31338833174565)) (node (lf 123709085556937) (lf 9371864833728054919240) (lf 123709085556937) (lf 123709085556937)) (node (lf 974951) (lf 882806692772347960) (lf 974951) (lf 974951)) (lf 878288798956634136)))) (node (node (node (node (lf 1138823) (lf 2684641308) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 7822320290746845429784) (lf 59926403915789) (lf 59926403915789)) (node (lf 9002984002601856041108) (lf 87970326142988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523833451) (lf 1062963872007028816) (lf 8523833451) (lf 8523833451))) (node (node (lf 9597722763) (lf 138551552344108) (lf 9597722763) (lf 9597722763)) (node (lf 4362543129) (lf 1135017065582231580) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1062952875280138248) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1153025970560024632) (lf 3277077) (lf 3277077))) (node (node (lf 10268876933) (lf 83565568262160) (lf 10268876933) (lf 10268876933)) (node (lf 125907840311429) (lf 4295327784) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 8707800028486463782924) (lf 7315693637) (lf 7315693637)) (lf 3457353)) (node (node (lf 1302559) (lf 954875276826345488) (lf 1302559) (lf 1302559)) (node (lf 114912724033677) (lf 900822184887844922) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 846767999343181844) (lf 17114718443) (lf 17114718443)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 138549404860444) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 86864371630108) (lf 1466419) (lf 1466419)) (node (lf 2023641) (lf 129756533358700) (lf 2023641) (lf 2023641)) (node (lf 1711436585663037532) (lf 7674611236765148987428) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 81000833945388945089052676) (lf 1144016570873266234) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9224227824150619963546) (lf 1144052852273938460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353229) (lf 6272532573176966791180) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 140753059151976) (lf 3440927) (lf 3440927))) (node (node (lf 10671546515) (lf 113254932381712) (lf 10671546515) (lf 10671546515)) (node (lf 1646665) (lf 116553870213160) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1044923084010487822) (lf 7047274535) (lf 7047274535)) (lf 3375445)) (node (node (lf 123705863954585) (lf 900803493189877784) (lf 123705863954585) (lf 123705863954585)) (node (lf 100948774286038799349235726) (lf 8265096210403906191418) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248886993) (lf 1071946882005975076) (lf 17248886993) (lf 17248886993)) (lf 13086752803))) (node (node (node (lf 2617319431) (lf 954849988058832926) (lf 2617319431) (lf 2617319431)) (node (lf 16443220147) (lf 116553870016540) (lf 16443220147) (lf 16443220147)) (node (lf 6510288921) (lf 7674485120582419595272) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106334) (lf 8781587017975575740452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13892706443) (lf 139648916504640) (lf 13892706443) (lf 13892706443)) (node (lf 1564831) (lf 1008893184392396830) (lf 1564831) (lf 1564831)) (node (lf 123709890896033) (lf 936836692819181580) (lf 123709890896033) (lf 123709890896033)) (lf 3244331)) (node (node (lf 84122774184073) (lf 2953117712) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912455598217) (lf 1144052852273938472) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742795) (lf 8560054940210190172174) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 10773348923201055662114) (lf 9297870665461944008728) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535388905489) (lf 1144026463994478656) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564565) (lf 1098971778305130538) (lf 7852564565) (lf 7852564565)) (lf 116553869975568))) (node (node (node (lf 40134926082057) (lf 112163272884264) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098981675520901268) (lf 927843783054671900) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1007691) (lf 846766899026231304) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 855787294702420010) (lf 3293443) (lf 3293443))) (node (node (lf 3422724115) (lf 1135020368882270286) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 1134993975837982750) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 846777894411108364) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 1946378259) (lf 927843783054671888) (lf 1946378259) (lf 1946378259)) (node (lf 13758980235) (lf 927851479636181036) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 1153055654555844622) (lf 15906676941) (lf 15906676941)) (lf 3162479)) (node (node (lf 57728185999399) (lf 1143997876691894296) (lf 57728185999399) (lf 57728185999399)) (node (lf 1008921229322191048) (lf 9372081006510169096264) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089207) (lf 1098979474886524984) (lf 2089207) (lf 2089207)) (lf 900827138058944536))))) (node (node (node (node (node (lf 90117) (lf 954846689523949592) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 7822257240352062128152) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728707) (lf 9298113888429124780108) (lf 1728707) (lf 1728707)) (node (lf 1693418338862825528) (lf 127555966599272) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 83572078723204) (lf 139651063988264) (lf 83572078723204) (lf 83572078723204)) (node (lf 12416508055) (lf 109955995140124) (lf 12416508055) (lf 12416508055)) (node (lf 1810643) (lf 8781397851398063046664) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 8781587021274110623786) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509587) (lf 1135023667417153620) (lf 46731190509587) (lf 46731190509587)) (node (lf 97926681115943860034904130) (lf 9371846796239801221150) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 882808890453426188) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 10671579275) (lf 109955995140112) (lf 10671579275) (lf 10671579275)) (node (lf 59928551710789) (lf 954875276826345516) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324303) (lf 828750302298963988) (lf 69826438324303) (lf 69826438324303)) (lf 3178869))) (node (node (node (lf 1335435) (lf 107214866432028) (lf 1335435) (lf 1335435)) (node (lf 1564839) (lf 9371864807339775852568) (lf 1564839) (lf 1564839)) (node (lf 680007) (lf 116009215361044) (lf 680007) (lf 680007)) (node (lf 16980598971) (lf 140753058922600) (lf 16980598971) (lf 16980598971))) (node (node (lf 11476787339) (lf 900822184887795747) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957909018) (lf 1135019264605519900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 1153029265873731592) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 8781695115361749106744) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 954846689523597328) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 138546786959400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1153049057351761932) (lf 16443580645) (lf 16443580645)) (lf 3391821)) (node (node (lf 10551960982613777399822) (lf 1144027563506122768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707854109071898132676) (lf 1135009369000771642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936169) (lf 9002947938064399990804) (lf 17248936169) (lf 17248936169)) (lf 3441021))) (node (node (node (lf 10000343173) (lf 107212987269150) (lf 10000343173) (lf 10000343173)) (node (lf 1532083) (lf 927828389891653660) (lf 1532083) (lf 1532083)) (node (lf 2023623) (lf 720652915320127496) (lf 2023623) (lf 2023623)) (node (lf 9445872513900345131196) (lf 8707691955289546227748) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13691363460) (lf 112163272884288) (lf 13691363460) (lf 13691363460)) (node (lf 35738356244511) (lf 918821190502776862) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 8781289767206029213708) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 1153035866567475262) (lf 3195173) (lf 3195173))) (node (node (lf 1253401) (lf 86864103194640) (lf 1253401) (lf 1253401)) (node (lf 57729259970569) (lf 954873077803057192) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 6567779558648170446862) (lf 16577781927) (lf 16577781927)) (lf 3539285)) (node (node (lf 123156108132504) (lf 1134990677302804504) (lf 123156108132504) (lf 123156108132504)) (node (lf 8781650092566125297806) (lf 9372080998813587701818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 103365234393126) (lf 1990771) (lf 1990771)) (lf 107212987154448))) (node (node (node (lf 11208302727) (lf 1135014319085289502) (lf 11208302727) (lf 11208302727)) (node (lf 12685090965) (lf 4295327772) (lf 12685090965) (lf 12685090965)) (node (lf 14564368585) (lf 7674512142180183867400) (lf 14564368585) (lf 14564368585)) (node (lf 17249067261) (lf 846777896155938854) (lf 17249067261) (lf 17249067261))) (node (node (lf 927828394254614662) (lf 1008916280780783688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 175926223028280) (lf 7527109338470707314718) (lf 175926223028280) (lf 175926223028280)) (node (lf 9445746397716005191888) (lf 846766899294666764) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227955)) (node (node (lf 101715094446217) (lf 139646432772112) (lf 101715094446217) (lf 101715094446217)) (node (lf 8560262142083443769540) (lf 1008908577555300396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 140750105985038) (lf 15772246187) (lf 15772246187)) (lf 3228003)) (node (node (lf 1324080283297005574) (lf 900803493189976088) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12396644407632368042000) (lf 1008922871206674496) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980549861) (lf 1044932980823097394) (lf 16980549861) (lf 16980549861)) (lf 138546786885648)))) (node (node (node (node (lf 548875) (lf 1134996726496591896) (lf 548875) (lf 548875)) (node (lf 10994736881380117200906) (lf 900803493190172696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135043605) (lf 9298113889528636407886) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693417238545760312) (lf 17181409440) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 109961364447366) (lf 13086752812) (lf 109961364447366) (lf 109961364447366)) (node (lf 1107989974287270054) (lf 123151745286172) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1728715) (lf 846777894142672904) (lf 1728715) (lf 1728715)) (node (lf 3375377) (lf 7674728338052042227762) (lf 3375377) (lf 3375377))) (node (node (lf 46731190509573) (lf 1144037459110920259) (lf 46731190509573) (lf 46731190509573)) (node (lf 117111747322053) (lf 8265096195010743402526) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 1071960074803331084) (lf 1597603) (lf 1597603)) (lf 3293509)) (node (node (lf 837756402512576650) (lf 123151745286160) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 59928820162573) (lf 1135020364117164076) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958123) (lf 936836693356052500) (lf 1958123) (lf 1958123)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 112161125400604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1958079) (lf 8265096191712208519192) (lf 1958079) (lf 1958079)) (node (lf 974919) (lf 116009886548010) (lf 974919) (lf 974919)) (node (lf 16846315707) (lf 1099009161700474990) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944059559947) (lf 954865381221548067) (lf 15944059559947) (lf 15944059559947)) (node (lf 103916399648939) (lf 1135020364117164060) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241755165) (lf 9002947931467330224136) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 140750240579646) (lf 3391773) (lf 3391773))) (node (node (lf 2080563219) (lf 86863432089616) (lf 2080563219) (lf 2080563219)) (node (lf 98531217785703672605851654) (lf 954865381221548072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 8781316789903305113614) (lf 15906676933) (lf 15906676933)) (lf 3539277)) (node (node (lf 88521357582479) (lf 1144037459110920208) (lf 88521357582479) (lf 88521357582479)) (node (lf 8707854107422429315212) (lf 9298059835337991585850) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958097) (lf 801730904363253796) (lf 1958097) (lf 1958097)) (lf 3359103))) (node (node (node (lf 11074117765) (lf 86865915412510) (lf 11074117765) (lf 11074117765)) (node (lf 12550824083) (lf 1144001175226662940) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 8559919828922833928200) (lf 1777753) (lf 1777753)) (node (lf 9445872510601273245884) (lf 882808892064038948) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 43432789811215) (lf 116559171977280) (lf 43432789811215) (lf 43432789811215)) (node (lf 1432179870104240158) (lf 1144001175226744862) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1826975) (lf 1153002877862707212) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 1153049061109858372) (lf 3326245) (lf 3326245))) (node (node (lf 31337759285257) (lf 900806791724777488) (lf 31337759285257) (lf 31337759285257)) (node (lf 99135754527523827993837576) (lf 1144026463994478632) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274537) (lf 8560027918612425900046) (lf 7047274537) (lf 7047274537)) (lf 3391835)) (node (node (lf 352291) (lf 6862900447727854010392) (lf 352291) (lf 352291)) (node (lf 44535523156041) (lf 1008916274136809536) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 801734202898137130) (lf 16443662515) (lf 16443662515)) (lf 107214866432016))) (node (node (node (lf 13745036271623) (lf 102265520603176) (lf 13745036271623) (lf 13745036271623)) (node (lf 16443187349) (lf 116553870049308) (lf 16443187349) (lf 16443187349)) (node (lf 14564270233) (lf 828750301493657608) (lf 14564270233) (lf 14564270233)) (node (lf 141304291885280) (lf 140750106181670) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 44531361882121) (lf 954875282128011340) (lf 44531361882121) (lf 44531361882121)) (node (lf 1597507) (lf 9297996769550045495326) (lf 1597507) (lf 1597507)) (node (lf 9445746397715736690848) (lf 846767998806310924) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3359035)) (node (node (lf 7969714099905612644488) (lf 112155286667280) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8560262142083443769480) (lf 112155286831148) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792429613) (lf 8781587005880947834894) (lf 68726792429613) (lf 68726792429613)) (lf 3178857)) (node (node (lf 1324114368157466630) (lf 837753097467297816) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 123709085573321) (lf 1144037459110920256) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 140749435043890) (lf 2023543) (lf 2023543)) (lf 139651063988240)))) (node (node (node (node (lf 1204357) (lf 1143997876692082712) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1008889885857677336) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 9372081019704308629600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615723) (lf 1062957274937262148) (lf 8389615723) (lf 8389615723))) (node (node (lf 2885787659) (lf 116553870237740) (lf 2885787659) (lf 2885787659)) (node (lf 1515577) (lf 927851479636181020) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 882808890184990728) (lf 1663131) (lf 1663131)) (node (lf 3490065) (lf 1062952878501363768) (lf 3490065) (lf 3490065))) (node (node (lf 10182981046450943836164) (lf 1144052856904466556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111478853765) (lf 9371954882630858309662) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 7674728317161321299980) (lf 7047258181) (lf 7047258181)) (lf 3375433)) (node (node (lf 1279072873654468620) (lf 954873077803057168) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100344827939107644646129676) (lf 1135030259721961516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718415) (lf 1098966279941685268) (lf 17114718415) (lf 17114718415)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 116561319460892) (lf 2483101701) (lf 2483101701)) (node (lf 16040419471) (lf 9371954879332323426328) (lf 16040419471) (lf 16040419471)) (node (lf 1777875) (lf 12617777235) (lf 1777875) (lf 1777875)) (node (lf 1711436586065756268) (lf 8781397866791225835556) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 42333143965709) (lf 1135009369000722467) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010609527555859234970) (lf 1144030862041055260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386013) (lf 720654015100207116) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 1062963873886077008) (lf 3522845) (lf 3522845))) (node (node (lf 10671562903) (lf 4295196688) (lf 10671562903) (lf 10671562903)) (node (lf 15503843527) (lf 109955995140136) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 828750301896310798) (lf 15369543845) (lf 15369543845)) (lf 3539279)) (node (node (lf 8191210140627843104910) (lf 83565836730392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 61028331806735) (lf 9371864826031473524794) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248919761) (lf 882795697656070180) (lf 17248919761) (lf 17248919761)) (lf 3473791))) (node (node (node (lf 13221798021) (lf 927848736225869854) (lf 13221798021) (lf 13221798021)) (node (lf 16443187379) (lf 109955994943516) (lf 16443187379) (lf 16443187379)) (node (lf 5973385241) (lf 720654014831771656) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544365527102) (lf 140750106165284) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9961593097067841052678) (lf 123158389325888) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12819325087) (lf 918821190502809630) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348696) (lf 828750301762093068) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 8781713142954398154832) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252196339615170568) (lf 1008893184392282128) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 110514274869385) (lf 1144030862041055272) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 7674593210272011567118) (lf 15638241481) (lf 15638241481)) (lf 3375457)) (node (node (lf 1400995) (lf 7600770210677578252312) (lf 1400995) (lf 1400995)) (node (lf 44535523123217) (lf 954875276826345536) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679253) (lf 936842191719497770) (lf 7852679253) (lf 7852679253)) (lf 109964249595920))) (node (node (node (lf 22541666230281) (lf 4496818216) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443023509) (lf 102258876825628) (lf 16443023509) (lf 16443023509)) (node (lf 680011) (lf 1071944681372106760) (lf 680011) (lf 680011)) (node (lf 3252619) (lf 846777896424374314) (lf 3252619) (lf 3252619))) (node (node (lf 1225023080250851336) (lf 1144026468625399884) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1614019) (lf 927828389891932190) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 7674611223571009454092) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 102258876825616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 99740291179273090748661770) (lf 138546787123244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 8781695092272004923406) (lf 15906726093) (lf 15906726093)) (lf 3178861)) (node (node (lf 22542605918217) (lf 954846689523761176) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432137) (lf 9371873840927309676616) (lf 14027432137) (lf 14027432137)) (node (lf 17114783987) (lf 936849888300892216) (lf 17114783987) (lf 17114783987)) (lf 837759151089598488)))) (node (node (node (node (lf 1204359) (lf 13086556188) (lf 1204359) (lf 1204359)) (node (lf 1400999) (lf 9298059816646293913624) (lf 1400999) (lf 1400999)) (node (lf 9003002017000365523092) (lf 103363488931852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833403) (lf 1071971071261786192) (lf 8523833403) (lf 8523833403))) (node (node (lf 10403029131) (lf 139648916504620) (lf 10403029131) (lf 10403029131)) (node (lf 3825541145) (lf 1144024264971190300) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 1071960074534895624) (lf 6510321749) (lf 6510321749)) (node (lf 3293461) (lf 8560172056890246201400) (lf 3293461) (lf 3293461))) (node (node (lf 117108257235077) (lf 837753097467133968) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412670172896167502018) (lf 109955994976296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 8781587004781436207116) (lf 7315693605) (lf 7315693605)) (lf 3490121)) (node (node (lf 17044242358287) (lf 1135019264605519888) (lf 17044242358287) (lf 17044242358287)) (node (lf 130306155323533) (lf 918836583665762362) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 1044938477575929876) (lf 17114718439) (lf 17114718439)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 138551552344092) (lf 2483200005) (lf 2483200005)) (node (lf 1378133375235407890) (lf 837756396002066460) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1777815) (lf 17181179987) (lf 1777815) (lf 1777815)) (node (lf 141304224768189) (lf 8781415881189735350308) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 9463480452) (lf 1144021520219095098) (lf 9463480452) (lf 9463480452)) (node (lf 9224227823600260169882) (lf 86864371712030) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471756) (lf 846754804666581004) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3473695) (lf 140753327587436) (lf 3473695) (lf 3473695))) (node (node (lf 1237139) (lf 116553869918224) (lf 1237139) (lf 1237139)) (node (lf 57729259987013) (lf 123151745286184) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1098966279539032078) (lf 7449927719) (lf 7449927719)) (lf 3391829)) (node (node (lf 10805821592) (lf 918817891967795224) (lf 10805821592) (lf 10805821592)) (node (lf 100949364644900102929465358) (lf 9298113878533520130106) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2105577) (lf 1098968479770247204) (lf 2105577) (lf 2105577)) (lf 139651063988259))) (node (node (node (lf 1543626759) (lf 954870333990141982) (lf 1543626759) (lf 1543626759)) (node (lf 12013838485) (lf 123151745089564) (lf 12013838485) (lf 12013838485)) (node (lf 729161) (lf 8559928836122088685576) (lf 729161) (lf 729161)) (node (lf 9445881521099733975230) (lf 9002947946860493013028) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671480967) (lf 139651063988288) (lf 10671480967) (lf 10671480967)) (node (lf 2089151) (lf 1134993975837818910) (lf 2089151) (lf 2089151)) (node (lf 141302345474209) (lf 1044923083876270092) (lf 141302345474209) (lf 141302345474209)) (lf 3260715)) (node (node (lf 88520954929289) (lf 102258474024976) (lf 88520954929289) (lf 88520954929289)) (node (lf 128107668906181) (lf 102258876825644) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 8781415869095107444750) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 9371657641756916432920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750395921) (lf 954876376337989696) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724936101522781798484) (lf 140748898172970) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 116559171977232))) (node (node (node (lf 79790579942186610048679940) (lf 113262784528424) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1098979476094877844) (lf 954865381221548060) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 614427) (lf 7674584199774221926408) (lf 614427) (lf 614427)) (node (lf 3318163) (lf 936852087995236394) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 1144027568137027662) (lf 10403094675) (lf 10403094675)) (node (lf 46734412161093) (lf 1144001175226941470) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 7010591487311040937996) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 1946378251) (lf 954865381221548048) (lf 1946378251) (lf 1946378251)) (node (lf 13893197963) (lf 954873077803057196) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 738678309751390228) (lf 16980484301) (lf 16980484301)) (lf 3285391)) (node (node (lf 57727112241161) (lf 837753097870065688) (lf 57727112241161) (lf 57727112241161)) (node (lf 696403) (lf 7822347340931912024140) (lf 696403) (lf 696403)) (node (lf 2023655) (lf 140749837697080) (lf 2023655) (lf 2023655)) (lf 918817891967852568))))) (node (node (node (node (node (lf 155653) (lf 954870333587488792) (lf 155653) (lf 155653)) (node (lf 10994736881380184383522) (lf 8264979098121896673304) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1990867) (lf 9371900864724097204300) (lf 1990867) (lf 1990867)) (node (lf 1693418338862694456) (lf 129754989854828) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 900803497552822404) (lf 4295327779) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16577405095) (lf 112155286831132) (lf 16577405095) (lf 16577405095)) (node (lf 1810635) (lf 846770197561163784) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 8781695107665167712298) (lf 3244301) (lf 3244301))) (node (node (lf 15944596496389) (lf 1144030864524427348) (lf 15944596496389) (lf 15944596496389)) (node (lf 97926681079912863791333380) (lf 7822338308443889827870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 936852085981970444) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 12550660251) (lf 112155286831120) (lf 12550660251) (lf 12550660251)) (node (lf 59928551710733) (lf 1135019264605519916) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291535) (lf 103364831641620) (lf 69826438291535) (lf 69826438291535)) (lf 3277173))) (node (node (node (lf 1597579) (lf 10939269148) (lf 1597579) (lf 1597579)) (node (lf 1368207) (lf 7822347312344609701912) (lf 1368207) (lf 1368207)) (node (lf 974931) (lf 122606285127700) (lf 974931) (lf 974931)) (node (lf 17114816755) (lf 1071986464424575084) (lf 17114816755) (lf 17114816755))) (node (node (lf 11476885643) (lf 900827140340645946) (lf 11476885643) (lf 11476885643)) (node (lf 11585104751532957843482) (lf 1144026463994478620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369941) (lf 8560226073697495678984) (lf 8389369941) (lf 8389369941)) (node (lf 3473689) (lf 1153051259327840312) (lf 3473689) (lf 3473689))) (node (node (lf 1677910035) (lf 1008889885857349648) (lf 1677910035) (lf 1677910035)) (node (lf 1630279) (lf 139646432804904) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1153051256375050252) (lf 15638241477) (lf 15638241477)) (lf 3440973)) (node (node (lf 10551960982613777367054) (lf 1008922871206674448) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8117504253868195217548) (lf 1144016568389730362) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958121) (lf 1153055654958497812) (lf 1958121) (lf 1958121)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 878304192522305566) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 954849988058529820) (lf 1466515) (lf 1466515)) (node (lf 1630359) (lf 6051162634893771505672) (lf 1630359) (lf 1630359)) (node (lf 9445872513900345000124) (lf 8781478931584518651940) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1171471) (lf 113260637044800) (lf 1171471) (lf 1171471)) (node (lf 69823350956091) (lf 954849988058611742) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 1152999579327774732) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 8781587035567761784900) (lf 3227941) (lf 3227941))) (node (node (lf 13745439023113) (lf 86864371630096) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729796874249) (lf 1144024264971190312) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 6789140487533087719438) (lf 15503777959) (lf 15503777959)) (lf 3359063)) (node (node (lf 15033704600) (lf 1143997876691763224) (lf 15033704600) (lf 15033704600)) (node (lf 8781650092566125265038) (lf 918844280247222336) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 1062940782262845478) (lf 7852679219) (lf 7852679219)) (lf 13086556176))) (node (node (node (lf 13355786375) (lf 1144021518340046878) (lf 13355786375) (lf 13355786375)) (node (lf 16443220153) (lf 109955994976284) (lf 16443220153) (lf 16443220153)) (node (lf 14564368537) (lf 738678308946083848) (lf 14564368537) (lf 14564368537)) (node (lf 141304359002337) (lf 882808892198256678) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 9346855575561) (lf 1135017070347386952) (lf 9346855575561) (lf 9346855575561)) (node (lf 21475369022) (lf 7600896314765679738910) (lf 21475369022) (lf 21475369022)) (node (lf 8302034753247350751392) (lf 7674584201973245181964) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277107)) (node (node (lf 101715631349897) (lf 102258474057744) (lf 101715631349897) (lf 101715631349897)) (node (lf 7969930299079227113608) (lf 1135009369000722476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 8781532962685419290638) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260771)) (node (node (lf 1324114368224616482) (lf 954846689523728408) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912858317001) (lf 1135023662652096576) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980549845) (lf 1062947379332612146) (lf 16980549845) (lf 16980549845)) (lf 138546787147792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134990677303123992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 918817891968090136) (lf 12550758539) (lf 12550758539)) (node (lf 102762974726248130400632900) (lf 9371900865823608832078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 1098982773421408318) (lf 2056315) (lf 2056315))) (node (node (lf 109961364447364) (lf 109962102112300) (lf 109961364447364) (lf 109961364447364)) (node (lf 1107989974287270038) (lf 138546787123228) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2056403) (lf 7010591485112017682440) (lf 2056403) (lf 2056403)) (node (lf 3408145) (lf 8560226096787239862322) (lf 3408145) (lf 3408145))) (node (node (lf 10182728842672787832836) (lf 1144037463741677664) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 125907840344261) (lf 9298113863140357341214) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1098981672567603212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 1279038238836817932) (lf 138546787123216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 59928551661581) (lf 1144027563506122796) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1044923084413141012) (lf 17114718439) (lf 17114718439)) (lf 3375481))) (node (node (node (lf 1089541) (lf 112163272884252) (lf 1089541) (lf 1089541)) (node (lf 1958031) (lf 9298113859841822457880) (lf 1958031) (lf 1958031)) (node (lf 581655) (lf 122606956314666) (lf 581655) (lf 581655)) (node (lf 16846250171) (lf 140753864228980) (lf 16846250171) (lf 16846250171))) (node (node (lf 24740957888523) (lf 954865381221621818) (lf 24740957888523) (lf 24740957888523)) (node (lf 138001394393267) (lf 1144027563506122780) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 1153035862943596552) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 936856487249707076) (lf 3440925) (lf 3440925))) (node (node (lf 2080563207) (lf 2684583952) (lf 2080563207) (lf 2080563207)) (node (lf 13893181639) (lf 1008908577555300392) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 738678309348737038) (lf 15906676901) (lf 15906676901)) (lf 3359055)) (node (node (lf 105014166282383) (lf 1144052852273938448) (lf 105014166282383) (lf 105014166282383)) (node (lf 8707854109071898083468) (lf 9371846811632964010042) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919785) (lf 828752502127525924) (lf 17248919785) (lf 17248919785)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 107212987432990) (lf 13221601413) (lf 13221601413)) (node (lf 16308986035) (lf 2953117724) (lf 16308986035) (lf 16308986035)) (node (lf 6510288981) (lf 8707493781512778776584) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 936852087592583204) (lf 2089087) (lf 2089087))) (node (node (lf 43432789794827) (lf 116553870237760) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564859) (lf 837756396002181150) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 738678309214519308) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1153055658179723332) (lf 3162407) (lf 3162407))) (node (node (lf 10330428896601853558792) (lf 918821190502694928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 99135754527527676485877768) (lf 1135020364117164072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047028777) (lf 8707601871202370748430) (lf 7047028777) (lf 7047028777)) (lf 3490139)) (node (node (lf 417827) (lf 711652308303462424) (lf 417827) (lf 417827)) (node (lf 53331750412365) (lf 1135017065582231616) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 828755800662409258) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939269136))) (node (node (node (lf 22541129293831) (lf 107214866432040) (lf 22541129293831) (lf 22541129293831)) (node (lf 12684927125) (lf 123151745122332) (lf 12684927125) (lf 12684927125)) (node (lf 761931) (lf 103364831543304) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 8560226090190170095654) (lf 3162371) (lf 3162371))) (node (node (lf 1224988445433233416) (lf 954875284275494988) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 565315) (lf 9371783745845017919518) (lf 565315) (lf 565315)) (node (lf 876645) (lf 7674593209172499939340) (lf 876645) (lf 876645)) (lf 3391803)) (node (node (lf 7969822190145161576596) (lf 116553870049296) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8560262142083443753096) (lf 113254932676652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 9002947934765865107470) (lf 68726792233005) (lf 68726792233005)) (lf 3211625)) (node (node (lf 1368199) (lf 83567179038744) (lf 1368199) (lf 1368199)) (node (lf 14027448521) (lf 1144052852273938496) (lf 14027448521) (lf 14027448521)) (node (lf 974963) (lf 103366442352696) (lf 974963) (lf 974963)) (lf 89620398440472)))) (node (node (node (node (lf 1335429) (lf 1144021517937393688) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 1134990677303099416) (lf 59926403964965) (lf 59926403964965)) (node (lf 8117540287063797563540) (lf 630578720192692232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389615675) (lf 1098986071956291652) (lf 8389615675) (lf 8389615675))) (node (node (lf 2885804043) (lf 116561319460908) (lf 2885804043) (lf 2885804043)) (node (lf 35737953443865) (lf 954873077803057180) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056347) (lf 936852085713534984) (lf 2056347) (lf 2056347)) (node (lf 3522833) (lf 140750106329144) (lf 3522833) (lf 3522833))) (node (node (lf 10268876947) (lf 83564762955792) (lf 10268876947) (lf 10268876947)) (node (lf 125908377247941) (lf 9372080983420424912926) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1153029266142167052) (lf 7047258149) (lf 7047258149)) (lf 3408201)) (node (node (lf 10478164980977407000588) (lf 1135017065582231568) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114897932) (lf 1144037459110920236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2089199) (lf 140748226986004) (lf 2089199) (lf 2089199)) (lf 3473785))) (node (node (node (lf 4630585349) (lf 123156241842204) (lf 4630585349) (lf 4630585349)) (node (lf 16040386703) (lf 9372080980121890029592) (lf 16040386703) (lf 16040386703)) (node (lf 1827033) (lf 12617777247) (lf 1827033) (lf 1827033)) (node (lf 1711436586065756252) (lf 6789167521225479897124) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 42334217707533) (lf 1135014320964337722) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227824150620029098) (lf 1135030259721961500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832804045) (lf 6051171644292049518604) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 140751448539216) (lf 3359007) (lf 3359007))) (node (node (lf 10268893319) (lf 109955994845200) (lf 10268893319) (lf 10268893319)) (node (lf 13893165191) (lf 112155286831144) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 103364831592462) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178833)) (node (node (lf 8191210140627843072142) (lf 837753097467166744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 61028197556239) (lf 7822347331036307374138) (lf 61028197556239) (lf 61028197556239)) (node (lf 2105581) (lf 936838893184614436) (lf 2105581) (lf 2105581)) (lf 3506559))) (node (node (node (lf 1105927) (lf 954849988058570782) (lf 1105927) (lf 1105927)) (node (lf 12685041829) (lf 112155286634524) (lf 12685041829) (lf 12685041829)) (node (lf 6510288969) (lf 6789041405042750504968) (lf 6510288969) (lf 6510288969)) (node (lf 14093884494345342271550) (lf 8560226089090658467876) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671480971) (lf 138549404860480) (lf 10671480971) (lf 10671480971)) (node (lf 17114325179) (lf 927828389891768350) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348688) (lf 103364831576076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 9003083079038570184784) (lf 3326247) (lf 3326247))) (node (node (lf 10330573028832560988168) (lf 1134993975837704208) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128106595147913) (lf 1135030259721961512) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 8560036925811680657422) (lf 128108541542600) (lf 128108541542600)) (lf 3408225)) (node (node (lf 1466531) (lf 7822131139562495524888) (lf 1466531) (lf 1466531)) (node (lf 53331750412305) (lf 1008918473160097856) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566565) (lf 1044928582776586282) (lf 8389566565) (lf 8389566565)) (lf 112163272884240))) (node (node (node (lf 40133852274697) (lf 13086752808) (lf 40133852274697) (lf 40133852274697)) (node (lf 846777896962130068) (lf 900822184887795740) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1007699) (lf 1098966279136378888) (lf 1007699) (lf 1007699)) (node (lf 3260675) (lf 8707691958588081111082) (lf 3260675) (lf 3260675))) (node (node (lf 1225023080250834952) (lf 954876383787122766) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1630403) (lf 954849988058808350) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8781415867995595816972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 1269787) (lf 900822184887795728) (lf 1269787) (lf 1269787)) (node (lf 13893214411) (lf 139646432968748) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639757) (lf 8781713106670514438158) (lf 139104127639757) (lf 139104127639757)) (lf 3195245)) (node (node (lf 57727112241189) (lf 1008889885857513496) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206733) (lf 9371900862525073948744) (lf 15101206733) (lf 15101206733)) (node (lf 2023667) (lf 1044936279357980728) (lf 2023667) (lf 2023667)) (lf 878304192119652376)))) (node (node (node (node (lf 1335431) (lf 10939105308) (lf 1335431) (lf 1335431)) (node (lf 1564843) (lf 9371846792941266337816) (lf 1564843) (lf 1564843)) (node (lf 729159) (lf 882782498349154316) (lf 729159) (lf 729159)) (node (lf 17114833147) (lf 140751448309840) (lf 17114833147) (lf 17114833147))) (node (node (lf 11476770955) (lf 139651063988268) (lf 11476770955) (lf 11476770955)) (node (lf 1515673) (lf 927853678659469340) (lf 1515673) (lf 1515673)) (node (lf 6510321741) (lf 1098981672299167752) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 8560226100085774745656) (lf 3211543) (lf 3211543))) (node (node (lf 14295441557) (lf 83567178874896) (lf 14295441557) (lf 14295441557)) (node (lf 7822338331541218279556) (lf 112155286667304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 9002947933666353479692) (lf 7852564549) (lf 7852564549)) (lf 3539273)) (node (node (lf 34636696870935) (lf 1144026463994478608) (lf 34636696870935) (lf 34636696870935)) (node (lf 121509793800333) (lf 927843783054721082) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 7674728321559367811092) (lf 17114718415) (lf 17114718415)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 139646432731164) (lf 4630683653) (lf 4630683653)) (node (lf 1378164162030886946) (lf 86865713807388) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 1728711) (lf 17181696188) (lf 1728711) (lf 1728711)) (node (lf 141304224719037) (lf 7674647265562168016932) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 112159649513604) (lf 109962102112320) (lf 112159649513604) (lf 112159649513604)) (node (lf 16980091067) (lf 837756396002148382) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 7674485122781442850828) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 140753461805166) (lf 3490079) (lf 3490079))) (node (node (lf 10671546503) (lf 123151744991248) (lf 10671546503) (lf 10671546503)) (node (lf 57729259986953) (lf 138546787123240) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 140748226936846) (lf 16577798375) (lf 16577798375)) (lf 3424597)) (node (node (lf 123156108132504) (lf 927825091356753944) (lf 123156108132504) (lf 123156108132504)) (node (lf 100949364644900102929432590) (lf 9371900854828492554298) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1908945) (lf 140748495519780) (lf 1908945) (lf 1908945)) (lf 107212584452112))) (node (node (node (lf 2617368583) (lf 1008893184392585246) (lf 2617368583) (lf 2617368583)) (node (lf 16443138213) (lf 138546786926620) (lf 16443138213) (lf 16443138213)) (node (lf 5973286937) (lf 8781289765007005958152) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 8707908128071660404772) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 113810124955783) (lf 918844288233209928) (lf 113810124955783) (lf 113810124955783)) (node (lf 17114325151) (lf 1144001175226777630) (lf 17114325151) (lf 17114325151)) (node (lf 123709622460577) (lf 1098966279404814348) (lf 123709622460577) (lf 123709622460577)) (lf 3326251)) (node (node (lf 101715094462601) (lf 4295294992) (lf 101715094462601) (lf 101715094462601)) (node (lf 128106595131529) (lf 900822184887795756) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 7010591488410552565774) (lf 7449960491) (lf 7449960491)) (lf 3539297)) (node (node (lf 10773348921001831055364) (lf 83565836828696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750363153) (lf 1008919572671742016) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549875) (lf 828760198708920370) (lf 16980549875) (lf 16980549875)) (lf 116553870237712))) (node (node (node (lf 79791760533807327459983364) (lf 116561319460904) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1098981675520786580) (lf 1008908577555300380) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1007643) (lf 8781388844198808289288) (lf 1007643) (lf 1007643)) (node (lf 3326211) (lf 1062952877561839658) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 1008922871206674467) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55530505183301) (lf 7527172388865490616350) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876131) (lf 8707691942095406694412) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 3959660571) (lf 1008908577555300368) (lf 3959660571) (lf 3959660571)) (node (lf 8634004080183119200394) (lf 1008916274136809516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 747685509006147604) (lf 139104127590605) (lf 139104127590605)) (lf 3342703)) (node (node (lf 31338833158153) (lf 7379535382582227583000) (lf 31338833158153) (lf 31338833158153)) (node (lf 942163) (lf 9298086866831360507980) (lf 942163) (lf 942163)) (node (lf 7986815033) (lf 104466222415934) (lf 7986815033) (lf 7986815033)) (lf 918841536568459288))))) (node (node (node (node (node (lf 548869) (lf 1008913529116033048) (lf 548869) (lf 548869)) (node (lf 10994736873683535806474) (lf 9297996766251510611992) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728659) (lf 9371954907919625748556) (lf 1728659) (lf 1728659)) (node (lf 13872483031964266987576) (lf 130854501482606) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 109960357789828) (lf 10939269164) (lf 109960357789828) (lf 109960357789828)) (node (lf 16577454247) (lf 113254932676636) (lf 16577454247) (lf 16577454247)) (node (lf 2056413) (lf 7674611221371986198536) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 8781713122063677227050) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 1144030866671910996) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681115941660810297348) (lf 9371864810638310735902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1044938477039058956) (lf 1990851) (lf 1990851)) (lf 3227973)) (node (node (lf 12550627475) (lf 113254932676624) (lf 12550627475) (lf 12550627475)) (node (lf 59928820162629) (lf 1144026463994478636) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627318350) (lf 855771900063236116) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3309941))) (node (node (node (lf 1335443) (lf 13086752796) (lf 1335443) (lf 1335443)) (node (lf 1958055) (lf 9298086838244058185752) (lf 1958055) (lf 1958055)) (node (lf 679959) (lf 116009483894820) (lf 679959) (lf 679959)) (node (lf 17114816747) (lf 1099008062188847212) (lf 17114816747) (lf 17114816747))) (node (node (lf 13624500363) (lf 918841538850160698) (lf 13624500363) (lf 13624500363)) (node (lf 11585104749883086422042) (lf 954876376337989660) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820701) (lf 8707800026287440527368) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 936853188714823742) (lf 3490073) (lf 3490073))) (node (node (lf 2080579607) (lf 1134990677302771728) (lf 2080579607) (lf 2080579607)) (node (lf 5302198343) (lf 102258876825640) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1153055654421626892) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 88521357615247) (lf 1135023662652096528) (lf 88521357615247) (lf 88521357615247)) (node (lf 8707800064226900869260) (lf 7822320309438543102010) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936145) (lf 747687708834709540) (lf 17248936145) (lf 17248936145)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 86865713848350) (lf 13221568645) (lf 13221568645)) (node (lf 1990835) (lf 1008893184392282140) (lf 1990835) (lf 1990835)) (node (lf 2023575) (lf 6272523563778688778248) (lf 2023575) (lf 2023575)) (node (lf 9445872513899808129212) (lf 1153022670682914852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 43431850270731) (lf 113262784528448) (lf 43431850270731) (lf 43431850270731)) (node (lf 69823350956063) (lf 1008893184392364062) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 720657313635139596) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 9002947964452679057476) (lf 3260709) (lf 3260709))) (node (node (lf 31337759301653) (lf 837756396002066448) (lf 31337759301653) (lf 31337759301653)) (node (lf 99135754527527676485877828) (lf 954875276826345512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 846766899428884494) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424599)) (node (node (lf 303139) (lf 711652306692849688) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 927851479636181056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 1098969579281874982) (lf 7986896947) (lf 7986896947)) (lf 13086588944))) (node (node (node (lf 7305658333200028598407) (lf 10939105320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416491669) (lf 112155286667292) (lf 12416491669) (lf 12416491669)) (node (lf 15101272265) (lf 747685508200841224) (lf 15101272265) (lf 15101272265)) (node (lf 17249067233) (lf 1044938478783889446) (lf 17249067233) (lf 17249067233))) (node (node (lf 44531361898509) (lf 1144024269602144328) (lf 44531361898509) (lf 44531361898509)) (node (lf 175926223028280) (lf 7822257243650597011486) (lf 175926223028280) (lf 175926223028280)) (node (lf 9445746397716005191840) (lf 8560027917512914272268) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309875)) (node (node (lf 119309428007049) (lf 4295327760) (lf 119309428007049) (lf 119309428007049)) (node (lf 8560226109437932765320) (lf 1144016568389681196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 8560226076996030562318) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 10847144904496058220550) (lf 1134990677302902808) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 123709085573325) (lf 1144030862041055296) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443547861) (lf 1071954578587369522) (lf 16443547861) (lf 16443547861)) (lf 138551552344080)))) (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 15772115115) (lf 927825091357048856) (lf 15772115115) (lf 15772115115)) (node (lf 102762089264516544363790356) (lf 9371954912317672259668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523849851) (lf 140750240350270) (lf 8523849851) (lf 8523849851))) (node (node (lf 1138699) (lf 109964249595948) (lf 1138699) (lf 1138699)) (node (lf 1107989974287171734) (lf 139646432968732) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1728667) (lf 7674674271766769500168) (lf 1728667) (lf 1728667)) (node (lf 3440913) (lf 882808893406216248) (lf 3440913) (lf 3440913))) (node (node (lf 10182981046451145187346) (lf 1144052852273938467) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 112713432342661) (lf 9371900839435329765406) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 140750105968652) (lf 7315726437) (lf 7315726437)) (lf 3260743)) (node (node (lf 10478164980977407000588) (lf 139646432968720) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344237589254090412032012) (lf 1135023662652096556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911055) (lf 1062937482922655764) (lf 16040911055) (lf 16040911055)) (lf 3408249))) (node (node (node (lf 872488965) (lf 113262784528412) (lf 872488965) (lf 872488965)) (node (lf 11476983951) (lf 9371900836136794882072) (lf 11476983951) (lf 11476983951)) (node (lf 974871) (lf 116010826072120) (lf 974871) (lf 974871)) (node (lf 2072701) (lf 846768000416923684) (lf 2072701) (lf 2072701))) (node (node (lf 15944059559941) (lf 954870335869190202) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916399583387) (lf 1008922871206674460) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305045) (lf 8781695088973470040072) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 1044942878306795588) (lf 3473693) (lf 3473693))) (node (node (lf 10256524826167014998022) (lf 2953019408) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15503794375) (lf 1135009369000722472) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 765699907113009166) (lf 16443547845) (lf 16443547845)) (lf 3440975)) (node (node (lf 8191075032088930599054) (lf 711652306021744664) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 61028331806795) (lf 7822338323837052616762) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906709713) (lf 103365100175396) (lf 15906709713) (lf 15906709713)) (lf 3408255))) (node (node (node (lf 11074183301) (lf 900827138461597726) (lf 11074183301) (lf 11074183301)) (node (lf 12685090995) (lf 102258474024988) (lf 12685090995) (lf 12685090995)) (node (lf 5973385289) (lf 8781280757807751200776) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902529118) (lf 1044938478649671716) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 43432789794823) (lf 116561319460928) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819325087) (lf 86865713922078) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 765699906978791436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 8707908152260916215888) (lf 3211559) (lf 3211559))) (node (node (lf 10330573011789929414664) (lf 927828389891653648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135754527527676485861384) (lf 1008922871206674472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282128667113555558440) (lf 8781388847497343172622) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539291)) (node (node (lf 1351843) (lf 7379409281792660979736) (lf 1351843) (lf 1351843)) (node (lf 44535523155985) (lf 1144024264971190336) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 103365502828586) (lf 2007157) (lf 2007157)) (lf 4496818192))) (node (node (node (lf 22541666164743) (lf 4295295011) (lf 22541666164743) (lf 22541666164743)) (node (lf 16443220133) (lf 138546786959388) (lf 16443220133) (lf 16443220133)) (node (lf 1007709) (lf 1044923083607834632) (lf 1007709) (lf 1007709)) (node (lf 3187075) (lf 8781695105466144456742) (lf 3187075) (lf 3187075))) (node (node (lf 10035389073414974177288) (lf 1008918479804039244) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 581699) (lf 900806791725056030) (lf 581699) (lf 581699)) (node (lf 942181) (lf 6789167508031340363788) (lf 942181) (lf 942181)) (lf 3506491)) (node (node (lf 7969822186296669536392) (lf 138546786959376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1663051) (lf 116553870213164) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 1153035863346249742) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309929)) (node (node (lf 1892519) (lf 900803493190008856) (lf 1892519) (lf 1892519)) (node (lf 15101206735) (lf 7822338331533634011208) (lf 15101206735) (lf 15101206735)) (node (lf 1040503) (lf 855785095008075832) (lf 1040503) (lf 1040503)) (lf 107212584484888)))) (node (node (node (node (lf 1597573) (lf 107212987154460) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 1143997876692058136) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834406036) (lf 103363220594696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833459) (lf 140750643003460) (lf 8523833459) (lf 8523833459))) (node (node (lf 5033287691) (lf 123158389325868) (lf 5033287691) (lf 5033287691)) (node (lf 4362543145) (lf 1008916274136809500) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 1044938476770623496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 7674701319752812838968) (lf 3178773) (lf 3178773))) (node (node (lf 14295408787) (lf 711652306021711888) (lf 14295408787) (lf 14295408787)) (node (lf 117111747289221) (lf 102258474057768) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 8560226075896518934540) (lf 7852630117) (lf 7852630117)) (lf 3424585)) (node (node (lf 1279072873654419468) (lf 1144024264971190288) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 130305886871693) (lf 1144052852273938476) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958095) (lf 7674584206371291693076) (lf 1958095) (lf 1958095)) (lf 3506553))) (node (node (node (lf 1409392645) (lf 123158389325852) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176328683662) (lf 86864103194652) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1777863) (lf 104464342736958) (lf 1777863) (lf 1777863)) (node (lf 1711436586065690716) (lf 846770199440212004) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 42334217805837) (lf 1144016568389681187) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227824150620029082) (lf 1144037459110920220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 6124958620587021942796) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 1099005865044639848) (lf 3408159) (lf 3408159))) (node (node (lf 1253527) (lf 112155286536208) (lf 1253527) (lf 1253527)) (node (lf 8486430125394151096454) (lf 113254932676648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 855771899660582926) (lf 7449944167) (lf 7449944167)) (lf 3244369)) (node (node (lf 8191210140077751713934) (lf 83567178907672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100949364644900102929465414) (lf 9371873833230728282170) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941713) (lf 1044925284241702948) (lf 1941713) (lf 1941713)) (lf 3539327))) (node (node (node (lf 1006706695) (lf 954852741804097566) (lf 1006706695) (lf 1006706695)) (node (lf 12685041813) (lf 113254932480028) (lf 12685041813) (lf 12685041813)) (node (lf 794713) (lf 846754804398145544) (lf 794713) (lf 794713)) (node (lf 115457101795695841518534718) (lf 8707800041680603316260) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 113810124955787) (lf 138551552344128) (lf 113810124955787) (lf 113810124955787)) (node (lf 140200551866527) (lf 954849988058644510) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315920) (lf 882793497290637324) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162411) (lf 8781713156148537688168) (lf 3162411) (lf 3162411))) (node (node (lf 10330573028832560971784) (lf 1144001175226662928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 128107132035269) (lf 1144037459110920232) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 7674611224670521081870) (lf 7449976939) (lf 7449976939)) (lf 3440993)) (node (node (lf 1351717) (lf 8264852997332330070040) (lf 1351717) (lf 1351717)) (node (lf 53331750395977) (lf 1135019264605519936) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566549) (lf 1071950180540858410) (lf 8389566549) (lf 8389566549)) (lf 113262784528400))) (node (node (node (lf 40134926016521) (lf 109964249595944) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675520901284) (lf 918836583665713180) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 679963) (lf 140748226887688) (lf 679963) (lf 679963)) (node (lf 3285391) (lf 1153022671085568042) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 1008893184392560670) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1153019370537369612) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 2080612379) (lf 918836583665713168) (lf 2080612379) (lf 2080612379)) (node (lf 15772262603) (lf 918844280247222316) (lf 15772262603) (lf 15772262603)) (node (lf 16980484325) (lf 9003083042754686468110) (lf 16980484325) (lf 16980484325)) (lf 3342701)) (node (node (lf 31338833174537) (lf 1134990677302935576) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206729) (lf 9371954905720602493000) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 1062950677867495480) (lf 17114783975) (lf 17114783975)) (lf 107212584779800)))) (node (node (node (node (lf 1597575) (lf 13086588956) (lf 1597575) (lf 1597575)) (node (lf 1400975) (lf 7822338305145354944536) (lf 1400975) (lf 1400975)) (node (lf 974937) (lf 140746884276236) (lf 974937) (lf 974937)) (node (lf 16980599027) (lf 1062977066146562152) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624254603) (lf 102265520652346) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 954875276826345500) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 140750105935880) (lf 8389402717) (lf 8389402717)) (node (lf 3375385) (lf 8781587028970692018232) (lf 3375385) (lf 3375385))) (node (node (lf 14295408773) (lf 900803493189845008) (lf 14295408773) (lf 14295408773)) (node (lf 8412634141899923931268) (lf 116553870049320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1153035863212032012) (lf 7852564517) (lf 7852564517)) (lf 3293515)) (node (node (lf 10551960965571011592206) (lf 954876376337989648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 130305886822541) (lf 954865381221597242) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936173) (lf 1153029266679037972) (lf 17248936173) (lf 17248936173)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 139651063988252) (lf 4630814725) (lf 4630814725)) (node (lf 1378164161560985618) (lf 900806791724777500) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2023635) (lf 140751649882174) (lf 2023635) (lf 2023635)) (node (lf 139104664527037) (lf 846777896021721124) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 112159649513604) (lf 109964249595968) (lf 112159649513604) (lf 112159649513604)) (node (lf 16912982202) (lf 86865713889310) (lf 16912982202) (lf 16912982202)) (node (lf 778319) (lf 8559928838321111941132) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 140753864458356) (lf 3522847) (lf 3522847))) (node (node (lf 1302679) (lf 138546786828304) (lf 1302679) (lf 1302679)) (node (lf 57729796874309) (lf 139646432968744) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 6125057700878335901710) (lf 15638257863) (lf 15638257863)) (lf 3473749)) (node (node (lf 123156108132504) (lf 954846689523630104) (lf 123156108132504) (lf 123156108132504)) (node (lf 8781650092566125297862) (lf 9298167921729048674362) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105553) (lf 765703206855852070) (lf 2105553) (lf 2105553)) (lf 10938974224))) (node (node (node (lf 9597689991) (lf 1008913529518686238) (lf 9597689991) (lf 9597689991)) (node (lf 16443138197) (lf 139646432772124) (lf 16443138197) (lf 16443138197)) (node (lf 729113) (lf 720657313366704136) (lf 729113) (lf 729113)) (node (lf 9445881518900173848766) (lf 8781695104366632828964) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 13892706439) (lf 927851487487967304) (lf 13892706439) (lf 13892706439)) (node (lf 17114325151) (lf 837756396404949022) (lf 17114325151) (lf 17114325151)) (node (lf 141302345441441) (lf 140748226920460) (lf 141302345441441) (lf 141302345441441)) (lf 3162419)) (node (node (lf 88520954912905) (lf 116553870016528) (lf 88520954912905) (lf 88520954912905)) (node (lf 128107132035209) (lf 918836583665713196) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 8560117990604973473806) (lf 15906726059) (lf 15906726059)) (lf 3162467)) (node (node (lf 10773348923200854310916) (lf 837753097467265048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12396576851988690042896) (lf 1135020364117164096) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662549) (lf 103366039699506) (lf 16443662549) (lf 16443662549)) (lf 116561319460880))) (node (node (node (lf 110511187370119) (lf 123158389325864) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416606375) (lf 1135009369000722460) (lf 12416606375) (lf 12416606375)) (node (lf 104576584825608356753915930) (lf 846767998537875464) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3350935) (lf 140750106214442) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1008922871206674499) (lf 1220629) (lf 1220629)) (node (lf 42336097181701) (lf 7600959365160463040542) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 1153022669072302092) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 3959676955) (lf 1135009369000722448) (lf 3959676955) (lf 3959676955)) (node (lf 1679437) (lf 1135017065582231596) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 765699907515662356) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3482023)) (node (node (lf 57728185999397) (lf 7527109335172172431384) (lf 57728185999397) (lf 57728185999397)) (node (lf 679955) (lf 9371873843126332932172) (lf 679955) (lf 679955)) (node (lf 7852597305) (lf 107764757299268) (lf 7852597305) (lf 7852597305)) (lf 927848735823216664))))))
set_option maxRecDepth 524288 in
private def p31068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185431a458d84860ada2c4c5890b1a14327ccc4c11f313e763d687529e5b13047964f9b827e06c27ccc4d30ea61eb4796c6b50f563cb27cbc4ad1e753d2622983fb1e913e5617187590eb61bf27afcf5f0e753e4e3a98f918f5a1eaa7c7c24305193e36072818e9f17188c7c4c4b90af6191a7c1c2cf09963e0a7c3c21f05653e16107850c9f0704fc7714f3b858e3cea7c0c1ef05213dbe7b786b09eff11642694f7d8ca21eac7bdc7ad1ef31bd41714f77865a0daa7bac7a10f3d3dce26182c302fe06827b8c7411edf1d6c3d386349edb02cc03a8c429ecf1cec7b1c7a10e291cf63c9873c9ec3130430786c50ca21e7c7afc7a10f5d3d2620881511e8b1cec3d086a09e77130430786c50f3e1e8435b87af1e5b068421786509e071d4c2694cab8822329e39e87930d5a0642644c63509a6321e781879e990304dc0b64c7b88fa18d2631c5cf0c691af63ad86bc98b30b040d047898f421aaa16ac2d50d991d863ac875b0f2d1b8617186d38d6a1b463d686f48d9b04dc2fc828c8d8b183c31a467183221ad431fc7ad0d5118f60998ee28a8b131479644f1896a0c2c20a43518532117c0aa42058a8a150c22441eb8c5207962fc865a83c7198c32f41db8f2e07663ad86a6818711141b240078dbe1b02002c52506a21552001c1d31ecd00060008ca10f12322479b8c7b038e001c655851f0b8a000c1508c87192a087c10d822118b23204654805d0a7607ac36686cf0f321e6c36086e1047e001407c81dd18c607c41318c8e80071e2464480071956171479b8c7b038e076c6438003190208940618c59012a082c36c878b03b1000e0ed8c870f1232240038cab0b8a3cdc63d81c7047a1b943bd86d30db6078c62c822d1952157429d800283c7025402e84f10415076e3c48c89000e32ac2e28f3718f6071c10f821b044231646408ca900ba14ec11e8f3b03d5001e79b8c7b000e146c28a8f61194d0766371823c8187086c1138671190d001e003879b0dc232b4061829f192a18f415f40c38f12322479b8c7b038e32547a3827118c500260e382a1042a0812003ccad000e16ec65240078d9e3d146538007191e099464a4007800232843c48c891e6e31ec0e381e503fe321c1508215040a3d7c0ec400383d6002410540019e6e31ec10e8c8700060854653800104463d8c640400380061e2c36c80c280073cdc63d81c70da2088c114822b19023164654805d0a7607aa000c00104463202000cf3718f6071c10e8c87000e329c28d855b042a00043c586d9040e000c00481db1eba078a000c1c70d8a1b440ed800103c5001e64a821d190e3cdc63d81c7000e0a7c114822b18b232a404a855d0a763d241054007843a321c3c48c891e6e31ec0e3822904563164654855d0a76079c36686cf0f321e6c36087610c7e32ac28f85c503ba001c27a463f8c7e0afa7b5c55f1ecf02741084f3d8c7e14a42bf40c3845619c479b8c7b038e08a47b340c1818200440614789992a1e2479e4f679ece31623c4c789191e17fc12c8caa9ed315747b34f23886e10e47914f67812a081a7b2c4af082d079679b8c7b043632040f881e489e313c40f54f6383ea3d862d88ca49ebf3cfc360470b8ea21c2a7aecf4d0d813d6e29e850c9eb30cc4015430785da102c1834789849e325233fc67f0f113d5e0c4818700553d2636c8f4903cd19c62ae8ca88cdb19b400642338ce200320f2c1c903ca078c29d805d195208cc62c4f5585da147420583089ea7118c20b46df8f321b7a7a8c49107513d3e2ed81130f0f19ec3c346438c86121c325432385e60c8a3c2c77b0f0919ce07c866f8b8a0734381866f0dbe08fa049c093040e1b6433986e3047d1b5e2ad81cb01260e342b787730cde1b5c10347778cfe1dda7a6c7990d993d2e3b9856e9e9319cc368476989ea19fc3b442058ab608123c1c6df0f321e0a79bcf37195609bc64a4f4781f208ea33bc6770dc93d162da8cac9e870bcc0298533063d3d0617980530a660c8234dc1110cf719ec34d4f3f8f321b5a79bcf37191e17fc79ecca50b7632b279dc6cf0f361b821d6c43b051d0e9e1d68485074d1a1634287078f161c1a79cc1c903d53cde1308c949e6b073c029853303c13cce3c586c49e63146c01d81de9e5f158c05382108ec719cc3b184f49e5b12bc23084e483cf072c02e81e69e571eb435a4f298a5619021b6c05906d93c9e2f786091e4b0b9c3c887930df13c8e26284df09ba196424883be9e431e5478fc77f0e313c7626283e706ea0f0278dc4c71df10d6e04e80ba86a30d6c1a884489e3318b4315850c8afb15f40db8f17830600aa1b6c53903d10d9e1b6843706cd3c56235816e9e2711ac0b84f118eaa3c3e3d0873a9e1b129c2078f0b831e3c2639e87930d593c1e250818f09a23c163558f038f421d52780c371071d3bfe1bd83c6885310bc21486509dfb131c196837507ca0f0277dc4c507d63be619683c49def0cb426283eb07813bd626283f10962138a779c6230c913bc61ba83a29ddf0554776c6b50f5a1a7a775c4c302fe186c0d18ee98ca21af43ad87b49dcf05f415142b58ac6125a0b9c173087605a2159c2b5092a0aca772c5370aba161a2bec139030206da2bac5750afa1432771c18503613b8625e844d0936134a76fc49d07b60e3a76ec49d097a0f6c76dc459099d3b6604d809f092d) (ReplayFast.packedGroup 6 0x40343aa87a10f3e414c59182bf0d8a090c2e785d7163e10040e2829d023a11947d4cfa904f5414e59084bd1632293480687530f5a1eac61e9055058a414a82ac5ef0ca2186c829c2bd162d412e35a80cb034530f68258b17164212f40b48a4d094240343aa87a10d561e7c7df80ff187a2c8c7cf85d70b9e2c7c0e2905188020a74232827d1f533cd420c4c3d987a17e42648fa90c3a4136331865aa09730f42fc84c91f520b5261ecb21163212f459285ef187a2c5c30d82c5209530f659285ef1f522c8458c845702d24134591866b201630f41638abb027e061412181b7056608bc144829d03894136311904ca09f06142c6504d9f5205a412182b7030a07027d4cfa905822c8425e85ef059a2c5c30d904b8ca21eac3d68753201a2932805c4bd093e183c80550498d6a1eac0d0847d0ca1411e2308469163e3f5c4ee50458f421e3a821c24320830acc10d82898512111c145503f8d621d6c3d3503d894e041c0938f489ff73fec3004ee99dd2068281cc137206f11940b650018c36400281ac48709120ada79dc3fb186b175c2084b1d81fe041c58f84010bca105a368c2d103d505a679d8b19149a05a426286d113ba2c745918c35157605dc7eb8b1f08c2139c81a8f6582ee3f5c58f8461024e130c14c85ef058e183c3288f650f261ec27ebc4ad08be175c7d14c3596322c7459186d113ba0a640b484c5027e3f5c58b82bf0c2a382c61a9035206317bc1628f7c9f7b049c0bb829918bf117c25381071f792c7658c86d113ba0a640b48a4d12b22c7423384611636022c58f8075020e31ac636826318bd2c762628f3b1ff11b460b48a4d026e11a458e8abb02ee40c436850358cce2c92818c169098a3cec2348ff98cd2139a58ec169098a3cec23484e7026e29347eb8b1702fa19a4368cb23095a0a740b680ff023a2c7c22885d71955078e36882e482d3293458c8b21097a40343a987590f5a1d6c35a87ab0dfa05a44ee829903c62aec0bb81271ee6068458b82c1058e2c9426485f905ab18a481c41e3899604fc7eb8b171ff20b8c0d882c5092a40c20b4ca4d164212f458c900d0eb21d6c37e8867026e2c7455d817705aa40d40f18169206e2c5c81dc2c305c940de15e90370486011413a41e3897a40343ac875b0dfa0a4c17182c1058e2c942ca84c90bf2078a16aca4d16422c7455d8177026e12f480687550f421e7c35584a11646064407f829d02da119458f85d71f3e1b1458b82d5164940e62ca8660a06f0af4121827904ea178c0f05035897a40343aa87a10d561284819c0ff03212c7609b8a4d097a40343aa87a10f3e1aac25084cb1fae2c5c0be8fbf032603fc4ac80b3163a40cc5918f9f0b9e175c58f84651f9140ce52684cb026e3f5c58b84bd201a1d543d086ab094205f40c98fbf01fe1d4c3d687ab1ff206d40d8895901662c7424980a9053a04dc79d816902da017c2358087008e40b62bd83aa9ff30b0416e8b250bde186c3284f3b8932293479d902d095e12cc55d8b1f164605dc22885d719563e8c07f89dd026e11a414e816c9e77293458c8b21097a40343ac875b0dfa3cec4ee8f9b85320ba279dca4d164212f458c900d0eaa1e843cf86ab093204dc7fc8abb02ee3cec4ac8a4d093212e458e8f8f8166064a240c48909023e6a79dcb23032203fc819816d0872119458f85d71e763e7c5928b1705a23e3a819ca4d16322c8425e900d026e3fe455d87590eb61bf4243848105260b8c16082c720632c942ca85f90cc13fe624484811ff140be787878ea05b04fc2658489093212bc25981b1163e2c8c16082dd0bae2c94815c5ef1ec140a625e8457093e3222813c46b02d91bb63d086eca04b1e3c30250239f221e32810c327203f1eb43a284308be717cc2fb850ca0371e4c80d501d898a0fdc23384e2a0371d5c26946ff8e021bfa398c77f0e61406608385d71e913b7e76f847b0325405e30e865aa02b01d40aa50138bca12dc3224c9180ea32427b2c45f0f221a8c30281510b9e175c7b28401163d40460838150a01f03040598cdea01b115c25084d2a01719447c984d2a013132c16b8ee2a00f12cc2735005895e400e08e84169f0b3c647c25001859205fc7964fff880a125a7c2c2cd056e0ae41268f849ffb01d40004ffb88560d327fcc2d903613fde25883f509c53d9607f81071eca2c7a7fac1770c1e0b2431fc1910c7e3cb27f9c63f0f553fc622a83dd09a13fbe07081b69fdb12847bf4fab8dea1bf43d6875b0d6a1d647d581a09fd710047b24fe99efe049c3ae81a10d7f1c0435f4fe7859a0a327f2c4950c893f8e25084591efe05447f0c7571fbf1e4c3514fdd8966188c3224fdb8dea1bf43d6875b0d6a1d640d0847109a51b8637081a08da31b443d54fd989963f5e1698ee29fab132c7e9c2d30c793f462c983be9f3b3e7435a4fcf88b212f40bf8fb703413f3631386250a193f2e264862905ae19827e4c401096a105a7e3c401082d3f1618584129f8710042094fc18eb61d627dfc17d03213ef60a88fbb83223ee63c486a08ce305dc093867103413ede77681509f6b049c7b9408d85820b92045c08b001e02327d9c4c905be196a7d8c4c90b2a0b7c32f4faf8d6a1eb47d6c6f505c93eae21084d285ab090c16a4fa985b62c927d3c23105653e962ca86589f47041c655c3fb19553e8612182b29f3f)) (q (ReplayFast.packedGroup 6 0x259c82cc4ab20b1412623484b3098a138c396c9670792130c80e83ef07ea3fa45b48b6d16d61c4c065832706e21eb43964fe9a03a0fbc5b48b2516d93c4e2538caa8517414c051816920ee0a2c14b8199172a0b1c7bd89f5059a3c4a7bdc2c70bde0a5c26181271ef64122789c29d038237ba33cc00d0ea219e258dc2d11635316625081771863130c7f448698bca21a2617c12702a10a2e838816920ee06640e0828a9137130c62c428b8cc605a4261900d0eae1e4c35180a3052e115c44d828b13f2049c0aa807312e10a2e0518297058e0a2a44dc66302d2130c80687590eb61e5c3aa87a10d56028c14b8457094205dc311813720fa0af414e8c31185e421c44e889b211215345c0846b1e2605b403f808101fe04540c7802b210606241bc8496a113182c6fa85cf0b5a1922843c297058e0b346f7507182d241dc261900d0eb21d6c3cb87530f5a1ad4051829708ae05dc0cc9071037e41f409b84c30c460af414e82430c8a173c3028c598bd610bc62c828ca10b01cc0aa508392e202cc5c3507782d206640e09076a0ff1324368507d89120b342c6507b9df22db283bcb71014605a422b84a1098641f426987570f261a8c83a89ed0eb21d6c3cb87550f421cec83d86230cc641dc5ba854d0bde0af45b4846b20fe19242e786050526179409b8b6f02da42061fd80ff082141fe4b385b30af62dac06080b307b6336283ec62320fa0af47c4507d92ce403c5b5507b92ce115c250816902ee130c25c8b6b01660f6c26890798eaa1e843558192a0ef221c311866316ea17bc30486010526173c15e82430c9209dc13c8577009e078283ac12705362aea839c13708912c5e22b84c3024e0a6c58b5071857a382a837c32d1fa11c763c4868c82d305a4334871ca0db1e4458cc79316311c760b482310966131405190610376251438e84e8a0d71d6c3a05061898a028c23484e3128a1c761e4901d07de0fd45688ad515a601dc59280b30e3a03d4641c7010d2931f66578c7d03ea320a396c72d0771411e3d6872c8b1b188c15e858c82af010405d414d82ae10840a64231857a08c280bc4b30a9a2da4808c66920393f4e26281b91fa5401623e846f0321400e1f983a69f8b05447b2cfdf0df105a615e81689ea710047e24ee381660f3c0784c91880213c2592c54d08b601dc19383d306992c8e02680ba96431bfc1744b1f897215ec3204169a0a605a258dc2430d990a2e25e828a96331be41744b1795761a8c3c987571fd92aee0a8815501fe041c03c8b6f16d2293620084b70bca3d4a4eec2cf027e132c0e28ee292b3114c8084869880212dc8014169814605a45ba8b9510cf0a5c2cdc4bd10cd05a605184c102d20a5c166859b15b2219e2cc900c8b37188c82745998eb21d6c37e82e885173e5480641698c462b3c0c2816884630614311816985a61632051ca4d1632028c59084c502d22c5c15f848d164a17e4332861d1f4907ae083819082d3256455d81771632028c59084c502d2219c4348b1b1646411c12182cd03d6136c7b28b250bf218a433086cd13ba3f5c58f84010b32166c648828d0516050411882bb0312417c83084169923100464846e189861b82366c29d0d993d965908177208e3d947cb89dd0b9e175c58f8c3f8802400a0f5c2cd164205dc82384c503d62c947b28f97058e27742e785d7187e401458f49599632028c59084c512b22c5c15f848d164a17e416e8665202d256609f8b19164205a4167905d16362c8c121895909be136c8358b250bf23f2c11a8290a0d712b459081690372277414c845f10ce21a42f79067163e100406d80d520be105c2e790518d8a41163028fb1a08a1e7a4acc0a316362c8c1678b19164213140b481b913ba0a640f58b250bde419c58f840108c212bc4ac8c9184c6099420b4b1b857a028a4accb19164205a40dc89dd053240744ac89dd1636022c64840a3a0a22c5c58c906b13ba0a640518abb0da70b0c09382e30da63dca051c0a3164a2c8433380a3164a17e47d8506b9632414458b80a3164a2c840b481b915760b0c16d86671d5541a67ba86f6a0a3028c5928b211f7b1314168866703d53ba6164848f89823ba2051cb1901462c5c246c5ef09820b1430d81e30ca1028e5268b190bde2c8443388690486123c59184ad1f7a0acc81a905113ba0a647b28abb027e061482e82b70146123411780db052210e42fd8f1920ce2c7c82f85e7082d419e22f84ad07f6041c2eb841120cb40bc3024f7d89823df2828c5ef164205a40dc8abb058e3d842e785d7163a2c7a7dec48f164612b42f78b2105820b3c7b08abb0b9e175c7b28b1f13ba2c7608e9050891f090c2f784c1164205a42598623059a0adc0c28abb058e3ef424789dd08be0a640938e992092137c58e448f84860a2431182b70312061c24782b3164213144338869026e11a414682050bea083c0f6850d0056178c08c82789f7b2c8425985ef09820a4c14e89dd08be3ef40938b1f2092118458ec7ad163a1a7c0a850638cd23aaa61ac3fb020e30d2830c5df0bce143282fc11f022e00aa82ec4cb027e06140db505b888a110c14650598166063a61ec5f905ab132416a4b2196422c942fc84c9187a416415f82d585a20b5282ccb21164a415e2fc90558992413630e82db2099414e26482d10cc607aa590cc3d164212f40b48a4d0942) (ReplayFast.packedGroup 6 0x1e47ccc4a7020e05347dc8fbe971b412414b844b16ce27ac5ae8b630bde01e42a684610c122d843cb81070eb61a9c0a64b7d88d2219c5be45c78d2a05a405185c720ae4252566c4b32021171e05186950b8e05a47cc905720922e348248acd211e12cc8444acd96ce27ac7bd8acc9f332c642e3869502d2028c8248f99171b19a45becb8d16f93e6605181690d2a171c82484cb052e3e6484784b309c60fd404580c1206227e45c0908300f215342de8c4aa11f423c5be4f998146412426589eb16ba2d8c03c84b309c60fd4045896501823e645af5049852e412425e8457201a024c3ac875713f22e043ad879300f215343cb86a3212f3b2c0aa5049a0922d722e3c69502d2171c82b9096a13315c428650978146425684b82970cd242527f7c5971fdd425e84b84b32039425e14b909590ce2d8c849d0311729171e82b85c6a12315ec32085dd0bc616222e3c0a302d21a5443385c717022d74830c2972063130481845c78d2a05a405185c70cd22e368478b628b8f028c0b486950b8e423c26284b309c639c41e483ef20c2130c14b8b8d2063186c8184b8d92e22e34065904a8b8f2d9c2e382970a9a116c1638f269ff313142598ff8a11f2e542a6845b052e17bc30d82c5202f18243c690078f5a13043d586508f17131480345c796c62b342aec6691ce10a962a69016812705f425084bd0c360b1426987530eaa1eb43d086eb0f561aac15182a50ca2194c7df8193039a03e42e3855d01251b8e3c586e2a093115425e8b67052e40342a685ef202f1d843044fe99fbe05327ccc0b318a13056250861b02fa0b2458bcf990842107c2474abb8166336234ac0a302d21a5455d8b710cd22c5c5ba861d202e07945674b17814605a434a8abb16e219a42598b5b02fa130430d840f93da028c80e8b6900f20a6c22f89670116103c7f483ef07ea1c4c5b68b6b01821eb4255837101661d2460a847e881f1314271846116de0fec2538107029a1a7c35087ad0f421d24355873b08fe063c207836f015202cc17c83a516d52aee4f68abb16ea2c6458b8ace9633187433181e4957727b425084cd097a0a6c22f8b5b02fa186c2f7908d1fda2b3c3a987590eae04fc26587ad0eb61e4c58c87490f561e5c35186510c12181455d82c10a9a173c2138b6908fe07144b381b500e603840a68b6d020e0dc45b78b6b08c63d4a34ad0490d2a19a45b84695a0921a54567816916b605f4250908d0cc62dd2824c695159e05a4051908f20922dc2825c0772095423e5678b5b02fa12848468fa516e93be6264859307da19741148ef89f4b187426485f91f49423622b861b05923e6234ac69516ea198c8464fc589963f12846c69516ea41d630e81e4a07b153403b82fb069d21a6232886883cb132c16e81e4a037132c2448fc585be06c2620d0470e251a560b48b5b0146310433485ef0c361304099817d16e2128422b8b1912ce134c3a987570eba1eb43c987010e921eac38b86950c9e16047e28b6908d6406c23f83fb10d22dba80dd03d06de16047f78b6d06e20ed45b5857b075202a41ea80f09fdf132c7f74fc588ae153403b83dd069a3f14211836f08fd3fbe0708ef89f1f0fec2074c419ce231045b84f03a0361e42738c4cb096611a40dc84e6988317bc0b48b5b0c361304099817d0146128422b8b191e06259c26987530eaa1d643ab875d0f5a1e843ad87930e021d243d586ab0f2e1c5c34a86510c9e0b042c08f8f079231042a6820316d203d41f980b316d531062db85bd08ae132c3008c410b9e11fc3209075092a07dc0db82251ce13e3e4b3845709423fbc2a485b10c02173c3208491032602a405983a916d53c0e2f784570942186c260817d1e061eb43d5864f0b02259c26987550eb21e843ad86ab0f2e18242a4854d16d23fbc1f98f8f16d53fbe4b38fef0b813c0e22b84a109823c0a83ac36f1f8a2da481ec3f307da2dac1b88b6c9fdf15ec5b580c101660f6c68f4fc588ae132c1ee8b25069a2db419280e1078d2c66250861b0982132c0be8489097212dc5b58b6f07f6134c3a987ad0e921eac23f865106e20b047f78b6c8b5f3f14174428b96321a8a0b4c0a320ea16bc0b4828b09660664334908908c2423414b8623057a19142e7905313f240f45c8508d851605a40cc84b30b5e19a484480a320ea0a5c1458461089619a4259901d0b5e05a483a862301460af43228f890b9e17bc7bd860513de27cc4f8878f07f6129c17d87a10e76103283bc07701e916be14586690b5d3b2e217860896f31e2437b45af82d205dc83a85af16f2116c7654b798842130c05182c703421ad43d686f512d70b1c3e3c29705cd16be1458469098a12cc27185af07920a2c1f7828b096640740b484c501461f1c5bc807712d6032c825cb2501e61c5c3c9868e9d970a2c259901d16f3414c5c0496b8da22e323e3d05312e116be0b490750516028c25984c509c605dc80e83ef07ea0b1c26182970b5e3c9c173854d0dea2de43d6904a8b5f188c4b587c712d20af42a686450c8e17942f185af063625b417d8ecaa0eb0a2c0b480a320ee405e4f681770332405c22f829b20ea1a8435387a10eb61aac3cb908d0cca18242f78b74a11b27b4259908908c22dbc845c4a703d5422626281bb09cd421e193834ca0ef028c0b4828b0cd24122838c4690802105c07f8f5316d6))) (q (q (ReplayFast.packedGroup 6 0x1a9e2568fbe8d4b1e9c351c75b0e511a8683587a68c0f13147fb44f1864e3c041a48f630e4510ae0bb8190882f183c256863482a712f4644406f81262dcc25680a3082e27b4037815316de11842318b7116d2104e25e8f7f0eb21d5c3ad87930f2e1a8c21f4153899e1cec3d0875502a62da42338b71081f12f47f64153853601e42a681528697100403c845f05361b94217842b02aa1a94353877f0eb61c643cb834b0c160be42e7841280df13c420b89ed00de13240498b730cce1b445ad817d081e40742578fd716dd103e0498b7300de132427886670da22d6c30a817d057e028c20b89ed05362da403c854d02a62dbc257808b182e103a0a9c45f020e133c303873b085e1e8435081528c0f117c2eb84cf205e181a278c41716e2071427846ab84860a42278c09316e6105c4f684bd1fda1d543d0873b099e2dbc20080a30eb21d6c3cb87570f261a8c21f8b690f3e1aac3a987ad0e9212b439682bf16b605f430a8191032630cc31b847f01fe0e142788b6a8e5b105c4f684bd1fda028c3ab87930d46117c14d806f0e5a055403989668e5b048c0939009159d133e22f84ad186910fe22f829b00f2153484b441780de024c21f8437089611a4232846b16e22dbc5b48b730bae0fec20b84bd099212b40be86150c6a1e7c3ce87a10f5a1d543a484cf08fe0f241e8836f1fa22db221fc43f00de024c5b984ad0146199c3968487095e12c45b78b6b07f61eac15f8b5b02fa18544428967018202cc6828795079e3be45b6488587de0fdc4b38b6d16d212fc1b88b2508fe1c4c3d687488f5710fc7de806e8f2b2dac5b7888b16d2153417d83d91a2e344c292831a8e8b04cc804443f887e2dc2269c4bd09a510fe0498b7300de10fc5b78b1b057e2d6c15285cf16391d06222836a887f175c152841796362d6a152c615205101be0498b7301462dd426085ef087e27b414d845f20ce2dbc037846108c62dc45b482a51fd901be5ba843f082e01ba387cfbb0299105e2f7809316e627b4051829b20ce2dbc257840108be12b44b380730dca2da438786050b9e105c7a980ff16d6053405986a10f421aac0cb470f8802183c256878f0f2e1e843ad879f0d4e053407f8caa8dcb100422f829b0a9a1ad4304842d0f2a1e5c3bf875b0e321a9c1a5814d05f203fc20a46b588be0a6c03c854d02aa076c304406f887e024c335806f057e150e0e28e0a80df10fc0e2829f014610fc4f6845f0536024c5b98b750bde13045b88fed0eb21d6c3cb86090a96153430285d10c1e1d4c3d687ab0c9e1d5c3c986a30e921d1435a866b095a22144448c3b04863e0c6f58acf047a05dc09386e508fe05540cf84310ef601bc1da870f065510fe5ba85ef01262dcc26084ad014610fc225846908ca11ac5b88b6f16d2175c2a68f030c0110fe0498b7316ea183c256843f16e2150c15f8b5b0e822dbc20084af110e06e456790011fea1eb407f879d1957318c20b4887898a13941fa896716d603040598cd48e8317bc30784c1095a0fec22885d7213218d4149879f0f4e1e843ad81370f5e1d043288411059203fc56785a3837205b22a9c4b107ce0e8a2a1c09316e6183c25690710526090c09b8fd3159e05dc2a18401095e04747d4841502de011c4b386350f3a1e9c3d6875b1e5a1ac41608193051202cc0f68b6b09e2021a2a1c0a320e23f4c5678177026e090c149809316e613142f7860f095a221c4458b6f07f611442eb8cab12ce41ec39684e121262da484d82c1051a416c14485430bea42742a985a30b5a143478c820f0576124c2b2509d86d60d8c0af8f3504f614bc2f4509b87f6183c26086511e5a1ebc3d687a10e721e743a5840d0c6211fc17c83830ace0dbc1d18b6aa12717bc260854d0c021e343ca87ad0efe1d243d58f2d0e3211fc32782c1164a0dbc2c0905b077e2db283dc967098a121426d84d909622dac06080b31a3e0f3c1ec8b6d16d20cb42cb83be995711440bb816d01fe32aa838c09316e613142f7860f095a42645b784af2126108422d8b6907ee13944b381b9159e05dc83d87a10d561e7c6319070a0f7130435b87af033e193c06280cb0b0241ea849c4af080217bc0498b730c1e12b408e84170b9e424a396c4c509ce138c0dc872d159d42662f7860f095a425622885d7212718143c787a10f3e18d2848c78f0c0110fe04984cd0cd62dcc5ba860f087e0afc81485cf0bae2c745b75039853a047481c443f88ae17bc0498b730c1e1304256900b09a60b043a987550eb21eb43d0875b0f561c8c3cf879721220a4c09b8243051a10fc8148fa98b9e175c5b7811d1f5142460498b730c1e13042f7864f0b0212b405186090c0a15242a685cf0bae2da45b78401023a3f2420c8b6b05f218dc2b385c107920fb44b38b6d01663c02847c4c3024e0682844c4a7020e3efa841c7590eb61bf4826c29705d1412607f816ca02317bc5c6c45b16fb153430446218c42187c28647178912125432446958df2171e3c98716886b01e414a8f9882d315dc84c40938d2a05a405185c7086a10e4826809285c32de417047018cc6187425c90908127112c5be846708d6118c14b8b8d212612f4250809313f22e4480681070eba3efc359c7010d652e3614b89eb16c62d840838ee10eae1e4c351814d00e625925becb7d20922e348478461052e40c44fc8b811722) (ReplayFast.packedGroup 6 0xbec66b51098d3a1c82883c6150d394416234910389620fd427251018d523cac82390d9a1b2067a87fcf0509a543f67e084d2a1f7026405d50f98c52198287bc32d077d3f3e3c48f751f9d15de23c83908ae315dc2b850f586e21a72879c04d063943c6223816ca1df124c1d450ed8196068a875c327076d3fd67fa8410a1d30c8429583a8a1cf06dc872c0d501b600aa871c0c521c30fa41ba9022a13f013484f50df8c460af432447018cc61c02778c3e91de13d2e3a38f4a8ab3156434e4ffb80ee15347fd50dd8a9a028a202c24d080914ce07081b6864714cc19150db826605c286cc42d0771435e23d819ea0eb199483a50ab88c612dc2bd83f319220c2c85550d588860f1a869c0cb0ee143468328410a19f013418f50cd8b2e0efa865cfdf0e5d432622381b0a12704fc8494ee99dd21042863c5c70691424e16c81b0869f11742e7841b05f20d3c8498348a18b10b40aa50c3808e0212860c5f905ba198285fc391217b1c9c3574fb38c3a3eca85dc05f010942e639886baa103173c84050b7885e18121b4c54906d142d60238041074d1c0630e87010cb142ce24883a921630e8c0268320a15f0e8c856c099164542ae1d183a706f242a602480ba9e8b3d140a650a786ee1432852c5f5048e1012372c2f90dc9428e23e8650a143083415c4fa58cca3e923d0c4610f41427e06b80ba9ee3183c25685d71ee2133a3a7c5570a1e153c2b7874f0ed9427630785ef0c9d426e0c281b6a12f010c0424f7f80820e923cfc4ff0bd104ee09d8f7e8e5f1ae4397879ea12710b42ff8154a11b0064042507b8c3641c62f78650a0df0bec804505d8bde402a825c327077140f6023831ca05f0ddc24b4ff79fee1ce2785c4ad020e3c2c2675025824e05dc0cf50238b2e0f0a806c60f0c61402624d85d71dc23c46788840ca003128426981770ea63fde795819e9f273e4c2694ff59e1e1d542694ff18e4e1cfa7f7c75509a13fb638887b49fc704e40154fe18bde3f6e30786509fa3124c1e34fcfa00a18d23bdc0a90ef53eae03483489f531e8c31a4fa38bca106a7bfc24501f93dae297831e9ed340bc2064f6786ea0efa7b1c4530bae12942088f491e1e10bc8124f55864e0dc41dc4f5388f60ee27a3c4d11e221042798c13901f93cbe7b383489e5b17947e14f0d858206da783c6790e3d3c0e332907e9dff149418f4ecb9fbe1d3422f8ecb12b13be62568f9e9deb0a7c15f4eeb88be041c2678ee99e8a053a76dc66d0d2d32ae0aa8fdf0eae135a644cf2b0ea6135a1dbc371076d2db62508b6c986b090c1444c339f863f1c08f831e982f014418f4b758a4a0c6a531c379005501be0378a62910f0cb41b1408981121eb60218047082905060a0806508911e8625784e28f3f12fc3cf479b87a6412a3ccc4ad1fe91e4e25e8fe28f2312f47ed4671898619c23c0c4a71f451dfe25e8faa8afb132c2be477d87f63c323bdc4bd1e0d1de60bf908c8eeb113c44346d7842e1b5a3b8c2c91dd51d9e1f6906e8ecb12f47f8475f897a40323adc1cd1e8d0db60fd836c838f071c7984751837228f20d1c4c30345135e25e84d6847f073411f423d839a08f2120c1cd048108ee0e6823a840f072c103420983960822105c1cb04150c16176830486070bb4181430985da0c220efc1c703bd0ee625f83b888230fec208440d87f6103226ac4bd09a919462608650833f130c0cf41a589860692329c4c10ca5193e260864e8caf130432b43bd897e0ef21dbc4bf076d0eee25f83ba83bb071c0ee47118eb61c42349c75b0d251ac63ad86b08e371d6c38d42338f3608ca382c79b0e091b0e3cd86c28e9f1e6c3ba47278efe1c9a348c77f0d2117263c985c888631e4c218474d8f261e4233ec7a10cf91c8e3d087228d3b1eb434e46eb8f5a1baa379c6f30ef91d2e37987708e1b1bcc38643738ea20dca195c75106551a063a886808d331dec34c47478f321d1a336c7990cd91d263cc87788d0f1e6434345c98f02172227ac76509e91d1e3af84f48e3f1d9c27a447f8e9e11fa388c74d08fd1a763a4847e8cfb1d2c23f44318e8e10c21b9c71f06e50cae388832a825f1a74097400d8cfa003233ac67500192dce2f78b718c3605fc7744b6f8a7207a60e481e88343130c0d04b6d88b2134625e84d096d7118c25a8f5296d304cc0d84655898219525adc3ed1fdd18f6265863c963b00f47aa4acf83963da22e6c4c71dfd0c6e179831a86430bcc1904405880a173207ec40701f907860e781e089d3131427444e7898a139a272c4c509c9138e26284e28837100420d44158802105220cc40108310df617b837c863b0bcc18e431f85e60c7a1e0c4c7078113ae26284ea866f0bd419b421183a608421e1c4c707850efe26383be878b131c1e243c7898e0f1a330c4c90cc1196626486588cbb132432e41b5899606d20d7c4cb035d06c626581b08367132c0d9465b8992196a32fc4c90cbd0fc623383f093db0b3c82e496783a63daa445c1d31e5d22262338ef4910f0f6481e4885827e0b640dbc4cb036d1eae19784488f3f067c23d83b88f2f116425e81551fc23b6a3cac37507511d660938fce8e77408c302472d83de151a2f9c04101050d2e2a6834a8ae315c42f9464b8aee178c3254729859e04fc14647198ace0e9a372c54906c50fc626284b107e21392368c4ad0855)) (q (ReplayFast.packedGroup 6 0x3bb61618127238e3bb41a852139e563e440d1847d20e148461668c34a41f117c14c86089f633ec4318520d85ea100c2244f6988a23da2905c22704461982098c21d04360a3a07ec249026203f2878c43921e1019e09a8066a413017c0208086a40f0fdc272520587f6128c33e5203906220cc01551ad826e46b2301c603083e182a883c59721ed3da67b4860a8b9b05fc88340d981b217327fac2d31fe9480616291faa3ff17bc1638f60a3fb165c78d51fb8bde128c2eb8f60a31f119c1f584e4a0cb12a417d9064a2bf04fc16c81b4a167128c8af4965a31e2592842c669216541be22f9084a01311548374f4789363d1a2e4c44d20110dce1fe85c886570bc41b942ef85de0caa7cbc1771f2d464e2589192a2db117c8b64fc5827e3f123b3c4c90ecd474e23091d2a3f3186c1629070a027188c15e9012a03312b480c51e98c1e0b1c58b46ef85461bbc37686bd0f5e47a28fbcfaf034545de1e283c3066a45da8facf2b098618547b9817f084e1a72828c5ef20a147ce0c284cb0c4612e424b51f186e246728f7ce9319f20e3474751ed8f5e3dd4318455385e60bdc2a94e6f88c212bc7e14e33816e1f5263ece6f18fa07ec1008e32a3d70bcc232811d082939be6578e6f03e6397a8f4c17f23cf0b248f2c65123c710bc0d051e1802e009405d51df8992100c17a90738bf241ca8eec623092d43b616490eca28f0bcc17b9146a05b0bcc17b84b92059476e05b818ca3b304fc14751d791860bec46751d591e6239c17d890682a30a640a8488787da221a8e9c4af08291e0605880b315a518e622987808c6718cc2378638986311bc23e8c308b1716442c5850c86db2ce42eb8b3c839307241b64f4f8b8a3d3a003c007048114160e982110a0a00aa8e8c04b2331473e29391cd809607828e5c5991dc147262e28240a38f05fc84751c58a4e470e02281e0a3832bd417d8aee959f2b3c36c8f33038d1b5e28c86d6a37f171407c823e8adf155c2b751bd87663b928ddc043010d3d767ae91aaa37311545e451b785922cfa8dac2a1047946ce02c81e8a36314dc2a751ab80ba46aa8d7c2c7166146b614e8170a35714ec0f451a98bde1dc28d3c45709ad447e226911ea34b41e426a51a383d246862a7919f8e961b52342c46909cd02e601c83050d0a02e2644c0cb07aa32240d1519d864e0f441dc517d81c227b22c7c04122f90cce2c78333077d466e25a837507d215e418a83a28a4b0d7429280470641445e1e79116872b113c1ca40fb88aa0f4426840a181f60284015519188aa135a7cac4a11f2a134a73ec015004602ea71bc52b0a5e190a678d1911ca5338e73e8e3719e208546714e37842e38da73ecd091ca2084c73e4b5f842e3aca4b2c96514c202cc5af4e799d5239e410b8d00a33314b40f04f47889a3d1a8cbcc830eb9465605980f4a3270f9c27151919a1e084c73f518fa31e02dc0588976a31f24c405a8a769c6f086471b4f29896e17847948fc2a31b41e42684fef8f123fba3b0c7610c11462e10a8d8ea31312ac05b8194a30f12bc23084e6832f2d8c058897c831b06342388196a30b115c2695183877611b4268518181fe32428bfc49d09a145f604c80bc9dbf1d54391878909423b7a3b7c76f0a9d45ee0608d0e88e71aec39886b90986032c193843108e60ee20a8c45f02a145e625a841a8bef165432f865d087217dc24384151f8e14bc7e6517786f600aa78bc3c50786111424981b69923118c64841b38092013420a413d827206d40d9813d1e2d45d622c84d2a24f449c2a74ff5830a06ca0c0c3a309222c7a09cc181027206c2798c49b1fe902be0c08f30801b02bc0065173808202f28b8c4910cb90cee19d840c9fc704f47f1516f80ea05328b6c45108b62862810c4bf204141962eb9064a2ab12c48aa516b816612ac0c9516988ce0fdc2754ecd85f6175c766516785f6385a832d065081945961be8496872b128c17d8394a2c715b431b453f88ae14fa7dbc1271f6e423a8b0c46f09a514fe228845f145514f629f853d0891457e17d8f8ea2bb1a84362473b8c1e1cec32847618ec213428adc45f0e9a3f7c304842f02a1456617d910ca2af0fbc274515587ea13a28a9c17d095a064a215c4a1085544e625091390ebd45460be8192a1672b3425983f50af642cc7c4514f81660bec68a514d8af63bc28a5cfdf12b13eee7dd814ea2930a6c039814ca28f12e42bd83a2a28b041c3c951438bae18127fbc4a722723b827c6c60f0eaa3dd4785c5d70c693bae00880849a4717fc6914ee9824e05dc2298107094e3ba420887390e863cac3598f8d033d02ae09381771e16133c77580e51fed003605980ab060a1c340065141809602ea89fc0e1078d44f63b4806b001908be144822f056544ee08384a7081e44e63aa8789085544de2db84e2a26b1214271508585364212899c3e9078544c603185f2a25f0bdc24b512d8bae40a2895c5310bd144a62ca865ea24f1d2c006512580ee03ca891c40d05f20e92890c55f0afd447e24d84d0a23b164c1df4f9d9f3a3b8288dc5ef0c091e5e039829b0f2d1c7e38f870b060944660ec8154a1af032c86b83baa22f032c07751158196067a889cf75094a18d2888c71b0f4d443e0bb81a09e430d1c7908600866f0cdc2244ff18196412a1cac40d1fe20e52886c4a31e023fc4206510b8166) (ReplayFast.packedGroup 6 0x1b44354904710262ef4333916909d60fbc8aa871890271e2437b903a8e332ebc5da8ba71fe225ea34dc4510bae1a6a06cc09708d2036438c91030bae2c6c5528a5f052e488a3fdc29714bd1c6606c85d708a2025c23481770d373c4c34bc0ff09df0a7464040d9812e13bc06c8b1b1565036604b8469220613bc04b84691f7a241c6028905235a0a7409b806902da03fc08c81150da21abc34889a90166445c9088c0d03da0fbc2cb80d9237513be81c80968483090427781de8c171a6c37345cd82fe43b204bc09705e34a243db86ff058e0b920d0cf750f12130c0bb84ad03261b440d081a30c6e024401b8427025604b433e811105e20e1434b87fb0cd90c0625281db8bae47fa04bcbff07e212c41fa91550a8a199c0ed80970532049c3698bbd20322a0204bd16d102620445178a1d141212942eb817f05863e7c2e6879d0f4e02a479591f50d6241ac7b981a3012e064c79d840d025604b4180926a83b72ffc1fa83f10a8a45b48aa86670c16049c14c87190bae406454d8a5f053201e42a681da8e33049c14c8bf516a601e4974460b97fe12c41fa84e5087610e41f8854522da45543338a2f143a2714121860b05263f9a305c1770c1615344f4460b8bae12947b4860b05f21e3c3c48f75032618cc05487189c1b37f412c8e0ca5d30a2c1a852e78f124b7e0588192a5bb0c9c1a352cf85864b3a5ffd2dd25be288c14c812725ce15141e483ef07ee2ffa973cc0520322a9296fd2dd1f5e4b7c14c92e71566175c911d22314e11dbe2eb8a9b0ede297a973c299024e12a40bb9019172202dc972d2b103254b8e37b82e8a5bf28bc96f92e1852e27a296fc5d7244627e27d7c5450b7e461a0d9c1b301793c8e7d781a08cb33c8c2c983ef090a121c1df84430cb14b763338e0b1f7a0afa875c3cb21d516262c4927aa17b0dc485e838ea5b71b7c3ad52d9985e3ee436852d788ae0b1c2f78127242e30c4960c7532582123a93cc457257d448e2528f3a97ff26745f8927917fd173625283fb1f3e1e743d385cd20d60dbc89152d5894a3e7a969c2991f6d4b4607f9138a59f18549108634a59b05dc0d081912597048c82452c987ce1392963c3151cdd4b1607f8f12a18f431c3ab52c38a1a15cc2b2c377041e1592960c47109a54afe24f84d28b4f169c83f52bd8b2a49ea95dc6f90e9a180a93cc12724f14ae62fc9276a16f108485b5285a50a1b8295bc59d24f54ad68188a7ea56740fc0c9527f85f249fa880c0cb06e244040c952858df2108494252b196f20ba2957c2db1bf94ab605990bf22d54aae1e68978a55330f433552a78b760d9a925c5f905a2492a952c2fb25494a8616392a0a54b1144251840ca54712a48ff52a18bde486c2108f248f5717ec3d5529f90d2303a940c0cb06e24a022d3c66b0b4e43e62fc82d121f10c6e295831aa53b12a48b1529b89523e7a94cc5e30bba143294bc59707de0f0a94ac45b09460bec20685ff068d4a4e23383eb09c54a060d290b925014a462fc928f85b649da792cf250c0941a61618f9f20d20b8a1bec56306f94a361e78f00a5173c6424b5289858e3f82211c0cb06e212a4261817f058618540d184230d6e4a1e213867ca50b1d3485b52838d4a0e4a940c3cf077149ce93983929fe30f641b88ff09fd711847f552238ada488c1744f5985ea3d6219ec33d086149fe07f91d2a4fb0fbc5f0527b8bf20b6c330527980ea032c19390cb06a144a62fc82db2251076e30581db06a1493e14c845f0bde0b1c92740d9865a036293bc66722513c8e333859307de455c79184e28847130c211521f8b12199c32c442386e2032c1e7921f033e108c33e86b6a4eb199c80e527385f249c62e78e6ea4df17e416d865ea4db183c30a8ba4a4d719d434c810ca4d30dc49025231895248c2933c4a905860b0414c926116c617e42b692630c1a18dc932cb210f51498e2ca8660a42b3cac7c892149fdb186c7f691f8876f0dc4823869d08460eda930d26117420b1c5e0526185860b245f5525f97c60b0c5dc525d94260b0c502525b85321b4a868c45121a10e0e261817f0c2a0e0a92cc9e500ee248a191c0530645495e17d8a02a4ab01d463b5253811631da928ce370635493e302878d1e563e44851908ea49b11847f58f6b23a50c7e1ac87ad063d157e2af82109dff3e44838435786ae3bfa79dc4511e75492e2ce90f8a49310e421d828ca48f032c1dc524580be020a921ca2f05f62872281c4f90a0617a2920c531239948fe0939114a47b14a4295841a8b9b130c2e6523b879a45fa91cc09d017d48962f79224a3db2ea42a68b2c8edf153425182fb1ed10e562b3839481bf183c7f0856d23d9036606c83c501be00aa177c2ef0edd48de4bf906f165d48d66438f9ea4671d3488d51fd87da47f2918c61522c50eb621c83aca45f191c2b38576a01b175c2b6900ca45b15b405a8390a20f0fb48834f1180c6021a1c1cf751e1e12a422885d7081a0e0c90243d787ae0bec78884d08c6315b43194383870618c2915c1cf04e948a624e9174a44f1eb40b55225824e2dc2911d0690c65488683482e49eef119c1f58f769d2f37bc2708e969e4f0b1c90d84211e4d487e1b880cb033e42e41dc52179e563e4490b521d824e0a6490d457788de15da90dc5ef24330b1c17386e10dea11f48035217858e4856838847d211d)))) (q (q (q (ReplayFast.packedGroup 6 0x2a8a0d0d031140d066e8b0907081fb061c07e409783420b1c04b819b052e0a644f39039047611a42778a5d01fe05dc170423b812e066c14b829913ce40e45a881a1058e19343358b551c1e126c3bc88fc8337068416385ef0c9a025c173903124364a8479386f50dee1bf42108127025614447c892130f123f048388655018a066c23786190c2e1604269823b053a37ec33585bf0b6a11a42728df31bee13bc8818485076603fc1e18aab17562ff211dc5370b02031451889e7140e2024406854d048613d450d867707ee3bec11d8de10766289a47ec2cd165d1a6e87483a48343025c0d0829711fa2d62170cb5114ba129c0c88b7905c9068634d82c30342025c47e88ff08d240e42778c11157203fc25382e11f7d23fe3698a3491fb17e494781a08da311b40c9469b8d360a6414b809716b2025c36889e68d371a6c0bb81a1012e23f423488ff22062d3c6044bab8716063a5a7cb9705d22de433d48ff853a199c6fd48fd91fa1a6c0bb81a1012e3ef451a8b59172e0ba437b86f90f121d347ef867b087e30241f88bf88cf712ac33d48fd8d3605dc04b8a07024e1b8404b8bc30bf2068416092769027121477b469b8342025c55c8fbd0d35068604b81a110260a5c5aa4813812e06846098c3d177e0b0c0bf86d305c628c437a86eb102519ee05b81928343025c33d829d034219ac6fd8525852e2d620d0c1a102ee1d7c3a986eb0a4a0b0c409c2db257a1b343068239054514960d0875f0eae1d3458d8097165e0a5c968903917760a742778d8302e611ac5d5854d1bea180c292840b1be1068604b81a10f6b0a5c52e46d196362cba0d0c29d012e068458d8a7e8cf7025c33d875f0eba1bfc3688f9b14691b4636880970eb30a6414b89e68da317e422b80970da21d6416a8a068eb30b0c7ca46d18bf21d7c3ab8fdf0ea63cac0938f7305aa049c04b92368cf7025c33d8c3d157119ee33d80970d360b0c4e18ab11f3a471a34dc09714fd19ee04b867b01fe270c53f829905861d620d0c2c3034119ee04b8a7f0586270c52e91c71dda3cac03c8753153248a46488aa28cf3125495e409785e2025a305c4a50227175c7cf410da50a0b8a06cc74d0b9e42da04bc10d01b2025c14e81130cd637ec2e4c29716ad044e06c9039021a025c58d85c9095a044c07f86d10d5a204c39e8f3b1771044e08982970c16175c58d82db165a1b341618e0c822712b40bb829d2072050c6c18ded02260b0437082e3025604b437a86f70df23cac3c4874d0346064c85b8091006e175c08888ff11fa3b6a089cb1b053a40e43668def04b2044c92f45c9821a025c2e4829714b5182e81c8b4e8b93036414e8b1b2072043404b85c9094a175c8348a7c8b93497c0d0c2db1bdd043e07c860a821b115c95f875d0dfe036404b9039053a04dc5ff81a11636090c3358deb021a44e407f90f1011a0a32086c457257e1d54787849f0286043479d8ab2821b1d6c07c86e70cf6043c086803d0b9106865ff80d9053a025c0d086790cd637ec14b8b308cf344e407f829d21e2127c22b92bf0eaa2ffc81c8f750b320a5c16d926316561834785459988ae16620d0c0d903420a5c5ff8a4e83432ffc81c8457257e1d5c3a687551e1e127c53d85d71e76180c07f84ef08d629d42a68a4e8227175c6fc40d983420a64369867902261a6c54087b505321b4c95e860d08be4afc3ab8fdf185e03fc3aa8f75093e18d42eb80d9192229d42098a4e8f6b0a6436992bd0c1a117c95f87551eea29dc94e8a608d37044c14c86d3012e29f2089c2990da6117c09382430d364afc3ab874d1fbe30bc0aa80310f6a37ec6f580f90eb61b9c374867b0e96044c2eb85c91c5a180c302851304d20d0c2f88dbd0402153a34dc097255241fc55b467983420a6422f86790d3616662cc92be8d37025c34d845f05324b6407f812720321b4c5dc8c811762324415f91ed0b76380a640c097024e0a640bb92670dc1270634f83508cf3025c954824305321b4c83f86791bd5242e2f3831508350686485869b012e06844e089b517ff115c95f86258eba1bfc81d41a1812e19ac0d085d70c4a40a430692bc8c4b175c502925d24423be22dcc6ff05c9068604b866b17fe115c95f875d0dfe068481d84ad02ee115c95f87550f12064c054913901fe1fcc3fa8a03096a115c95f87551eea17e42ca92bd0c1a12443128627205218dc2e785671f92106c1d48437062a16e4396850c8343115c95f87531e561d5464082c30c2a0682640c4ad02ee115c95f87550f12064c4ff80b713d52ffe04b925d057e4aba485c0970f6a41fc51989c508ae4afc3aa8789093e05dc0c989f9016224a23dac09725511a6e15f8e0a8cf312b40bb81cd0532049c22f92d9020a04043ad86e705d21bd437b86f90dfa3cac3c48fdf1f82067c0c9815524f2015c048890b0cf103664df925b14f5025e04b846901b24a243d78f0f22061a6c35ec4a50d2e3cea34dc4690bde4a243d787890f6a1af434d8f750c1e40e454f929d14d51a6e30782c7095a4b341498f7c81b3025c23480d90d362ffc640840908d213bc54081190cce45a48aa8a75063a459c53b4c818bae12947cf90690f3a1e9c1498f2b20d63dcc9658f3a97ff1a6c06c809720720a7453d8ab305860b6c52c8719852e37ba34dc09708d205dc34d80d9012e11a481c84ef01fe) (ReplayFast.packedGroup 6 0x19a425982bd12da030405b8c1b016e12ac33d86a90d5e1a74393860d245d194e16386531f59286616981b68eef15e4286471f88aa0c9c86346dd8f5a3daa36bc4af0f5a49322a0c13f09d913ce1e6917f25d61d4a276c1c5036113ae176871e800f13b4279800703bd0f7e91e841b1f8e0e7c23190ce838f071c5a1807900e6264a0e3d259143100261c383410609001636b80050012071c98882250436089c13f8dab1a62372c6f38215159d0a0e23484ea838f4c542d8827f1bc900266c0827f1af9001698986d7038e35ec6be80050b62363a002c2811b0e146c2a082830436089c6bf8d91042a002436e8777184630942de80051b1636241c3856e838f1b5c9888e290b760894140821b1bb6071c6de420787660f7a0e3c1c70ab608543608f3f0012081c04a8d3684831b6479986e3048138a62d885bb1c514c562d88dc48daf09846e185b104363cd48e782611bfe335470286d71b9d4c4e14293118b7637227aecf5d03b9071e10a81c6a61f331c0888cd0a61b00640088086a61700640088082a61301041ad53078b8a08fa982c51f00760772981c51503b94c060f881dca5ff04fc97492fd892a06da97dc2df0b3a038478b501588ba4052929c07524a54be607081c522bd489e33491569e8b3d14859478789563fac73780ff05f242f40c6411181f2102c2e281110f0e176a34cc1110d320c223b0c4570ec1465e9768defa32e03c2631cc631fd50a866f78dcd054237720b8c081005502860b8816d00be010c0504fef88ca046c9134f1b895202cc7f791528e0b144c0e483050e0a1b3a1a6d05f1fd5052622e842d02920d3261fc465187d15862b082109be737cc8d342a38ea61d7437586ff05460b8c11c8f1a8cab183c16381771e460b942178654a5ef2c6c0dd52f588be0a6430252f3895a1e247ba86a720323e7a978c6a90f3a1a9c77c901981fe406219bc205066d4bbe30e84b30cca191286cd0471e564362976c49d07b61352975c4bf093a43d2921d2431445485e1ee92168b5b0fcc18783a3074a16b40208366a5d317e43305247881e37ce3ae86ff058a0b921ddc3d5083a1d4c6f983baa46b04cc0dc81b4805f00bc287838d23070d0c1824fb7820e3eda895d12b04f1435e25084d29f9b0b1c90945899f9a162235dc6bb05920b0c5f046bb973a0b1c5db441da08e3cac86b43bd8d76460c398841d07790eee26a84d708da0eea8f4c2c723cf0f54803c1a50ea6401a202c5f5080942ce22790b29ff7116c7fd51e3893e47a2239c3d308e513c61e584f0a1ab435432f5191893e48d495f50b982fe3e44795861b23cd401e06583d5200e135c238846d083a068c85c9246877710841dd4df388e213521ddc0cb1be60eea8b0c3dd2321401e1ea84d5034a1d4a32ad0070de9194e7958f910ca6195423e91e28f230b1c37a86fd0f223e447e0916108512d0e4af807516854b3603a8b44a5830bdc17983aa9ea7183c31b452f8a5e0e8a0d2d0471e56032c0d281a3085a3d4a618cc31024e115c2f792152581033606685851e0d48e60259238a59710ec1484f1b85260a322f1c3c91e3515d62ba85dd0a1a178c2ba512f880644ba396c5ad0e594abe2c99132a25744ac13a52a993060f545e3528f87ba0f444c3528b893e1b12801c57b20054a162bd83f30745447659e854d00ee2c941a6911d17bd49de0f69210a23b0c9488e522b83aa48aa935c98d10d22622933c0811e29497e03f8f14a4bb0dd41e1525785362ce2643c12702a11c2664386368d331a64384523786ea0fa41d4519b80d205ba263c3e9098e0bd47b3513386ea44ca263c401098e0dd41f483332335460618b841497f346045fc5229898e0dd41f483331de215e42b98ffe99570f7403a8caa872f0e6c1cb83bea4471c143b650d78196435c21683bca4430dd41f290f6a42f01d4079519ba3364a2a7ffc50d1e323ffa86cc0cb21b1408e0629022a3071aec79587310ea6460a88ec37507d244722a8c55106cd431e1e890c701f539b66528e5503e639b2905c5cf21bd47d616d920b051d019e0f68066a1433d5c850802a9f030b347c051ed8c3a198c7c451c7820e10428ddc2c10cc6196a8d7cfc70836118c7a151ad842a373a8b3c0330a360772834cf7d20d20b8a8a1c77f05c9192625c8648a22f1bcc36a50fd858646ba847c0ff1f7d3dae20a8f6b1f8d405e87e86fc8d7317bc80b447585860b1c540433d8532049c22d84c30bde485c163848f0f1a1a7c84784750c120d4419e86b88c9315ec86f4575a14a15d43245113a4ae27fa876c11501f9066e22b819aa06740cc7e3419b8dea1bf47c88fc1033543a62378f7ca0ff07540e88290a0d31bdc3c49004a0cb17947f550198b9e3faa809c2cd1bf93f9e0628efc9f3b16745534f9583aa074c1594f69a56e2ed27afca79079a29da79dcb1f04ca3e22777c4b70bca437c2d990129db7198c30e8b1e9c1f18548894e0d864e0f2c1a44df7a0b60d8a295c52b0a523f0a6f9c7330d7e067a17fc2ff1e0d30be2568c2e9bc31ad459c4c81992209ac5b54c2f8ada19ec5ffd03f0c6d2ff614d8b3c97570a6c5284b4f890e4af24f3c5cf083123fe7f08f5f224523f60938eef033d20362eb82a49013177c852461988a2450a30bc45b20c913d61728b7903250b9e05982fb0ef90b8616381e323f108ee5588a9905f6)) (q (ReplayFast.packedGroup 6 0x3fc81d8bb3057a090c44d82790b9e428c3024bf1a1460a2c511899d21823024334829d170e03040588cfe866f07b419b4b4b8516288c860886918110a2e0a48b0705322d2c1458c8696972d2c5f88149160e049c22f8299218230247628c07195626725a5d0c118122d2c07f810721a92d2e0a48b07218230246438fdf0eae1d7c5668c0682932d2c51191010292301a880c99d170e43046048b4b14462a94762829901624ac40c64ec5820e3b125a5caa52202301c4338b4aa30743942be5101a182157460450c1954a43048808a22a2e3041c7b150c18c5e430404b8b0722e2301c7c190391766203460251718c5e430404b8b0708d23e0c81c84ef1766301407f86a0a18344048608a22a20345c46039101169545c614c899d25c63c3c2678c051696458e14c807305d21be43a68fdf20de053480c90b6a1832d2c14b90c0a2b3061416084cd0a8144f679a8418a2032a944338bd882932a943af8149133943565268c049ecb0b042a041498eae3f7c2e3874d17b2133422f82990286071486a8c051eca2fc403a83dd202a049c85b8b0702920b6424050d58eae3f7c3aa878917b213340a18aa5038a42240838bb3190e3e0c5834f658eae3f7c3a68bd9099a0a640a18aa5038a3d942e790b720de2d2a7b2d0d51eca2c1a86ac4a108c61d543c482d91f0612045d9908f1f8d430686a81b921822c1a86ac59b180d433e2e78c3ea18f04747f550c1a14605dc256899d25ca02c45c350a3852e2d2a7b2c99d024e0a645a582e91eca41ba762cc0501fe4192654cca906863b12843c4a102fa02c48d25085884e109424743eb88ce0fac89a90f688531ebc35b861b08523dca151c17d054541ce149903080e301c489e4fc59f8a1254860505d838a0704099909a8ce3129c08382c30ce140fe03a83d301dd40be1b8922ca0370f546f9501788a21cee2eb85ef0e753f760bb8f2305ca10bc37a86f71f221e2480286508c3f187c8524fad895a458a7d4c4a10162308a7c9c1071f1d3cfe1638c589e67175c7984ee78d4a18da745c6af0d661c9c3d486370c6611e49394e6d8cf611f494e4e31894e471a0a8c299216e0542714c73d08fa3ea26f3c47d03250d3e08f834e9bcb45c486a4ddb82ee45aa6c8c0ff0319063e2538107031d363e0918fd89b170f4c825434f822e43920a7c4ab01664a320a4c34f01fe05340a785ff029136260bb91e29b0f40fc20b4d81826635f6169909a9a6f4acc3624c5d88b6175c8ac4c239bde1352046c0c5011a06da388c61507f6175c38887a725a9306e0bb80b3079e44025bec29716f92b3e06280ec93531a4c37e43e382660f8a4d3c1d503a20a224d2c5132305267e4cf8e3103f639b24cfc1d7040239b24ccc2c7024e4a023b0cd731aca0d0c62e4661852e15342f78760878f0b7c0708661092212541e38445036d264e25285d72055078e30781e320e12626072814e8e1b0af47ee468383aa074c15d407d8e1a1a0c03e497b899241ca4b6c2bf1d29257e16381770c1e3df421786e08337066c17246a18bae3be435091228c97370c0fb8c6c850706e414145fd88b60f4c2e38fdf210e17f480a45718c3a12cc97786470c9617742b8921e92a312c4964493b854e2622491c56d1a111bbe30d817f05921bba3efc6151dcd0a9e15387df20ae26a23efc7df0606269460d82a7060608c415e82cd12a207041638dfc8fbf0c0c4d284a112751f6e22b905c8dd7405c17242a786060a9c4d489a7134a1bac4a887df23c51bae49d82a713520c0c4d286eb124604fc92381c50fb51bae4d382a713520c0c4d2849f053a306c16981332136089490843858ea63cac0bf82c31ee6048c15142a7870a25444d3893b0606257c0e282a7187a25ea153c303134a1d7c3aa8f750f121d4c375849f0c2a05f48a982dd0c6e1b3411c82a7042e25b24afc38512a21f7633c8fc4870b0c0c0cc833d8382025a181c33d060625441c289a724b6248c2348acf1ff10e164af833d060625441c28923052a1b4a1c2c7dd13520cf430a830312a20b0c0bf84c308d20a5c17186e112761bdc37f8427095a199c30387891eea064c31b847f070a266219ec97b067a269c4c989a90fbb0c0c4a8860f058e17bc3ee8f7c93273ef44bd47dd852e257a19ec4b3060625443348acd1326414c4d487dd0d0a248c19e87df82ee24ea3eec303159e25423edcfd912f51f660dc81330cce406c34247aba05e14323b1c3e724b90c0e181813f0fbe1f6c16c829d07c706e42348c2324690c0e4918299060625ec81889a905ba4ae2181c93b12460a6409f84c5099a1f7c3ec87dd0fb60a7c0c289ed059e3ef44d485ef0462269c256860f048645f44cf895f12da0ba437a86f70df23e447ba874d1fbe193c20b8f53253a10fc2c285830baa17442b3899913261d8c3a3876909620fd420384670f561cdc38186e907c60c0c11e821f1d160aec698c30d1e313096062915e984702840d84c1b92f61e4622b8f9323f11dfe37a87910efe3e4420f90a2891717bc14c8f7c88833aec72982151cfd101e2208407091606dc1d183a9009a4392297c3f50af619a425986470c864214248852e96870a648184acf8cd212cc0cc81bb08d2181c27183c907de267c4cc8371127612ac0bb84c30cd22b3c4bd896d0cf61aa43598f2b1ee6109c894847f0c3626a2567c9991276) (ReplayFast.packedGroup 6 0x9bc70a91cf0bfe3842027c02d009d00ee016802f042e001401d8daf009f3cd46ff403b84c200ec6668db3009e36d41cc80c0809f01346148c27009e3194030814b1b4e018c898808702ce0d4c142844882970574696805d0a723ce436a86f3237a05b46dc40d18a72052a027c50f068a013c69680d1044a369c07b822d1b7103de29b80f681a307ec0e4404f80d2031404a805701d2058c6dc83b31dca013c068416398ca34b41a28163044e369a0b6c5a91b79058e29c81fb0297153c8cf81e680f714ec1d980d10b0e013e3798688805b001403d802d009e00ee130803a809f00b4002804f007501f602b80350a320d0400480e900f9044631d8dbc809f013c016807b02c609b41378e211bea00d46c6814b022209546f14111881614640884163809e00d403d8519005e085c13691cf19a6331c0a5826f04aa3374668840b261e03e40b1411181f204440b1c56d0d31013e016807b005e085c0b1804f1886473c637404fa38a336c1378e2104da09546c6804f1bc5058e0168005007736dc2dd8dbc805b01ec0178217000a00b419c834302c609846668c65008200ea0b1c163005a0cfc0028db50b7e36f20b1c02d06860ce403d802f042e09bc0b68c7502c633720b6c02d06860ce401782170bfe31ac6698163808a00ea027c40b007a14643398681061100b603d802f039600b4143804b248209b412a826103e205740b180950542077429c805d009e37e40fc816d1e71013e28c82ed060e00f402787030bfe19b407c8ddc8543018c8988087026e409a0f8c02d00f60a1c130924103e200b403d828704c24904150815903b90a860168287248201ec13682610542364c183c5ff1b050a860168287248201ec130822502c6015c0178095044e088c01a82550a320bb40e582a11bd237e471580f9040614dc89342a1805a01ec13082550a3217fc02782a11bba4b6c3814287805e01ec016821704de098466e85ff19a507760ee8dc082c734ec2ff8d32805b00bc10b8005199a0304002807b005e085c666802d1b4e0894696851906fe089c6dc8287060a00d401e8c651af6058c89842878e061d247728dbd076616fc6da402d800a00b4632815983f60562016c02d0a7200140178217199a14640ae8d2d01820dfc02e83050e063d3479c402d800a00bc10b8ccd00f600b401a803d18ca35ec05d930b02c7058c6d685ff03ff09c46dd41f198d617fc63a41dd8bfe371a0e4c2251b4d05b628c91a082bb010487d41598a720d0c28c80f7a342072203dc567000a36bc51191cf2482380c704807b1b0a2d2c6f682511bbe03e428c8e0b01ee19bc02740f7867e16fc700407ba48238248e78e0304ce17fc6f6404f807a0c1a017c0051b52159c79a8dd1005e375429391cf03c2288c667804f04de0e346bf8dd901ee2c72017c0051b5200bc1368dce805f01ec63480051b523cd46e88343006a159c6bf81591446333c01780f784de03dc6ec41599e6a374428c92411bb20c1c6e780f78ce609546e5407b800a36a46e7826f1bb247146ea8261160d00ee98680ba800b085410c8ccf000a31a401d804100f602ea030c06102ba020a03dc29d261501560fa853900ba468a01dc2150432333c0028c690082159c65581d71b5a015401f803b1c2635fc13880bb187243541ae930c80ab075c6d682150432333c0028c69008230b428d8567185632ac02a8d7f04ae030405d8379013601ec6ea930d26160d741b0835f06aa05b40ac844907461c2c24384b90d924c046df828705760afa03dc5671956085402a8d7f04e230e40eb85ff1b5901560eb8dad042a00146348219199e146c2b380ff00f61b043658f4d0e96077476281ff00aa0ce407b40558082021c02a806316de36fa0eec51b042a0864667800518d2075c6d6807b0d921c2c020816d010e48240318d2f1b7e07c47ae85a51bad05b610a800518d2146c0eb856706720d741af90c11ba60e1c182407b8082077498081ff1b7e37540319131026e021c1b0816c800b075c0028dad03fa159c03d90c10066085410c8ccf0a36459c364870b0012374c34089a50b7a3752340c37f018100162b381d700f6430410a851b19560994131824f18723d3c0028dcb260a102c2e286c70d921e1438585db0ada2c7207bc54f0a7214dc6df82271bad01ee2b38cab042a1a0403d80f71e9e052c6e6826518724c1436086df049e46fc6e550d981f2472207bc5671956085410c8ccf0d0201ec02680330a36077436086c70f0a03dc1388dd881ef1b7c0a182571b964364204812101ee4c1a86cc5c50bb618bc77a823c8d0307f400282631b9901ee10a8219199e146c026803300f60772002c20103fa07cc6ea80051b9901ee364868121b201ec02680c121f60e6469780e91ba5436602b90fb1a5d43562ff8ec4a183384c6d94dad9b5a08546e650a39e9a46ca511ca2319a930e66ec82151c4d30ae61582151871384e70982151ba13d3e8c58d7e9d8b375410a8e1e995746b47024c09818233524c8c38901d62642490c921016a02dc48a4921924202c44dd4bf1816a24ea5a5c5ff1c112c1e2ff8dcc9447381410b8dce9137102c01e80f91e9d1b460a48aa48517032c0bb80b101e21a2c34690d90f121b420a4c28b144605245838177218230245a58c0508a22fc4603875f0ea61d5c3ae8f2b0e9a1bfc09b829d2272))) (q (q (ReplayFast.packedGroup 6 0x23e4417874b25b11e360cc869f11f61e4c26284b30c3a052c34f88fb1e061e4a34fc7930fae1ffc46389990d3e1e344298c870e9620ba3c6c97111f21e4c25989a511522664354878d0fae1ffc46382f3053217bc22f86050b9e39bc46f49998f2625c447c84b3118e3e444cc8853134a47e445449a58c4625624cccf2b0fae1ffc4638127058e443c41749718fae1ffc463897111ea26643d1874d12dd26664b888f5094a175c362497185e61e4c73785cf12e21f5c3ff882f082e17bc22f904492e31f5c3ff8299118d25be14c88f78bde18623c9c79311f61f5c3ff88c711ee20bc2078f3f0ea6214c7c8896f13ba22a24b7d1f9118d1e4e3eb855b11ee1f5c46388530f2623a60df80968f271f5c3ff8127105e1f5c3ff88c705320bcc8a2879311ea03fc25b8fa291bf23d4844882e90f70fd48a347d792e223d44b788f910f623dc3eb882f08d20bcc00b80250cd22b3430388df11d202f48a7497192de21a447c496f905e25c4429896f11f619544634971905e21ec47b846912e223d44b788fb118e06e47c188a923f21ebc3c484a7211e13ba4b8c87b11ee06e481c496f90f623dc4b5c46923bd1e3e30c85d71c1e1e3a43dc82f118e219c43d496988ca10524acc4cb030a44ba4a2c4571e6523f625791ea911f173c239c46508e522366558dae8f0b132c09f920c8e970bcc07f810723a623d23a4c7891bb507fe2eb81fe8e8b3384677821519f91cee6f784d08e1702dc058899c8e0712cc27146f38e3a465203dc55700f51b5608e8c908d970c9c17d83711c1a31041dc46c982fa117417d80b3020e1df2363c11d206d107e95f841f1fb51a6630d848a8d030af47c5461f86ba187c340468986d60d9c1878f588d033e940498a708c3f0d74049861e8cdf0384870461f8c3e19bc0378299046240c4530466f8cde28e233cc2990bde41a2339c669005d187e30f8093136519b633486068497092c15b461f812619b22eec5dd0c3d19b6336866f814601bc14b8f27159a1534532466d8126157451c4659a2d63fcc8fc4641a17240c45b987130e7210b494a435d86ba01ba31ec0ff190d0d7631d8b9312de29bc1ae89f70532028c039916305d22e3c37c81071fd118ee537835d13ee18ec56d8127081e1d4c795806f1e7e3dcc5cb8c3d16c918ee1ae84cd0c7627745b2463b94de128431d8b970f2201ba31dc35d0ae313342adc2dd027e19e427645238cce19621aec35d14dd146e4f6822518690d761ae8b9307da01ba27fc5f5049a0a320f8c1f125d911ce08e841887db219c051439d823243c21aeca6f06ba06e456d8177073a2e14255896f016601bc0c987890dee0fb415f92f7172e11264b580a287db0e745c28a6f12de01bc14e80b3018233e414b80a2873b0d841f68b7f11120e743338b96873b2b6c4b7806f058e1124909839c87db0d8456d806f096211a41fa84e30cce43741f64449818a032c8708b8a87db2e5c05182971e4d0e7637a835486c311a40dc910286bb11a48818b8502c625bc1ec835d0b7e11a41b043998bf247d21c6cfa718690d86537896f09ce12c48078b8486bb25bc27284b1170a29bc0608aba86ab1f1c051416386aa058c1cc835d00de2b3404b435d80de0fc41ce8361071a12cc257835d14dd0e761f880c108d22b341fb854509ca1214244839d00de0fb417286f70f121bd47c88fe120e22e1423e916a87db24ec4c9896e873b0b048838b69128a2b4c56a80b3079e33621ccc16308d23fe41aa816322d20e64333897087330fc41cc839d0182199c5388add016633547ea82be873b2e1c5698745057e199c705439980de0e342598096871b11a490343619faa28e21afc99312750d765338a61240229aa1aaca6502c611a48818b7706aa2e04333835c86ab01bc0b184691ff22dfc04b8ad122062ddc1aa82c1058a18f45ae43558bde12a44c98f6116f6173c863416382c60d54333918716f627bc446888f00de0a645328309020e37ec5bf8d9504c615c21aac163170227bc03782990bde0d541fa91550a8a19a45bd8b7f20ce29921aac16316ee27bc037829914ca40c45ae83550cd20d76807896886ab025c7c18ad086a716747e2431d81c23fd2184c29922e1058e233806f02c645a456683f70cce151427289b314de29c414c845f14d6025c39d8a39058212020b1c3f100de45a456683f70cce1514184831d05320d4c5cb8adb171e0b1c0b143538532025c8b88ad6863b025c4e44309861227dc4f889f913e648047c189ea86130a641848b9722e22e42184c29920620c247c18b6486130a6481891711f062d82183c4a708ba3cbc7c942b588e610c423b9114855b0c9c4cc42a9a03e1ce495242a181960f4c193812721964052143c0b318b90a160598cb284ab0a640b141ff82ee18e20f8cf0522d5079e17d8e8e83bb0ad415d41c9897245320cfc20f0575062e7dc895882db067c3a9842109a1059e17d84f080a3014418e416382ee114c7db414b804a00a40c5912e82230fb487b408f8a4617a427f855480c301cc0bf88fc809f12ac60d403b8c8e0994320402f8376461a016c3f70f410016002802f042e00ec666802d1b6601346d78c29184e156c06080bb073a023c76c804f02220afa027c29f055a0aa46d58db104161b6437191b50eb617140ff8d7a807700ec016802f042e013c79a8cd71be2) (ReplayFast.packedGroup 6 0x3ba046d05d1fe900f622683d509aa1d7437f87551eea3c3c3a99047081a3d1c31a8633007a11e430986110a3202348ce83b9065213aa20ec0ff23350ef6307870882db12840bb83d501960ef420e816c8e1f12840f544d781fe173c26b469f8bae240233ec463096e0bcc796463b809e1f82312c2f307960bec7638d9d0bae041c41d436985e61ff43fc880f100a0f2c2eb82fb1d8d0bfe40285d7101d052e48385d71225031e2eb88e480c3052c03080c70c51048e2eb82ea822712bc93a40c78c760bfc091843908c6044c250879106d22054402880d20aa031a1b4c1130ebe1d543c484a10f22133414c86d32112216c2ad89068227133400b8029004a007c3f7920309361a7c3a58791102e1e9c41f8b19022620ea091c1230fde18942fc878524b6205a091c2f302fa1d7c25087530eaa1d5c3c88f2b0f121d340c880ff02460a641b486d30cfa1e142f585f925ea279c483467d85e6219442d8b4f0829048e40a84c90bf248343c281231ee61fc217fc67d0e1e17e40be82fd100e1c4423189010ce23f5c17f885e8e230a643c286d310bd0bf6179801705ea007c17e470f85e6005c17a801f05fa24345a188068cfb0bcc00b82f5003e20dc17ec46707ee0bf231dc40305ea11ac4bd870f0cfa20dc41f8acd019220ec31d882c8cfb1c3c0be867d23f21ebc3c4817d20620a5c43f87c522d6032443c467d8e1e12fc4868acd019223f448986d10cfa241a387c62509421e4443388828c4b1f0480d883e86d30bcc17a82992112041c7cc86ad22b601a41b440c788060bd448980c7101d135e25686a70d661ea47cf442585e61794737414b80c218a421284d70c4a052a33ec4a306e21c420a5c7c1029620fc8fc87b90f61052e06484c5053e199c33e84b30c3a052a33ec82d0f820bcc00f867d23a639bc47e90970fde09c403a8c9e8cfb20ec179850709f620cc2f48ecc8c7747e43d78f7505e6005c0148025003e480425486c524e2480a312d2910192189424688f28c4b12ac1b880c902fa12fc31287eb0c360b148fc8b430f1a1ebc3de87c30cfa06e416c8c368c4b12ac0be82f322d61aa43578f910e4e47e40a791d523a603fc31288fd1029189614c80750e1d14061b883cb095619ec05b90be81930bcc00b82f7004a032226bc42500c218a426b848d11cd135e41487d302fa12fc00b80250cce23ec46e80bd06e212ac8b580b318361aa442784d71632239226bc615183e1a72212c061084a20a4471875f0eba1bfc26b903b109d135e47184a10f22239c1798b1911ca0a9440685cf11c211cc2ad442580c218a4280845509ae48ec3aa878911ea05f48b584250fd6115491d8753208e47c406290eb0b020edc22a923b0eaa1e240be916b0f861154312923a884b48ec3a98f910c360b14328842509e5135e314850109ae1f548b087570b8e2c9443c44d78c52018428083d108aa23d40be84a109ae1d543c48f751f7e064c07f80a9205a23e4058902d1be618ec2508615101a18dc2b392c1090e12d495e890691f30bcc3f382a5101a173c8bc893a91eb18a428083d108aa1f0426b87570f73171c592881a8a031404477862900c21f843dc896b0c521f8447a885f05861f1c43f48f591f2243458c89090aaa20dc25689010bae3e7c3d3871b11e923e68fc88f90f611ee640380751dda217c3dc896b8df223e62e388f5964a21fa3dcc80705320b8c16287b88aab12d48f545018c520dfc1e583f90fc2005c28084fb003e155443f80870a9a01dc652487588060bd4232897a8f73156c48642ff9632242217ec08306c901863e8862900c2234c1ea8827210e01ba063c46b12f5018620182f500c20bf4030829f0fee209c17f88f911ad01863e8862911b601843fb861b104e05f417f88d70cd22b3406388be80c31f440308629002e141c01284fb037211a48818ff9104e230c05e88d711fa0f3c05988cf0bd225c42eb83f71a3901863e888750c52213406580610fee1ee4469896b2352236a3dcc0cb00c21fdc20182f507aa115c80387b905921d5c46d85c712f62c9423588be80c3117c14d80608f7323d426843ffa3a609cc73743fd899a06fa1dbc2dd25fd052e0f2814a85ff1854179817d095a3f5c46791d31cde03fc2e78f6f0d4d0bf6234897a85d718d47ba9090819312c41fa80bb0749031e19388270f7212fc17982eb002e009447d88c3017a0dc41e780b3095626648e980ff20b21aa482383b70d3a0ee42c2858307fa0ffc60e80c701920bf417f4999918612ac1b884bf119e475c1fd9109029d25c641388c301660f3c00b8025017a235c179801f117e317446788fd23a639bc3fb808504e201d462448fb802e0bdc01284b10c0e22241fa846101761a6a47cc4c90c3a12cc58c814a91eb1284413487780ea01cc43b48df82fa12845b688c7816241e21ebc44d07ad22a6407807511c9214e0bf923e850b032c142482fa3c240b23ffc6af0e4e053a3ebc2db07091e4e78f8e0c8f1b0b1421490850cf91a7e7da8f2b0ea619c434f474b9f821ac4844869f9dc220da314c82f0f1a214c34f88fb0f2618a483a88f88c531f5c3ff87930e96231c31488a905320bcc35391710d5a23d43a68fdf1cde173c0a846298f1a214c3eb87ff118e0a6434f88fb0f2618a44ac84b3095e20bc47c917111e91e363eb87ff08be231c14c87930f1a)) (q (ReplayFast.packedGroup 6 0x4afc3a98f91251230f441f422f845e01bc143822f007a18a4413882f05fa18ec47742fd85fa05dc22b84a109764632143c03d033208bc3148025003e038c41391e10c5e187c43d866905fa1f440658cc4845f0184311862f007a0664314822f096619a4388887b159a05d414382a70792187c14587d50fa614042b382bd0c8d0bf60588e32854f12cc2748703054311a40dd4287959a21ec41688290f821c440ba80cb1fe21ccc35f81a31e060b1c41f422f8c5200f4030822f050e0a8416382bd0332070480942a188ae20fc86b87550f120a8441786d0854305dc33d889c850f2434163883702ee0a1c0d180cb0fc10a1e35b8789105e20dc0bb88ef0cf6225a117d05300c30184450822f007a066431487cb050e22c41ea900707760b1c2c088bb24f6187419e42878f96228414387f505320a8417e88a4850f100c17a8469104605dc143897b11750a1e06582c703461afc33487b71fc222d2117c03d00c20a1c45881990c52009400f80e30f9608bc0dd80cb08d2181c3e58017004a02f43088cc4850f00f42668199038208be01e819900c218a4012801f01c61f2c0658d3c807b0a9c2408061045e1fd4411803d11620a1c21288af020e005c014812105e6367c0648acd0e950a9e030822f007a22c43348287845e018424088230fea22d414388af06122282143c061045e133c240803d11620a1c45d88230fea117c1798e6f0b9e1f14030822f09021fd414c88a0850f208c3fa82f311420a6483a88b522e222bc8e98e6f04e209ac3338e94845f133c7c1822f09020712117c4cf030a120417987111f060b3c4f6828723a639bc138825f04d608ba143c62901920bf41538017003e021401481210a0e13ec2f4828709c20da4312893b11da23841e78ffc8c4b1e14416862510511e162eb8309020e1e146d142a7901e1f9c41d890311e2239445483cf064e0bec1834287802e007c04280290242141c27d85e9054e1ef43f7880506d21ff43fc83c9050d0a9e00b8025017a210c46782a7106623b447080b300ea3142421c5d71b4a32c408388770f81201e00b801f010a009405e87f71186209c3e88f6d117d1fc68e9826b1cdd120626784810f770b3c4f687b9844a0a7461a4481899e04cc01e84cb00c222c4234920d0bf2018423481b90c5222ec7fc9103116a23f445388af090213941e483f70f9622943088c5c8903120416089928f1b0a4c824467d9f8609cc20a44bb87aa0f343ea40c7820e3cc201ec4cf007a018445088230ebe1d7437f82e9052e21b201ec4570c5230f401e80c70976235c46d849f0cfa155446183cd24761d543e88723205e01ba33ec0c711ae06142668f650fb512ee61e803d097620fc33e883f0ebe1d7437f881505324564171467d8ebe1d547ba8789018e244c2aa88f31cda227225dc03d018e115c31480fb0aaa47ac24c89ed018a134c3aa875d1eea320c25d867d0fce3b8c478467d85e6223c20b44bb907620b4307929d103d03ee26689dc818f12dc4d2403d807a256430689a5018e233c89688d6818f18a4063878d1075031e314912d106627b415380c507aa3ea444a403d81f6126461e8185099a18a411884bb06fe00f43dc867d107610ec0c284cd018d19f621d8499030a133433e8903018f031c169846b09d919f63af87551eea06143dd82d30cfa06da3ddc5d7082d1ee63148185187a126411884cd09760dfc01e88cf11ae1986307912c81f703ec2668231097503ee24c8c3d030a18a417b840306fe47cc3dc803d0cc2233c46b80fb117d198606388e507a21984440414b853a484207dcf8d01f5031e3079029018e175c1e8866110f900f646d87bb120e244c0a587c3026600f43f547b987e61ee47c147c391b6241c489883f061220523dcc2f505e60d941b184cd0a0e13ec17b840323e617a40e2816502be090c8e2827a8f1b27b433ec0c50cf9031e06388e08cfb22643f385b387aa3ea22d3c5d70c65133e267878d10be01844228629110621942d988630b4e0bcc3078807205116ce2d382bd0c46205c83e8ef30c8a16cc2bd884323c2214405b83cd1a09169e40b884d0b4e414c43285ef0b9e115c3af87570e9a1ee430245a78b9e141c27d88630bd221d4432860f2051133e3c6885f08ae0184422862905e61fc433e8863093e1f0c26887550f123c3c7ba887f102e133c42d884f10f23f0c2e7928b0b4e219243cc81710c612d44288e6d1085213e43187f10eaa3c3c40b84cf10b6118c43c884e90ff1e3442f862900c2211433e88630fe2205c24f84570f8613443aa87891e1e3dd443f8851110621943078fad1085220e0308c3d108921fe40b849f05e60bdc267885b096a0e8c1d285670152379c31b47c387aa1f0a33ec85f0cfa0f241e6914710a119f63f8885f234e005c0148817037e21e4427867d10b6048408382bd1b0921e63f887570e9a3f7c21f8840900f175c239885a8f1b0184422878d10c60af43888175102e188c259862910f62b343348851109e191c42185670a011e3642682f30f1a474c73788fd102e09c42e787f104d6117c14c8e950f8a199c43247c58bde411420b478d909a1e343dcc29710811e36426885b102e0c243f884692132477c432478591860f3c1e587d28e97229417d88a68e23131417b840309664772308c8230166229a194c7270f4a4a72077c75d1906) (ReplayFast.packedGroup 6 0xaf46fe4351816206320b6c9bf13aa05b451242e187ba237a16ac2d518022f4c54f8867168d0b56170866705a901c6783807102520d4216acbd305aa1a9c60142e192760b84582866503722f4c50f8a9f113644a460241e5a03a121c0f24665a2d22fbc3329253143d199617087d9160917f62cb83ea856b032c09384c308ba01d41e983270e5e17f415a42e185c22f4a16ac2d5180a1a645e942d58c3a19945e982d503ca2c1216aca9f05c2300416a8c0509421a7c16387c7168d0b561708c010bf2415c6019279257a0b5416d860d070a2eba170c2e12522301234cc69905c22c1234cc7d9143e2d0c1188bae85c3487450f82e1180624ec3ec8b0508d21f6c34c8bae8fb71f6458282c7153e24ec166862f0cd2187c06080b11a211f665e9855d18061f64353c2e1180900de3ef8ef90d4e00dc8a946998cd21c0c1f785ef21a62fea170c69905c22eba34cc699143e229c5828a9f0d32287c44e895e8d331a646008fd3160a195454f46998d322c146c48a9e8d330b6409f82e1175e45f484d893b17f603141ea8b831f522a7a170c2c505c21f6c60042e18d32287c83988ed11d61b8c1708b04914f226c54f489d852a2d1a44dc93b11362d0c5d7489b85b204fc84d80c505320ba437d8691168e2e0c03980b101d9226684e829916421eda194c329045d225e80a8bf4912b3d0c33e488f8a9a0baa0b5c469037204cc0b54883993e394c1008eb89103343c75d82171cfd203e169880e90ff0b64407c5971e2d1d164078e750e8a084c72143bf85ea0bdc1df803c90f7165c01e858a831705dc093818b031d188625f926886671244199862090f33c248c4413da1ca04f243bc0e1007921961878404883712dc20d4863826e05bc21c828c90bf008400980ba8f3f42e435444f789ee1e7a428c069232904d609a925e909f090c0f682888503145c7a5427f8912121c140827e908b02c483b484389424b7c1728fa902ea210a2acc6130ab218da421c0c51e1903be077911e902b129430782990bde425220fc2e50dea1bf47c88fc1083d203e3a28217043238d2402c13f05b2439a3fed05f19211fe62568fce8fe339bc60b8fea8fcf3c2485947e188ba171c7ef90c5069109fe13f82ba8fab12e41d447d38966463a1c8c47b08fa3b9c1c847cb8bce3f1a3bfc17d095a4acc77c47658efe31fa342c2050521043e250876481f306e4342403781f200dc08793068f8706fc705477f8efe399a3deca370372296a3d2c133037206c23c2c6f705c91dfe1008e2e8e970f9c1ba90b10f291b8e16c83e28db30b4c8734359853a05ba120c3592079082636c86e321b1001e07c80070482082229cc51503ea14e42a7463b868618ea219c483086616d489b473783e61cca004c0e9001101ee073807a80130e1c00447338a7646ac2c3d1170b0d09ce139827119c51c463688bd88e0b0d044c847018e9a3f7c21f46d7979a0bec5f24207854e070203dc05d00f5002600483410e0e1cdc103407b812201ea35fc5f51eb51ade2eb92a48d3f0b1c3bf463b806a1c12314c3db1e3518964178700818f1134063422f895208ba308c4ad1ea5147628e889a8aeb114c7c9455388c21b5a004c51900110f5e24e83d68a03114c718437d8966489a04bc62f012d029e053837c899f154c01e40cd8b060332176c4b90ae90036176800c898f12d4263442789524032202c4b925090ff62fd8f80878f0f6c8cb438d89560e3423d847917fe45aa1c6c4ab01660e44956872708fa1e9431b4369816612a43c48f7522d6063423e80ff18c50cf60bb92de860707bc14742ff8c561012168c26f22790a1e25a9180850b10e4965425f87aa421a117c3cf205d07fe58585d71621054657c81498bae2bd2071c59d078d01862ce813305be03841e381b708863f4201ec629007a0184117828702ee038c22b814911ae30f448982c719121f9a0a4c151084e18a401e822f050e05dc071875f0ea63cac0a484cd00c2066419e8c3d0ebe1d547ba845711b6183c27988c30aaa233c2eb928a82a30a1c071803d0c5208bc266819902ee1d7c3a98f2b222a070404b87d0829306641fe80970fee48fc3e840e3807a08bc143817700c2038c0a4815111ae203c093829903fe317c48141ff901e117c17991d31cde1fc407f82710b9e097c969924f05820a144894151807a08bc14380e302920bcc0a881ff23a639bc3f8827104be0184166904084d7086c15941ff8fee07fc4674151807a08bc14380e3029201840a88fbd0f86257c7cb829905fd054601e8287095a08bc071814902ee018417991d31cde03fc13885cf04d6097c0c88f970d5a1d347ef8151102a0b44142c38d21f105260cc88e911a5038e01e822f050e018417980e311a6242458d890d1f2e173c239836881c718a401e822f050e01840cc8507004a13ec00f88fd0bd2038c0a488d7119e1f442eb80cb1a7635e42708d6d079e0324461414991fa052418187e70bae3e5c58d87ea829323f42348285095a306c06488ed0bae477c7cb8148850b03240658017004a02f414288f1079e02cc66284e119790a1600b8025017a1f9c14288f08977173c2eb8473127512063078c2e86d31a7c48442a988a20fec25f832705510bf617985cf0bae11cc4194287904e0a1c1178061007a20dc41d82f11f7a20fa143c22f00c200f422b88271076))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf24512828b13e501b601881bb02da01b449d866922aa403c16a406d80620bb40368b0f11c63042036c2ed006224ec90e885510b22c340388ad6806f0a5403982e9135203b2018c2ed006200dc517848d0462280a035c7d707b21bca01bc2ed053205b4018893b159a45b401b82e90df21d347ef806b0b9e446c85b889680d719a4386403785da05b4018893b159a18bc01b8bbd17ea187c03a8f9b01621bdc37d87890d221f5c07a82d507a619bc606403785da0a640b6803112762b343178b43174e01d430f80b105d21bec34880f501da0f641e980c505aa43845da4031806e24ec0358a2f22fa27b451280c5145a0bb4400880313e6279405884ad052e0ba437a86f70df63e443c48f750d22427496f818d1ea6105c07685850b0605e40bd856b0ba200c40368f0680d70bb414c816d006e24ec03589ed018a187c05882e90df61a44076807316a101ae14c893b22fa27b4062806b17220ba405886fb0d2203b40398b5280d701ac14c845f0f8a17542e884ad11222e2444982e911321bdc37d85850b063dd434887471ea63b8c3b9856e80d70a6422f87c50baa17bc26084ad05d202c437b86f90df622643c4874d0d22064c0c6920f01e203b423b8537028a01d4039806b08620ec4177403785da1bb4517803714591bb617686ed17762d0c60846ed85da0a6449d86ed177a2e4438fc4ad05d22de443e46ed92762d0c45588ad16c201c614c845f0f8a17542e885ef095a0ba405886f70df222643c48f750e9a3f7c0c9818d1ea6483c0bc817b020a15a429b80708ccb0f4c5ed42ed82da4a445f382ed142224ec332917d13da2f6c06286ed04622f92376d25708be233446484ad0c1e01bc59c80b100e603b4345868d0d1e3e443c48f751fbe427496f818d0c6a05542c1858502f205ec08285d10baa04a4783466594222e7c332806f127602c45088acd179201d433486ed0182022c62846ed927628445668bc900ea19a41fa866f17b60f4c35ac08b1959199649d806f17ca12b430d817d10fa30bc05886a90d5e0b547c886910cde42745ed8b3900e603d41d980ec85db2f9c5088af5024e17bc1768be5159a37845e442ed94222bd409381770bde183c0378b39185e1ad416a8bc903760fc20b6c16d0e3e1994376872f05da2774501472f82da199438f87d90ddb28ac4ee86ec82db19945f184a1230a1d543c4816d027e0b642768185173e1f5c037471f8ab619960df88e50e3e1d2439786650eee2c2a332c09712761e5c5168665145d1e5e09388a702da12841ed879725ae2d4a453d21d181d1c7e3a4871f114e2752397ca030e5e2ee238fc71f24b628aa472c7490b2a43e482b88e711ca2752473c8e3145a496c5dd4749927628445f18af502da1d2476e48e58fb22c2a376cbb91686303a01bca03058a47e43d787890dda00da471c1990376025a470c5f505191d263a48754833f3c640cf850c91bb05dc617448182ee120245ac3d90001214e0bb817d15cd0f1e05983c6856f124424982b68fb73dd43c48e6c8faf05f433d462581fe4522199c3e9039238dc199416d85aa05b412f87db0bf222d409b862505ba214a312c7db08ae2a242fc88310fae189455847d7948a17e430a87d7257d22d63ed84cd137e156c544925b14891f6e5448ab3058a47e43db86ff05031f1c52c425f85021f6c099816d05aa097c16e85f910a716541db82a3853a0894147425f916a214c099866f05b224ec151825e916b214c2508b190cde24ec3c8825f9722097c60642a389420b1415184d507aa107c605489d827243940da489b816213d2429c06f0cde24ec12f8bda8fb705b43ed871f0eed1f6e250806f0ebe1d543c4887d12751c7e0be84a10586450a140c89b081e1d7437f87531e5605b426682d50502156c7cd8af5204a24ec0628853255e2f6a140c16d05aa226c207875d0dfe2274453866f0e3e3e6c20787550f1205f425081930fb63dd43a98f91119223345f38bdb17ca0a942e88637213a160c2c28281016224ea38fc4cd113a229c16c85410926122409f866f081e1d543c4817d094215ec45a819301520ea41d5893b07e60be41518c0d17ea01d438f42a38ea63e4430d82c50ca217ac15148b5927622a643e806e914f2c3c5a18af4913b103c3a98f2b182a3ed45f3489b82da284426682ed0bf2415c95e82db145a14fc2ad860d257e0e144ea487d82fa4b7a01bcf75006d1f7e062857c8fb7186c30a8c1085db12845088791145d05b63ed82d502da29ec544813705da2ac493c875d0dfe413452c42ed906220cc17647db8fb62cac4338b9e8fb705b43ed87bb0fbd1ee616687b88fbf2bd43bbc867158915ce2b987768fb705b416a8137059a1f7c58d829d134e21f443387da90fb0bb4433887c8fbf12843af87550f1201bc19e893a85db188c1668243057a0ff4159820f05d91f6e5a88d8916a51a9e0e08e0a82db13340b68a7b13ba26fc5448a4525ae2acc49d90f90b020eec7ce416d82da1a9c5cf87d98532166a397cb9f0ebe1d4c79584cd037e2b9c79f812702ee025c5de8bbb1276187488a8f688d4f05b426689dd081e1a9c3ae86ff1f351a9e20787571fbe2bd4093893b20de2ce234cc29505d105b62668a0302da28b44ee8a11099a06fc04b89d482db13344ee8a11099a06fc4ea8665145e43e42c0859d02da24ea332c2cd058e) (ReplayFast.packedGroup 6 0xb6444e467388c219b2212c01d084a11842578669203a181c47d86728e9f01d403b89de8c5b0efc8bb45658c5a15922bac0e1101d002601a800885a309b4168448385ea1e9208dc4a70ae9033e232811a819b033c06644078906101a363c4a91d1518fe7ca90a08c070ce492940f783f603da02ac51500a91496034899e88530b24214434f895a0cf20d9c927012e245a086cc3f04ca1b1a06cc5bf0a8900767d7801d021a03643018117891a25fa06cc10d003a045c30180d9052e05dc2f78b2f2172434c3b886a9169a03148b590e11691036608b80d90039045e08b810d003a06e4301848d15d5043600e8117037212bc31f88f5021a30fc2e784170f521bfc174829715790436256801d0bde045c47e84af187e173c7b08063858200be2578c3f0bbe179c08e8461098a100409b829d04860d3c1ac8c35005e1eb40318f56803b045c0dc801d095e06cc58a8177187e173c3018bc30586149408641b3803a045c0dc860303660a5c5658785166106ce3a781b3112e0ba425686f70f120cf45b341b395da18540d98adc8e9f260444b89568c07045c2fbc8fd06d312bc2308137187e047414e85e70bbe0d643d6819f84860b3442783fd033e0d3c7ab41178c0617bc2fb81170e9e2d0c1b4897e8f8b117c3a68fdf223640648a4474f891a281a301c117003a26b42fb8bc302fa28d414c82e90dee1be43c4860322d61c42301c9ad1fbe180c5ac4611992209c45b54603895e11841a58bf922910da614c82e90dee1be43c4874d06a2406497a40d9858e17bc90c906905c603fc37c80d91fd5045e00e85f70fe606ec22f8299095a11843fa8b430f8a173c7378feb05e6045c08f83690f922014958889886d30a6417486f706d2183c14c81b308be1f142e78feb01fe1bd437b86f91f223dd47ef8603213a18448a4814d0a6e01d43a747f585320ba414c86f70df24bcc3a68fdf13020da436887f50b9e3fac5b580ff0ff345bc5d647f585321fe485b80ff202a32445d647f38bee00743f987f50c7e23d44e547f594121e144ed47f38bee225430788f512360b644798a010fe627fc19489ea8fe723d416c88f314021fcc3fa84ad08c20a1c4648feb16d6045c4fe880511321ab42e38b2513bd232647a85cf082e1ea437f82e9052e277a44ac01d0bee282449492f30e2a0b644798a29112a1b4426b88091439225605988c890132c944f445f78bee06ea2c5cf190b164b0a399c56d11e11a164a582ee8bef0b4c479803d0bed18ae97386f685df06142578461098a1004121813f059e0d3c01782ed8c562022139c297138d077637b92e105d106ce17480b111f106860d08a3483130b4c479411387661cca017c1dd0bf61a12011c18906f23ffa00ec11308c20df4257801d023a1b741ac401d8cce00bc257811308c20df444a86670f42148c01e82ef003a13f4011801503a602143f881b3249a16dc2de827304e20bb21acc13706b123d648491f8912f4bcc16188968c071d348ad90190c0517de47a834f934e24047ca42ef85be16542fb834f05dd252e2f392c692133e449784249849202ba480c26312010a1e08f8286920309947f548c98efe0f3c46440e38bf2038a47dc4af08c217948328c33023e045c27e8f29092a201247cc8ef0ded23d64f680db01aa061416c813f095e10042628243069a177c2f388ea91e703842cb83ef1e2d18fe2568177058e3e5c30785cf1fd603fc31f48f1895a02dc745867a8f0b0b0c979878491df12b43c48f751b22318a476c2d91d5514363e5850c91cf0dc447347a589f6141c3d248eb87fa077678c81dd0a19067e1219211059a07440cf48cd924e23344bf48e9927607c412f48e78796412a472c56d016e30bc7d6847b2505046e08d8286919b0b0c62c48c98b9e1e1a456d27f031922ae3c48f7518f645aa3d5c18505a61eaa453c0b31dbe4bb23d5c68321cd106678c87aa86270c4c20c4899891205d481948978dee0b8a1e0c3c10079224e3ed92e28cbf0c4420c44d79922135c5b54431894e10c218cc57b0c0e10dc44483f50962072478e87950cbe0c6487d45d585f21752448c17909c91b2e22783cb0d95107620e80ec814311a409981b9053a0b64849915f134e038401e80a090f715cc85a8f5710b30fd42588573216a00ac043820d06f20aec69883a28dc70a743714855a4a21cba409c59707cd12fe25f90f48bab0dbc1d142778baa09da401c2bd202520064a6894b016e1dda3f3c0b30eed1e9643d82f7227e00f23cbc21919a91dde3f3818c8e3b1c7407641818b9e06023b9cf41074d1d2e7cc807325991d260bb82c70cb91cbe17d8eb08d0f04cc16c828d051e09140f6918281a71a1c06946f3858e3f72376c3a707520c34853465f89621d2a32ec89b0c3d18e640992928bab420413a43e787ce3d9a2e8c4a70ba10d461a8861e8ba318e471485008adf03846c045418c421eba276c17508ef0b642a04431994e42ca208d15d08210ec60c282d309d90df6333860685cf113c173409381260d7216ec5f905ba4762145c43908760a2a16bc2d71f950bbe32f865d088e4bf216bc2d7088e426a176c88301450a2e32d8495036106be0ea8015004e073c090827a82f312240d7416d81f212243d240f38c5e187a036c07507a603ca018c16d252200c4176816d127606ec03689d511c628b433482a706fa)) (q (ReplayFast.packedGroup 6 0x173c0924255803a00c4050800d007212cc0dd8255070e0a644e5866922ae45540be861b23f2274c2a089d0870f0954050800d0376007401880392062251c4e58075020e19a48aa8f4515c5095614f80a1001a06ec19c801d006200e4317866922aa095430f80c9020e02c4400400d80721574006435182fa186c2a091f8825b00e4317865d05ca11f407eceff0de9003601c80fd159a007401884a70c5e00340be8b43058a197448f400d80722b34334801d006204b409285cf0e1a25d4451800c825b00e4566866913fa1a04096431982fa3fb207ec48d007219a400e803101fa09540838299024a173c38680c112ca343c665826319fd095601c8acd0cd2007401884a7025a246c4ff911301660f6411e83ef14020c9c78087250e56171c39e86ff252a0ba211ecec921e6347a096c0390c5e187c49080c881fb00e4334801d006212cc2bd868107ea181c18c843b025a049407e85cf05822c7c24884950faa0e8c85681b6825b00e4566891b14020f4c045874f000104ae81e805102d5028601c8fa5025a02844ab87e90fd61b8a050c12d014204aa0d0d23510ee0f8a095c01d007204ac25384690cd22b343368e710e061b445768b0307de02cc17d8b090ffe4542096c0a1003a00c40968981125200e45668997086a258a096c0a1007218bc30f80b1003a00c42538acd025a21f435686af0b8e1a4439381a105321d2a0d0c039159a007401884a7143a0684368924307b2053c1c780f114520dbc062929683432b3450e866906322024514412d803a00c401c862f1412041c14c83511f721092095c55d161d049625387f4814300e478181171fa611a405080390c5e255c30f80b1057a188c2598669159a19b4381870d0c8e2c0c36883c90b9e0e5208bc0390c5e3ef4334861f057a08c4340870b03763022064c2bd0cd21a048bd40a1807200743e480308073032401c8655024a045c06480390caa049416380a104aa249c14e87e50fc6129c0bb829f059a090c1ae89611e461bcc27a8297025604b408580ad25423a2433a85d30cee08f2092c0c900720b1c05084a70caa05dc32e40a1819200e432a801d1276028414b8b508143032401c8655058e17bc874874880730494050801d161a129c064895500722bac0be82c50cb900e609280a112aa00e414e801d161a114423480c90bde0b34121905b15920a5c0ee82e90b9e1bdc37c87890e9a0d4430480ff0a92153413d8b011e6a04a61fb83628143028401cc1250072255401c812513b2218400e800d006100e60928759003a00c409280c9007219340d08b43116600344bf4039830a27b48be80d5018a007401884a708a2049406485ef06ba0e1c49387e312c2268408381290ba6176417486f50dee1be47c887891e1e1d347ef915b200a06347c7843f0a96193c01c80b70b0613aa1c3c12506ba007401884a708a203242f780b105d2077437b86f90df61e24391874d0d220d4430480f101da03fc083840b0a920f2403483450276202c513928d143628842338688824b049406480a1070e0a5c28c851b1326169e1628abc8a3700745624519819204940508387052e0a4c09b84690c1e12b42f7801d059a2b1422885d70612105c17580ff0f4e15240b7869320d601a420682f90486416c4a180a3016203d41e4833f06c62b021c3c13708d2183c25685ef003a426449d885710b60a748188f7d15ce0b04876824324ee0ba41fe828d15ae1bdc2fa80b111261e240c982d5031a05d407f885906b10c2622885d708210496064801d00624264184827301920074018909913260b14160830905260a5c28d89de81fb041c33c40c9a52203f406489ac81fb03243f980fd024a175c2539291259e2602092c7f30bae032422881251f7a0a741218137059a258c302828c824b03f40bb84c30fe63ef4184881113d227e414b88930a3103f694887f3019203f4092838681fb1fcc18480fc8ab31e9c83586bc870f11a44ab898103721a5c35041258fe60c2406480fd1fa6255a07ec92901934a4409280c902ee1fcc2538b590c560d72064d291024a238c3f9880f019211a40bb8137116e130c07e8519166103263f9812502ee238c234813701fa1b441fa80c881fb11442eb8f1301fe129c455916b0dee1a3435686b305d21cf43d48293081a169c0b7838710a103263f98125059a238c22881770bae3c4c07f80fd026e11a40648359053a090c4d3927707fa0a342fa887a8a33175c14b884f08a2175c789810b094e0fec17481dd0dea1bdc2f885ed1e1e3dd420685a70ab21464275484f852e153495d82e8901f175c25392ce8ff301a41ac47f5820e0a640944125a5220492094cf49085e4342092c12502522c5448989110dc504a609287f30bae04a43fa8aed0efe02c456e47f588a2175c0948137053a090c166828d159618162f5829703bb41b4302412988d206e488186d101661dfc7e988b911761b8a092c7f303ba243c51a800d8532041c25384510b5e0ba4217812502521bdc37c90d10f123c3c7ef8ecb0bb2063408d814d068600320eec4a70bae0c240ee87891eea18d423e92df13f11fce00e893b25221fcc0bb801d182212b45a98b910c570a5c31582e88fe74a4400e8031120a241c3718b0e82f305e407c47c9803a19a47389053161d1e961fa82a6884b1fe4504401d803a21a421247858266) (ReplayFast.packedGroup 6 0x3400e814313ba11dc0ba845f05320ba437b86f90f121d3433d8bb116d603220ffc04d0745065e00e800d032d06ce00e800d172a2d0c5b1419796262d0c5744135a11600c2096ce0b003a0a646fd826104ca098c1278dbd1c5a36546f5851f0b8a041c08085db0f0608fa050cbbf012e2ba2023c54d25b90076050801d008e00340e08135036604b404b9057032d06ce3af87550f12128443e83ec803b028443381b302ee0074050875f0eaa1e24250895b25be028a0d9c01d008e2af443380a0826b0074050875f0eba1bfc09a81b3052e43f417241b3826a0074050875f0eba1bfc43390fd05c504d600e80a10942011c4338acb0f222af200ec1ff003a0a7409b81b30582090c1468047001a070409a41ff83660b04050875f0eaa1e242508047048a0a5c05181ff159216344a1817525bd07fe0238245052e210405181b3187a07fc00e829d026e0b04121828d0bea0ff44d380a10ebe1d547ba8789251639b42eb85cf15862b142c5831508e509162cd80a0825b0284023812c83ff02840238867159506ce050875f0b721d7209ac0a1003a4b44878412d90ce250a050c047014204b400e813503660a5c163800d038212344018b2c83670074050812d026a0b1c2f78047001a40c4171921920d21be421080ff0e9a070414e84ef1bda11ac15e80c8826b0b1c32a864d001a2d543358297053a40c474c82cd177d04b60068047014200745638297053a04b4585909916220a5c006903115d20af41669042825b0034023801d038240e2050c12d20ae028400689aa81932ea45be8b2c814304b482b812d001a007494f84a7014203249308177001a226c5ca412d808e00340e080c9012e028400e8c13177e0b0c14e82db0e322d52064c047001a070400e8b13026e0a7481c82db158e1b3414b8ded04b20e646fc861d03fd0286023800d038200748768137053a090c58d82cd014249dc146890d0c460af41ce863e814330f458980971825011e00e80c9025a028402384a10f22219c4ad40a190ce1d7c3ae86ff008e320c3aa878909421e44099886d10d60b6414e81b3014602c4421813507ba2ca2023c23101421d7c3aa8f750942065c876856f007a04cc307928b09763c2c2e7893b08ca047461f84870f56011c1ac419790ce2582050cd81018a15bc433875f0eba320c37f87550f1204cc05182e910860a4c1ea83dd014211ac5a0412d8192007409682970f7600342468b2c825b1eec096800d206222c2096c00d0c9a0a743dd812d10d20b644d381b3001a17bc8188b2d12fa065c5dc82e908a21be437d874d0d22182409a854d175104b6335896c81fb045412280ae81930074064812d01fa219c4b1875f0eba320c37f87550f121284099884325be0b941ea83dd05d205d41608293036e031407080a108d62fca096c01d019203f400689ab001a04b4118929f1782129c43e87890dee41345ab41b3853a0b640998119022a1a1c3c290e52306110c0af8066826b04cc09a8f1500d202043ef80ec825b0a74006866b0f760afc2e48e94822f061436c40c987da007406480fd853a0b7416f8133257a125411281b6819300345ca40a1816210740c64093896a30fa01cc627090e21d4232811d0a19007600e80a10072024c433891881271d7c3ae86ff0eaa1e24250809325be0ba40bb82728127272432a8092814300e400689f5124a275c0588177058e13d4172846f01f900e6006803909421d7c3c887550f1202844f5891b09da4b7a050c00d13b900e600681c5091a3e0c502401d801a071401c80c909421d7c3aa8789022e00744949057036500760509057003a272c43e89c8822f03243af87550f12128401c800d038a045c61e89f9067a276a08bc92920a606ca064c039001a28cc4eb85f920aa007201cc00d038a00e4250875f0eaa1e2406487dd1251032600681c51f06156c050c9f910fa282201cc55b146500760068199037e025c5188a350ebe30f495e82db0bf2281c3068384801b04b400e81171276129c050800d02ee066401c848d0cd22b340648125054e25d44b2897712f20f2417d90bd032504b601c82bd001a028416382cd20c5045e00e8117025a079e25384ab05a904b60068039014218bc3a441258cd20fbc1534117801a066401c80c98cd21e92050c0391f4a0074064893b094e1144050800d02ee066401c862f130219a45668671054e265c49483ef07ea11a44d1899d08620bec07f835900d213c4385861e819300e47d280a1001a05dc0cc8039003a19a456682a707920fbc1fa86d122d6013c35486ad181a2edc5f986bb1e56171c228867105f60b9c8878a2901fe10b42348fab06b1028601c80c9052e02847818962819300e400e811708d2028449d8f030cd22b3433682bd053a49444cb81e71339028601c862f0c3e02c4064400d84aa049423480a1001a00e400e8669159a19b438183ef070e04b45708afd06a22bfa096c0a1001a09540928469007219b4334870307de00741c383fb094e0c641ca829702590c66260894f129a251c1b88318825b028400685a702590e5622d84a72062251c5718ae501660bec278807715790e1e49d8ae710a6196416a4255824a11a4050800d007218bc336861f01921e0405b894c824b0284006803904aa049456689cf16862b82092c255003a00c4050800d007219a456689cf0e1a))) (q (q (ReplayFast.packedGroup 6 0x3d5c2e1841881d719a433385b50b7616fc18585a900de0154005895d0d4236d426f80c122660afc59b80cb157e0d84169909b0e820c12005c537040207ec10180eb1a9a34fc6a285570a1e086c6a081cb04c60afc694829f049e09946a18d510b8a436437486770ed21b6c005820a81d7080c10086a11cae1af47208557012a098c15f8d97053e093c132820b1c7a082472d405580aa03ac1c5821901d225740fe81b2843332fc10c8d7087173b3c10c8d16836703a41d9898d131e261c3b18f77130a01c44c184250952116c08e81b281d7352c72a8ce71cba0ecc074838b130e1d8c4c240558a6e1b044ae86bb0d2e086c361851500aa03ac6b48219197903ae1a280eb0a9e152c65b405592ba2cf435080e51a3233b42ab856d0e6e015459a80cb06722afc1b083048d871b0c6a480eb19691b0e35080e519c91aee35d8213042a33043508d188d8308040fd86bb0d7a1a846a0821b1a7d1af671c821b0a491aee35d86a1196a085c6a646bb99ca085c72b46a181d20ecc1a289871eee260a185c5bf0b7616a43338669061609bc1368f351fd60d9c03882610d4203a46bb8d2b0ec235942058bc88d433b4476a8e9f04060db2038c95d131a263c49d89830bde183c22784a500e10c2e03785bf0b7616d42d4830b1aea35cc6b58d4f0d76085410083451ab62ccc04e8b2306cd0c2e33486670b5216d42dd85bf00de0c2c1df86a101d2386c7698e591da2137c060821504020afc73e885f001e3a0c106802b0d1201346548b32861725744c6898f18fa42742f7821b0f621d341858ed71cbe0854742430b840608042a686191cc2260c49d856d06ce0c2c4c246a18d42257463e821b0d7a3a1c67a82191c751af635e82150402084c69046bd9cc2085c67446bb9ae635ac6618d4f01d608044ae46a181d2039468d46978d2e33cc0748cb88d2f03940758d568d27049c22c90008ceb19d4624467f879e0f6c5ee465b8cb620d233cc00d12b919d6642821318f119c66cd840b1d6d197603283628cb7003446843c185ea0bdc1e0401980323baa32cccc91a06102c6864655966a44cc59b40bf8f9a261c31690e1004202fa315c2191a1d003e00780190175189e04e91408c1301d463646059cf62d7c68245f5843a3a9a2edc98d00ee2f320fbcceb19f207dc62445d9890e3d422eac48921dd07e60fc8e948ba7070417145c9838222322dcce731d26085471f434186823abc1a28c9286830cfc1a08c968b5f31e464c82151909166e2cd87648b4f358465d82191a8d168e7248ea9043234022cdc59b03ea07ec63c459b9c9e325c0f98e668b1b3acc72682191a09162e21a8a8c8abb070c171455b9b5e34d470180551b85151e7f181b687cf0f9c21b919282f306e40bc45399cd239942058d988a4310dc2a341138aae044a182c12d13c100fe290803f060a488c29c454ba1461daa1c4c33f060a488c8d840b98a5a470a048c09101ce0cfc1c485130171150e3b685418d864c0a28fc92d136201d4529451b8c1e0ca228cc489090e0b7c864865a82f304cc0bc450d923a282c03b89e089eb405c52e44f1a02e2a8a276ca41147e0bec52244bb858a122a24acaa505f62a6a164c47514e60b2454744819266032c54344358bae2a22218c4a91ea51096096891c8843173c94d43ed87da2f641618bb2883b0b241638ba287db0b1c1648b9a87bf02c405b899a864309bc13691ae8007222c1d183a9009a0c8427c8002824717bc3078122873b00147124399801a12ac2568bd6872b00345f282d509022bd21c3d1c115e10b2e823800d139a0a7c23d82cb13da1bc406287071b160c120cac4a722461d0c39e86b30f46065423e8f0a870b0fec08d85d508fd0d462eb8a10867b11a41734319973e175c5d14315895a34da181c00d17da1dfc5d242e78266168a171c0051c0909ce70287971b5d096667c8e3f04323a4a020c041211a02ea12ac5fb060509366c3834e848b003405880b7130908fe35987a90c61077e00680b1131d06fe2b686c68367183c7f58c630b9e48cc3d14197a1724bc2096c0c912ba01e44c140c980ea01cc59940a18bea093439440718bae223a00ec4ad2055003600e87d9001a17e4050861d003a01c40938177053246ec370400d8142003400e814300e206640df812702ee117c14c86e1058e49845ca89ab0162062c2d7803101fe12dc15e85e521be0f7c66a40a180e2003400e8143033206fc04b817706ba0284250875f0eaa03243c492df187a2332050c0c9001a01c400e8143033206fc14c86d3187a0282064c071001a00740a18199037e025c335812c80e301c482b801d0532166c038800d003a032414c8ad9162230f4574871f12a501c60d98071001a00740a180c9037e117c14c8b13032e17bc15e8e0b059a090c81a81dd0b6a482a038c00d003a050c06481bf053219ac6fd8e0b04ca098c15f824f04c238b46ca829f1bd636f42e28107020a43640e6851f0dd21b7c33f86c10bb6077c982886710ba2c4c0388952819303240d9c75f0eba1bfc7cd801c8193003400e81430ab6003400e8143053227740648b43047e06cc23b817505d21bdc37c87890e9a3f7c33d9089180e00c42f28b6b17ee10fc5ab423f857e04d633585428193003400e814313ba06cc5e085ef001a00740a1847702ea117c14c82e903ba1bdc2e78789026a) (ReplayFast.packedGroup 6 0x239207bc35f131901b60dc846902d6098c86d403783d2050c00385bf0b7616d42d48669044a087c15f80f71f0619a415f86670b5216d42dd85bf000e03140f48143044a087c07b818501c2036c06a8229053200341df84df03560ba437c85c7006e297c4a081b306d6110c355403785320ba437d86910df21d3422f8143001a446c2e7803712de080490882430522098c2218feb06d62a9c0368a94840300343df834d004500de14c82e90df23f7c3a6800d107224fc52e835d229200dc21f80ff016a2a6409d8689154503de15f81bb040248441ce800504ca387c70c8c711c4e37141a2851101ed07a633486670b7616fc003820b001a0314112822901aa038415f81851fa624544e189c5136626f43078329137612c410a81e9036108560068fd30fda26c426f879b13724844121868904c602ba105c1fb041308940a582be83fb003452e8a49052e0b1c7e68f7883f700344e188e3135d07a621d84e481d3175c12640d380622a2204ac4a51e15016648e893303761514005803080af27144c989be804700344a0893f00ae2452003c023001a19a433385a90b6a16ec2df800701a6137c26d8059012a297c52e81e3058e0b1451b89ed149d025600082bf012a1d8c2ba800d052e03a417486f50df23e443a681870e220f6454d4095801a0a5c17486f50df23e443a685c7012a06cc4f6818683672ab45928a9a830f0a5c2f78b8d001a2a649448a3e812b24d4808894080b3034c2628efb06d607ec1b5844506ce0afc79a8d7d057e00040dd90ed00b20254006829701d2061c0f48c54830f039c05f8c4f076629a2074c00d0395034e004800d00020afc7fa8c7318a60ecc5568aab05e2290a004c0090789015e40a893a804716a42df800700ae25740118b3300020f641e9865480af19a433385a90b6a16ec2df800700020afc02b8caf18b60ecc0698c6f09be136c0749133178e2a1c5ef8be1095a183c22d85ef02460bac5ed85cf069630fc50740e980de0304625824501ce24ca069c001195e316c1d984c51df6119c4c380e7189631bc42f84db00b1015e33482bf00de001c2df86670b5216d4011805701a644cc2a68a83179a260c5e380b101d23f4c577834f01961c72074c9ed0375034e03780c10a9a2a0c5e68983178a02c42b68c4c80af151402b910308d215340d9829b1415015e03780c1188609142a68a82804719a415f80070b7e00042d485b50b76131477d836708ce0dac79a844500ae136c01190ed030e28640dd402386d60cc4197836700de00041df8059012a02fc0698a87126620941e780231509034e12280b107520c3c3e68a62817f31146268215188d02561b5843d03a6083410782b1055e1a248b2405986d60cbc1b383bf018239f4011c30d0aca008c344405780de0fc40608c43048a01565438933079e2a12005c5d70ba100261e18437090a1392003c5bf0b7616d42d486670cd2002c003826f00ae09b47f58f3506ce098402a829700110156006820305d21be43a6854d01a5002674e8ea31abe3a840048e9a800f002c2df85bb0b6a199c3348055000e015e00682bf14be297402b82f108ce0dac51b844503f63f62003c2bf053e02fc02c8d671d9e3954292803303fa086c74e8e8104c6093c04a82151b42001c7464059857e003402c892f01d20a5c0f48d5e80b327b402c40bf9fea080402c80be8403003430f809714710166006805901d2072e4a0893f05e224aa02ac00b001a16fc2dd85a90cce19a402a80a300ae3bec1b3846706d60be40fd81cb0401015e00682bf0a3e297c52e8fd300ad08062a283f114b229544968a5d14ae11442eb80b5221907ee00682bf14be29740f182c1048607a482d41cb87e2295449683cf14ad015e1788a3680ab002c00685bf0b7616a433482030402015c1a2805518fa39146a7821b01d2072c49a40578402080c2df86691c8207a41008db480ab080410181fb001616fc2d486670cd213341a2805500ae35140f48d2c81a72a5454d88f71531015e02b80e9076626544cb83e105e2034c39a40559df6015469f8d450436072e0e581e9857e27b414e81ba8397119c272827f057d015600680e9076624e2005c5bf0b76199c334800b04de09b479a8feb06ce01c40e58055167a2cfc59c8b3308b6129409140558bb601dc5e48055179d072e0e5836d16660d141a18ec6839701dc10181b397922f3c5e680eb894a175c228905080ab1294024c4510245002e185806f0b7e16ec2da85a90cce19a402a800b01d62cf40248d671d9e06cc2b68b34809319a433385a90b6a16ec2df830b001603ac4ae887100de01540248d4b1ae234e410a84df01823564899885f013a2cdc34483d3166503ae037805500b2012405fcecf1caa149410a821b1d0101666a58d7103e608546aa821b1ab1012607483b3017e261c02680491eee474c038400b8cd2199c2d485b50b7616fc037830b00aa14dc00580eb0066072c1048d69042a355c10d8d5300b207a42a086ce8413145401983450a86153a0e5c0c10367257443883bf22662cdc0658abf06c20c141b3846706d601342228331057e217c7ab86d881d719a433385b50b7616fc18585a900de01540058b3d10e221bc4398537077e13140758d491a9a30841a285570a1e15b4599854f1a5a2cd41b3846706d60c343b584db009a0cbc1988747057e)) (q (ReplayFast.packedGroup 6 0x64333866917da17bc54688d7000e2be44c680590962440c14f801b02ca056c5d184a717ca1eb44a5813d85da067a02cc0190cd22a3457c898d02ee199c5f6800700d22f5c02780b322d62f7c35486af07de165c14e90b90d222e8c166824320b62b3c1e2401b82ee11a4333866917da001c0349103053e05945d1806f0162064c357869104860b3482d881317be032c076401989ca04f40d789b70cce2a3c413882500b2001c03781d901a61184257893300322a14254856d1ea61e9c351822f150e0bbc4f680d70f96017c82f4019827a01640d78007136e13940ec80d3095e11843d68185104e20943088019010a3f8c00d86d883b3199c5478bab01d506ce0038611011506be09e8667151e183c02c810d013e2a2209ec0590cce04f4272806f024612bc230800703171eb492289ec824712b406984510bae062c0f48123082e041c2a487a70fee1a8c83581af081a283417c82fb1416119c4438a0f045e24720d7c4b106fe034c2eb8451030a12b40cc862f01d607a4091801d082e0a4c083810b0f3a1e9c0d786b120d6103417c85132452283c48e80b10596064a09ec667021a3f4c936809f1196233c371409f837211a42ac809480c73f843ed87ae80b3016451e8667151e018c4db812708be183c003806900de027c54284a90ada18dc3d381d91756055204fc0590cce018c547862f136e09bc06984af08c21844541834b14a1018e02c8667151e28f4413809f095e30fc2e7813d150a12a4362879d1f2242e47f0806314e504f602c8a3d0cce2a3c04f84af187e179c2ef826508d2001c3d688272206056c09e819f14e504f62f78771018a4384240409f88d2183c21a8a8908a2129407581e90246025414980ff0a921e743d38f91217241ac7f08a73081a0b0452884ef04860be42a684e120b60d8c54140598cce18bc0038059028606ec04f8afb04de0364018409f88be050c256806902ee049c7eb8fbb006203fc23084af0a8a474c3e59103063d016631780591292273457d809f095e30fc08e85cf23a60be426382be813f016457d860f139a0a74234862f095a052420e801d0c6a11440f4812305821e9c07f854920d613bc20684e105f20afc121905b06c60f84038c54d157d0166256800702ee13940378059131e285c46d92df0d5a1acc39e87a900e20da45f3407188d201bc0ef84ad08a2175c0ca840d0c6603fc17c85670ada13bc5ec84e109b60e9c1d190b5013e02ea02cc60f09ca01bc0bb8c2f00b201c409e88c306d101c6257846104fe440c0dd802f187e0b040d9405980de05dc3178059048a0e542eb831480b3183c272806f048618bc25683f504f6007431a824d05821e9c02c893b20d611a414e84510246416c03886e5081909ee1fa8243000e173c1a88469053a44140af827b008a3cd48e2814b059a37dc78844e58c5e0afa263c06f0162183c42484ad000e01a447787150f5e0c5484e817511ca160457884c70c222bcc1f083d3064e116c1a4434397362bc41a18bd8899f0b545f88a6a887f260c1a78aee821b04cc0dc84af021910f6006882c884b2304006882a883b2bd40068a44883325cc006893088232524006892a87c32bbc0068a3e8677260c0068934828f0fec25280eb0bae07a404a8123028e1e743d3901f20d60cea0d7c4fd0a1217a40d7439d88d2436a1c5cabf236e2c9a1c2cbed083a2be21b5cf7501290d163b9874486871e7c43e413d939a28340bb873300dd04e609c813c8563129c0f5c2b103d50cc60068711065f40c453b430d95360c2e8188a74860b00344a09031126106fe48e80b3095a183c0df806e85a323cc50742bb951a041c037898d016206343568fdf22922cf2158c6ad0d661cf41c241bf91ca06fc45642af823a0d6214fd0d30ee2438c5ef427f87ea133c2cf83be84df117c136860f0bae07a404a81070f461d345d5911a84db2a3457c8177094e041c09381910d5a2ff48a54261a4621a9411741678946059a12bc00d135e20545224219853200348188f8314fd08567ba929c841712a416a41e988a2175c252841082e70034524893f058e003441c82bf21da194c17285810dea3f3406280cb15560d6408c862c82130a6417486f91fbe1d3437b8f751e1e117c2eb84a51ec6186404a90b70c6618c420681090be217b430990150ad613aa05fc00d138627143f687ef122a26cc0c4860f137a0ca44dd89ed018a035406d89b1052e1e6c17489b90dee1ff47ba8095137d00de14c800d15722924093921a800f19a40b980071f060afa003c66902e600dc00385a90b7e0efc2dd85b50cce137c26d80be8367173c00e40c9950a1adc54140bf80da031411280e1057e01bc05f80d301922fb4547818b8016285a064c1b3031502fe03780e1043e031416881e904021a1406080c9060a2cd452880b3017d032610580b1017e032403b8a0a84172a1c3cd8a828403257448e834b130507a61b3831105dd06ce0f480d283172cf450a898d151a2f7c14d807301621e6c0768bcd0d1a1a3c1b38f0f0f8a0be408d80d282e700dc00385bf0cce19a40d98545044a08a410f82bf00de062c23484e5090e122415d8257049e05ca0c5c0d3031601640f48a8f142e02c4083819483d317bc30780950f461d3430c82932421062e59e8a15131a2a3457c829b0162062a0d9c0070cd208240dd416b895a) (ReplayFast.packedGroup 6 0xfdc2429107000e03240068a4b00061b4455683cf019608246b7418b959a00340648003030e062c0d781bf891a29ea0d7c0c9037e06bc0ecc4a3001a175c90091ff147506be00681ae837f001c1fb828283170034064818b15623f4c0d9418b800603240038187203a0fdc24282830182062c05a8d1f220e0f3c0c4418b801a0d741808a38831300340c083011485061e006846915460b5405785d702470c2407591ff01fe0a4c1738a408193061c09180c913f6285c4db817d0006283405984ab0c36001c8b586a91f2242e483d89cd0582030460f84bf05a1048e00180c1030e01bc0648123000e06245ec80b50316047c069418b974a2a3c0018bd90d922b345e74189800603040c3806f0192048c0038189016a062c08fc7a120ca1794480811f1cde349c67f83571a45062e0038003018201bc05a8c1f0982117c06984a30316186c56681bf1506041c3eb817d0d521acc3be847f097e0e045e383ef1a3d06fe03a82fb18a240f468a418b94e6041c3f38acd1731062600180c1030e01bc0038a85048a07640c38003150a03245cd817d020e422c3568fdf22922cd20c3c00d0192061c064812300060a64198862f0c3e02d4060800d000e0ba467f86f904ca098c1278d27199633dc28e8acd02b601d41ec87e082470afc064c18b0006001c0648a0d142e26dc05982bd142a01bc0608cdf037606fc09140c98312062c001800700de03040648bd9151e02d466f81fd0375032600180c1031601bc0c4800703be15b405a843119be1e743d381bb1f221a8c835909d045e16040fe8a8707de0fac3d080c901a507f62b6838d02460f243d041df800603040378007150a002c12281d981a6240467f829b1669062622f818b0006001c15e8a8d17ae03040598cdf037607640c4818083b3001c546800317ae02cc66f83cf1a3e136426e901d179a01d40b38c5101a61b7413887868317062c001800703b218bc4718207001a077c556883d14e204241f787a11565077e00681fd03bd081e00681fb031226f20fec60f001a0a6424582c1003229a44798a388033006417441df9482062454e41d98316003415e8aab138645f401b418b857a062c00181a383460a5c592869505d1068e0068a5514be028c28d8a5c83170af40018007031640741fb84af03460f3c0d1800d0182347c26780b5136629c440a835c8347003455189bb154a205416a418b801a2a4454d8a990c1e0ca45324003800e000c2348606830f26d44e29031052e26c20c0caab001a2f7a0a6caf9001a292209dc031156100ee87d869a800704ec25880070cda15ec1fa9155086e081c00181c9246e427c78e4003800e04ec1fa866d08c212c4444814d01a6000c2538681007624745058a0f13f601bc43e86ad0b8e2c944f0403b8af6041c01d87430d66422c0c6817d01522e645ce83a705f225cc193807507a60c1a01dc57b0236140417c818080072a0c4db8933150e0f4c3408bab126626dc54180750af6061c03780030075061e03a857b030d0536006800722aa04ec1fa82070cda10e44448681029a26d448a89b9137a0f4c0c58fb31389062e16282d91d850536003813b0d0245541fa82070532053483a8304829b001c09d915507ea081c33684391f660a640038681001a19b4230888902b6062c818814d14f5062e0068aad07a601d4003866d08c20fd42bd862f0962222430f80030076061e3ea83a301520be407a87e10d1d00ee24883790076323c0ab8344829b222414c815b07ea0ba403a8299001a15ec37a86f91f221d347ef9015029a10bc85b920f0b9e102c2a48b1f0fc2170430683d30b02193c556415b801a0c3209dc2bf000e45540dd8607087610e44f682cf0486089414840ed9112022a06cd0c31efd02fe0068a7f15722d0c4e1406580ca3c72057c4a50415006610a86f6800f006400686670cd202bc55c81d9000e250405f8a4b012e238c26d816502b6003441f8a7101b20da455940d9801a129422885d701b20b9437a86f71e563c3c7ba840d012a18cc31882f908fa159c5528ef10346032c55640d984860034160828d0bd61fec0ee40bf803200343338669015e2ae40ec800714e23f4c0068941107a27140848ab308c212bc0c540af815e00643348187001a270c333893f006e07644f680c5043213840c2845f053220ec41c85ef000e01a4121861f05d2077437c86fb0b9e3f7c34882ff029a03b407f80b502762a8c09f8185100a0ff42b990b4815f076406c89ed018a3e0c2708185030e17bc3338669003200340038069048602fc14c845f102a16a42da82e903ba0efc37c86fb0b9e3f7c348814d01fe3fac05780231062201407690b5099d03660c3801911c606ec06c8256830f07643348019001a077c49f800d1fa6292416682c7053a194c1728a5d03fa160437a86f9052e03140658f910e9a3a5c55585e3030d077e0ec8fd3003200bc4c985f703670bc420e402f9fa6003416082c7102e00bc51b841d052e03aa0d7ca7f001a123455c419f88be0a64305878f0f4e10bc88c401b895e108461f4019800e006433488d70036067c0d78461095e1eb40d9832103b216d42dd82ef13da179c29a83112175076633482be835f006c06980190cd2006c15d8a14833f0064334801b142a2a3413680310b7e01660dd854480370064334801b11aa235c371401b88d2)))) (q (q (q (ReplayFast.packedGroup 6 0x334002860f093e024c1328005057e02b4307849f02ee2c5c160817700060a741219249038213bc81c80ff1fee23a2056c265015a003451b908324f102b6002860f04ca127c0bc90290ada0542002c265000a02b4066c2c7083d02b600689af08b24afc3ae86ff0d3228da002c265093e001451e89b71266049c8ba87571fbe41bc5284005857e01bc1328003037a183c77a849f097a06943358c3b04da1164207800502a61d4c3aa82ab1e563e443c48f750fb637ac7a981cd0b8a145c2b4823f02ee0d3c21590250eb6064c34e87cf0202041437380ad213a0334195423f80de0994001826d081e1d543ed8789037a08fc0d2866b12922bc43088603087d09b648e89cd02ee062a132c2bf0f76098e15f82578006277211fc60f0006034c29f823e82730c5c09c424f8a9a012211fc5d702a508d61b58754845f184454d4005893e103c00283bc8433003455b421595ee003452341af835e084e006806e84171bd434f8f2b1f2211c423791e484132fb4103c00d1571079e22b81530b9e079c18c4201889a46e20a9c49f02a507f612f817d0e1d079e08e846508e63f2417c88a71735077e5f4800d1569061e2008465023a061c19b41d9823a119400184b519223f2420a8bcb0b9e099417c845b07a60c9c31a816f0f4e01a438d8348829f047423284731f920be40a78b9a837f003451c41af800629b20b8c49d016a1cea0a8c15115e1024e0bc90290ada173c21a8093150903765458097148d035e0588003001a234c256856d035e11f41c888e507920f3c1ec82f917ba2f2c06e80d708d60cb40b8836482a3173c0498150836715b405b84ad09a21d543918f750aee3eb20d7c4ad001a000c05b856d0cf630bc35786b308f21c9c3d483930c660be42e785d708e62f8a08fc11d023d069661e82be831712b44639278830f118c18941798e1249e20b3c4630cbd047e25a890a821b0b7c2ce80e11bc903de2ce926e81930a7409b8119010205ba04fc2df0a320a2c2734003a522000a036c02d0a3e01dc4dc4051889e059a027c0cb034a1a2c05a80f0805f328481e8ec0805b050c039851e8047183c30d8a7e800f2dd418d85c08007008c017802d0c5e187c15e800d0006001c4c28419018209140be8acd067601b449d82fb009e345448e8051207a027a036c003000e047a027c2fb020e21e408d402f804600340168003000e0e644c78985131a00bc49d80070f4212bc230860f0bde0fdc19d845b0402257461f854d0b9e0baa017c00d131a183c3e887cd07f610240f48f0b01d6175c07b81070f3a1e9c14982c1123a3e4483583e3213a4a942088581130605dc1f584bf130d008e0178023005a000c003804f230e12bc49b892b128224cc0dd84a9219e47fa027c02f004600b4495894112660c0449d402f805a00bc0368869127d00be011802d000624fc15e8419126e24ac4a0893b126605fc30d84290c42049449c4023805a000c003802308c212bc0868321120224dc499891505320c1472382bd009e03044978cff0ada084c752802f1ced008e064802d000e008c0b682c106be2502011c0c90c5e00b40118932819300b403680071ce224fa036c02d009e24cc48a82990609018e05f8a8c809f00b415e893e805f14ac890402d8192001c001802d005e2f6454780631ce22bec027812517c1018e0038a8f00062f640318be70f42461c0dc8afb009e49f2031cbed0bae2a3c0018bd901662a3c5f6800317b201b457d817700de08fc33d402f819200bc43480628293057c36e40638192001c017802d00060af403780c108d21c0c1e4878b1ce212cc03181e7048a0d0c566814902ee45ac35490b9173e2e6417d8777026e0a7468a80ff207a05ba0a4c387030d018e2f78a8514e62a243a880b516e21dc485c829d085a1204389873919fe4a4c94a8a82805f0324003802f00c5027e234835880c7000c016806f035e091400380c9018205e404f8063029205dc1ca916b0d5a1acc2e387a9084e04ae5e687751679018e0b6812b0582345403186d6813f2f5c16a860f013e06ca0bcc18b057d01b6003800302f206e4036858f19bd062e01680c9035e000c0378245000e030466f81b9072a06cc0a4804f02ee45ac35987a9084e2f7c31c83eb046a052a0a4c06f0006001c57c8149031506ce5eb80e915e106be0018007018201bc5428a8d016a10d40c5c56d1a4e34942818f3c805f000c3d0846907ee062a016c0c9005e11a4001802d031704740c4c55306b100b6003802c805f03240c5802f001a000c36880071566000c24a8469018229c405a81879a2a014481e8358805f062c006802f057a06fc06480071ce204940038e7108d2061c38183c90c5e187c251800d016a123451d8a7914ea0b1c1b881a505f61c841c74187801a000c2468a76805f062c00680c90006061c0178189037e00340ec8a99029a29fc1ec86408313001c0648003030e062c006816d02f201b41608189034720c441986e2831301a4062800d13262a6436580e1030100be064818b1fa600bc006817383662ac2017c18907de00bc23480070006061c0068a9904760f64764903d02e506260018189034600be0178992834700340d18a9883172b3400680c903162acc2348ab9035e2a0430587a70f5241ac37f912301fe13bc0dc8a5f14960b243e341af8316001c0648fd3203a) (ReplayFast.packedGroup 6 0xdbc2e680d715ee2f2c09983f3080a1f54187885f001e460c1608657075e0ed407840dd8af612e487083e9039242b43ca40d780760034002800300820af45d0886917c601bc253898b10fa1ab42e38b25167503361ba83e51dfa01ae85787948083001482b8005057a00ec001800d174205f40378beb0982186c020898b038a02c40358bd5018212ac3eb8c190d521a7425f836f220e2f72035c04107e6010400282bd0076000c0068ba117d6186c2608a1302fa12e42bd861105622f8a020c00d000a00ec0018beb14260af45d08bcb131607140358041244a2bda035c003007600140068a131796262c03a806f057a2e840358bd48083000c01d8005001a284c15e8ba100de19bc5ee8c2507a60c9c058903f0d161a348238789077211b443e403b800a415c06680f5019a00ec0068005057a2a044da92d714760a6422b804105d21bf47e091a709a6127453b86110cde056c1e88a78819b001406b88690076003406682e50dfa3f04770819b1565033600280d710d200ec00682c51566033477040d78076037437e8fc101ae000c07486f9001a115c24686eb138a297c24e8701045e1b4206bc003000a00ec074800d057a0b1406b89c508b20a648d384d3093a1b443378611155a0f440ad40e98a7e03a207ac005057a00ec006886914f63b843ae86ff05d20a5c52740c988d60322074c00d1dc2134c55989bf08de12ea06ec00d05ca0ba416282991389035e00682c50586292a020c00d136a29ec14c91ca8077001401d804120ae2a3a020c00501ae00ec51e804110d22a2424d82bd0ef229ca06bc005057a00ec5398b19151e186c020813310d22a2424d844d07f624cc03782d914a246143ab85c701ae2a141ed81710eea031454181b716b605d42798a8681af00142ee8825104e0b64099829d04aa05a452880fd126612e43378a87164a2a0c1f9846b01921bb400791828083001482b8005007626dc15e8a8f0082001415e803b14e62a3c30d803b000607144998825104e01bc09f92f922be0b6423b889d150e03140ba849307aa469c3a9875d1906035c54280c1016a306497540d78076001406b88651505035e01d89b7242e24ca020ca3d059230c201dc00500de0af4250803b00822b7c0bb84190162064c35487891e561d5406b89fb10d23b845cf40d7821e2e640bb8edd247e40945cd8fe71739010600290570081011e00286630c3a3b6c79d827121e24152020c005008221a40be803b094201bc4748ee10eaa1e2443e8411182a263a020c00520ae05f4250806f008209140c987890eaa103c0054041807600140378041008e42ac60a800b131e0b845e7404786fe01bc12f913b001501062bd84b906fe05f4250806f097a25244e68afb11be186c1e483dd03d60f84855825e807700140378047057a1064058804110d22e7c2508ee10eaa1d743c48c83032606340ba847d01fe00ec5cd83db114e0bec5cc846b0ff203d201dc005057a106406e80050af612e443482bd173e3b843a98f91026617bc838864f058216040db80c501ae2e741f481c906ea48dc088804d0075035e0028869057a2e7c22683d50e75011e0be8005008221a4250806f11d23b843aa878910fa011c58c898e808f001403784a102fa010443488e91dc21d543c4887d0fae26142bd84b9032602a491b89870eae171c3a9844d07f612f430d869d06de0ea41d5895d07920fcc17c80471305010600282bd01ae010406ecb191749010600282bd01ae27ec20787550f12128403780030bde071420c80b103260634020817501fe041c1608b9f0362179425b843b1f8d035e0be84a1000a01bc00181c50016103c3aa878910fa1f5c0c887cd0fa226140fe80ff05b2179409c841a80171284005891c81031f5c0fe403781fe476c5cd4005800600140ef8005034a00dc1038080806f00140408037029a0b1c172808d858e082a01bc2bf010200dc001819b05821ee40464081800a02045468af9094205dc1ae91850eaa1e240c980b11319020601b8005057e15bc6c0835d151a26340c080c50b65018e1ea8c2280831d4c3aa8f910f12379c32840378082003400281a5138600dc0028041001a0694001813f0762018a020c005142a2a3422c84a1230a1d5c7ef826315f2049c5fe8155131a01cc59e400b88ae43fc43e4005834a000c002800b0432002c00281a500062faa005c0050006002c02081c101b901060058003000a003457b898b0382010481c8be301d206ba020c003000a0694006800b15ee262c0e0866b0c1e284c1378be3035e040430886031795002e00180050cb602b430781af057e0614005893d04ae04cc876856f05a61b64554811906522a84067829d0486218c55780810209002e00281af057e000c32d81a50cd6183c00684ad131602c400590ed00822f8c6c0815101ae2f52020d0ed02660034001898b0162061432d80ad0c1e02540f480eb0bae1e7407f8293003a411c160808d018a0c5423d856f0db22f746c592671795002e006800313160714509800b19be2f8c06086111796010492a41518266000c0ec866f17b904162528003152e093c52d4101951623745ea40ad906e00344694005834a0014056800d24f203363ae86ff0ff60ba2056c1a504ca00140498a8f00de05dc0c5898e8127292c0068afa800b0994002806f001a033451c4005815a)) (q (ReplayFast.packedGroup 6 0x3ee944924f0f62173c7ef863d1fd500e601c810101f606e40b18339095e04cc7f7846106c203f608e8f6a81f712bc07e806f001a043c4d98a65053249d407d903114c20b6408bc9ed043e054a087c0fd0376058a080c1bf00dd03f607e8461095e0d2c05140fd80de00344d940fb80de0034538403980de03d430f8097001a06640dd8a71053a17e416d813700720a3a07ac61f25120b1c3db86ff06a903c6037800d14d503be5ea800d154103a655f800d146d031e79a867c810f3aec3158e52810319cc0a8407f82e23be2031c4f514bd01862f7860f0bae3ec430c4047823204e412d913c807304dc0ba811d020211942648401040a00e497483590bf2050443a80470b3a179c0b38187010d011e12a8588806f1d5c7ef87550f121d4c7958177020e049c8128989031d009e01d8e0a8017009c005886900fe2c6c023800d004e002c434807f006e01845ce4037808e0034013800b10d22e8c4b992790eae171c3a687550e460f540a785cf006d009e0318b1900c60034023802704622e92031c06300162c6c03fc027001a236407a4063804e011c005800d174a0184023800d174625cc93c87570b8e1d3418c800b173a0f5401bc8a1113e019c5cc8ffb164d009e013807f10d2002a013c00b01f615bc01380fb006e002c250800d1b0201bc06280b1078e018c5e8403781f6002c2b7837f04be009c77087551e1e020407d84b9134a188c01b8185001604cc265800d018e3604169806f018a035434180b101de01a41f9857b01d247cc1bb83f308d643b432486890a7a4a62063c4b9134a002c1ea800d118a019a040c44d0c9a002c25080f503aa073c040403781f6002c2b78027001a03ec01b806f094213543ae8c830162002c6c080c501e101fe07d864d01ea0b4c01d8f94804f03ec005856f01f6002c099803d018e188c013807e818f193400687cd018d009e00a80270f5503ee023800d01f6227c4508067001503ee023800d113e193407d800b10d203f4023800d173212848c287570b8e2e7c087866f17361dd4593410f808e003425080fd230a1d5c2e38b99173a2c9459340fd808e003444f807f8c9a01fc11880f5821e003407a8047174a133433580fc821f003407a8bed008e2e940058be7128a03fc09982cf053a090c0ba800481eb133433580f501f603f6005856f007a04cc8768117019e019c01d84cd001a00dc1fc8eb481f7031c023800b001a2e8c93681e681eb031c00580f50ade00f4033800b0ade1284006820109a61d5c2e380fb179a2f7c5928b3c81f7002c2b78d81018a003401b84a10402134c3a9904701fa183c07d40fd801a2f6c12f8f55179103ee250823509a503d6023800d17460c649369028818f002c06384650266003403f856f007a261c4c6845721da045c1438985079a06cc03740c7801a263c006898d0cc224ea03fc419008f031c023817d0016003408e8c9100fe1f340f888c0818f115c00584a1001a01fc0ea81cf11961d7c3aa8f0f01030a7406e407f8016011c0828067819203f409982d901ea01048c1844300fe019a023c00b0942003402381d5039e1f3445e8455021e1d54787829d0202037408e88ca808f011c005811d08ca0a7406385cf08e63f2404040c7801621a43af87570b8e1d340068409054a49ac5e683dd1ff62cf2040cf430231011e0238081001a08042508b19018e134c3ab85c701f618a40958be481f7003412f880d17ad031e006833b12762614804898c808f00342508201008e134c3aa87891151011e005829d001a04140408201007605f4099833b1276263c4c283d707f6186c2e785d709e60b6412a898d130e05d40b4804681030034100837f04be020401d91ed0942134c3ab85c7001a20345e6898d07ba4472040c00d04020dfc12f866f001a1284082800b053a134c3aa878902660b6412a81750ae622a40068037101a128426987570b8e1d343a983fb02fa12f419d898f130e25744c6861b0bde0c9c2a684b90d3a18041a3836f05f2102c3bd83aa806f4a3c954400b8ae203ec005811b0102003406380310bca103c3aa806f094200dc5cc8413164d031e01d84cd018e173c23b87170b6a05e2040c11b0016103c3aa8789001a01bc25084cd02fa02040c885e5096e03fc7e38437087210ec082803b05b211dc2ee907f0e2e05e40b4859f0e59046e01d84cd0269002e006806f13f6003400540378f12003408d803116d600dc526411b9e1e1e2400681070236063417c80a9016e400c5cd417989123f920bac24711c105c62e78239027105262328148809f0f3c02740d781ae3e220adc00d08e905560dc839c82a700ec7d04151800614ba09cc03b04f1046601d827c822300ec13a41058a16120a080c03b245503d614e868681d3100c20340dd807609da06bc82f06650016002912a808f1c5c299404181c200f4872403b800a415c001800500760af40208a7d1516123455b404180760014001800d0082415c5f540418006001415e803b001a01bc02088691316011c5ea8be3094e2e8443e86af0d221aa41fd817d0982186c34e84bf06de2f748838bcb07b2211459d40478082003401d80050006035c5f58b190382011a06bc00d000a000c01d80dd17ba01044348be30af601bc25382bd1742262c43e86af0d221aa47c88f2b01620fec0be865b015a130430d85ef0d3a) (ReplayFast.packedGroup 6 0x2a6449f82c707b201dc01740e3801a0fbc2cb821f025619a41e191330a46000c06080e3058223cc083814584860ada090c093004a183c00c4107801a056c51d81211491038e1f78597043e04ac33483c3001247f429180030282087444588f3056e06ec0718145020e32320a2c16104a63faa0a0c33b125a250449f845b0a9a183c35c413d89e21c4201bc037153504e67588eb51a1e1c1464f412b878a0f0c21b9134806b00d407b41218242166410a4121a062024c01d800d0a46199c5218e0b1d2a06ec234816506fa104464f8025079e3ad41fb83e100ee28da08dc29701b303ac06c4027801a046c52480270242205420e40278c9a19ac01341219f5e046e0a181ba81b34a44049408587963b22032c98b001624ca02fc05f01b2021202fc05f00c904362fc8290820f35740728cfa820b2e840068a7c802f08440c2801682030b144f68a7c80a71244243804b00a60e9207bc513071103d6295857e80ff1e6485c86ef01fe1e7403f40f1800638dc2f08e6e80a30f2c17d84a307f6014478087210e4a408439e81452165038e3338a8902e62aca06ec289075a096c2774017802e151a06bc01705dd033600b813c818b005c2b940bd802e2012059c0170d7d02b600b863e8147005c1a6409f802e417a046c0171f0901be00b857c8057005c01540498682325201ec4a7009100de80b8a98805305342b6802595e20034520401f83a6075400182c1056600341628820802f00ec00b802500de00dc01e82f700520bd400f808d0a0a3bbc866408d811a005c012806f105e02f427d81e100cd01be03788d7001a20ea037c03d002e0bdc00f80cd00de02b422b849f016600ec04f800d10461e448c8883f05fa1d9c06b81c50145027e059806f015a115c066809f1186209c31488a0816700f4925806f007a19ac062856f00de033400b8025013e02f40e08cdf01ba230c059882681bb003404b8816818b01bc33580cd013e00f400b82f7003e035c0e29107010a038c403409f80de027c06e80ad006e155406b845f007a0bd41cd83970782160406280f110764afc3a98f91213a167441f40f1801a002c349884c81bb00dc25a803d05e63bc204fc037007a0bcc17b84b5013d02362d080dc806f01bc01b803d05ee02b404680f111ae233c46185d707ae441c45f40f1801a03d4046843d020a00dc01e859705ee441c080850709f617a407880f70cd504060068037107503de05680f708ae0efc1e484d10eaa3dd494d810107ae43e44574101a1f2229207bc0370936127c48140f5806e005c0148025003e20ec2eb920281e3070471640dd8b6e0efa01bc0f7001a01bc07a80f1002e13ec056884d11b6233c250875f182a115c3aa803711423c3c121829d03c2037207bc06f01ea03c400b8029004a007c41f9203102e20dc770875d0dfe209c16387c7103501be01e83ef00dd03d607880f5015a12cc4d280f7107e209c246882281ef03d40568107019a005c014800d119e03dc090810101ad041e01e801705ee00a428580411ded0406083800d0006005c00f88bf010a01d463040f7801a00f406682f3002e009423481b912a21f4c05e88c3221622fa07ac0f1002e00a4012801f001620fc901849b0016209c3c88231104503c630e92b7007900de00680ad0016213422880d7006e0332071c00d24aa20a206bc7f7001a1fba066c7c1001a1f42051c0850c1220a204fc3e90749023601e83e900df165c1df406799c6001a01cc2cd02a5001e109800714da019c01c806f03820404078849b01c645f4538879114c100e60468a71007203dc033408d800e29b404f8a3900de0b1c0468354813f17bc01c800714da115c033881d1f0601bc01d8a61058a1e44805849d06ba035c533403980de00e40038a6d125e027c53383db08ae45fc3ae86ff0cc629c46f98a610146112451c40a3863a019a01cc00700ce0d743358039012e3f1451c409f800e29b4033892f013e29941ee83e90076380204fc00700ce488401c84b90af6033201cc5930cd5001e0378067000e28e401c8a7125f60d4c270810c8073027c53082c50072187a04fc007147245f40334007800e046c30f4039932600e2003c92f00ce165c1f783e707d61e845338a6501e20f6417d80071d91019e033861f00de027c51c80f514e2238c234837d01ea29c4037892f013e28e453480670c3e299c21180a281eb01bc04f8a3901ea019a08dc039094a175c8ff866714e1027e08d8a7100ce027c0dc89b300de187c40a80388237019c04f81b9136601bc497811b0256299209ad0b50d1104ae33381e4823700e430f8075033e028e7de8a60813f019c534892f013e058c037861f0cce29c401c80a314ce440c1b0843b13663f6403a819f14c1027e534806702c601bc30f809f230e29c4078915514ce028e2f785d724020aa46c78a6080cf01bc4978a6d14d20f548d387531f2204ac538806723f22982033ca69125e29b408d8a3907aa469c3ae8c8313da03140338a65224a028a033c13f0762207c40e8066825729a44978a6d023628e42fc813f05be16541db8fc50546071208dc3bb23d2479c2c08a71058643e4530410f838a06d2080c4cb0802084c536881f103a00ec0e2886902660d7424f92790eaa3dd402385cf0bce177c7cf8a61030a0b3c121903511d5011e14e811d08ca011a01cc03901e1))) (q (q (ReplayFast.packedGroup 6 0xfd43d0802b0962000c87d805f00d601c479a83fe80e316d4033406b8802131424b80031116036c12580ac80bf43ec1fa87a10b6a176202dc5a90c0d00ae015837509620fd4870859707ce16d4035405986ea12c402f403d8bde183c260845d028d00ae01e80ab00560034064929100b2016c03880311dd2285a038c081252205dc006807117ce114409b829d01120c0c058800681130b3412184ff258a0012038d291001a1b545e783d3064e116c09b80cf08d2003408f811d053a474c1ac80cd05f201a45d2834922223be202dc00d2522173c2eb8be7218e00c202cc03d0156032c01580c9001a020400185ef0ee201642eb803100b6001c2e7800d069e431c3578bc9025a1a44422836c80b7173c5b583190486052c166826a80b300ac01e8145019100f6015800d2522016457980930bde00f457a86d5218e04741f085cf23a60f4c19382f900e2116c790403da5220164049802b001a2bcc04080c9108e212c0a1837f000e175c228840907f617bc30784ad016200f404a819501d60c543ce87a70f4603fc0858103052611ec0bd8f9120d6427420685850b06144c02d84eb0b860dcc11c800480b7411c8108d8b00b608cc0974059805600340648031139a00348b8829b157d00c61fa8059006100ae26680c900564a4451e8081023611a48818089052e1ef2044c0c9005628f426692910102046c234910314860364174841d0df21b542e383e1164a1ef2015c13d07ea12c404480ab01964a440018a8f104a46a453982cd0486054c52882b7041a1e6c54183f10b5a06ec14e90ed24ee00aa09ec0ab01960324948813d059a054c06492910102046c0a7c21b029504f60ad82f1150205fc8fb40ab81920fd409e80ab05e22a1a055c00d015604dc0a78bdb032e033c5ce829d023e03320a7c5d7028b093400340ab801a06ec50785450156034a09ed291155a00345f040c981020604040814d027a032c9488081028208241f891a90376051446a8ba3059a43b4064814b02a607b4106802a828b003416392130dea1f1c52e4141953200345e6413d827a02040a6413d87a64a441fa80810006032c09e800d157246a41638a7f059a3a9a09ec0cb01021e6c59e412d8cca2f2208dc11b03f5023e55383d3152901ce30a829924ca0252024c08f07e2012400689c501022ae452f80730375023e00689c514be12c454d808f08c20d2a047c081001a012452f89c5153601e42a68003192e00345598ab914be2a6c4e285d700f2023c64e4073801a250403982990962000c096819f193e31b46458ab309be32041a58a9a825b00340018a8104860b3c7c389ec80c7018c076c13d0259012602480ec827b20542f7845f052a00341fa90310d32078c0ee86f90582007c2e7874d1fbe1c0490785490242452407f8feb14f62a540a9824908ce222410680490d1104864988121127504b6006892d000e003414c9031149e20640848a590243252c06b40638102009c7bd82c701f6018a08dc8e3004d012600384b107ea000c08d85b500924c2c0ab4049875203d41218048823712c41fa80451e6a46641d383a306f2450207ac3a91116338a051c63b0ce1027e096850c80930b3415b403f9926325c63f8049007e31e2044c4e3054213a2031c00d13620a640314027804e024a031c06314b100de80b878d11fd00be05185e701ad00261f78597043e0f141e184450926002410e81b680130024006802f07de165c10f83c306f60f1419a913323fa00dc044809f01c7291408d8a36813f165c10f91330a4647f41f783c5066a0f0c1bd812b0cd200bc004803701120034034836f064a000c04f871105aa0b1c09e829714a9027e006809f15362a5416391fa816f15b4003409f801a027c4a08ab307b2116c17d8f2f0d6d027e163809f07b217d204fc0e31275022610f91fd0b2e44cc01783ef078a0cd41e1837b025619a40048037207a00340018aa3153208ec49f83d91d5900de0e9809e801300bc1f78597043e04ac334800907860dbc24283c5066a0c9421b913323fa148c01b8a85151e2a0c54680b7147a038c54481490111038e22d85ef0c1e130425483fb0d6e1ce47c8869d203e06747f040b787de21fa01bc59707de087c1e18493110a165c1f7821f22660f0c1bd802f22e604ac3348563090a0f1421b91fd0a46000c01b809315e205343078007016e00a40b58d0901ea0e1a01bc597043e44cc1f783c3025619a41bd802f22e60f1419a91fd03a600dc0038bd7016e038c04fc09f0aa5038e5eb8bcd0dae40f468983d9131900de0bb85230b2e087c89983ef078604ac33491fd006e1c445e78007016e19ec2b686ad0d8e1cf435b8be6806f05dc1cc836f000600dc1608077828a222a01bc5ef0c1e130c7f0848f250e1eba017c3ef0b2e087c1e28443088a00bc1498130805f0fbc2cb821f025619a41e18493226647f42918003005e221401b812100ee2cfc59e8b3501c62afa090c3e1178a2f3c0718bcc80ef01dc3888af117ae183c2a6845b0d720b040a283ec80ef01dc4a4898f131a038e0bb860f185e001a01bc933150a2a0c03b8a50805f0fbc2cb821f025619a489991fd0a4600340718409006e0b04479802f0242001a01bc063028200dc09e807780ee22d2090c00d0242053c3b786d0829f0034163860f003204f2017c00d029a2ae45518a5d0476) (ReplayFast.packedGroup 6 0x1cfc3938739208e0bec251928d01ca239a00dc2fb0109006629685270b81005e00c8005001a00040018411002e24fc566801b127649440018005159a0cec000800d0e5e24da00dcacd0002001407885e50fe1005e00680050036245414c87bf000224dc8188023002e24ea011c4a9016e018200dc4691ce203e40b68133037224fc25782c1006e24ea00cd21d058e06640068001122a24dc00c89310c3605fc85c84290f3a009449f801b00450096000800d126e21a4092893b0c4224e200cd21d001a24542348001058e06640028019004612bc08e901d0311008e006835f127d006600184b3054e188c00c401f800600662db8646802b049c16392151381001600a8669000a006486385bf0b9e15140dc801f00460a5c0124027801a1ed2012c00d14ba4a8c51b4023801a008c32681070bde3df200fc0050bee0066002801f0cd200640128fd302990096334800d003224fc00a82c7004a2aac0278006804b007c0048038803f19a400c800d1562114400a84c114fe008c8fc87af0f621ecc39185c70e6224fc012801f029a05fc902862123520dbc8118aaa804b003455884a300020f241f783f71556050411d837120963834072928c803f001409981b90cd2003400c883908d2224414e8155067a010c08a80408033001400c801f001a264c0d1401f8582007c14e81a08033003400c82c701c500660068fe10f6e1bfc4c98280800b001400c800300020054003856d124203042da8d088033001430780190029005e00b8930800b0014334800d138600343348a5d0cd20a640068f7b127e40c401382c10049009e14c845f0bde1f1c79286f90b9e3f7c3128fea800b19a4326800d000a270c52e8f7b004e418453f82cf004900160028993000a0054334813b1fc2183c3d78f75253a001a002c2c5058e0b0400a800d004a183c00289bf00330a6400c8006804b19a4006814d022e29fa002c2c5001a001440a89b4800b07a407f82c70cd20034121881501d626bc14980a100090056334800d0002005416a8aa3015e007440a89ba803b003455185d708d2048a00ac01507ee1514334800d00022a8c00e89bb0372290416392890f6e1bfc3e38a54803b003400086691546109414c80fb2062009453b801793da036c06a802e802b11842578669001a00045518015012e009400b89bb053240c47c18a76802f025c01281331fde03f200ac00108c212bc00a8149055d005600680011522118425789bb06962952009c5970255000600a8001126600040098017003a3dc449d894b028600c401580d7083100ae00084b10026005400b801d1ee224ec23084d713060d2c4ae401d802a0004040898c802f00540009291131d00560068013028600049488081127e250408d8299102a40c40904013802600340009291010200541b081ca802b004c00680011229004e000801300022474000929109620fd40408003082224cc4c787cd131a05dc09b829d00fe10641218015062a007405482c1056601dc0ba8c35075207bc06240158b9e175c023893a80270d8448e400187ea00042a28081252200ac1b08013002a284450a84a50bae285c2f7860f07e2282c881844b05d615344f04015802600041f883f50a8a0204948802b06c2034c00a814115063dc45e740158a8a034c1f8800300ea380463683d300b22a1c0c08f7117c1004e0068001220610ec1f883f50a8a0204948802b06c2000c7ec80bf002a27144da82c5002500560068e010cde023c006881500e62a02009c00d00ad00060158361002601ac016801300560d8400180010116315a000c01500b616a4016803f002600ac040836107ea000c045800100da01241d98c9a802b0fd40158361002600b401f805b0b6a137c2588003000e022c0358001002a023414380c70162005c2d7809d1891016e1fa87a1005a00fc009802b06c2022c0358015000100fe1fa83751e3a0f0c21b805a802b017c0314013802a2224233802d005612c41fa80030b6a004c00b81831109005e05d83a9007e0ddc03381d3043a005a009c011002500562dd8888802700540098134805b00b4003406d83020f4c0a0406380560204948836100c60f4c0a08b3313c603b45a2406381020d840c08049166d017e015808106c2017c1e981810092023403680d280934a44006804900c626f202fc02b01024a441b0814100be003402480ed1371017e04680d300be282a036c181141e017e14d9170805b00ac1b083f5000600b487d9245007e017c44490fb043e01c202fd0fb00be01ae04f800d00d9017e10f8674807f3cd48cc83a6805b01ac008822500be05748a0804d007202241fa837f000600b42d785b1007d02261fa92a7111100b6015929106c2027c0068049005a147c83089b480bf00ac0d381ad044a06ac0358089002a017c1fa800301260e9c033830f1e81024e25883f50b6a031427182470509022602f808100560d841fa837f0006022411284f7002205748a090a9009a154404985bb0b621102049c03f013e071c00685390146147c0f98e4a8113164425883f5000617ec0f78255052200e412880f500e216c429084e280d700ac0d381ad002200540d584b107ea000c0448077075215e4035855e811b2a1c1e98a82811300ac0d381ad002a06ac25883f50006013403b83a30af2259c035c08d04860ff202fc461050e)) (q (ReplayFast.packedGroup 6 0x8400285a50b5616a40078f350076007c1b3801c804300142d485a50b5608b4113800f1e6a00ec73f8ebb1d723ac47358d631d6a143c19f80d1053a07e2002c02d000a0144003401f9e6a4714022401d8116327c005c06b013e007419d800d00f2147a002c0390b7616fc003800f1e6a00ec015802d074e181400583ff0cce19a4010801f004a013c73c8229000a00a41228d0719760a7401181f7006d00a6546858b150a2a3c05780de800b19a4333800d000a0b9452586d115662a0410483830ded00963348667004a0034002815b149500961c28025048a3424014856d07d900961648a3c804316ec2df8007001e3cd401d81b905b2011447983670682016c0178a828017001c01d85bf005a18140078f35074e174c00584930352069c73c83c300a9002e0e28133000e003c79a83a70076221416c822501c239e4005800d004201641628a77004a0412010c2d905ba09440864011801e073c0088021017900b600781cf0076001c02580c110be4504000809b017a174a015c03b05c6001a012c3db2555003e01985b50b7e0094007802d005600ec0038031026e00f402081d1044607b42e4888500de122424981fe8083001c015800f007a00cc2da85a9004a00b401d823705b2172201ec29d044a08a404c815d075a42a41ac4033807a01042db85a10b6200ac01d803106fe0e7c75c8883193e394c75e8eb11d6a00cc07b404180560574007802d007601040af915f0d4d010601e800f008200ac08c81110b96030429483a10af60e7c4b485e880830a74007403d808200960078143005600ec10f809d00c2011c01285bb0b7a2c8c01e40258056027405d804d008e018410d803b004a003c015809d01760134060804700c2086c10f802d007616fc02f84b9009236040e08e010682156a023c0610436087c007802d005616d42d889671b0203040e0804680c34c24015405f8cd64af461e8560808f0dfc1cf8e171c4631dc31d8dc880630304015400f8076003c01687c3001e00b401d813f05b2043c01881a71c1500c60168476801f00b4015803b000e16fc2da85bb001e01a40e2888d04360d6c0268367013e01ac006859b1259003e016802b0076003c0e285f318d900b6023802b8076001c01885a90b7e16d4038858d043a087c2d1805f005600b40998d81036e3c5c2ea8055876e002c006805902020b147af400b80aa0194005867f01dd017e003803b006216d4038821f0b4e16fc2c685a9000219a4004805b00aa091402f83b31a15017e5e8892317bd016e3338001001a001402ccaad12820f3c5524057926602d45424031806216dc2d8803b000e33c410f821b1d72343c7298eb51ac639ac07381f50cf224b2028c03b1101013e10d82231cf10116022808b01060fdc233865c8087380c66a8d351bfe3804122809080270914009893300862a12024c0c106b6222c0ff403d9d763ad47588d6300fa327a012cebb1d723ac47358159193d005e024803b000e005c10d802504b23cd48e18e631d2247bc645863b1d1d0096003803b002e087c10e8221009200f400b809d0b82011c012866b021e0b5c223856124c5012601d85bb1d29005e2dc91cd002e39ca023c0010181010e05a856d1ca24734684404180761104003403f843a087c087403d8b7e3a5201bcceb1a16044c68440318076021c003402f801a091404f8c48805b0704139402b838a09ca012c1c31bd9008e011803b00cd008e01d8023238614c42ff8d0c8047008c0128217007639ca012ccef0076005a011c03b1d25007e0dd82e2803b2454006891c803704fc087401380260f7c55140179d26085c67c40158c9637b2009c3df016a24fa001c01d002e00140068001000600541f78009002626fc4dd89b905f60f6411e8ec901520c6c0174013802a0fbc002800d0002006c00f80131545007e00b83ef003a0014006801f1532004e00982a6803f01d41ec86b48037005431780050c9a046c009c3ef01c2004a00ac01d002e003400080150036007c0118a91007a0b52011c60f0652001a00fc9bf137626e417d844f00461ada00dc015002e0034000801b0376007c0fd89bb004a26ba00fc01d002e0034000801f15220ad4520401f803a005c002800d0002007c54c83e1004b03cc163804e803f0f3c70e800d24aa0ab412084ed1c2d006e00e8005001a0004001801b003e00944dd89b910aa270a012c00d05324ad414c801d000a0034000800324a20cbc00b8299000a003418582fb00ea022c651401f801a26fc5a18a7a803700340c2801b156226fc22f82990049006e00a801d000a00340008003005626ec4dc89c309664944311801f003500ae2298017030a007400680010bde0a6401281411546014405a8006804b17bc00280010006131425986230c8e19142e78f2505820ae40538433092d005600e8017001a00045498aa7153a26f417d83d900ea17bc14c87e1002a185c3d88a43155647e41188a78803b0034016801d005600945538815137900be1918066805700148b481b9003a00b480e8499090a441c0068aa703b6290a00ec005203a12641fb8acd002e0004001802b1d6a0f3c00e82d48057001480e916907ee005c0008003037623b424382c505820034015904f14ed00b600283f7159a005c006800100062a8c0128aab00570f3c75a4025800a17f2011c73f0f26) (q (ReplayFast.packedGroup 4 0x16c42da8f35039e00ec1bf80531d7242947588c9f0c7603140f78e6a8007003c00085b50076000c1348ebe8007003c00080b90b6e16842d885b51e6a00ec001837f1d2a3ae475e8eb11d6a327c10180348007003c79a80010b6e16c405c836723a216d401d813880030004002821b043a003c79a8003026e0a7414483ad0262037412d844302de470c8e284f904220294008930d02520702001c005029e0006002821b043e08741108007001e3cd401d801b0002007c91c8003041e27b40dd80090b7616f400c400993da06ec000804318da0fdc0054003800a003c003801b000248e40048f3507fe086c10e803b2522004c144826704d2005c00a800d00062504556871104120984540401581a6005432c40178cd2190a00ac24500ad004e003803b001e001410e821f0436006c00f800124724a4412d8251002a097479a83ff03ae06ec44281830e2e084427c8017003a034c0098658803b0034001802712822acc41e8109138900568af80151bfa0e2c87e80e880333cd40e785c1003247140598243003a0a140618290803b189c0058f3718e6319c6388c5300f6310a00dc0050436087c110803b0036070c7028d351c16370c70385570b7e14ec02e8e011e720ecc2c3401b827e00fa002c03b000e0014116822b0042007400d855c803b) (ReplayFast.packedGroup 1 0x78f35000216dc2d880b906ce47442da803b0272000c2e7800f000214b40f080b90b6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31068 : (runProg 6 (evenMask 217) (s31068,get4 s31068 0) p31068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h87 h88 h90 h91 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u87 Z1231 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1234 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1236 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1237 87) 88) 120)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31068 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4097,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z5005,Z1005,Z1005⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5823,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7364 u16 16) u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z182,(R Z4308 u84 84),Z182,Z182⟩,⟨(R u91 Z1391 91),(R Z5147 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,Z7618,Z3357,Z3357⟩⟩,⟨⟨Z460,Z4676,Z460,Z460⟩,⟨Z1746,Z5283,Z1746,Z1746⟩,⟨(R u113 Z2513 113),(R Z7001 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨(R u109 Z657 109),(R Z4858 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1944,(R Z5480 u86 86),Z1944,Z1944⟩,⟨Z2787,(R Z7177 u16 16),Z2787,Z2787⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4146 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5034,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u43 Z2214 43),Z6110,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3139 109),(R Z7390 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4516 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1477,(R Z5167 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2333 45),Z6857,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3433,Z7759,Z3433,Z3433⟩⟩,⟨⟨(R Z507 u78 78),(R Z4743 u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1781,(R (R Z5322 u84 84) u86 86),Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z7027,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3671⟩,⟨⟨(R Z747 u16 16),(R Z4887 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1989,(R Z5712 u96 96),Z1989,Z1989⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7278,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4192 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1279 u26 26),(R Z5065 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2234 107),(R Z6685 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3205,Z7447,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4558 u96 96),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1572,(R Z5199 u84 84),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6897,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3488,Z7797,Z3488,Z3488⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4767 u72 72) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1850,(R Z5383 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7069,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z4916 u78 78),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z2044,Z5746,Z2044,Z2044⟩,⟨(R u120 Z2887 120),(R Z7310 u16 16),(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4245,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1344 90),(R (R Z5091 u78 78) u86 86),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2269 107),(R Z6755 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,Z7483,Z3263,Z3263⟩⟩,⟨⟨(R u87 Z346 87),Z4600,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5259,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨Z2481,Z6936,Z2481,Z2481⟩,Z3555⟩,⟨⟨Z603,(R (R Z4797 u72 72) u84 84),Z603,Z603⟩,⟨Z1883,(R Z5458 u86 86),Z1883,Z1883⟩,⟨(R u113 Z2725 113),(R Z7141 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3767⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z4942 u84 84) u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z2074 u56 56),(R Z5773 u96 96),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2989,(R Z7347 u16 16),Z2989,Z2989⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4113,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1067,Z5011,Z1067,Z1067⟩,⟨Z2155,Z5837,Z2155,Z2155⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7368 u16 16) u30 30),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4331 u86 86) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u91 Z1407 91),(R (R Z5151 u78 78) u96 96),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2317 109),Z6833,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3390,Z7689,Z3390,Z3390⟩⟩,⟨⟨Z474,Z4704,Z474,Z474⟩,⟨Z1756,Z5297,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z7005 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩,⟨⟨(R u109 Z664 109),(R (R Z4862 u72 72) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1956,(R Z5488 u86 86),Z1956,Z1956⟩,⟨(R u120 Z2815 120),(R Z7181 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4156 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5041,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2221 43),(R Z6236 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u109 Z3147 109),(R (R Z7394 u16 16) u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z247,Z4528,Z247,Z247⟩,⟨Z1496,(R Z5173 u78 78),Z1496,Z1496⟩,⟨(R u45 Z2337 45),Z6871,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,(R Z7772 u30 30),Z3451,Z3451⟩⟩,⟨⟨(R u43 Z521 43),(R Z4750 u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u43 Z1801 43),(R Z5364 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),Z7038,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3677⟩,⟨⟨Z753,(R Z4893 u72 72),Z753,Z753⟩,⟨Z1993,Z5720,Z1993,Z1993⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z7294 u16 16),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4214 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1286 90),(R Z5071 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2241 107),(R Z6722 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3209,(R Z7453 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z307,(R Z4565 u96 96),Z307,Z307⟩,⟨Z1588,(R Z5206 u84 84),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6908 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3495,(R Z7822 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z573,(R (R Z4774 u72 72) u96 96),Z573,Z573⟩,⟨Z1859,(R Z5395 u84 84),Z1859,Z1859⟩,⟨Z2628,Z7076,Z2628,Z2628⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4922 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2049,(R Z5755 u96 96),Z2049,Z2049⟩,⟨Z2916,(R (R Z7319 u16 16) u64 64),Z2916,Z2916⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4256 u84 84) u86 86),Z141,Z141⟩,⟨(R u90 Z1348 90),(R (R Z5095 u78 78) u86 86),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2275 107),(R Z6766 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u120 Z3304 120),(R Z7537 u30 30),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z360,Z4624,Z360,Z360⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5263,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2485,Z6943,Z2485,Z2485⟩,Z3561⟩,⟨⟨Z612,(R (R Z4804 u72 72) u86 86),Z612,Z612⟩,⟨Z1887,(R (R Z5464 u86 86) u96 96),Z1887,Z1887⟩,⟨Z2743,Z7159,Z2743,Z2743⟩,Z3774⟩,⟨⟨(R Z960 u27 27),(R Z4951 u84 84),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u120 Z2078 120),(R Z5781 u96 96),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R Z2993 u124 124),(R Z7351 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4117,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1093 u86 86),(R Z5015 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2178,Z5862,Z2178,Z2178⟩,⟨(R u45 Z3111 45),(R Z7378 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4345 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1412 91),(R Z5157 u78 78),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2325 109),(R Z6847 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R Z7736 u30 30),Z3395,Z3395⟩⟩,⟨⟨(R Z483 u26 26),Z4730,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1771,Z5305,Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R Z7015 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4868 u72 72),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1967,(R Z5498 u86 86),Z1967,Z1967⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7185 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4166 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1187 87),Z5049,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2225 43),(R Z6256 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3179 u64 64),Z7405,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z261,Z4536,Z261,Z261⟩,⟨Z1501,(R Z5181 u78 78),Z1501,Z1501⟩,⟨(R u109 Z2357 109),(R Z6883 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R (R Z7781 u30 30) u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4757 u72 72) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1819 107),(R Z5372 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R Z7057 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩,⟨⟨Z773,(R (R Z4905 u78 78) u84 84),Z773,Z773⟩,⟨Z2002,Z5727,Z2002,Z2002⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7299 u16 16),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1335 90),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6730 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3234 u64 64),(R Z7457 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4570 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u91 Z1611 91),(R Z5213 u86 86),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R Z2457 u16 16),(R Z6921 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3501,Z7834,Z3501,Z3501⟩⟩,⟨⟨(R Z588 u16 16),(R Z4778 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1866,(R Z5406 u84 84),Z1866,Z1866⟩,⟨(R u120 Z2660 120),Z7080,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4929,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2054,(R Z5761 u96 96),Z2054,Z2054⟩,⟨(R u60 Z2947 60),(R Z7325 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R (R Z4012 u72 72) u96 96)⟩⟩,⟨⟨⟨Z152,(R (R Z4274 u84 84) u96 96),Z152,Z152⟩,⟨(R u90 Z1352 90),(R (R Z5101 u78 78) u86 86),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2301 45),(R Z6775 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,(R Z7560 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4644,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5269 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6962 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3609⟩,⟨⟨Z616,(R (R Z4812 u72 72) u86 86),Z616,Z616⟩,⟨(R u45 Z1892 45),(R (R Z5468 u86 86) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2762 120),Z7163,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3800⟩,⟨⟨Z991,(R Z4958 u86 86),Z991,Z991⟩,⟨Z2086,Z5795,Z2086,Z2086⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7355 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4125 u78 78) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5023,Z1114,Z1114⟩,⟨Z2205,(R Z6037 u16 16),Z2205,Z2205⟩,⟨(R u45 Z3119 45),(R Z7384 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4364 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1432 60),(R Z5163 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,(R Z6852 u30 30),Z2329,Z2329⟩,⟨Z3417,(R Z7747 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4735 u72 72) u84 84),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1776,(R (R (R Z5317 u84 84) u86 86) u96 96),Z1776,Z1776⟩,⟨(R u49 Z2528 49),Z7023,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3656⟩,⟨⟨Z724,(R Z4877 u72 72),Z724,Z724⟩,⟨Z1982,(R Z5708 u96 96),Z1982,Z1982⟩,⟨(R u87 Z2828 87),(R Z7206 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4182 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R (R Z5058 u78 78) u86 86),Z1254,Z1254⟩,⟨(R u107 Z2229 107),(R Z6278 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7417,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z269,Z4550,Z269,Z269⟩,⟨Z1516,(R Z5192 u78 78),Z1516,Z1516⟩,⟨(R u109 Z2363 109),Z6888,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3463,(R (R Z7790 u30 30) u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4761 u72 72) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1837,(R (R Z5376 u84 84) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z7063 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩,⟨⟨Z810,(R Z4912 u78 78),Z810,Z810⟩,⟨Z2018,Z5738,Z2018,Z2018⟩,⟨(R u120 Z2883 120),(R Z7304 u16 16),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R Z3934 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4231,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1340 90),(R (R Z5082 u78 78) u84 84),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2249 43),Z6742,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3258,Z7476,Z3258,Z3258⟩⟩,⟨⟨(R u87 Z342 87),(R Z4586 u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5217 u86 86),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨Z2476,(R Z6926 u16 16),Z2476,Z2476⟩,Z3521⟩,⟨⟨Z593,(R (R (R Z4784 u72 72) u84 84) u86 86),Z593,Z593⟩,⟨Z1876,(R Z5417 u84 84),Z1876,Z1876⟩,⟨(R u49 Z2687 49),Z7102,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3762⟩,⟨⟨(R Z905 u26 26),Z4935,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2062,(R Z5767 u96 96),Z2062,Z2062⟩,⟨(R u60 Z2960 60),(R Z7330 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩,(R Z4025 u72 72)⟩⟩,⟨⟨⟨Z161,(R Z4284 u84 84),Z161,Z161⟩,⟨(R u90 Z1356 90),(R Z5141 u78 78),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u45 Z2309 45),(R Z6784 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,(R Z7597 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z414 1),Z4668,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1731,(R Z5275 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z6992 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩,⟨⟨(R u45 Z625 45),(R Z4852 u72 72),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u109 Z1925 109),(R Z5474 u86 86),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2772 120),(R Z7172 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3818⟩,⟨⟨Z998,(R Z4965 u86 86),Z998,Z998⟩,⟨(R Z2097 u72 72),Z5816,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7360 u16 16),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4099,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,Z5006,Z1009,Z1009⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5826,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7365 u16 16) u30 30),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4312 u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u91 Z1394 91),(R (R Z5148 u78 78) u96 96),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2314 109),Z6803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,Z7620,Z3359,Z3359⟩⟩,⟨⟨Z466,Z4688,Z466,Z466⟩,⟨Z1752,Z5284,Z1752,Z1752⟩,⟨(R u113 Z2515 113),(R Z7002 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩,⟨⟨(R u109 Z659 109),(R (R Z4859 u72 72) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1949,(R Z5482 u86 86),Z1949,Z1949⟩,⟨Z2801,(R Z7178 u16 16),Z2801,Z2801⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4148 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5035,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u43 Z2216 43),(R Z6170 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3141 109),(R (R Z7391 u16 16) u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u65 Z232 65),Z4517,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1489 u30 30),(R Z5170 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2334 45),(R Z6868 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,Z7760,Z3434,Z3434⟩⟩,⟨⟨Z512,(R Z4745 u72 72),Z512,Z512⟩,⟨Z1782,(R (R Z5325 u84 84) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z7030 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩,⟨⟨(R Z748 u16 16),(R Z4888 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1990,(R Z5715 u96 96),Z1990,Z1990⟩,⟨(R u120 Z2871 120),Z7281,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4196 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 (R u90 Z1281 90) 91),(R Z5066 u78 78),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨(R u107 Z2238 107),(R Z6715 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3206,Z7449,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4560 u96 96),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1575,(R Z5200 u84 84),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6898,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3489,(R Z7807 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z565,(R (R Z4768 u72 72) u84 84),Z565,Z565⟩,⟨Z1853,(R Z5384 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7071,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3715⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z4919 u78 78),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z2046,Z5752,Z2046,Z2046⟩,⟨Z2893,(R (R Z7311 u16 16) u30 30),Z2893,Z2893⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4248,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1345 90),(R (R (R Z5092 u78 78) u86 86) u96 96),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2270 107),Z6758,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u120 Z3292 120),(R Z7522 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z348 u72 72),Z4604,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5260,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2482,(R Z6937 u30 30),Z2482,Z2482⟩,Z3557⟩,⟨⟨Z605,(R (R Z4798 u72 72) u84 84),Z605,Z605⟩,⟨Z1884,(R Z5459 u86 86),Z1884,Z1884⟩,⟨(R u113 Z2726 113),(R (R Z7144 u30 30) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3769⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z4943 u84 84),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z2075 u56 56),(R Z5774 u96 96),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u90 Z2990 90),(R Z7348 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩,(R Z4041 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4114,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1068 u23 23),(R Z5012 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2175,Z5841,Z2175,Z2175⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7369 u16 16) u30 30) u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4332 u86 86) u96 96),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u91 Z1408 91),(R (R Z5152 u78 78) u96 96),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2322 109),(R Z6839 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3392,Z7712,Z3392,Z3392⟩⟩,⟨⟨Z477,Z4707,Z477,Z477⟩,⟨Z1768,Z5298,Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R Z7006 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3639⟩,⟨⟨(R Z665 u78 78),(R (R Z4863 u72 72) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1959,(R Z5492 u86 86),Z1959,Z1959⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7182 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4158 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5042,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u43 Z2222 43),(R Z6242 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3150 109),(R Z7395 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z249,Z4529,Z249,Z249⟩,⟨Z1497,(R Z5176 u78 78),Z1497,Z1497⟩,⟨(R u45 Z2338 45),Z6872,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R (R Z7775 u30 30) u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4751 u72 72) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1807,(R Z5367 u84 84),Z1807,Z1807⟩,⟨(R u113 Z2554 113),Z7050,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3679⟩,⟨⟨Z755,(R Z4897 u72 72),Z755,Z755⟩,⟨Z1994,Z5723,Z1994,Z1994⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z7296 u16 16),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4215 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1292 91),(R Z5072 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,⟨Z3210,(R Z7454 u30 30),Z3210,Z3210⟩⟩,⟨⟨Z309,(R Z4566 u96 96),Z309,Z309⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5207 u84 84),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6916 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3496,(R Z7826 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z579,(R Z4775 u72 72),Z579,Z579⟩,⟨Z1861,(R Z5396 u84 84),Z1861,Z1861⟩,⟨(R u60 Z2637 60),Z7077,(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4926,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2050,(R Z5756 u96 96),Z2050,Z2050⟩,⟨(R u113 Z2928 113),(R Z7321 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨Z146,(R Z4270 u84 84),Z146,Z146⟩,⟨(R u90 Z1349 90),(R (R Z5096 u78 78) u86 86),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2277 107),(R Z6769 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7538 u30 30) u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z366,Z4626,Z366,Z366⟩,⟨Z1678,Z5266,Z1678,Z1678⟩,⟨Z2486,(R Z6950 u30 30),Z2486,Z2486⟩,Z3589⟩,⟨⟨Z613,(R (R Z4805 u72 72) u86 86),Z613,Z613⟩,⟨Z1888,(R (R Z5465 u86 86) u96 96),Z1888,Z1888⟩,⟨Z2752,Z7160,Z2752,Z2752⟩,Z3793⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z4955 u86 86),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2080,(R Z5782 u96 96),Z2080,Z2080⟩,⟨Z2999,(R (R Z7352 u16 16) u64 64),Z2999,Z2999⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R Z5016 u96 96),Z1101,Z1101⟩,⟨Z2202,Z5868,Z2202,Z2202⟩,⟨(R u45 Z3113 45),(R Z7379 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4347 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1413,(R Z5158 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z6849 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3397,(R Z7737 u30 30),Z3397,Z3397⟩⟩,⟨⟨(R Z484 u26 26),Z4732,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1772,Z5306,Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z7016,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3652⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4870 u72 72),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1968,(R Z5501 u86 86),Z1968,Z1968⟩,⟨(R u120 Z2821 120),(R Z7186 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4168 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1190 87),Z5050,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2226 107),(R (R Z6257 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7408,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z262,Z4545,Z262,Z262⟩,⟨Z1513,(R Z5182 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2358 109),(R Z6885 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,(R Z7783 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1827 107),(R (R Z5373 u84 84) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R Z7058 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3688⟩,⟨⟨Z774,(R (R Z4906 u78 78) u86 86),Z774,Z774⟩,⟨Z2006,Z5731,Z2006,Z2006⟩,⟨(R u120 Z2880 120),(R Z7300 u16 16),(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4228,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1337 90),(R (R Z5079 u78 78) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2246 43),(R Z6732 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3235 u64 64),(R (R Z7460 u30 30) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4572 u96 96),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1612 87),(R Z5214 u86 86),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6922 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3503,Z7837,Z3503,Z3503⟩⟩,⟨⟨Z589,(R Z4779 u72 72),Z589,Z589⟩,⟨Z1867,(R Z5407 u84 84),Z1867,Z1867⟩,⟨(R u120 Z2666 120),Z7089,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4930,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2056,(R Z5762 u96 96),Z2056,Z2056⟩,⟨(R u60 Z2949 60),(R Z7326 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨Z158,(R (R Z4275 u84 84) u96 96),Z158,Z158⟩,⟨(R u90 Z1353 90),(R (R Z5138 u78 78) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2306 45),(R Z6776 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3322,(R Z7588 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4648,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5270 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z6965,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3613⟩,⟨⟨Z617,(R (R Z4849 u72 72) u96 96),Z617,Z617⟩,⟨Z1913,(R (R Z5471 u86 86) u96 96),Z1913,Z1913⟩,⟨(R u120 Z2763 120),Z7164,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3810⟩,⟨⟨Z992,(R Z4960 u86 86),Z992,Z992⟩,⟨(R u120 Z2087 120),Z5801,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u107 Z3037 107),(R Z7356 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4128 u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5027,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2206,(R Z6065 u30 30),Z2206,Z2206⟩,⟨(R u45 Z3121 45),(R Z7385 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4366 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u60 Z1433 60),(R Z5164 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2330 45),(R Z6853 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3418,Z7749,Z3418,Z3418⟩⟩,⟨⟨Z500,(R Z4740 u72 72),Z500,Z500⟩,⟨Z1778,(R (R Z5318 u84 84) u86 86),Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z7024,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3658⟩,⟨⟨Z735,(R Z4881 u72 72),Z735,Z735⟩,⟨Z1985,(R Z5709 u96 96),Z1985,Z1985⟩,⟨(R u87 Z2831 87),(R Z7260 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z5062 u78 78),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u107 Z2230 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3188,Z7420,Z3188,Z3188⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4552,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1518,(R (R Z5193 u84 84) u86 86),Z1518,Z1518⟩,⟨(R Z2381 u78 78),(R Z6892 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3464,(R (R Z7793 u30 30) u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4762 u72 72) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1840,(R (R Z5377 u84 84) u96 96),Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R Z7066 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R Z4913 u78 78),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z2020,Z5741,Z2020,Z2020⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z7305 u16 16),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,Z3970⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4232,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u90 Z1341 90),(R (R Z5083 u78 78) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6743,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3260,Z7477,Z3260,Z3260⟩⟩,⟨⟨(R u87 Z343 87),(R Z4588 u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5220 u86 86),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨Z2477,(R Z6927 u16 16),Z2477,Z2477⟩,Z3522⟩,⟨⟨Z596,(R (R Z4788 u72 72) u84 84),Z596,Z596⟩,⟨Z1877,(R (R Z5454 u86 86) u96 96),Z1877,Z1877⟩,⟨(R u49 Z2688 49),Z7104,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3763⟩,⟨⟨Z906,Z4936,Z906,Z906⟩,⟨Z2064,(R Z5768 u96 96),Z2064,Z2064⟩,⟨(R Z2971 u26 26),(R (R Z7331 u16 16) u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨Z162,(R Z4288 u84 84),Z162,Z162⟩,⟨(R u90 Z1357 90),(R Z5142 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2310 45),Z6787,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3326,(R Z7599 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z437 65),Z4672,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1742,(R Z5276 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2509 113),Z6993,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩,⟨⟨(R u45 Z627 45),(R Z4853 u72 72),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u109 Z1931 109),(R Z5475 u86 86),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2774 120),(R Z7173 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3823⟩,⟨⟨Z999,(R Z5002 u96 96),Z999,Z999⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5817,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7361 u16 16) u64 64),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1064 u23 23),Z5007,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5827,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7366 u16 16) u30 30),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4329 u86 86) u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1395 91),(R (R Z5149 u78 78) u96 96),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2315 109),(R Z6809 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7624,Z3375,Z3375⟩⟩,⟨⟨Z470,Z4690,Z470,Z470⟩,⟨Z1754,Z5286,Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z7003 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3633⟩,⟨⟨(R u109 Z660 109),(R (R Z4860 u72 72) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1953,(R Z5486 u86 86),Z1953,Z1953⟩,⟨Z2804,(R (R Z7179 u16 16) u30 30),Z2804,Z2804⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4150 u78 78) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5036,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2217 43),(R Z6172 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3143 109),(R Z7392 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z237 65),Z4520,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1490 u30 30),(R Z5171 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2335 45),Z6869,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3436,(R Z7765 u64 64),Z3436,Z3436⟩⟩,⟨⟨(R u43 Z516 43),(R Z4746 u72 72),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1784,(R (R Z5326 u84 84) u86 86),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z7033 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3674⟩,⟨⟨(R Z749 u16 16),(R Z4889 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1991,(R Z5716 u96 96),Z1991,Z1991⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7292 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4212,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 (R u90 Z1283 90) 91),(R Z5067 u78 78),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨(R u107 Z2239 107),Z6716,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3207,Z7450,Z3207,Z3207⟩⟩,⟨⟨Z300,(R Z4562 u96 96),Z300,Z300⟩,⟨Z1576,(R Z5202 u84 84),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6900 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3491,Z7820,Z3491,Z3491⟩⟩,⟨⟨Z567,(R (R Z4769 u72 72) u86 86),Z567,Z567⟩,⟨Z1856,(R Z5389 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z7072,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3716⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z4920 u78 78),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z2047,(R Z5753 u96 96),Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z7316 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z3988 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4252,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1346 90),(R (R Z5093 u78 78) u86 86),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2272 107),(R Z6764 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3293,(R Z7532 u30 30),Z3293,Z3293⟩⟩,⟨⟨Z354,Z4616,Z354,Z354⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5261,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2483,Z6940,Z2483,Z2483⟩,Z3559⟩,⟨⟨Z608,(R (R Z4802 u72 72) u86 86),Z608,Z608⟩,⟨Z1885,(R Z5462 u86 86),Z1885,Z1885⟩,⟨Z2731,Z7155,Z2731,Z2731⟩,Z3771⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z4946 u84 84),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2076,(R Z5777 u96 96),Z2076,Z2076⟩,⟨(R u90 Z2991 90),(R Z7349 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩,(R Z4043 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4115,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1082 87),(R Z5013 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2176,Z5842,Z2176,Z2176⟩,⟨Z3105,(R Z7375 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4334 u86 86),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u91 Z1409 91),(R (R Z5155 u78 78) u96 96),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2323 109),Z6840,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3393,Z7718,Z3393,Z3393⟩⟩,⟨⟨(R Z480 u26 26),Z4708,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1769,Z5301,Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R Z7007 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4866 u72 72) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1962,(R Z5493 u86 86),Z1962,Z1962⟩,⟨(R u120 Z2818 120),(R Z7183 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3858⟩⟩,⟨⟨⟨Z35,(R Z4160 u78 78),Z35,Z35⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5045,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u43 Z2223 43),(R Z6244 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3151 109),(R (R Z7397 u16 16) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z255,Z4531,Z255,Z255⟩,⟨Z1499,(R Z5177 u78 78),Z1499,Z1499⟩,⟨(R u45 Z2339 45),(R Z6873 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3454,(R Z7776 u30 30),Z3454,Z3454⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4752 u72 72) u78 78) u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u107 Z1815 107),(R Z5368 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R Z7053 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩,⟨⟨Z758,(R Z4903 u72 72),Z758,Z758⟩,⟨Z1995,Z5724,Z1995,Z1995⟩,⟨(R u120 Z2877 120),(R Z7297 u16 16),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4216 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1293 91),(R (R (R Z5073 u78 78) u84 84) u86 86),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2243 43),Z6727,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3211,(R Z7455 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z315,(R Z4567 u96 96),Z315,Z315⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5211 u86 86),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨Z2435,(R Z6917 u16 16),Z2435,Z2435⟩,⟨Z3498,(R Z7832 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z586 u16 16),(R Z4776 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1862,(R Z5401 u84 84),Z1862,Z1862⟩,⟨(R u60 Z2648 60),Z7078,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4927 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2051,(R Z5759 u96 96),Z2051,Z2051⟩,⟨Z2942,(R Z7322 u16 16),Z2942,Z2942⟩,(R (R Z4010 u72 72) u96 96)⟩⟩,⟨⟨⟨Z147,(R Z4272 u84 84),Z147,Z147⟩,⟨(R u90 Z1350 90),(R (R Z5097 u78 78) u86 86),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2299 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4628,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5267,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),Z6953,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3591⟩,⟨⟨Z614,(R (R Z4807 u72 72) u86 86),Z614,Z614⟩,⟨Z1889,(R (R Z5466 u86 86) u96 96),Z1889,Z1889⟩,⟨Z2754,Z7161,Z2754,Z2754⟩,Z3794⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z4956 u86 86) u96 96),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u120 Z2081 120),(R Z5788 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7353 u16 16) u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩,(R Z4050 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R Z5019 u96 96),Z1102,Z1102⟩,⟨Z2203,Z5953,Z2203,Z2203⟩,⟨(R u45 Z3115 45),(R Z7381 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4348 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1430,(R Z5159 u78 78),Z1430,Z1430⟩,⟨(R u109 Z2327 109),(R Z6850 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3399,(R (R Z7740 u30 30) u64 64),Z3399,Z3399⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4733 u72 72) u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1774,Z5312,Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R Z7021 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3653⟩,⟨⟨(R Z696 u30 30),(R Z4874 u72 72),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1969,(R Z5502 u86 86),Z1969,Z1969⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7187 u16 16) u64 64),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4170 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1193 87),Z5056,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2227 107),(R (R Z6259 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7413,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z263,Z4548,Z263,Z263⟩,⟨Z1514,(R Z5185 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2360 109),Z6886,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,(R (R Z7786 u30 30) u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4759 u72 72) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1828 107),(R (R Z5374 u84 84) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,(R (R Z7059 u16 16) u30 30),Z2574,Z2574⟩,Z3689⟩,⟨⟨Z775,(R Z4910 u78 78),Z775,Z775⟩,⟨Z2012,Z5732,Z2012,Z2012⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7301 u16 16),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,Z3885⟩⟩,⟨⟨⟨Z88,Z4229,Z88,Z88⟩,⟨(R u90 Z1338 90),(R (R Z5080 u78 78) u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2247 43),Z6738,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3236 u64 64),Z7474,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4582 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1613 87),(R Z5215 u86 86),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6923 u16 16) u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3506,Z7840,Z3506,Z3506⟩⟩,⟨⟨(R Z590 u16 16),(R Z4782 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1873,(R Z5410 u84 84),Z1873,Z1873⟩,⟨(R (R Z2678 u84 84) u124 124),Z7090,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4931,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2058,(R Z5763 u96 96),Z2058,Z2058⟩,⟨(R u60 Z2957 60),(R Z7327 u16 16),(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨Z159,(R (R Z4276 u84 84) u96 96),Z159,Z159⟩,⟨(R u90 Z1354 90),(R Z5139 u78 78),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u45 Z2307 45),(R Z6777 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3323,Z7593,Z3323,Z3323⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4652,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5271 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6968,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩,⟨⟨Z618,(R Z4850 u72 72),Z618,Z618⟩,⟨(R u109 Z1918 109),(R (R Z5472 u86 86) u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2768,Z7167,Z2768,Z2768⟩,Z3811⟩,⟨⟨Z993,(R Z4961 u86 86),Z993,Z993⟩,⟨(R u120 Z2089 120),Z5806,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7357 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4130 u78 78) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5028,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u43 Z2212 43),Z6073,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3134 109),(R (R Z7387 u16 16) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4368 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 (R u90 Z1442 90) 91),(R Z5165 u78 78),(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u45 Z2331 45),(R Z6854 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3424,Z7754,Z3424,Z3424⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4741 u72 72) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1779,(R (R Z5319 u84 84) u86 86),Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z7025,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3660⟩,⟨⟨Z736,(R Z4882 u72 72),Z736,Z736⟩,⟨Z1987,(R Z5710 u96 96),Z1987,Z1987⟩,⟨(R u87 Z2833 87),Z7272,(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4185 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R Z5063 u78 78) u96 96),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u107 Z2232 107),(R (R Z6600 u30 30) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3197,Z7438,Z3197,Z3197⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4554 u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u90 Z1552 90),(R Z5197 u84 84),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6895,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3465,(R (R Z7795 u30 30) u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4763 u72 72) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1847,(R (R Z5380 u84 84) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4914 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z2021,Z5742,Z2021,Z2021⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7306 u16 16) u64 64),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4235,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1342 90),(R (R Z5086 u78 78) u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2251 43),Z6745,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3261,Z7479,Z3261,Z3261⟩⟩,⟨⟨Z344,Z4592,Z344,Z344⟩,⟨(R u91 Z1617 91),(R Z5221 u86 86),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2479,(R Z6930 u16 16),Z2479,Z2479⟩,Z3525⟩,⟨⟨Z599,(R (R (R Z4789 u72 72) u84 84) u96 96),Z599,Z599⟩,⟨Z1879,(R Z5455 u86 86),Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z7129,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3764⟩,⟨⟨(R Z907 u26 26),(R (R Z4937 u84 84) u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2067,(R Z5769 u96 96),Z2067,Z2067⟩,⟨(R u90 Z2979 90),(R Z7343 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨Z163,(R Z4292 u84 84),Z163,Z163⟩,⟨(R u90 Z1359 90),(R Z5143 u78 78),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2311 45),Z6790,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3327,(R Z7601 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z455,Z4673,Z455,Z455⟩,⟨Z1743,Z5277,Z1743,Z1743⟩,⟨(R u113 Z2510 113),Z6997,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩,⟨⟨(R u45 Z628 45),(R Z4854 u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1939,(R Z5476 u86 86),Z1939,Z1939⟩,⟨Z2777,(R Z7174 u16 16),Z2777,Z2777⟩,Z3825⟩,⟨⟨Z1003,Z5003,Z1003,Z1003⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5821,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z3061 60),(R (R Z7362 u16 16) u30 30),(R u60 Z3061 60),(R u60 Z3061 60)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1065 u23 23),Z5010,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5831,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z3076 60),(R (R Z7367 u16 16) u30 30),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4330 u86 86) u96 96),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u91 Z1404 91),(R (R Z5150 u78 78) u96 96),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2316 109),Z6812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,Z7627,Z3382,Z3382⟩⟩,⟨⟨Z472,Z4692,Z472,Z472⟩,⟨Z1755,Z5291,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z7004 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3635⟩,⟨⟨(R u109 Z663 109),(R (R Z4861 u72 72) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1955,(R Z5487 u86 86),Z1955,Z1955⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7180 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4152 u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5040,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2218 43),(R Z6234 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3145 109),(R Z7393 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z239 65),Z4524,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1491 u30 30),(R Z5172 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2336 45),Z6870,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3437,(R Z7770 u30 30),Z3437,Z3437⟩⟩,⟨⟨(R u43 Z519 43),(R Z4749 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u43 Z1789 43),(R (R Z5363 u84 84) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z7036 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩,⟨⟨Z752,(R Z4892 u72 72),Z752,Z752⟩,⟨Z1992,Z5719,Z1992,Z1992⟩,⟨(R u120 Z2874 120),(R Z7293 u16 16),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4213 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 (R u90 Z1284 90) 91),(R Z5068 u78 78),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u107 Z2240 107),Z6718,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3208,(R Z7452 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z304,(R Z4564 u96 96),Z304,Z304⟩,⟨Z1582,(R Z5203 u84 84),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6901 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3493,Z7821,Z3493,Z3493⟩⟩,⟨⟨Z568,(R Z4773 u72 72),Z568,Z568⟩,⟨Z1858,(R Z5391 u84 84),Z1858,Z1858⟩,⟨Z2626,(R Z7073 u30 30),Z2626,Z2626⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4921 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2048,(R Z5754 u96 96),Z2048,Z2048⟩,⟨(R u49 Z2908 49),(R Z7318 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R (R Z3992 u72 72) u86 86)⟩⟩,⟨⟨⟨Z139,(R (R Z4254 u84 84) u86 86),Z139,Z139⟩,⟨(R u90 Z1347 90),(R (R Z5094 u78 78) u86 86),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2273 107),(R Z6765 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u120 Z3298 120),(R Z7534 u30 30),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z357,Z4620,Z357,Z357⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5262,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2484,Z6941,Z2484,Z2484⟩,Z3560⟩,⟨⟨Z611,(R (R (R Z4803 u72 72) u86 86) u96 96),Z611,Z611⟩,⟨Z1886,(R Z5463 u86 86),Z1886,Z1886⟩,⟨Z2734,Z7158,Z2734,Z2734⟩,Z3773⟩,⟨⟨(R Z959 u23 23),(R Z4950 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2077,(R Z5778 u96 96),Z2077,Z2077⟩,⟨(R u90 Z2992 90),(R Z7350 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1083 87),(R Z5014 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2177,Z5856,Z2177,Z2177⟩,⟨(R u45 Z3108 45),(R (R Z7376 u16 16) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z194,(R Z4336 u86 86),Z194,Z194⟩,⟨(R u91 Z1411 91),(R (R Z5156 u78 78) u96 96),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3394,(R Z7734 u30 30),Z3394,Z3394⟩⟩,⟨⟨(R Z482 u26 26),Z4729,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1770,Z5302,Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R (R Z7008 u30 30) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3647⟩,⟨⟨(R Z693 u16 16),(R (R Z4867 u72 72) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1965,(R Z5497 u86 86),Z1965,Z1965⟩,⟨(R u120 Z2819 120),(R Z7184 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4164 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1186 87),Z5046,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2224 43),(R Z6254 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3158,(R Z7402 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z258,Z4532,Z258,Z258⟩,⟨Z1500,(R Z5178 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6875,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R Z7777 u30 30),Z3455,Z3455⟩⟩,⟨⟨(R Z533 u27 27),(R (R (R Z4753 u72 72) u78 78) u86 86),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u107 Z1818 107),(R Z5371 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z7055 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3683⟩,⟨⟨Z772,(R Z4904 u78 78),Z772,Z772⟩,⟨Z1999,Z5726,Z1999,Z1999⟩,⟨(R u120 Z2878 120),(R (R Z7298 u16 16) u30 30),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1334 90),(R (R Z5077 u78 78) u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2244 43),Z6728,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3232 u64 64),(R Z7456 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z318,(R Z4568 u96 96),Z318,Z318⟩,⟨(R u91 Z1610 91),(R (R Z5212 u86 86) u96 96),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R Z2456 u64 64),(R Z6919 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3500,Z7833,Z3500,Z3500⟩⟩,⟨⟨(R Z587 u16 16),(R Z4777 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1863,(R Z5403 u84 84),Z1863,Z1863⟩,⟨(R Z2651 u56 56),Z7079,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4928,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2053,(R Z5760 u96 96),Z2053,Z2053⟩,⟨Z2946,(R (R Z7323 u16 16) u30 30),Z2946,Z2946⟩,(R (R Z4011 u72 72) u96 96)⟩⟩,⟨⟨⟨Z149,(R (R Z4273 u84 84) u96 96),Z149,Z149⟩,⟨(R u90 Z1351 90),(R (R Z5100 u78 78) u86 86),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2300 45),(R Z6774 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3318,Z7558,Z3318,Z3318⟩⟩,⟨⟨(R Z375 u16 16),Z4632,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5268 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2492 49),Z6961,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3595⟩,⟨⟨Z615,(R (R Z4811 u72 72) u86 86),Z615,Z615⟩,⟨Z1890,(R (R Z5467 u86 86) u96 96),Z1890,Z1890⟩,⟨(R Z2757 u56 56),(R Z7162 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3799⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z4957 u86 86),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u120 Z2083 120),Z5790,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7354 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5020 u96 96),Z1105,Z1105⟩,⟨Z2204,(R Z5995 u30 30),Z2204,Z2204⟩,⟨(R u45 Z3117 45),(R (R Z7382 u16 16) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4352 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u60 Z1431 60),(R Z5160 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2328 109),(R Z6851 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,Z7742,Z3412,Z3412⟩⟩,⟨⟨(R u90 Z495 90),(R Z4734 u72 72),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1775,(R (R Z5316 u84 84) u86 86),Z1775,Z1775⟩,⟨(R u49 Z2527 49),Z7022,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3654⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4875 u72 72),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1979,(R Z5508 u86 86),Z1979,Z1979⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7196,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4172 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1200 87),(R (R Z5057 u78 78) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2228 107),(R Z6261 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7414 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z267,Z4549,Z267,Z267⟩,⟨Z1515,(R Z5186 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2361 109),Z6887,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,(R Z7789 u30 30),Z3462,Z3462⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4760 u72 72) u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1833,(R (R Z5375 u84 84) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z7060 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3691⟩,⟨⟨Z776,(R (R Z4911 u78 78) u96 96),Z776,Z776⟩,⟨Z2017,Z5737,Z2017,Z2017⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7302 u16 16),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4230,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1339 90),(R (R Z5081 u78 78) u84 84),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6739 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3237,Z7475,Z3237,Z3237⟩⟩,⟨⟨Z341,(R Z4584 u96 96),Z341,Z341⟩,⟨Z1614,(R Z5216 u86 86),Z1614,Z1614⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6925 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3517,Z7843,Z3517,Z3517⟩⟩,⟨⟨(R Z591 u16 16),(R Z4783 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1875,(R Z5411 u84 84),Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7101,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩,⟨⟨Z883,Z4932,Z883,Z883⟩,⟨Z2060,(R Z5766 u96 96),Z2060,Z2060⟩,⟨(R u60 Z2958 60),(R Z7329 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨Z160,(R Z4280 u84 84),Z160,Z160⟩,⟨(R u90 Z1355 90),(R Z5140 u78 78),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u45 Z2308 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3324,(R Z7596 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z406,Z4656,Z406,Z406⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5272 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6991 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R u45 Z622 45),(R Z4851 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u109 Z1924 109),(R Z5473 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2771 120),Z7170,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3817⟩,⟨⟨Z997,(R Z4964 u86 86),Z997,Z997⟩,⟨(R u120 Z2092 120),Z5810,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3042 107),(R Z7358 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4084 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4132 u78 78) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5030,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u43 Z2213 43),(R Z6097 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3137 109),(R Z7388 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4514 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1466,(R Z5166 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2332 45),(R (R Z6855 u30 30) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3432,Z7756,Z3432,Z3432⟩⟩,⟨⟨(R u90 Z505 90),(R Z4742 u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1780,(R (R Z5321 u84 84) u86 86),Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R Z7026 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3668⟩,⟨⟨(R Z746 u16 16),(R Z4883 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1988,(R Z5711 u96 96),Z1988,Z1988⟩,⟨(R u120 Z2868 120),(R Z7277 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4188 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5064 u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2233 107),(R Z6626 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3202,(R Z7444 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4556 u96 96),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R Z5198 u84 84) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6896,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3467,(R (R Z7796 u30 30) u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4766 u72 72) u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1849,(R (R Z5381 u84 84) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z7068,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z4915 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2043,Z5745,Z2043,Z2043⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7307 u16 16),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩,(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4236,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1343 90),(R (R Z5087 u78 78) u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6748 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3262,Z7480,Z3262,Z3262⟩⟩,⟨⟨(R u87 Z345 87),Z4596,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1618 87),(R Z5258 u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2480,(R (R Z6931 u16 16) u64 64),Z2480,Z2480⟩,Z3553⟩,⟨⟨Z602,(R (R Z4793 u72 72) u84 84),Z602,Z602⟩,⟨Z1882,(R Z5456 u86 86),Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7132,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩,⟨⟨(R Z908 u26 26),(R Z4941 u84 84),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z2072 u56 56),(R Z5772 u96 96),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u90 Z2982 90),(R (R Z7344 u16 16) u30 30),(R u90 Z2982 90),(R u90 Z2982 90)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨Z176,(R Z4296 u84 84),Z176,Z176⟩,⟨(R u91 Z1388 91),(R Z5146 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2312 45),(R Z6797 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3328,(R (R Z7604 u30 30) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z459,Z4675,Z459,Z459⟩,⟨Z1744,Z5278,Z1744,Z1744⟩,⟨(R u113 Z2512 113),(R Z7000 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨(R u45 Z634 45),(R Z4857 u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1943,(R Z5479 u86 86),Z1943,Z1943⟩,⟨(R Z2785 u86 86),(R Z7175 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3830⟩,⟨⟨Z1004,Z5004,Z1004,Z1004⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5822,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z3067 60),(R (R Z7363 u16 16) u30 30),(R u60 Z3067 60),(R u60 Z3067 60)⟩,Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31068 ok31068)
