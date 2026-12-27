import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29036 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 137455464202430) (lf 1071953475719888944) (lf 90119)) (node (lf 123708011454609) (lf 1135012670153392192) (lf 123708011454609) (lf 123708011454609)) (node (lf 33539064422427) (lf 9298086849239174463532) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 7674728314962298044424) (lf 16711885013) (lf 16711885013))) (node (node (lf 92919001325703) (lf 3195179) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716705222823) (lf 9150449830861283524624) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115221553312) (lf 9298086856935755857978) (lf 106115221553312) (lf 106115221553312)) (node (lf 1876131) (lf 101162317971468) (lf 1876131) (lf 1876131))) (node (node (lf 10035389090457605750796) (lf 3178857) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34637904994347) (lf 9298113859841822457880) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 14160461836) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1044913186124136462) (lf 7315742763) (lf 7315742763))) (node (node (lf 119307817394325) (lf 864780749256523806) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416491669) (lf 7379517376979811090472) (lf 12416491669) (lf 12416491669)) (node (lf 123709085573325) (lf 792708304429219848) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298276040563618513108) (lf 1044925280483246116) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1597579) (lf 3227907) (lf 936846586276347954) (lf 1597579)) (node (lf 11611218085) (lf 1008922877850550356) (lf 11611218085) (lf 11611218085)) (node (lf 68723839311931) (lf 1135009369000722478) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 792714901499052044) (lf 2056413) (lf 2056413))) (node (node (lf 2885804043) (lf 3277113) (lf 2885804043) (lf 2885804043)) (node (lf 8560081976655523119240) (lf 9298167898639304491024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125907840344261) (lf 9298086860234290741312) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 127550597431308) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 61027123585063) (lf 819741997224280094) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947084) (lf 950352991003951142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 91270203015206) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269899) (lf 107213926809644) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 9298059825442386935848) (lf 101717107957927) (lf 101717107957927)) (node (lf 679955) (lf 639585921125171208) (lf 679955) (lf 679955)) (node (lf 8121131065) (lf 792724801130463270) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13221568645) (lf 3375377) (lf 1071961172301299772) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 8264852992934283558928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 7379535399074901999670) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305045) (lf 882795691481792524) (lf 15101305045) (lf 15101305045))) (node (node (lf 17043571204107) (lf 3424585) (lf 17043571204107) (lf 17043571204107)) (node (lf 1053944578930204834) (lf 8264916047727113371672) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13490512007) (lf 8265096220299510841420) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7674584203072756809742) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876933) (lf 819734301515366416) (lf 10268876933) (lf 10268876933)) (node (lf 3288702993) (lf 9150449838557864919070) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 950360688256548912) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315726417) (lf 1098979474886524984) (lf 7315726417) (lf 7315726417))) (node (node (lf 10551960965571011592206) (lf 107214866432046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076653869361651826838) (lf 954857684640055340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 6789149491433807593480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8255332411) (lf 936839989206581286) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 1098982770468552766) (lf 11208417415)) (node (lf 57728185999399) (lf 8264916043329066860560) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356260913) (lf 9298086854736732602422) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709622460577) (lf 93465736462348) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7600770206283894702214) (lf 3359063) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941055082509) (lf 9297996766251510611992) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 950352988990685192) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 8781442890692871716878) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671546503) (lf 107212584632344) (lf 10671546503) (lf 10671546503)) (node (lf 11289668611578869858322) (lf 774711497971826728) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5436465225) (lf 127557509644348) (lf 5436465225) (lf 5436465225)) (node (lf 66528306159701) (lf 747687702123823140) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805829777) (lf 878307492936286266) (lf 10805829777) (lf 10805829777)) (node (lf 136901614297257) (lf 7600923344060025405484) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023623) (lf 828737102253850632) (lf 2023623) (lf 2023623)) (node (lf 8389369917) (lf 93465736609834) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1024097) (lf 8560226095687728234544) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1008916280780783688) (lf 352291) (lf 352291)) (node (lf 94905178124558541550600218) (lf 9150593961442522431532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272217) (lf 936823496532164616) (lf 15101272217) (lf 15101272217))) (node (node (lf 110511187435657) (lf 3522863) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716705222821) (lf 9150485859658302554128) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630403) (lf 9298276008120105762874) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 114354578489356) (lf 1892515) (lf 1892515))) (node (node (lf 97316511015049) (lf 3309933) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189316623) (lf 6346436652957855711262) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 14160855052) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 792714902304587796) (lf 16040943819) (lf 16040943819))) (node (node (lf 119309428072601) (lf 1008895937332641822) (lf 119309428072601) (lf 119309428072601)) (node (lf 101167016476820) (lf 9297978760649094119464) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085573265) (lf 1044909887320064008) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130803) (lf 855774096402137124) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 872488965) (lf 3350935) (lf 101162318004280) (lf 872488965)) (node (lf 15369314469) (lf 1117015865977405536) (lf 15369314469) (lf 15369314469)) (node (lf 1423205656265465914) (lf 1135017065582231598) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728667) (lf 90170691190796) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3277117) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 9150296712871999160344) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 9150593972437638709312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 134148204101644) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 1116979577059917854) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989769924) (lf 1098994318696153126) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131407344877774) (lf 1044926383753330726) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12550660251) (lf 864785690951942188) (lf 12550660251) (lf 12550660251)) (node (lf 105015777091735) (lf 8265069178910537269288) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 738678308946083848) (lf 1728659) (lf 1728659)) (node (lf 136905641238745) (lf 8560118003799113007142) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1105927) (lf 3391763) (lf 1044949469739221052) (lf 1105927)) (node (lf 1035920284480454790) (lf 756683905322778640) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691405471) (lf 9297996782744185028662) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 792724797103849484) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863553039) (lf 3391821) (lf 43433863553039) (lf 43433863553039)) (node (lf 1417261) (lf 900803493190025240) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9298167931624653324364) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 6789149494732342476814) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220741) (lf 878307490117713936) (lf 1220741) (lf 1220741)) (node (lf 4362477585) (lf 9298059819944828796958) (lf 4362477585) (lf 4362477585)) (node (lf 131405532717199) (lf 1044951123838697520) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315529777) (lf 1044939577892864062) (lf 7315529777) (lf 7315529777))) (node (node (lf 86441664369572064459407374) (lf 116561319460910) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 6863008545114027376684) (lf 31339772715033) (lf 31339772715033)) (node (lf 974937) (lf 9002758780282980319240) (lf 974937) (lf 974937)) (node (lf 16980599019) (lf 792726996932493354) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 22541129293831) (lf 3195173) (lf 1044942872938086468) (lf 22541129293831)) (node (lf 57727649128485) (lf 864770297587679248) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738222010417) (lf 9298167919530025418806) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709823778976) (lf 882802288551657484) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 927828394254614662) (lf 3539291) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 59926672416781) (lf 9298023787849274884120) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 936823494854443016) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 936826793187835918) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1253401) (lf 900827138058944536) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 7527046293573482151976) (lf 12550856883) (lf 12550856883)) (node (lf 5436465169) (lf 950373883335802942) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781798484) (lf 765702100633337892) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 106113677910169) (lf 954870335869190202) (lf 106113677910169) (lf 106113677910169)) (node (lf 16711688377) (lf 9298023798844391161900) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 8781478916191355863048) (lf 1777753) (lf 1777753)) (node (lf 139105000128732) (lf 936842188229836842) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 1335429) (lf 991297) (lf 8781695110963702595632) (lf 1335429)) (node (lf 1400995) (lf 927853686511222860) (lf 1400995) (lf 1400995)) (node (lf 138001528610987) (lf 864791188308672558) (lf 138001528610987) (lf 138001528610987)) (node (lf 9150593986187708924056) (lf 9003056017858387312648) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 7379382255801213173892) (lf 3195187) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 9298077826646756917264) (lf 128105521160357) (lf 128105521160357)) (node (lf 55531042054213) (lf 9150485886046581620800) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990851) (lf 134148203708428) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559503) (lf 3482023) (lf 114910844559503) (lf 114910844559503)) (node (lf 61026184060943) (lf 9150341752166807830558) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 936826793389326350) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030764498567338) (lf 765702107344224292) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7969822190145161576584) (lf 1135014319085289502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 134152767963284) (lf 7527136365566029725736) (lf 134152767963284) (lf 134152767963284)) (node (lf 123709085524113) (lf 6051171642093026263048) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023667) (lf 1044925280752042020) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 8560172056890246201400) (lf 1409392645)) (node (lf 1368103) (lf 1135043453861691459) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 1117005965339246638) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020867216195738) (lf 104464342564876) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 42332338626571) (lf 3350935) (lf 42332338626571) (lf 42332338626571)) (node (lf 90068884478223274941366282) (lf 7084306412609045069848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 87970460172302) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 684626312694005776) (lf 1220629) (lf 1220629)) (node (lf 3288719405) (lf 8264961087021922041886) (lf 3288719405) (lf 3288719405)) (node (lf 120960239378628) (lf 116009885728810) (lf 120960239378628) (lf 120960239378628)) (node (lf 7449976881) (lf 1044931881311469616) (lf 7449976881) (lf 7449976881))) (node (node (lf 14832378005) (lf 918841537910636588) (lf 14832378005) (lf 14832378005)) (node (lf 105015642841239) (lf 9298167911833444024360) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 855771899257929736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 936839987327369254) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2617434119) (lf 3375385) (lf 1071984262045827132) (lf 2617434119)) (node (lf 26940786663461) (lf 7379454313390888255504) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575583) (lf 9298023804341949300790) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 91266713174028) (lf 1810637) (lf 1810637))) (node (node (lf 43433863667727) (lf 3408207) (lf 43433863667727) (lf 43433863667727)) (node (lf 59926672416811) (lf 7379517368183718068248) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 9298167932724164952142) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 747675610717143054) (lf 16577781927) (lf 16577781927))) (node (node (lf 3691192343) (lf 1008885487811190800) (lf 3691192343) (lf 3691192343)) (node (lf 106114751766673) (lf 8265069173412979130398) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071971074416623758) (lf 950367285460631602) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 663601) (lf 1044942876427747396) (lf 663601) (lf 663601))) (node (node (lf 105014166282383) (lf 138551552344110) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524279021593) (lf 9150404810258172526636) (lf 66524279021593) (lf 66524279021593)) (node (lf 103367511432038938879508502) (lf 6789194527430081380360) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056379) (lf 828755793951522858) (lf 2056379) (lf 2056379)))) (node (node (node (lf 40133852209157) (lf 3326245) (lf 1071971067906326608) (lf 40133852209157)) (node (lf 31339370061833) (lf 8264961079325340647440) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691389105) (lf 7822284280641524072506) (lf 106115691389105) (lf 106115691389105)) (node (lf 876647) (lf 1071953475719790604) (lf 876647) (lf 876647))) (node (node (lf 44531361898509) (lf 3440993) (lf 44531361898509) (lf 44531361898509)) (node (lf 59927477723149) (lf 9298059816646293913624) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668971721) (lf 1098994316682887176) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835670185) (lf 7674701296663068655630) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10330573028832560988180) (lf 1008895936929988632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16308986035) (lf 9297933724652820332584) (lf 16308986035) (lf 16308986035)) (node (lf 6510223437) (lf 1098994320709419076) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 7674638258362913259556) (lf 16443662549) (lf 16443662549))) (node (node (lf 12953329817) (lf 1135014320964337722) (lf 12953329817) (lf 12953329817)) (node (lf 136902151184553) (lf 9298059827641410191404) (lf 136902151184553) (lf 136902151184553)) (node (lf 5973385241) (lf 1044909887320457224) (lf 5973385241) (lf 5973385241)) (node (lf 16846348527) (lf 7231952435987167510576) (lf 16846348527) (lf 16846348527))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 936846584397135922) (lf 1335431)) (node (lf 10773348923201055662114) (lf 954876383787122766) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1126004372998078618) (lf 1135007169977434158) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 78069352218636) (lf 614427) (lf 614427))) (node (node (lf 7379454317793767399556) (lf 3359031) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 8265096187314162008080) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681079912863791333380) (lf 9150503900445091135552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 107759387836428) (lf 1876069) (lf 1876069))) (node (node (lf 114910844690577) (lf 3252619) (lf 114910844690577) (lf 114910844690577)) (node (lf 34637770743823) (lf 7527046288075924013086) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458639373) (lf 116012436684880) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 936838893184614436) (lf 7315497005) (lf 7315497005))) (node (node (lf 2080595979) (lf 1008898686447255592) (lf 2080595979) (lf 2080595979)) (node (lf 34638441930791) (lf 9150449844055423057960) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322158224) (lf 7010402333927667777544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 7010555472807673069606) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 1044936275868319800) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 8264825971336519286800) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211743) (lf 1117015860944044078) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 792723697592205324) (lf 8389402717) (lf 8389402717))) (node (node (lf 9887797105876965343236) (lf 3342661) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167038635) (lf 774702701878804504) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302181895) (lf 9150593976835685220424) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 87970460565518) (lf 15369543845) (lf 15369543845))) (node (node (lf 1243039678052057092) (lf 756694357259911184) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737416622097) (lf 8264979101420431556638) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465358) (lf 1044951123436044330) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909393) (lf 936849888300892216) (lf 909393) (lf 909393))) (node (node (lf 14765260954) (lf 1135001675037114412) (lf 14765260954) (lf 14765260954)) (node (lf 7010591510958326464662) (lf 864785690750468140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 738665109706276872) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531562716496056) (lf 855775195913764902) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13355786375) (lf 3522841) (lf 7674728344649111994430) (lf 13355786375)) (node (lf 31339370061863) (lf 9297915697060171284496) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292319) (lf 9298059833138968330294) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 93462515236876) (lf 778271) (lf 778271))) (node (node (lf 87420906365063) (lf 3375445) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538124898317) (lf 9297978751853001097240) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 9298276022413756923988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274569) (lf 7010555459613533536270) (lf 7047274569) (lf 7047274569))) (node (node (lf 10268893319) (lf 1134996725959720976) (lf 10268893319) (lf 10268893319)) (node (lf 105564995944592) (lf 9298113863140357341214) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412365) (lf 950367285863284792) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 1098992669026058320) (lf 7852679219) (lf 7852679219))) (node (node (lf 855771900802187406) (lf 1008906383028650038) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12416639129) (lf 9150422824656682041388) (lf 12416639129) (lf 12416639129)) (node (lf 1777815) (lf 8560081958509419560968) (lf 1777815) (lf 1777815)) (node (lf 8389615677) (lf 855777391849996330) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 40134926082057) (lf 3260711) (lf 9003083092232709718120) (lf 40134926082057)) (node (lf 97318121824421) (lf 9297996761853464100880) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115624272048) (lf 8265042167208377647162) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892581) (lf 101159096745996) (lf 1892581) (lf 1892581))) (node (node (lf 26939175837705) (lf 3162467) (lf 26939175837705) (lf 26939175837705)) (node (lf 11812577450) (lf 8265069170114444247064) (lf 11812577450) (lf 11812577450)) (node (lf 8560226109437932765320) (lf 116009885581324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 7674728318260832927758) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 101715631349911) (lf 878294296917508126) (lf 101715631349911) (lf 101715631349911)) (node (lf 16443187379) (lf 1116985074618056744) (lf 16443187379) (lf 16443187379)) (node (lf 53331750363153) (lf 1099005866588143720) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712114405) (lf 828752498637864996) (lf 16712114405) (lf 16712114405))) (node (node (lf 15101075617) (lf 954870336271843392) (lf 15101075617) (lf 15101075617)) (node (lf 1531963) (lf 9150503889449974857772) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 7231979435594699227144) (lf 5973286937) (lf 5973286937)) (node (lf 16779231470) (lf 882802288551755824) (lf 16779231470) (lf 16779231470)))))) (node (node (node (node (node (lf 155655) (lf 1024121) (lf 1098975073886765104) (lf 155655)) (node (lf 8265006124671624741008) (lf 1135014321366990912) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 67624059232299) (lf 8265096202707324796972) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368537) (lf 8560172030501967134728) (lf 14564368537) (lf 14564368537))) (node (node (lf 92918464454789) (lf 3244331) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824393) (lf 9298023783451228373008) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 9298113878533520130106) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1098979471933243404) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750792) (lf 3211625) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941189349391) (lf 9150593950447406153752) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 116011630624780) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 8781695092272004923406) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715094446217) (lf 878307491057238046) (lf 101715094446217) (lf 101715094446217)) (node (lf 16443187365) (lf 7527091329569755938856) (lf 16443187365) (lf 16443187365)) (node (lf 114912858316945) (lf 74770817318920) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023543) (lf 90167201726500) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3252619) (lf 882806686598266936) (lf 1597587)) (node (lf 95119098552453) (lf 1117009268907638868) (lf 95119098552453) (lf 95119098552453)) (node (lf 68723570860077) (lf 1008911876090232878) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810587) (lf 828743699054886924) (lf 1810587) (lf 1810587))) (node (node (lf 80396297311661228071944203) (lf 3391803) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8560118005452542083208) (lf 9298275985030361579536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713432342661) (lf 8265096213702441074752) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1071984262045827084) (lf 7852630117) (lf 7852630117))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 61026049777679) (lf 837756396002197534) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 116009617293350) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 855775199403425830) (lf 7449731119) (lf 7449731119))) (node (node (lf 1532059) (lf 878304193461829676) (lf 1532059) (lf 1532059)) (node (lf 101717107957911) (lf 8265060171711282511912) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 8781289765007005958152) (lf 1745107) (lf 1745107)) (node (lf 66528306077753) (lf 9002803832771928522790) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3440913) (lf 936856480001851452) (lf 11074183301)) (node (lf 127005875314855) (lf 9150296708473952649232) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638307647519) (lf 7527109351664846848054) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305037) (lf 936838887815544844) (lf 15101305037) (lf 15101305037))) (node (node (lf 17043571204103) (lf 3457353) (lf 17043571204103) (lf 17043571204103)) (node (lf 1053936882281627786) (lf 9150359763266782461976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503843527) (lf 9150539935839179931724) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 738668411462385678) (lf 7449927719) (lf 7449927719))) (node (node (lf 1253525) (lf 837748700024881168) (lf 1253525) (lf 1253525)) (node (lf 35737416572945) (lf 9298023791147809767454) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858267791) (lf 116010288382000) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315726385) (lf 104464342564924) (lf 7315726385) (lf 7315726385))) (node (node (lf 10551960982613777399830) (lf 107215269134382) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1515577) (lf 1008900880973807660) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 747672308961034248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255266875) (lf 1071947978162143270) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 8560226106682844512324) (lf 13356032135)) (node (lf 57727112241161) (lf 9150359758868735950864) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592317) (lf 9150539923744552026166) (lf 4362592317) (lf 4362592317)) (node (lf 123709823844560) (lf 1098971775351734284) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 927820697673220230) (lf 3424599) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 59926672416805) (lf 7600923333064909127704) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 950356287525617672) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 7010564466812788293646) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282224791) (lf 878301993096364056) (lf 12282224791) (lf 12282224791)) (node (lf 11289920815357227327522) (lf 6862963506918730334248) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535523123217) (lf 14160855100) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867093) (lf 7010510435711887654948) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12953329823) (lf 900822190994817082) (lf 12953329823) (lf 12953329823)) (node (lf 136901614297241) (lf 7822284272944942678060) (lf 136901614297241) (lf 136901614297241)) (node (lf 1630359) (lf 7010591485112017682440) (lf 1630359) (lf 1630359)) (node (lf 68727329366077) (lf 1071950177185005610) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1106053) (lf 1024065) (lf 936845486764720176) (lf 1106053)) (node (lf 417827) (lf 1117002671837872200) (lf 417827) (lf 417827)) (node (lf 94905178124557991190806554) (lf 9298167914032467279916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 8781587002582412951560) (lf 16711885001) (lf 16711885001))) (node (node (lf 110512261177481) (lf 3178801) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121808009) (lf 9298059812248247402512) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 127550328635404) (lf 1990891) (lf 1990891))) (node (node (lf 114908697059465) (lf 3342701) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026184060967) (lf 7084306415907579953182) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893197963) (lf 134154579509260) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 792714905525813268) (lf 16040943787) (lf 16040943787))) (node (node (lf 6789122479188201341064) (lf 1008913529518686238) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134152768077988) (lf 7379535391378320605224) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085556937) (lf 74774038544392) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040055) (lf 7674728330355460833316) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1098979471933276216) (lf 1409359877)) (node (lf 11611185285) (lf 1135030262339436640) (lf 11611185285) (lf 11611185285)) (node (lf 1423205656064114732) (lf 1008918473160097838) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056395) (lf 91270202834956) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3309885) (lf 11476885643) (lf 11476885643)) (node (lf 32438747504683) (lf 9297870665461944008728) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412634141899923931268) (lf 9298167925027583557696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 7674512145478718750734) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1134993975837835294) (lf 1450033) (lf 1450033)) (node (lf 114362968260804) (lf 950356289807319082) (lf 114362968260804) (lf 114362968260804)) (node (lf 7449976937) (lf 91270203408422) (lf 7449976937) (lf 7449976937))) (node (node (lf 12550627475) (lf 878307491996762156) (lf 12550627475) (lf 12550627475)) (node (lf 135802505339063) (lf 9298086847040151207976) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 792721504474628104) (lf 1744981) (lf 1744981)) (node (lf 136905641238713) (lf 828753598149492774) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 114356457701436) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 6715371526736136437776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575611) (lf 7527136373262611120182) (lf 12953575611) (lf 12953575611)) (node (lf 16980353237) (lf 91263491948556) (lf 16980353237) (lf 16980353237))) (node (node (lf 25840603750411) (lf 3457357) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941055131685) (lf 1008889885857529880) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 9298276018015710412876) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 747675607495917582) (lf 15638257831) (lf 15638257831))) (node (node (lf 1745045) (lf 900799095143686160) (lf 1745045) (lf 1745045)) (node (lf 91880723694654925561987088) (lf 8265060166213724373022) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1071971074416656582) (lf 116010288775216) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 860241) (lf 104464342941758) (lf 860241) (lf 860241))) (node (node (lf 88521357615247) (lf 123158389325870) (lf 88521357615247) (lf 88521357615247)) (node (lf 66524279136297) (lf 7084369473998944649260) (lf 66524279136297) (lf 66524279136297)) (node (lf 729111) (lf 6789167505832317108232) (lf 729111) (lf 729111)) (node (lf 16980598971) (lf 792727000153718826) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133852209159) (lf 3227941) (lf 1098986069003436100) (lf 40133852209159)) (node (lf 31338833158153) (lf 1008885487811018768) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575929) (lf 9298276005921082507318) (lf 4362575929) (lf 4362575929)) (node (lf 123709555343520) (lf 936845484885409804) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 33538124849165) (lf 7822320290746845429784) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 950373879711924232) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 1044913185855340558) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 31337759285257) (lf 918841536568459288) (lf 31337759285257) (lf 31337759285257)) (node (lf 12282388627) (lf 7822194198753371848744) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 950373883738456132) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936103172250566740) (lf 7010528450110397169700) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 106113677910161) (lf 1008913531397734458) (lf 106113677910161) (lf 106113677910161)) (node (lf 12416524441) (lf 7527172396562072010796) (lf 12416524441) (lf 12416524441)) (node (lf 6510288981) (lf 9002839845076273135624) (lf 6510288981) (lf 6510288981)) (node (lf 16980590812) (lf 1044928579286925354) (lf 16980590812) (lf 16980590812))))) (node (node (node (node (lf 1597573) (lf 8120967233) (lf 1071953475720282160) (lf 1597573)) (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 138001260109995) (lf 927841584031383598) (lf 138001260109995) (lf 138001260109995)) (node (lf 778333) (lf 738668406630367244) (lf 778333) (lf 778333))) (node (node (lf 7379454313395251101828) (lf 3227955) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 8265069165716397735952) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734143692805) (lf 9298059838636526469184) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990819) (lf 936853181466918924) (lf 1990819) (lf 1990819))) (node (node (lf 97317584773257) (lf 3178869) (lf 97317584773257) (lf 97317584773257)) (node (lf 34637770743847) (lf 9297915704756752678942) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162629) (lf 116008007073806) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 828752502127525924) (lf 7315742797) (lf 7315742797))) (node (node (lf 7969822190145161560200) (lf 878304193193394216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 7600923341861002149928) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 6493893499862860808200) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577880247) (lf 765703200144965670) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 3391755) (lf 882806689282687032) (lf 2483134469)) (node (lf 30239724216359) (lf 1135043458626453624) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244527) (lf 1135020364117164078) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 114359947362316) (lf 1810525) (lf 1810525))) (node (node (lf 42332338626565) (lf 3547567) (lf 42332338626565) (lf 42332338626565)) (node (lf 90068884532266470469812234) (lf 8264898033328603856920) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302198343) (lf 8265069196502723313736) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 855771899660582926) (lf 15638241445) (lf 15638241445))) (node (node (lf 46730922074131) (lf 878285499884830736) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737416622121) (lf 9150404802561591132190) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 950363986388828202) (lf 1695823) (lf 1695823)) (node (lf 909417) (lf 96767761547312) (lf 909417) (lf 909417))) (node (node (lf 10738679956) (lf 954870334929666092) (lf 10738679956) (lf 10738679956)) (node (lf 135802505322675) (lf 9298275998224501112872) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 936836692550746120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1121531563521933496) (lf 1044926379994873894) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 1099005860212703292) (lf 9597689991)) (node (lf 31338833174565) (lf 7600815242275805528080) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911309471) (lf 7527172402059630149686) (lf 105015911309471) (lf 105015911309471)) (node (lf 2072797) (lf 1071947978161569804) (lf 2072797) (lf 2072797))) (node (node (lf 81605370723245044522893318) (lf 3440975) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538124898341) (lf 7527091320773662916632) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 9298276019115222040654) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 765690006005432334) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080563219) (lf 1008913528579162128) (lf 2080563219) (lf 2080563219)) (node (lf 106114751733905) (lf 9150512888952648220702) (lf 106114751733905) (lf 106114751733905)) (node (lf 1071970524325265550) (lf 116010422992946) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577299093589848621104) (lf 107762877825092) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 105014031999119) (lf 878304194132918326) (lf 105014031999119) (lf 105014031999119)) (node (lf 11511308765289750265880) (lf 9297978762848117375020) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1777875) (lf 792708305234821128) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 8560118005998136262698) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 22541666230281) (lf 3162407) (lf 1098992666073202768) (lf 22541666230281)) (node (lf 57728186064937) (lf 9150404794865009737744) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691389089) (lf 8265006138411358617658) (lf 106115691389089) (lf 106115691389089)) (node (lf 942187) (lf 1098975073886666764) (lf 942187) (lf 942187))) (node (node (lf 26939175854089) (lf 3473761) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318390292645) (lf 8265060162915189489688) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 14161281036) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 8560145012202737745934) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 84628054252196339615170568) (lf 1008913529116033048) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8929061901273685835922) (lf 864783491727212584) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395921) (lf 114356457726032) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028053) (lf 792723701618835492) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15100813465) (lf 900827140743299136) (lf 15100813465) (lf 15100813465)) (node (lf 136902151184537) (lf 7600977387255553949740) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967257) (lf 74774038937608) (lf 8120967257) (lf 8120967257)) (node (lf 16846348479) (lf 7674674293757002055728) (lf 16846348479) (lf 16846348479))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1044932977064640562) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1008919579315667022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1126004372998013082) (lf 864793387331960878) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 936826793187459084) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1138699) (lf 3408183) (lf 1138699) (lf 1138699)) (node (lf 128105521160329) (lf 9150539902853831098384) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 9298077853035035983936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1044949469739221004) (lf 7315726437) (lf 7315726437))) (node (node (lf 792721505079378056) (lf 3277175) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 61027123585067) (lf 8264916051025648255006) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928551661581) (lf 950352990869733412) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 1044925284241702948) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3959676955) (lf 1008913530189774888) (lf 3959676955) (lf 3959676955)) (node (lf 65425170178103) (lf 9298023796645367906344) (lf 65425170178103) (lf 65425170178103)) (node (lf 1008921229187940496) (lf 7231763262812585050120) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 7231916401692590342182) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630814725) (lf 3293453) (lf 1098979471933669432) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 9150269686876188377104) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356146207) (lf 1135030259721961518) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 828752495148040204) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797121270128132100) (lf 3293511) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 129204227498123) (lf 7084324427007554584600) (lf 129204227498123) (lf 129204227498123)) (node (lf 98531217785703672605851654) (lf 9298167929425630068808) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099005867796758692) (lf 1071944681774759950) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1243039678253408260) (lf 878294295977984016) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 4362477615) (lf 9297996769550045495326) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929432590) (lf 116009886122026) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909361) (lf 1044936279357980728) (lf 909361) (lf 909361))) (node (node (lf 14765211796) (lf 1135014320024813612) (lf 14765211796) (lf 14765211796)) (node (lf 9076653869361651925158) (lf 900814488306303020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 7231862342004387381256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121530463204868280) (lf 9002866883166711824422) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 8560172060188781084734) (lf 10134610055)) (node (lf 26940786663433) (lf 774698303832293392) (lf 26940786663433) (lf 26940786663433)) (node (lf 864796144299327646) (lf 9150503894947532996662) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 855777391849848844) (lf 1843297) (lf 1843297))) (node (node (lf 113809185431687) (lf 3391829) (lf 113809185431687) (lf 113809185431687)) (node (lf 59927477723179) (lf 7084387477402337886232) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 9298276029010826690656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8121032777) (lf 7231916388498450808846) (lf 8121032777) (lf 8121032777))) (node (node (lf 12282175639) (lf 1134986279256612880) (lf 12282175639) (lf 12282175639)) (node (lf 105564995911824) (lf 9150593953745941037086) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436465229) (lf 116010825646136) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 127554087125096) (lf 16443662515) (lf 16443662515))) (node (node (lf 855771900802154638) (lf 1008913531129298998) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16711622839) (lf 9297996777246626889772) (lf 16711622839) (lf 16711622839)) (node (lf 1728711) (lf 792708308456046600) (lf 1728711) (lf 1728711)) (node (lf 8389566573) (lf 882798990016872490) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 1099009158747635820) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 7379562399781945344016) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115624272032) (lf 9150485882748046737466) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925349) (lf 882806686598234124) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 3260771) (lf 44531361882121) (lf 44531361882121)) (node (lf 11611226276) (lf 9298086838244058185752) (lf 11611226276) (lf 11611226276)) (node (lf 8560262138234951729288) (lf 116010288283660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129196200) (lf 8560226076996030562318) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 101715094462601) (lf 878296495940796446) (lf 101715094462601) (lf 101715094462601)) (node (lf 12013838485) (lf 1134999473395974184) (lf 12013838485) (lf 12013838485)) (node (lf 5436416017) (lf 130856044576876) (lf 5436416017) (lf 5436416017)) (node (lf 16712114389) (lf 855774093315112996) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677861009) (lf 1008911880586788928) (lf 106113677861009) (lf 106113677861009)) (node (lf 34638710399027) (lf 9298077842039919706156) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 7674701293364533772296) (lf 8120901657) (lf 8120901657)) (node (lf 16779231422) (lf 936845484885508144) (lf 16779231422) (lf 16779231422)))))) (node (node (node (node (node (lf 155659) (lf 8389599329) (lf 7674728336952530599984) (lf 155659)) (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 34638576115755) (lf 9150539918246993887276) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 882780301003620360) (lf 15101272265) (lf 15101272265))) (node (node (lf 110512261111941) (lf 3309867) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289447) (lf 7527172381168909221904) (lf 128104984289447) (lf 128104984289447)) (node (lf 581699) (lf 9150593969139103825978) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 104457765879820) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605734408) (lf 3342697) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 61026184060971) (lf 9298167903037351002136) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893214411) (lf 116012436029452) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 1071934784022609934) (lf 7181262891) (lf 7181262891))) (node (node (lf 101715631349897) (lf 900827138461597726) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443187349) (lf 8264961092519480180776) (lf 16443187349) (lf 16443187349)) (node (lf 123709085573321) (lf 882780298318807048) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 1071946878650122276) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 936849882932019256) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 1423172670715281452) (lf 1116998268757737518) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728715) (lf 81367887151116) (lf 1728715) (lf 1728715))) (node (node (lf 10403045515) (lf 3178813) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009301034123400) (lf 7084261376612771282968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125908377247941) (lf 9150539929242110165056) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 1099005860212703244) (lf 7315693637) (lf 7315693637))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61027123585039) (lf 864777994169073694) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724082885) (lf 950367284655325222) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 882796797167697958) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671579283) (lf 864785690750451747) (lf 10671579283) (lf 10671579283)) (node (lf 135802102669491) (lf 9150503887250951602216) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 666607515668217864) (lf 1728707) (lf 1728707)) (node (lf 8121032761) (lf 828753594928267302) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 1044942872669356092) (lf 13221666949)) (node (lf 819747502366670982) (lf 9297870661063897497616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 11732417495893667069982) (lf 8264979114614571089974) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16980386013) (lf 1044925280483049484) (lf 16980386013) (lf 16980386013))) (node (node (lf 25840603766799) (lf 3539273) (lf 25840603766799) (lf 25840603766799)) (node (lf 8633913990596238000266) (lf 9297933715856727310360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893165191) (lf 9298113888429124780108) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 6272640660667535507470) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295441557) (lf 878304191582781456) (lf 14295441557) (lf 14295441557)) (node (lf 4362477609) (lf 8265042151815214858270) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 950367285326413872) (lf 131405666967695) (lf 131405666967695)) (node (lf 893009) (lf 10738303036) (lf 893009) (lf 893009))) (node (node (lf 10551960982613777399822) (lf 109964249595950) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558553) (lf 1116987273641312300) (lf 35737953558553) (lf 35737953558553)) (node (lf 778329) (lf 7674593206973476683784) (lf 778329) (lf 778329)) (node (lf 2072827) (lf 1098969576329019430) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 936856481880997956) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 9297933711458680799248) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356228145) (lf 9298113876334496874550) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013430876934635680) (lf 828759092217905164) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 927828394321764490) (lf 3473751) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 33538393350157) (lf 8265006119719660945432) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035271) (lf 116007604027400) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 7010591488410552565774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12282159239) (lf 878304192119652376) (lf 12282159239) (lf 12282159239)) (node (lf 11289920813158002606098) (lf 7084324435803647606824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223439) (lf 130856044576828) (lf 6510223439) (lf 6510223439)) (node (lf 13724936103172250681444) (lf 7674593222366639472676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15100813471) (lf 900827140340645946) (lf 15100813471) (lf 15100813471)) (node (lf 12953526441) (lf 8265006130714777223212) (lf 12953526441) (lf 12953526441)) (node (lf 2023575) (lf 7674674271766769500168) (lf 2023575) (lf 2023575)) (node (lf 139105000128732) (lf 1098971775351881770) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 1138821) (lf 8389402689) (lf 8781587024572645507120) (lf 1138821)) (node (lf 1351843) (lf 1135017068199903304) (lf 1351843) (lf 1351843)) (node (lf 105015911276715) (lf 9298276000423524368428) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 9002947931467330224136) (lf 14564270233) (lf 14564270233))) (node (node (lf 110512261243017) (lf 3211569) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 7600977371862391160848) (lf 128104984289445) (lf 128104984289445)) (node (lf 1613893) (lf 7600959383852160712768) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 7248248844) (lf 1925315) (lf 1925315))) (node (node (lf 97317584773263) (lf 3285391) (lf 97317584773263) (lf 97317584773263)) (node (lf 34637904994319) (lf 7379454321087469649950) (lf 34637904994319) (lf 34637904994319)) (node (lf 8634004080183119200394) (lf 950352989393338382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 828743702544842772) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969822190145161576596) (lf 1116999920575774750) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 134152768077972) (lf 8264979106917989695528) (lf 134152768077972) (lf 134152768077972)) (node (lf 114912724066449) (lf 1071931485486940168) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 8560226089090658467876) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 7674701319752812838968) (lf 2483101701)) (node (lf 15369347237) (lf 1135030264486920288) (lf 15369347237) (lf 15369347237)) (node (lf 1423205656265465900) (lf 1117004865827602478) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1663131) (lf 93469226123276) (lf 1663131) (lf 1663131))) (node (node (lf 13624500363) (lf 3326269) (lf 13624500363) (lf 13624500363)) (node (lf 90067113590792198824411146) (lf 6346436649659320827928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670170696942895236) (lf 9298276011418640646208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 747685508603494414) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 6863008537417445982238) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960239378634) (lf 950357389318963242) (lf 120960239378634) (lf 120960239378634)) (node (lf 909421) (lf 93469226270762) (lf 909421) (lf 909421))) (node (node (lf 12550627467) (lf 900827139401121836) (lf 12550627467) (lf 12550627467)) (node (lf 101717107859607) (lf 9298113868637915480104) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045589) (lf 828750301493657608) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641107641) (lf 9002839861568947552294) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2617319431) (lf 3227925) (lf 1071971067906097212) (lf 2617319431)) (node (lf 1035927981061849222) (lf 6862945479326081286160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691372703) (lf 8265006136212335362102) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 855775192826560524) (lf 1810645) (lf 1810645))) (node (node (lf 43432789794827) (lf 3539277) (lf 43432789794827) (lf 43432789794827)) (node (lf 33538393350187) (lf 1116976278525034520) (lf 33538393350187) (lf 33538393350187)) (node (lf 40136939708425) (lf 9298113889528636407886) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 7010510423617259749390) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 900827137522073616) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 9150503881753393463326) (lf 106114751766697) (lf 106114751766697)) (node (lf 936862535504150670) (lf 1098994319367241776) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 860209) (lf 1098982773421408318) (lf 860209) (lf 860209))) (node (node (lf 88521357582479) (lf 136352529055790) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279136281) (lf 7527091331768779194412) (lf 66524279136281) (lf 66524279136281)) (node (lf 680007) (lf 765686707470549000) (lf 680007) (lf 680007)) (node (lf 2056435) (lf 9002803834970951778346) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13745036271621) (lf 3260709) (lf 1044949470007853136) (lf 13745036271621)) (node (lf 57728185999397) (lf 1116971880478523408) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575921) (lf 7379562422871689527354) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 1044931877552914444) (lf 843877) (lf 843877))) (node (node (lf 9346855575561) (lf 3375457) (lf 9346855575561) (lf 9346855575561)) (node (lf 59927477723173) (lf 8265042148516679974936) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 936823495659749384) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 78072573820942) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10330428896601853558792) (lf 927848735823216664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16308953267) (lf 8264916056523206393896) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1044951125180874820) (lf 5436448841) (lf 5436448841)) (node (lf 136905641320661) (lf 765702103854563364) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 123708011454623) (lf 1116999922454822970) (lf 123708011454623) (lf 123708011454623)) (node (lf 16711622825) (lf 8265042159511796252716) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 882780298319200264) (lf 5973385289) (lf 5973385289)) (node (lf 139105000128732) (lf 9003056036550084984874) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 1138823) (lf 794689) (lf 1098975073887158320) (lf 1138823)) (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 855786745484361882) (lf 1008906378532012078) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761931) (lf 747675606019325964) (lf 761931) (lf 761931))) (node (node (lf 7379454317793297612932) (lf 3277107) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 9150512881256066826256) (lf 101716705222793) (lf 101716705222793)) (node (lf 55531042086981) (lf 7822338327135587500096) (lf 55531042086981) (lf 55531042086981)) (node (lf 1597603) (lf 104460852903948) (lf 1597603) (lf 1597603))) (node (node (lf 114909770817673) (lf 3228021) (lf 114909770817673) (lf 114909770817673)) (node (lf 25841409253391) (lf 774706000413687838) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 116009886548010) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 90170691387428) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 900827139132686376) (lf 1269787) (lf 1269787)) (node (lf 34638441930803) (lf 7822284270745919422504) (lf 34638441930803) (lf 34638441930803)) (node (lf 941365585509941392) (lf 6789041405042750504968) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023655) (lf 6789194543922755797030) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 8560226100085774745656) (lf 4630618117)) (node (lf 30239724199943) (lf 6198790635077291409424) (lf 30239724199943) (lf 30239724199943)) (node (lf 35738356244511) (lf 1008922871206674478) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 10738302988) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217707533) (lf 3227973) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532267569981440010) (lf 9150341748868272947224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4899528711) (lf 8265096218100487585864) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 936836692953399310) (lf 16443547845) (lf 16443547845))) (node (node (lf 46730922074117) (lf 711647910458277904) (lf 46730922074117) (lf 46730922074117)) (node (lf 26941189333009) (lf 9297978755151535980574) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929465414) (lf 950367284923760682) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944145) (lf 101165807665208) (lf 7449944145) (lf 7449944145))) (node (node (lf 120957017735316) (lf 1008900885470511148) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015642742935) (lf 819749693805674540) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 1044923083607834632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521802424) (lf 91266713354278) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 130849266565180) (lf 10134560903)) (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325111) (lf 8265042165009354391606) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 792726996127137804) (lf 794719) (lf 794719))) (node (node (lf 87420906365067) (lf 3457359) (lf 87420906365067) (lf 87420906365067)) (node (lf 24741897609229) (lf 8264961083723387158552) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 9150593983432754987092) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7674611224670521081870) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691241495) (lf 1116971880478695440) (lf 3691241495) (lf 3691241495)) (node (lf 105564995944616) (lf 9298086841542593069086) (lf 105564995944616) (lf 105564995944616)) (node (lf 1712209) (lf 1098994319501459506) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1044949473497514064) (lf 1990771) (lf 1990771))) (node (node (lf 720663361889681550) (lf 878307492667850806) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12953526455) (lf 7084387488397454164012) (lf 12953526455) (lf 12953526455)) (node (lf 1777863) (lf 7231916385199915925512) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 828755797172748330) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 1071984262045859944) (lf 40133852274697)) (node (lf 57727649128457) (lf 9297978747454954586128) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691323553) (lf 9150449853951027707962) (lf 106115691323553) (lf 106115691323553)) (node (lf 942147) (lf 97860561813516) (lf 942147) (lf 942147))) (node (node (lf 44531361898505) (lf 3514795) (lf 44531361898505) (lf 44531361898505)) (node (lf 96768634470564) (lf 9150503878454858579992) (lf 96768634470564) (lf 96768634470564)) (node (lf 8560262142083443769540) (lf 116009482878988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425576) (lf 855762001774231566) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10330573028832560988168) (lf 1116999920173121560) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416606373) (lf 900812289283047464) (lf 12416606373) (lf 12416606373)) (node (lf 5436448785) (lf 116012436258896) (lf 5436448785) (lf 5436448785)) (node (lf 16980582645) (lf 801730897652367396) (lf 16980582645) (lf 16980582645))) (node (node (lf 12953329809) (lf 918841539252813888) (lf 12953329809) (lf 12953329809)) (node (lf 136901614182553) (lf 7822338316140471222316) (lf 136901614182553) (lf 136901614182553)) (node (lf 6510288921) (lf 1071931485487333384) (lf 6510288921) (lf 6510288921)) (node (lf 16846282943) (lf 8560118009296671146032) (lf 16846282943) (lf 16846282943))))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 97863783120946) (lf 1204363)) (node (lf 10773348921001831055364) (lf 1117005970372755534) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1126002723126591642) (lf 900822184887795758) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810643) (lf 78072573444108) (lf 1810643) (lf 1810643))) (node (node (lf 1006739467) (lf 3424567) (lf 1006739467) (lf 1006739467)) (node (lf 6789194545579406164104) (lf 9298113855443775946768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115943859833552900) (lf 8265069192104676802624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 114356457701388) (lf 7852597349) (lf 7852597349))) (node (node (lf 936836693155233928) (lf 3375481) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 61026049810447) (lf 9150359766565317345310) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947140) (lf 116009483075620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 90170691780644) (lf 1957999) (lf 1957999))) (node (node (lf 1302683) (lf 1134999476013858856) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407855638) (lf 8265042157312772997160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 7674485120582419595272) (lf 696403) (lf 696403)) (node (lf 8121147497) (lf 7674638259462424887334) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 936853181466918972) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 9297843639466133225488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 1135043453861691438) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 90163980304396) (lf 8389369941) (lf 8389369941))) (node (node (lf 9887797121270329483268) (lf 3375433) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 129205167022219) (lf 7379472332187444281368) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893181639) (lf 9298276015816687157320) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 738668408241160206) (lf 1892455) (lf 1892455))) (node (node (lf 1220755) (lf 79169333870608) (lf 1220755) (lf 1220755)) (node (lf 3288719377) (lf 7822284265248361283614) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 1098994318964588586) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449747505) (lf 101165808058424) (lf 7449747505) (lf 7449747505))) (node (node (lf 14765260948) (lf 102265520603182) (lf 14765260948) (lf 14765260948)) (node (lf 9076653869361651925142) (lf 918828887084220460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 7674584199774221926408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 7674728331454972461094) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 8560226103384309628990) (lf 11208351879)) (node (lf 57727649128487) (lf 7084324422609508073488) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581121) (lf 9298077847537477845046) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 936842186350477324) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124972175) (lf 3473749) (lf 113810124972175) (lf 113810124972175)) (node (lf 59926403964941) (lf 8264979098121896673304) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 116007603634184) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032745) (lf 7674638246268285353998) (lf 8121032745) (lf 8121032745))) (node (node (lf 10671546515) (lf 1135014318145765392) (lf 10671546515) (lf 10671546515)) (node (lf 864788446778294416) (lf 9298167906335885885470) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523155985) (lf 1098994319904112696) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 1099005863165591656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 855771350710796430) (lf 1116999922186387510) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 136902151184567) (lf 7379562415175108132908) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023635) (lf 8781442887394336833544) (lf 2023635) (lf 2023635)) (node (lf 8389566525) (lf 936842186350624810) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 7822284257551779889168) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624206496) (lf 9298059835337991585850) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990885) (lf 936849882931986444) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398541) (lf 3309923) (lf 44533509398541) (lf 44533509398541)) (node (lf 11812577444) (lf 8265096191712208519192) (lf 11812577444) (lf 11812577444)) (node (lf 8560262142083443769480) (lf 116010422517772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020815994978472) (lf 936826795067047950) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 88520954912905) (lf 107212987285534) (lf 88520954912905) (lf 88520954912905)) (node (lf 16443138213) (lf 6863008542915004121128) (lf 16443138213) (lf 16443138213)) (node (lf 6510223377) (lf 134154579509356) (lf 6510223377) (lf 6510223377)) (node (lf 16980549845) (lf 882795691481989156) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863905425) (lf 1008913531800387648) (lf 123705863905425) (lf 123705863905425)) (node (lf 34638710399019) (lf 8265069181109560524844) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 8560145008904202862600) (lf 15101272277) (lf 15101272277)) (node (lf 16779165886) (lf 1044931877553012784) (lf 16779165886) (lf 16779165886)))))) (node (node (node (node (node (lf 548875) (lf 8389599297) (lf 882802291236175920) (lf 548875)) (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 67623924949035) (lf 9298113870836938735660) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711950553) (lf 8560226073697495678984) (lf 16711950553) (lf 16711950553))) (node (node (lf 92919001391241) (lf 3457327) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 8265042144118633463824) (lf 128105521160359) (lf 128105521160359)) (node (lf 1614019) (lf 9298167921729048674362) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 107756703416332) (lf 1892547) (lf 1892547))) (node (node (lf 88520417992841) (lf 3244397) (lf 88520417992841) (lf 88520417992841)) (node (lf 34637904994343) (lf 9298275989428408090648) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 127557509644300) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 936836693356052500) (lf 16846282987) (lf 16846282987))) (node (node (lf 119307817394313) (lf 927848736225869854) (lf 119307817394313) (lf 119307817394313)) (node (lf 16443023509) (lf 9150404808059149271080) (lf 16443023509) (lf 16443023509)) (node (lf 114912858284177) (lf 936823494652559368) (lf 114912858284177) (lf 114912858284177)) (node (lf 13798705064518622167094) (lf 7674701308757696561188) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 1089541) (lf 3293443) (lf 1044936275599523896) (lf 1089541)) (node (lf 11342749829) (lf 1117015863829921888) (lf 11342749829) (lf 11342749829)) (node (lf 11658900736126696767532) (lf 1135012667535654958) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056403) (lf 81371108376588) (lf 2056403) (lf 2056403))) (node (node (lf 11476787339) (lf 3244349) (lf 11476787339) (lf 11476787339)) (node (lf 8560118009301034107016) (lf 8264852997332330070040) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8412670172896167502018) (lf 9298113881832055013440) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 130849266565132) (lf 7315693605) (lf 7315693605))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 1008893184392413214) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990906280989769924) (lf 116009617686566) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911055) (lf 936839992696242214) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579275) (lf 864785697394393132) (lf 10671579275) (lf 10671579275)) (node (lf 105015777091751) (lf 9298077839840896450600) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 7674512142180183867400) (lf 1990867) (lf 1990867)) (node (lf 113643491687329514818043960) (lf 7674674288259443916838) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 107759387836476) (lf 13221798021)) (node (lf 1035927981128999074) (lf 6346436645261274316816) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691405495) (lf 9150422830154240180278) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 90167201529868) (lf 1843421) (lf 1843421))) (node (node (lf 43432789811215) (lf 3375437) (lf 43432789811215) (lf 43432789811215)) (node (lf 1053944578863022218) (lf 864774695634190360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8486430125394151096454) (lf 9150593979034708475980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 6567788565847425204238) (lf 16577798375) (lf 16577798375))) (node (node (lf 14295441557) (lf 864770297789153296) (lf 14295441557) (lf 14295441557)) (node (lf 3288670225) (lf 9150485867354883948574) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 950373882396278832) (lf 131405532717255) (lf 131405532717255)) (node (lf 892977) (lf 936853186835775550) (lf 892977) (lf 892977))) (node (node (lf 10551960982613777367054) (lf 112163272884270) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524816023607) (lf 1135001672419229740) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159)) (node (lf 16980599027) (lf 6789194546121779052586) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1122313) (lf 3178789) (lf 8781587035567761784900) (lf 1122313)) (node (lf 26940786647049) (lf 837748699420803088) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592313) (lf 9150593966940080570422) (lf 4362592313) (lf 4362592313)) (node (lf 123709823844512) (lf 96761050169356) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 927828394321764486) (lf 3391835) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 59927477755949) (lf 9150449835259330035736) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311039013061) (lf 950367282642059272) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915945) (lf 7231952417295469838350) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 6715326495144419672198) (lf 878307490654584856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11289920815357025861650) (lf 7379472340983537303592) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412305) (lf 134154579509308) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 6494019616045590200356) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88521357598865) (lf 918841538850160698) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953526425) (lf 9150449846254446313516) (lf 12953526425) (lf 12953526425)) (node (lf 1108004269683425430) (lf 8560117987306438590472) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16980590836) (lf 855777394937020458) (lf 16980590836) (lf 16980590836))))) (node (node (node (node (lf 1204357) (lf 991329) (lf 1044931877821808688) (lf 1204357)) (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 105015911211163) (lf 837769590141796398) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 1044909887589253128) (lf 16711884953) (lf 16711884953))) (node (node (lf 6198790635083801870468) (lf 3162419) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 8265060158517142978576) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 130849266171916) (lf 1925283) (lf 1925283))) (node (node (lf 114909770817679) (lf 3457393) (lf 114909770817679) (lf 114909770817679)) (node (lf 61027123601455) (lf 8264898036627138740254) (lf 61027123601455) (lf 61027123601455)) (node (lf 1679437) (lf 116008006680590) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 81371108704276) (lf 15772246187) (lf 15772246187))) (node (node (lf 7969822186296669536392) (lf 1134996726899245086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 134152365310100) (lf 9297996775047603634216) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085556881) (lf 720654014831771656) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 936838889694953508) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 7674728341350577111096) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 1135043453861691427) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 1008919572671741998) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 10737909772) (lf 2056347) (lf 2056347))) (node (node (lf 909820593553129611) (lf 3162431) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 90068884532267570048622626) (lf 756688303369289752) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670172895966150788) (lf 7600977402648716738632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 828750301896310798) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 3342721) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365777) (lf 7084369466302363254814) (lf 26941189365777) (lf 26941189365777)) (node (lf 120960038027460) (lf 950360687853895722) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449976913) (lf 93469226663978) (lf 7449976913) (lf 7449976913))) (node (node (lf 10805797013) (lf 918828892922937388) (lf 10805797013) (lf 10805797013)) (node (lf 105015642841255) (lf 9150593959243499175976) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 87970057519112) (lf 64327135043605) (lf 64327135043605)) (node (lf 136904835801273) (lf 855775192826740774) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 127550597431356) (lf 2617368583)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 12953575607) (lf 9150449851752004452406) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 936839987327189004) (lf 16980353229) (lf 16980353229))) (node (node (lf 43432789794823) (lf 3359055) (lf 43432789794823) (lf 43432789794823)) (node (lf 26941055131661) (lf 1134990677302951960) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 9150593980134220103758) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 7674593210272011567118) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080579607) (lf 1008895936393117712) (lf 2080579607) (lf 2080579607)) (node (lf 97318390276241) (lf 9298077834343338311710) (lf 97318390276241) (lf 97318390276241)) (node (lf 1071971074416656526) (lf 116010422599730) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7047094321) (lf 936856485370658884) (lf 7047094321) (lf 7047094321))) (node (node (lf 105014166282391) (lf 138549404860462) (lf 105014166282391) (lf 105014166282391)) (node (lf 35737953443865) (lf 8264961094718503436332) (lf 35737953443865) (lf 35737953443865)) (node (lf 581655) (lf 7674611221371986198536) (lf 581655) (lf 581655)) (node (lf 2056427) (lf 801734199408476202) (lf 2056427) (lf 2056427)))) (node (node (node (lf 22541666164741) (lf 3309861) (lf 8781695128555888640080) (lf 22541666164741)) (node (lf 57727112224777) (lf 1134986279256440848) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362543153) (lf 7527136375461634375738) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 96764271394828) (lf 876645) (lf 876645))) (node (node (lf 26939175854093) (lf 3408225) (lf 26939175854093) (lf 26939175854093)) (node (lf 59926403915789) (lf 9150485864056349065240) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 116007604420616) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 1071934784022216718) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330573011789929414664) (lf 954870333587488792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12550824083) (lf 9150359772062875484200) (lf 12550824083) (lf 12550824083)) (node (lf 44535388905489) (lf 116011630952516) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712114419) (lf 792723698397610020) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805780625) (lf 1135009371618508858) (lf 10805780625) (lf 10805780625)) (node (lf 16711622809) (lf 9150485875051465343020) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 936823494652952584) (lf 8120901717) (lf 8120901717)) (node (lf 16980541660) (lf 1098971775352274986) (lf 16980541660) (lf 16980541660))))) (node (node (node (node (lf 1204359) (lf 1729450434685042752) (lf 828760195219259442) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1135019269370642508) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1126004372998078634) (lf 1116992771199516718) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761883) (lf 792711602964119564) (lf 761883) (lf 761883))) (node (node (lf 7379454317793767399558) (lf 3326259) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521225897) (lf 9298086833846011674640) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412128261) (lf 8265060184905422045248) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 936856480001851404) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114910844559497) (lf 3277173) (lf 114910844559497) (lf 114910844559497)) (node (lf 61026049810471) (lf 7084324430306089467934) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 116011631378500) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389500973) (lf 855774099891798052) (lf 8389500973) (lf 8389500973))) (node (node (lf 2080595987) (lf 927848736896958504) (lf 2080595987) (lf 2080595987)) (node (lf 31339772796967) (lf 8265006128515753967656) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322190992) (lf 639585917903945736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023607) (lf 792724797909237798) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 936849884811231288) (lf 2483200005)) (node (lf 56628540203047) (lf 7526956208386795044880) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356211759) (lf 1135023662652096558) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 765702099425329164) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102815948431499) (lf 9297915701458217795608) (lf 102815948431499) (lf 102815948431499)) (node (lf 6912860231) (lf 9298113886230101524552) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 1044923084010487822) (lf 16443547813) (lf 16443547813))) (node (node (lf 1243006692703223812) (lf 878288798419763216) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3288719401) (lf 7084387480700872769566) (lf 3288719401) (lf 3288719401)) (node (lf 100948774286038799349235726) (lf 950373881993625642) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944113) (lf 882806692772347960) (lf 7449944113) (lf 7449944113))) (node (node (lf 120957017735316) (lf 1008913530458210348) (lf 120957017735316) (lf 120957017735316)) (node (lf 135802505322663) (lf 837764092583591980) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974708232082422267924) (lf 6493992579054663139336) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9187586568371679461560) (lf 1071947978161750054) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 134148204101692) (lf 11208302727)) (node (lf 57727112241189) (lf 9150341744470226436112) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819325087) (lf 9150485880549023481910) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 828755793682972684) (lf 778319) (lf 778319))) (node (node (lf 113809185431691) (lf 3539279) (lf 113809185431691) (lf 113809185431691)) (node (lf 59926403964965) (lf 9150404799263056248856) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 9298167936022699835476) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 792711603769704462) (lf 1908841) (lf 1908841))) (node (node (lf 10671562903) (lf 1116999919636250640) (lf 10671562903) (lf 10671562903)) (node (lf 97318323159184) (lf 8265096195010743402526) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535523156041) (lf 116010825252920) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913395) (lf 114359947591760) (lf 7986913395) (lf 7986913395))) (node (node (lf 855771900802187414) (lf 927848737836482614) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12416639145) (lf 8264979109117012951084) (lf 12416639145) (lf 12416639145)) (node (lf 2023641) (lf 7674638242969750470664) (lf 2023641) (lf 2023641)) (node (lf 2072701) (lf 9002839863767970807850) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926016521) (lf 3227943) (lf 1099005860212736104) (lf 40134926016521)) (node (lf 57728185999369) (lf 8264979093723850162192) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115288670369) (lf 9298023806540972556346) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 936846584397053964) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398543) (lf 3539297) (lf 44533509398543) (lf 44533509398543)) (node (lf 96768634470564) (lf 9298077831044803428376) (lf 96768634470564) (lf 96768634470564)) (node (lf 7969930299079227113608) (lf 116009617113100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1049465172316979368) (lf 8781505941087655018510) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573028832560971784) (lf 1135014318682636312) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416606357) (lf 1008898681950552104) (lf 12416606357) (lf 12416606357)) (node (lf 6510223433) (lf 127557509677160) (lf 6510223433) (lf 6510223433)) (node (lf 136905641205973) (lf 828752495416639524) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15100813457) (lf 927848738507571264) (lf 15100813457) (lf 15100813457)) (node (lf 9150449853405433495704) (lf 8265060173910305767468) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 8120901705) (lf 1098953083654209544) (lf 8120901705) (lf 8120901705)) (node (lf 16577847487) (lf 828759095707631664) (lf 16577847487) (lf 16577847487))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 855781792983531570) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1135020368882270286) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738222026797) (lf 1008908577555300398) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 1071934784021839884) (lf 1810635) (lf 1810635))) (node (node (lf 2885787659) (lf 3506487) (lf 2885787659) (lf 2885787659)) (node (lf 8560118009301034123428) (lf 9150593946049359642640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747322053) (lf 9150512907644345892928) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1071971067906097164) (lf 7047258181) (lf 7047258181))) (node (node (lf 936845489248256136) (lf 3408249) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34637770711055) (lf 9297933719155262193694) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 116009483468836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960527) (lf 828753601639153702) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269907) (lf 1135014319756378152) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123407757334) (lf 9150485872852442087464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680003) (lf 8559928836122088685576) (lf 680003) (lf 680003)) (node (lf 8121131113) (lf 8560081975002093977638) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 104460852903996) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 6198817656675055681552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 7084387493895012302902) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 855774093314916364) (lf 8389369933) (lf 8389369933))) (node (node (lf 1171471) (lf 3408201) (lf 1171471) (lf 1171471)) (node (lf 837764100167843978) (lf 7822194189957278826520) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503794375) (lf 8265069198701746569292) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 7231862345302922264590) (lf 7449944167) (lf 7449944167))) (node (node (lf 14295408787) (lf 107212047761424) (lf 14295408787) (lf 14295408787)) (node (lf 4362477613) (lf 8265006123018195828766) (lf 4362477613) (lf 4362477613)) (node (lf 114912858300559) (lf 950357389721616432) (lf 114912858300559) (lf 114912858300559)) (node (lf 893033) (lf 1071957877122252856) (lf 893033) (lf 893033))) (node (node (lf 1302559) (lf 102259078152238) (lf 1302559) (lf 1302559)) (node (lf 9076626847213796245654) (lf 927836086473179180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 6494001586253917896712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389615675) (lf 8560226090190170095654) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 936853183346114622) (lf 13355835527)) (node (lf 31338833174537) (lf 7379472327789397770256) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356260921) (lf 8265069186607118663734) (lf 35738356260921) (lf 35738356260921)) (node (lf 123709890896033) (lf 1044928579017981964) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 711647915559436422) (lf 3539285) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538393350181) (lf 9150422813661565763608) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485861384) (lf 116009215262728) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 792711606990929934) (lf 7047028777) (lf 7047028777))) (node (node (lf 12282159251) (lf 878288798956634136) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 9298275992726942973982) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 116011630624828) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 134151156957292) (lf 2007157) (lf 2007157))) (node (node (lf 10805829785) (lf 1135014320695902262) (lf 10805829785) (lf 10805829785)) (node (lf 101717107875993) (lf 7527136367765052981292) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 7674647250169005228040) (lf 1728663) (lf 1728663)) (node (lf 8389500989) (lf 1044928579018129450) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 92918464454791) (lf 3162411) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402149) (lf 8265006115321614434320) (lf 128104447402149) (lf 128104447402149)) (node (lf 869299194036617376) (lf 9298077849736501100602) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876163) (lf 1044936275599491084) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398537) (lf 3342691) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189349415) (lf 9150539907251877609496) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 116010825220108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 8781587005880947834894) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349909) (lf 878304192522305566) (lf 101715631349909) (lf 101715631349909)) (node (lf 16443138197) (lf 7084369471799921393704) (lf 16443138197) (lf 16443138197)) (node (lf 114912858317001) (lf 639585914816921608) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443547861) (lf 936838887815741476) (lf 16443547861) (lf 16443547861))) (node (node (lf 123708011454617) (lf 1116999922857476160) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064487979) (lf 9150512896649229615148) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 855758703239348232) (lf 14564368585) (lf 14564368585)) (node (lf 16510730430) (lf 96764271493168) (lf 16510730430) (lf 16510730430)))))))
set_option maxRecDepth 524288 in
private def p29036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x373c6ef8895045e19e433d824706d20b0244ac00b001a092434182c291230ff46f7481f9bbe1d6433a8767111e206e4938912872b0f1c6d38367057a09e458c8e01072a38342d78bf51bdd0e561e38da706ce009c6f2837d1b0e377c6f7812307f60e5422f8361111e206c45290e108490af615e8dee8ceb048c1b044ff862622446e742bd857a37ec86a8e0d09fe0fec1be8dde89ff0d9c15e86751b9e435470690d71b8a0d9c0138de5057a37ec1cc90d51c1a1adc10383c71b4e083400680a7045e3674127828d06fa013c7038ddf09fe048c40f4825904a225286bc20d057e429c1be8b6983461062448c321063e435a33ac367004e379415e8dfb08be3714103831307fa19d46c3481f96d20d8233ac09f05b210941568365a1ca229215ed0d51c1a37bc70482bd1b9e0b6c3808dc5040e0f1c6d38367004e37941be8ddf02460e5c1ff83611126208c44189af05650af686a8e0d1bde1adc6e28207078e369c1b380271bca083415e822f049e0a341be8e071bbe048c1cb90e30136029c6ce8d87009e00c427f8875103e207444880090cea0d92871cda71bbe048c360820719d60b0c15f868d0e1e1c2c1fc840f1c160d84448881f10ea08ec27f832300923674012812f0bc6074c2a580e8857b3824106800d008e0b0c6c38e010a561c2c28d82f1057a382a86ac3c71b4e0d9c01390d51c0e0a3458c8e010b5e438a877c487008e1ae425550ed8b5616bc70090eb890e011c35c84aca1d310348444bcd979a36ca873c6010b81438e8718d8697eb361c7008ceb1c1214ac28d82f117ea19342e150e5924e21fa871cdef0d52379483c87dd0f421dac48a8823114e10b4870c2f11c112f360868358878f0f1c7044b6990ea24a444843c79b0e0f1c6e7804306ce009c6f2837b070e37bc6ef8e0d05e21f8c10587590d462da458c824f04f20a346e28e07072e1e8c3b28913103621cc44784ff00060d925b4ce0d1bbe0d9c0138de5041a3804295851b16d208bc13c828d1b8a381c1cb87a3179a2fe43c783bf0bb21eda5b4c367004e379410686790cf61acc1148e0716d209846e290df8492242600a82c2878f027c16e83c71bdd14c62ec83c08a5714c430f852a893b426c0dd436786ce380435c8e091bde361c1798dcf0456027c38082c9078e369c24e8ddf06fa38343518e0d0fc6369c018809f0e020b2467590df0e3602ec484883b91d620ea86fc4870a1e12ac25790db8bfe212e32685be893b00c4243809f04120ffc09182b310fe206c41a884b017604e428785ab095d0f1e380820907020dec1c38de51bbe38341ff86a30fc61d64159887f1106206c41188a51226224c2138765078e0d8a1b3cd8705e6373c04f8e090e0208246f782c90d4a146c01a849d1bbe0ffc159836710fd127601a848306f60df46d38e0d0b5e02ec24e8bf39072246445a43679036436a013c289041a2c647008bf3001a009c0218da706ea0e0c6ef8e0d1bde082c09187590b5e04e4425881b111e0d9c1fc83ff057e373a86cc09f05ba02ea5f9c28916323804106822f07020dd41c1867b0d32369c6ef8e0d1bde382409185af04161d643f187691226206c447836707f20ffc1608dce9633083402386b9045d26be04f8d86857b2ef44d783170646373c6ce82bd014e0afa15ec70b1c1638245de82bd1b8a43641908dd71bf610346ef8b1908aa2f3258cc397046637945b4829717e5111e48c886a857b1c2c3878bbd16320af47058e090d0626bc02e824d0492111c6fd830f1bae0a145f9c72b1c0d111e02e83a7088e114c6f78de517be037c2348dd7021a36ca58cce0b1b3a153c1928bf31bf6034422b8b18a1bb1c3c05682c4a1b720d405d50d99b8a26bc1958bbd05fe0c2418590d79b3a382c053870b058542fe32085fd0cc9420e2eb85d5217d41ee420902d925a216a073d0830fd10396072801501cd119e233902d08c64092233c46708d640f283ccdef08d63792707ce0f20f61cb483b4e0fa0f641e26c4ce031c1e146c6c450d58e7e3822869cb6f0dbe2fba83dc73f0e6641ea868c2a5053a1acc37950cf851a0bea866c54502220392865c22b02920e42864c1a1218f02b431850c58eb61abc3c04deb8f4a1e7c6f550c38ba602940548630a18307dc2c48668a17f19843fc862b0a9542f62e98630a16742cc58686dd168d42ee48888c285ff37146eb82ff1b9d42e630285910cc942de00d800b0d6a12b285ac0d909d942ce36f86db16211bf637e86790df542c63038666a15f1604856c5050a9913b60ce81d489c713b427185e6a1571c2c39450a9881a0dcc34582c6a14f1c3416150a5883a1f563ea87d30d2d06960d281dd2147069c01244ff8d8208fa27cc4ff0baa13e2850c4870b721ad4257469d8d3a1e7c371509f8e121c1c318509d8c1a063a84dc19f0342009284cc92b11b5425e28585528fe7179c3f98630a12b12f4282857f0a99424e25e8550a12312f42c2854ca11f1f443fe508d8b16190c331508b9b7e37441308dd8a1131c2c16350878ca606f2842c175082f216c496885083270afc16181a30e1a1c3c318418b832617640c54415882e18bc20a41a582ba06940ee50838d5e1bca309c1a903ad17162ce85c50c2616d2840c19d03ad41fe0aa81c2a0fb382c70487311bad3906102821a9b7736ec019802d1b0936ee72080291b75) (q (ReplayFast.packedGroup 6 0x1e6f780271b7a361c0198e0906f23834355800707f208143f1813889c7439443344af804e36f424dc2eb1bdd0e863b38866855b081410f4139843e04864358919114e10aa069c2571b89001e0138dbd1bde001c028c2eb1b0d000618983fd055e0ab43388001048100de380871a800f126c0138dbd040a0de470686ab06ee369c01b821f10de23ac45b886d121a213c4358919120e37bc1098ceb1b0e001c1d08dc500a2095c70380d306e6003c0118121025a04e42d585af1c0212bc35884ad09c61b1c34b44af8cf61d8428784ae81a7009c6de83791c1a1aac1bb8da7006e33ac1ed83a3074a1bf426484e301a50e8610983a106e6005c12240519b0e001c1bb8da70936009c6de820506f238343558037043e21ac48c883910ce249c439805104261d9444d89030d7a1b043618e071c1642ac163850b003a029c2a68373097a0f6c37d49038426009c6de8205058e007405383731b3a0e4c027823e9137361c6f780271b7a08146e7809f016e03ac481910707fa226a481cdcf0626226e6fd883f88e20d6a3b2cd87000e0ddc6d38def0936009c6de820506f238343558037043e21b4486884f10d624644538839120e219c493887300a21d842878765016e03ac70487e3085a11741ad47658d1a19ec0138dbd006e084c1028001000a027c09c8dcf0b5616bc3858e011c1612bc361800f047e0e4c1b947618dfe009c6de86ab21e1001e1bb8da70936009c6de820506f238343558037043e21b4486884f10d6246441c88691252240c433892711f20144109824f052e0a041eb8e071b8a0dcc360800f0046048409c85ab0b5e38043b2867b0dfe12bc256850f099202ec37180070ec219da3b2c5af1c0216ac36080271b7a08143558037043e21ac48c883910d224a4481889b0176143c25484c90d39126e1bc8e0d06ee369c6f780510eca126c14b883e9137026c04f90fc89370ddc6d38def06f238343b280271b7a08143558037043e21b44868917093620fe3cf8e068ecb1d540138dbd040a1aac01b821f060721b448689170605126e3aa86850cfa009c6de86ab0dea1e6c181c7dd0ec9034e70084830b5e126a028cdd7004e36f402882511b8a093c1d0821304d2207a028cdd700a2034c1d08213060633b2382c83f055d0c0e1fc80271b7a01746ce8def0e0a219c4358927123221fc453889b1b9e0c0c05090fe9137009c6de82df220920fe441891910d60862069c0510742375c10980271b7a0814183889b19d2440c1638dcf21ae1a143aa875b049a091c706804900ba0a1c3558d9d1c0e0f9405082191bde219c493887f107e23e487f89af07fa382c6fd845b0e5206fc29980d2a1af084c1d08373002e33b6122824d050e1b3c86b8e0699d3084c341868b049a005c1b949af8e061afc87c489b87421da61098768860f084c1838769802a0074126868506e50c1e1098307049a005c02e83731b3a1a2c18190fc860f1a0c36782c71c160c146e740519bae084c6e2805106120bfc18583071b3a382c6fd80a721d101466eb8051124e219c6f78705804e36f416f840106f238322d6c0271b7a00cc6c34401840a1aac10c40519b8a375c1e1835f0426009c6de820510e621fc1bb83791b4e37bc70682df2212438c6e7910708060ff420087dd004e36f41028037042e21b448689170d5633b467489af056219c43398705047608f43b2876900a21e142d6839d0c36226c49588e6a1c7438c0138dbd040a375c6f782df006e085c43589191072361c8858d9d014e0b1a885c09d01de02da884c0271b7a08146eb82df1b4e00dc10b886b1232229c6e283f9220e44146e7510790fe21cc15782ad0ce2000411e510587f210346fd84610849440e0138dbd05920b2c1628dcea20321ac48c88a7084943fe10282cb055943f61638dcea1f71abc37b50a180c6092a3ddc04521411ece3d985d70f7543e615880070ced06ae0d681ab004943de6ce86cf21eb017412650f3841221cc43f823d00020ac241bc929106d43c670487e30e3543b645284249033206400450e38e1641f2870c1ab0831437e103839706c5435e39b8e0a903b207400441d383a6037a447c88f1bad4356386863097eb2464483488f9b0e0b946f74859924e223a415c1750fdf20ac42c47e78fce18843f74913890e12ba485c7cd0eb923fe36286f690471b1437a46759046229c2164027804e19d2449c05d04912246494888c90ef382c6ce80a7211120a61228247002a1a0c163481f848e1b2c703481b9052242a3b3c92710e519d670487471bad0f1e4118876872b19dc41488fe86cf373c6eb82ff06020ebc6fd42bd90ea00e64948880804f0d9c10682bd04f222546e780391bf6009c117800b048a0ebc6ef839507fe37ba1cac367057a22546e78279007237ec1068027045e002c12486cf1c161c0c12283af1bbe361c04f839312260f1c6d38675112637bc41182d911060aca01cc2bd12260e52013c3c71b4e1adc7068367057a09e458c86b309f243b40138de51c0e1e8c34c8679112a373c4898e010072120c10682470492012402e8d9d0142207c4488dfb075e377c091875900121d9c40d8818903f0e4c1e38da70d6e38341b382bd04f22c6435984f921da009c6f28e070f461a6448983951bf60ebc40f489584f2083444a822f0cf219ec86f491384f20d9c10682090416) (ReplayFast.packedGroup 6 0x22a440586bd16e122a63e288a8920f07dc33349038f8a1fa247ac41702e1236e0a78704813313042f34097812e002c04c48bf8f8a19143f448af8dae0f0c3dc48a990162dc2448c07509b51d963ba8b710eca202c5b248698ede1de434b47658eca21a40f18b0890d312bc5b187650cb2214c0f881f516da2ab4523814f111e216c49688ed0afa0c04404863510d1223e0cd8659038622362208b608ecb1d943ba880916e121fe307818c90ef24b4476487390b6070a226c44d02c6075a435c161216921a65b5877316e1218e0f98647036d13fe2f8859d09fd214e3038768903f1e3c0b1836907b60ef23b4c1f90da5028622a80a08ecb2db43b0c64721611c1632c84350336070a369c6470ccd1aae26f867191b619b649588be89ff16d40b884e391b624ac42944af8fa21e2c24dc44b0ff5119646d892b10b9117e3038318888b1b143fc4427818e040a1d7c5a30eee427c34b436791ea218a18cc6450ccd0c3e0ad879707790c363c583078ef60c1630087b4860317d432e421b8076086a17fc5ff0c9a16f2157c649093e16f2132c50b2121087e36986d10bcd02863e880518f2e1fea003c20f0da64282000c0071bca009c6de80011bae0994028829d061a028417f82f516c10286050830f1b3902860288dc5000e37940008dd70612361c237830480a30144186821f10ce249c43f80011bae001c10980271b7a08141808dfb075e0c1c6748769055e0b1c6ce8dcf01420c62180c051061a087c4348929111a001c6f280271b7a00046eb8265042611941808393060e0d2c6c380ef1b3a0abe02e82af054e0912186c001111d0c160038de5004e36f40008dd704ca0c32180c3670002375c1828dcf0602001c6f28465004e36f41658265043e21a4494888d0696219c49388af088a06fc22f805d084d117e07580011bae037c213cd9d01de361a1b3c0011bae0c146e78301004e36f4165821f10ce249c43f820501360c6633882b0860b001c6f280011bae11940138dbd04ca0c141878d9d1b0e0c3617080ef043e0c341a5430f80a2000410980a7211241f2186c89110d10c1602880011bae084c187830d10ed01460038de5004e36f40008dd707f201446fd84651bde0b7c880821e86070e643618760855f1b2c87a421f800e37940138dbd0002375c13285ac80a30fe40038de5004e36f40008dd704ca08142068dcf059616b4433892710fe014470583050e060aba028c0071bca009c6de80011bae373c16582650b5a219c493887f0ce200046eb80271b7a373c1658213040a0acc15780a105fe0d9c87b4001804e36f46c3803306320004102805107f210342578dcf042e027c433892710fe1aaa028cdef00a20c642d68867124e21cc2138dcf004e36f41818dc509c63674000821f1b6611d45e64303842637bc02883190b5a219c4938873084e373c22f8e0b00020ebc440830288bf000418c87031206371444087331c0d109e18c8001043e084c0138dbd040a0afc160801d014e1a2c38583730eca367470583931b8a0c8c0278238882702ac31843039c0e1b3c126801706050c6600080071bca009c6de825304da37144408e06800300042578d86800300041b4831908ba00041fc8427049e104a213c31908ba00041fc8427082737bc88085ac864b182c2f343199bf6087c0038de50426009c6de8319064a37bc22f8bcb16ca0e642094427800e379410980271b7a094c209c26d103e3712192c36900010c6600083f91bf6087c10980271b7a081412783251b9e0c646e284ff135e441a18cc24f050a009c6de8e070d420c946e78001043e0da41fc8dfb0426009c6de8205063209343678e0b0e060c6c38243199bf6001c6f2805d1b3a0c645dc845f1bdd0c960008dfb043e001c6f28213082637bc22f836917960e646e28bb90476382c40083250da2241a11dc6cf0e16242412640019bf6126c6f78e09049e01442d6886b1232229c0038de508be00042138dce80030004703821f04260b04385866c8003093c1428dc51bde084c10f84ff000e37941cc80271b7a081402885ad10ce249c43980010476373c3618e0b0e160b0224dcdfb043e001c6f28213004e36f424d825304da22a46e28e071b9e19bc6ce83191bde01441fe8bb6893737ec10f849b1b9e37bc02883fd16c5126e6fd80271b7a245c24d8d86922f087c1098916935f249c43385ac922f2d8415f82c109fe005434182491b8922a610f80071bca084c01388a91b79241e87a8d9c9153094c1608dc50d0622a2028c02700a236f2454c2bf002a0922440c213075e1b2c14282468eab1c0c18e80a105611aae15986718e023822181c007004e084c1b9875b072237ac181466f8d960a14449466d8e56382a2d6c0271b7a08142d644e3809e0c54102866f047a19b4338821909c6241a337c20510e621d4493892910ce220410c866f120d16b62d682168ceb19d44354401921a22a2181c12b0426009c6de83730eaa1d6c7068def0d560c0c200490781420c541584903862e1b0c879442787fa1f7c21348b78f1e226e30586f10f6d087e6c38def059238243ef80271b7a08143538033000e37bc10f886b1232229c83c842c8ecb084c1d7837321521a1400a824c8ec30814129832104751bee05382c28d7b194c3f4400190e621fc00041398d9213da003c0271b7a382400382ed1bdd))) (q (q (ReplayFast.packedGroup 6 0x2f92475c55b0e2a147429a8abd118d0ebe3b683ae91d3433c37e48e78cae450a0c9c211032521ce2fa887284371ab410d4829842220a211dc2110475071632c81c48473081c11c436384160d8a1b0c20b06c108f6103823c8483081c12042b184120ac2159c20905650ad610482b48933120c24c45b78b3a16da10cc205043114de32b85368b6b16742da45b18b3a16c20e4c6590391070632c81c0838f19640e3453b8cae14ea29ac6570a6914e632b8538843b081410e4217840a085a004c9190011213648c884c903b24a440e48cb9222232a422c91110892086491882091cb248c4904833925620ca092c92b0249028e49580a2916322c449748e39162241245cc8b1117112ee47584ba905f23ac4174787921a1e1a450c90d1141213e486884e9177249c45d4819924e20623c3c91b0f0d19de47d8676917723e433b484991fa19da30dc8e90c3520ce473861a8ba323942e8482191c6174225dc8bb097504964248124814720cc051400990420022846c6c1047f081c11f508982aa070e32c81c28cbb17d432ac6550cb9382e0ce81df02ae075a6efc60f22550bfe2d182fe8eab08243aa46fb84221bea45bc3e1116d224e10788929bbb1b3c8554dbd8422429a671c2112111129e24384a6895b121c256475d8b4e1d72097c5a9025d08be106822e8497083c125424d841e093215fc211057d09261078248848f083c1234245841e09122e1c5a30b8516f62d185bc8b83168c2e0450d89161432254c487095112ae24384aa898f122426342c784220b1a160c21105810b1610882c485870844161492d804e36f2485c0011bbd0dce10983729193181446448cf83c6382a461c7c5211522563c8890a8cdf083c337485b8422437242ac2f3112916ee302908c82ef452455d817717ce17ec3b288030dba2fa43e285bb14ba0d74039834722a6191c30286670cc6079458b814f10b516ee32381f72172241c3348bdd0bae17f42aa85890b1e01e43fc8be317c22f7c38e848f0cae12cc2818535224a137a0bbcabb0c8e181c33381e5162e053c3b2890714ba01cc331835d068e216c5ee80970dbe37640bb83c307922f2c3c787b50d5e1bdc3628ddd0e5a376a0bbc7650c8e181c4838a5d068e2aec039835d0cc6199c0f28b17029e216c04b8ce317ba1b7c6ec85f90aaa45340bb885510ae1eac49189111086230c08184df018e12345f085bb0b02446242dc6590aaa42342c28bdf17c2140c0638103108224b442d88cf0382071c29c819b085e1c748478bd4a2a7025c37e8dd8a29b07948a68174a2a31b5c3d9514f8f161ee28a6c14f162d16fe300864d0b46052c2df514b8e2a3cf2819d03b0b5e40ca8a4d13d17ca240c4048be8a28f188431781baa28b19440da51438382186429b5141897a161c27e45bf8ef616fa556c151060317d432a8175155a0c0289fc5050a59240e3298775120544f689b8be4a2771abc3c086850de911163ca844480a31f140285139900a2fa287cc64d0b46052c87c5137901e2f9a5fac8a310b92326321858b0cc922d65fa88b48cdb19b446451358d661bda899c67109b1036606a80d9004944c60ab8612a25f2fa44028be48a4f190c2c085268f9319640a781c28f8f1f243e386969183248c460512da24a136252fc07914bd05b648a816ca2571e3c1f187b8a25303445dc51278f2e116a028c45900a1449655e88bc8b6716742d9512389661372443c911110e0ca2890cabd1081447e3c783e30f6944763c587b4a237123c26c511997be123c5f1510f8716443c1c6511790be22741cf4827801223ac4135115829e05c2889c07302e944462ce81310b69443e021822ea0ff1964221907e916742ec42b4105820a211e4598846957b24b446741778eca025c6e8807300ee2af20b6c1770b9605b2157c5a3055d243e488890ea21b17642f287b4a1171e2c3fd4f9f9f3e09dc84551098c9e1faa444c8b31111441e119839ea20b2444443510383520772880c5050c6143fe36d84d8877718b429743b9877217941dd50a98f2e42a287ec6210c46106287cc77d0b7d43de2a280e4a1eb426c0da50f38f8a43c63cb844f0ff5436e2d190da914724ac4514b718b3a123c2d84899925a22625b7c6090ccd1d963b28b6f21d2200c5b850e98ca6439e3e287eaa1c701d46da48e1925a23842e850d78f221e5434b484b8b46212a85ac653036d235648888d4a1531f143fd50a180ea05d2848c3e7031541f6282854a9c1b11443e88b650ff5184e22b86129c1706742264deb8d961bda6d3c78f0f692db62e7816e96d701d40b74b67891e3d3a5b2c5e516c71124309486591662192584c62f0fd12276491889c955b23c448ac92310a922a63c687890d2d223e32987cb0fd1223648c89148ecb1d943c588a916ca12bc5b18da70f6a176430786010c0e182c5568b6b16da2d9c31a86550aee223418088ed125a216c0f18b09029e223a446c6551bca2234584819b029e070c43b8300911b37944468b089bcb11446e7c1d70c5e1fea675c151087e33aa676c1e319d921ce32a819b0cba23b4496814f088221ca6d3c8a907d22d92676c451210121de43b885a99d717d432a819b11ea070a674c7cf0f9a1a5a485c5a712152f362d190e696c31f4422b8800948f168c32485be935f168c2df49178ca2160c28285289213168c2dd48a98eca) (ReplayFast.packedGroup 6 0x2f9c3e385d30f8a18c23e3c65302ee269c4d588490eea1ecc3da86e70dda17743e38630a15323e45f290a9226d42b64078be4a15305dc378877510921eca783c75f22212ee642487b88f27141c34b436d8f260db43ae467195764524783864512562f9c2fd806b14ba19c45ef8575092a198c5f186050c762f7403a86db091e057c26f87a121522312338cabb2292079458b814f1e0e19140358a5d0b76198c5ee85d70f8a19c403a857b0ff610bc0e38861108a040c19e8bb88ba3174485d84dca1531fbc8a64f0797d23c1c853c80317cd19c60628bb882bf137c33885b0819b057c0664f5990be234c4734f07a2923b9e323892a9ccb427c2a4850c9b6712f42a64d9b8a1214a26c4c151079a05d26c2c4b30a6d232e02084a88cef141c318406b80d615544658d85155a232c0358d8917be15b45ee855b17c205dc302808b22821bc433b4d89919601ac2aa86430cd236160fb88ca9257181c33148cb919644f2483c8ed205a0702465cbe500d605dc2bb856517ba2f843c3c08b0c161bc48a0436b891e16cc28e88cb11b901c63fc853d0c6101ae03891490b222f741b58be70db616245f084b3157617e42c78bdf00d61e1c495890716cf18ec24791330b6524ae1b586769243052c3c047878cee19143c3490797c6222e2fe83188f0f04c40de46778f0e2f9a336c4d90cda14721b5d1490333181c097c647120d033e39081c280ff0574012407180d601c485f8be312563c1c4948be700fe19143218be917be1d8c7ac87bb1e9e123c041cbdd0c0a19aa03fc06b0cd201c603f806b1e0e01c4490407f80e22f8c55d888b00d605dc4d389ab026205ac6d9807f0106193487a40cd86d604ba038cbe5157617d44958071111618d432a88ef213219da038cbe517ce01c44958635157617d444583c300d605dc6d98655011623bc4788bdd2132230448a85b502de1d7c2e780ce80e32f9c5f28635157617d432a817700ce24ac47790990b6603345ef88ed157a40b4035807103322c5a495c5ab111601ac0bb8abb134e26ac098816b1b6601fc041808b21362f748a2892a955b1914334492f8e4614ea495cbdf09522d9a494c6070cd5222e035888b124f191c334492182962f8a48dc6190a6d24663508e4091172f94445913692031b3c1264115a13e1ca2038c8ed11de2af484c85b3091a03340388bdf17ba194448b8529022a04745f08501017e14da445c06b02ee0fb479c484987da05da413c9210b851e1e4018be88eaf111c10b4721885e42a22d6c4e302dd125632085fd0cc501ae0358be3092a12d6326814b0efa2c240dd406b9576078458b814f03ee2f940358be70bf618d432a88f1122a16b425a816e8b5b2aec0358be70bf607dc5f286350caa23bc84c85ad02d619de3d085b48b5b2aec0358be70bf607dc5f286350caa23c448a81e1162e053c0b884b5826212d432981bb03462f544398bb8896b2f9489c8be6892f1f143fc449580d62f9c0fb912e8923140c29a439b86f609fc1df434b8bc21ee2099c0450955045625884b317c2037485640cfa2a21372066c48d091e2f74038c6f109f101ae0bb824f157626a44d281e103ee2c5c5f2814f0bea16b40878115023216fc5f1806b0c6a197418088ed11de23c41e1902d157a4264460891502de04cc09a807117be19dc0668bdd091e37546c28d9b096a136a066cbdf0f36093c4d489a50992161c30586f109f62f842f084b10a061edc47385350ebe033c06687210b62206424a8d8912021b8a038c0eb13522694287858d0b062f745f084b311ce033c06880cd103220d444580b906963602035cabb0bea05dc4d489a517c618d432e88ed11de23c484c891509222f7c33b839b17ba01ac038848f0b6605ac09983ed1fe23b9c4948e7a87372af4816859d1576053c32c879b01d605dc12789a9134a13242c3860b0de213ec5f084b10a06239c47085350096033448c85b30b6a05c424a84970eae0e6a33bc17707da19dc15386f10e3f1ac425346778452089c4894491957618d432e88f1122a23bc84c88ed157a40b42ce85f5029e19643cd80eb13522694287858d0b062f745f0806b00e212cc47388e101a2033448d85b30b6a05c42488757073614d430c880903862fa421788c287371c8438f86770f0e21241cd8827032e1f2248dc177049e2aec4d489a502d604cc40c83ed106a222c05c834b1cc916b648d85bf157607dc5f285f503c22c5c0a78177135226945f186350cba0c0447883c3118224540b78131026604d42d68bdf124e041c041808b022612a45ee848f09b6401474b8ef9096b12d4494d10b013a002441c49278002009c1c445ad81d6093c4d389ab0a1e19442d6807f010612722d6c5ad1b0e21bc41d80bc924716fc5f1491b83ee2f940f08b170b7e2aec2fa817717c618d432e88ed11de40b455e909912362f740cc8bdf091e16cc2d8813102d61d7c1f6902f124343bc1c841999576246c5ee807100d6053c075850f033216cc24684cd122e2f8489488e683332aec0a78177135226940b5813307da39f405e88390012066404e81c09237019c55d814f01d605dc12789a9134a132430586f1228213f427c8be10962123447385b3019a033c48cc02b026601ec40e882c92231904333490d87922ab2482c03d008216f247ec16511f701642f344a5894a242247ccbe91012)) (q (ReplayFast.packedGroup 6 0x132e26587a6a1131de43d94bc98c6a1952308c06b03f243a43084abf901e3012308d08900d618444db8ac1136a302c86e8bed03c607d403a857b1636200c8678c09157e1e2c5e7844f229a11e43fd87ff0bb21f3c1e086cf21f221a41ab8bb78dda1eca5dac3dd22992afe2578bd70a6a21844228bc312f70cf406281028c23422455f806b12f6184485d88090c6a2b145f8857703c607d42578655163e2994476902d2266053c5db8bc910e62ed25dbd1410a6a2eda4bdd089157e01ac85d8809218a18d45628bf10aee078c257865512f62c7c5ed88ed17a640b429a514d8f1e447422787b90ff61ffc3bc91498d8a33a24d9c5e503b926b61ee89a38ff61ffc88e87b90f9e1f344d0c6c50d5e1a5a4bdc44f0f2e12bc1ee87b90f6a1fec3ff86c50d5e1f3c37b8479050a0ee41098869134226b44d9897b134615dc8a1c63510e54506221913d818a071a89bcce90ff1422687490890c1644dc89ccc0b1006302289bd0890c16431640790c4a25f11040e25089a1d2422287ac39d0e660ffc19346ef8dd21bbc34b5089957e01ac87a90bb21122b14605880f0c6a078c0fa8c0d163e2994257857d225d42264048803136e2b044da90dd1812078c3c584af16361ee45eb814f0de21b94375819b0eca43e40398bcf087e0f248429088a2670284897cbdb10e62f1a895c00d225510663e88418a257194424e4501818e140429c51298de21ee2892c6f10ec9446606381c0a223194431850f9889e33a43fd4c038016092a55fd0f9157e17d460150f98be217ac56050f5a19e203c4018c0aa1bb07d453050cf87d23024862c809181942ee6038809180521c6039890c8da722e4438406ba29201ac30486d300d607cc8a450b58e4e1c9434b48f991f20702856c6b5094d429e284852e9e4f1f444004bb9897a152a040c08102b22ee278cc7890eb92fa6316852c892312cc2484be781b600925f2c651227d2f8e43b865497c31f145efc78b0ff12f76043819097ab17542f1818e97971bb434b4bb98c1e0fd40c74b178d72244a55dc5730ca929767aa8f2704ae3c624d4c389218a0e42479c8d511e5244648885b4934b16cc488d09911de195247cc5cf0a6d222e2ac84908a6b10fc0cd90888a0318640e044b9897a165a051c5fd1221020e02b829e80d712e403580a3157617d42fd8be508be2f9a035d14900d6028c44584b880d72f8c05184b92292117c5f389a517ba1b6c55d806b14ba01d404186530a0218bc29a8bdf091e18ec0af87e98ebe1fa229acabb0a02067458b814f0c5e065405184b92292117c5f389a517ba1b6c0358a5d00ea020c32989a90bae19a42c087fb17c210bc25981c309ba42ec4304501814612e48a4845f17ce26945ee86db157601ac52e80750106194c47c86ab17be26a42e985d70cd216043e287f917c218c438e84b30a021374892853496db1b1439446ab891e18ec35585b29353028c18c84b8934b028c25c8653073d23e625c80a3026242d2041c555014601ac52e857d0af6020c5f2481d829e031c0b787c7922a3d623ccc64703711c862f281d68ce3182c8a744b997d212e485344b78966031c25b8f588b5b16b42da44b981461d8447c44b791821372203c4df09ba16bc5b6439f8c0a199a14dc385036d06d602281b48487173c0ba41778c5614ba067c2430f321b52058c0410121028e0518be3053619c43e3866121f1028e3e381e5215a2f7c55d8bb917ce17ec14d86710f8e197c2aa806b14ba2c5c0a790bf17aa066c0518be10b0a2f7403a848f0db6137c45e88c5205a1fbc0e18d890e422f2a051cb170f8e19c432f829b215a033c03590bf17aa066c55d814f0cb21e0c5ef863b0b3a2ee45f385fb0aaa29740bb824f1352269428180c70382217442f88611066245444e882111aa1ef425b84b90a721c7439187970ffa2f2c21783cd1b120e7c1ce817100da08f4091840710ea207405880a2819f1f1c0f290ad17be18ec55d8bb917ce17ec14d86710f8e15540358a5d162e053c8678be10b0a2f7403a848f0db6137c0af88bd118a1d7c81687ef111e36245ea8bcb0336033a867cbdf0c76167428180c7219e2f543e589aaa19f19640cd81c110ba20cc854c7bd13552ee614d8bb917c61dcc3f34bb9a15a2f7c3e3863b21522f74247878b177142fe3e587ea97732aec0358a5d00ea17c433886610aaa2ee436b84df02be23143af87ef0f6a0f0c8a650ad8ce21f1c2aa806b14ba2aec2c5858117ba2f8403a85f9096642b45f386db09ba22f48168abd11ce079458b50ad8f8e079433887c70b162f742c08be109662aec2fc806b14ba01d414d8555162e053c0638f591182245426e914d0dae0f0c3ba87b285372fa414d90a691cf053c06388e685371f1c0f2829a9c0b115c45749238ef60fb43da48af8fa21fea14dd0ad17d219c43e38b17115e2f842c08bdf0e2a18fc3c5829b124501c60d187d100e10a6e5ef8abb17ba17e40358a5d00ea19c4330855502ee16ac2478bb90dae1bb40af84a70ebe381414d87b4915f2aec0a790ad17ba17e40358a5d00ea19c43e386610aaa12cc0638f590f16230448a84dd115e05d2856cbe9214e42a60bb86f10ce21f1c330878b109126ae3fd87f9085e1c740e38539134f2354430409980b60262424c3ed0f711f1e338806b0406067447c8653215216642cd8505215a) (ReplayFast.packedGroup 6 0x113c23d52358c6a17ac8ad89df0a6a2174816909911da16d432a81310aee15f40c58a0f011225728d1c991144a18d425789f1234625dc0fa895d0afa48ce43989cea34707ec8ad895d13be15f48d1523188a247ce0f1847aa2b7183c2d284890f1e43360ad85e69d8f0fcc307911c9d8b456c0e14a098d2e28247624d998f96068c3184a09a45a28a47638a2d101627f40f889fd1412078c4c54a0993fa28240fa8952941306fc4b989fd095e27ac3c583e9145a121c00985a500461224010801b01d616fc8f992311336023c1a38a090c1613dc2f38167089e11e43ff90cd139603142208d989413266c50486f70dbe376423a8dfd0882272a918c78b07d248cc3788091246208848d5834d089e093414e523387d21ee43058091245e48c63088717084637ca917c221069a0a9a8f9c07500e628244cd860b22513b1e916890314513b1634b922d14523b144fe880b120628b2762c6971d8a48b451483e9004611ec257844f06e53b1634b922d145212bc34b922d145248bc918869713d648b451483e90042006c4e582c7246626dc1a8834d12a6266c8f9844f08a2276c4c580df046603147658ec507fe3b1a919c2c9055648cc3ba838b221e0a343d95233945a108c38b8fe0a4630fa423d522f8d2e48b451483e9090148b6407880321d228b2915c9f5091e27e2914c2210715489e06b850b0a99489632085bc8b7316e42564bcb8dce2f2a911c6c50e0e1a5a910c6070f16268a90fc609063148763238b6e972b2e645ca87631735273e4e789d10d2d30be0638c2ea4371c2c37d5213857e0b04006921296ab03245aa52198426084420e52178eba1a5a388c7110d2d485635b822ea42719ec1175211821a0392907c3a707431b2c1234239874208e2906c19b0f91482e3598293007e08ba437c86f05594826365824a86cb0ffc15983650855481e3678246a40b1ed437a40b7885a02dc41d88aaa4070174122520180ae09228ffc057048947f602b91fb8d9609228fcc0ed016d474e1d091d2a3e322943ee842a90df47c443751f78286080a8fac381037547ce124801b0d2d47c641d80b6a3df1ed45cc51ed86f60ef28f5cb9b10122e5a11ec04d047947a602b91e78d9e09228f2c0eb01c9478e0278323047947862dc8128847b1b0c11e51df8d8208f28eec0a719c5476e1c381baa3b323b45e4c5eb1791475e0a181b2a3ab1b3c44951d38066085a8e8c60f0f71473e305860f0129473601a849917e602e28e5c4eb21dd472645c8830a38f07c40d951c58c1207fc0c651c38bca1fe43fd86cf076a0932657c571195d47062ad8561196132be2b28577195d1dce300864b0ee62422094c4ef0d62010425640a58252029401248778b8e173c32a8877038546fe32881baa37b399c7b782ef1ffd46ee17e82c0a3731bb43db50df8eb2437a8dbc0410d6213bc25551b587ce11ea8cdc1450b793ca6108820d05e93c6e6da8f2904aa3c6a869c7650dba434a810c54d0e5104ae1c8812b06e50b5616a90211cb20b5c71e502185ba466a16ace8d1f060b547f04f6da0420b641758f6ca04339841698e46a033095c10c4e77a03239dc1789020a3670b7482551b18f2a091a0e5c1cb014a037a72dd1b11cb63f9c16c8e949cb70b6c1788e5aa36340fc7ec82dd1d0946be0be808ea35b006400d90d6a3570f941a68478922317ac4885035a06a1cfc81b51a98f4a39e28d3c84711ed46960f481d6a34714d48adc5eb22b546862c08662a33f07fc18c519d9efe3a241708ffaa3370bbc7b451998e160b0251bc57d0ae228da8cbc1e302b9465629c91938c2a19528c8c7fd0ffe1e54674518f8d0e1a34394518d8cf61ca28c5c24d0f2a1b3c40051898c9a24228c3c1a3037522ce2fd86db00ea05d445984dea30b068c0dc51838c42188c20d50a38a160092157c5ff055d05760ce81b881b3057406c815d03b607640b090a2837b435c3ff41b38366188c0de45b78af216da24dc7d1093545160ce9144a30306a40ec40db898a036c2a646d38da612620aec15d210145fe0ce81b6a2fb15142cb517b8a0614e28afc15122bd01fe0b0807ea2f3190c8b74aeb8bde17dc57551778e42199c8bac5d70bb23792390c6230c421144390917388a21fea26cc8c10f3e13628b8c6050b2219aa2e8c657096617428b7c58f0cd145b61b3889ea2d7421429a50f9a1f207228b3c1a3036d2076259881c9f9b1f3c4004f67888e20e248fc91f16ce24947e482eb1ca9247e48f8f6f1c720b647b3491f923e38dc1728f6896cf0b2c17182df1fc1249616982d71ffd247e16782cd1c79247609381668be7400c73982d91f99133e2f991668997167426588d911be426447087ef123e05cc26787a691eb053c47a87c88b8b011448945b780ea0c021b5c63b0a062d9c39f836a899716742e285b7123a05cc42887ef11c22494265491d899a1354470891d0f4d207603a881ca2d305540a88aa8a2cf17bc2fd8afca2cb13c427285e68d8f1b2436385e6a2c717ac2f885ed15d9458657f85f519a916ce24785b2a2bf053c599515d834610628adc8771791297e0398a5ea2b31b2c1265157895e2f5a8aac4170a69369e1ee8da6a2a71914873515180e6040a8a7c0a70049453619e8102a2731bc42cd51338e160b0a889d0c5227143e64d3853aa1bb0f4488950cf891618c285dc6b70f01)))) (q (q (q (ReplayFast.packedGroup 6 0x308a90cc1a32431303e16b8f2c84331a9c10c40e7888a039a2dcc0450b712f9621c8c0e8b07160c5f2532982aa10e40e353278426084420a53258296421a88bc55b1939441e0aa8443220d41fe0aa844320fe08cc88b532391ae21940e0532184420d3c17e531fa1ae179a98ec62d037124be259892ea637053c84281c0a633053c0aa8ad8a5df31f49778c7e95232a74545848f15214c5e19d834914dd4c5683d8102986730cc0638a6ea5d34ba40e253138672040a607c43b181d4c4628285830a594c3e35682aca61b017406f48dd891e2374248c55709214c2e21d843918314c2655e85008a8315042f348dd91ba17bc31d85b0a60b4c1431841458c9a05140dd4f278f2e1154793530788b61fea97ac23318750f1e1e38838a23715b488d45218aea02d497a8520a5c7181497153058fa226bc20d93038e1e1432980c339020120660618818a5ff410c28d8e88a5fb17743fc52fb8c8e07dc8c243a38746179a97cc605097a161427b52f7826206ea97ac101119b211c46652f39082040a3e3c4b30f8d4bc60628845229920b641b882ca5df123c64152ed87ae116a975c7bd0ff914862ba80b50e321482974d07b02013d567a7871f1ea94b9e8418662a4eb42d43fc455d8cb215722e6c7970ff1157628180c70aba49d40e085cd25cb20cc42e52e38b0a198a534c33114d1431e8638192a5c30cec1a28b76a5bf1e5440052dd8c5a06ea96dc55b01a249e24d3c55b01a207244d39278a5b3338c29192d7834218c296ac34f05e9022e04584fc91bb235446e52d3849a130c3678552a5a319fc34386f2a59f01dc2b786e10d554b3602980dea5970f941a992c2a5930f941a68480962f011c58b52c7891e3d42962d0311196379a961c1f909014b0627986fc825704ac1c552bf848a091c030821e8c2b1c641a080b51cdd148e05682c68a3f147c30a8522a57b45942cd529388964a4c33352bb80e636d2205c19b0f7e102a95cc1a30fa2106a95bc053011d4ad633d868b0f014ace23887faa563053c88c43b387660ec42f350db8c9a0e0c86d52af867a3052956c7970ffd0b163e782c4a557108c56e4be781ae2f9a943c2b70835436e86d9286a55340b46c451559762455486e52a78c9a18c2952c0c713554a8e225847c8b8719342e152a18896423a94fc1f503654a76220920ca537316403a8a74a533113c23c4083a35e08840418090819b067c0665273889611ea7f5d2731fd54a5e31587f8a27b053c89e5295889611e225cc4fb097213e2949c5d7115d42460f8814321214a4625e9226820b23dc2b98104a51f153c2a984bd0b3526be3e890c70835209e41389aea51b166c2a548278bfe209a945d0b51e4d4a260a191c6a50f43bc2e15285841a0e22931c60324c54a0e06281c4a5030aac204527f868a0d2452c527d9f9e12a293dc6db0dba294293cc72322f549de005800d01bd49d628180c70382269c29b45bd8c8e17f42de501f8a36401280bd0291faa0ffc80b4fcf829206ca202c1a103710ff61fe8fe7203e0ffc81f43fd87fa3f841fd8fce87fb10141fe901ca4e73f543d18fee9ce712242d285e69c4339cc2d78e208fcb1adc3f250038426083c1df4f099ff2400c2d78f08a4e313f427b926f8d62244a936c5750ae2156c549526b8b3a18ec41952698ada1b6c355526787220e243ad8372a4cb263c4c88024a4c70514425522f8b0e36ca8e0c6050b0a19928d8c6470bfa052c4d745b38c7616ca093c161024e009286ec5fb21b902a630f80a88d5717b435547a78bf61e9a8d7c3e5245d45863cb91b0a28315948e05019807a46ba488c63512212496350901885970b2c49250c1899e45826c4c1552281248e2fd8d888b43180449141258b42049225dc48509751ad632390c08b731ad42dc51a18c8646828d2c1572349470e03091c295d717ec5755261814e0afa6cdc6511b35497e303911c8437081410d49a58bd618d44d2525782ae495a85cc647217148962fe9224a33f07cc90e51778c12467a0f6c1ed22ed24ae322892a90d70784435525d86e22252851c5510a9e1314851525b833a077c0db525983fe028a92bc1e916c5399631880a98152399285cc1f7217123ae281863f11d549561c883890eb61e023d3c785079a1e9a929c1a90f96193c31841d5835207528a6c07522994946243864d0b7b052c2de524fa49e203440289fea49f280c4098a32a04740a473c851b204549360fa924b8ca648cc0dc52498d1a1a4434a86870cfe2822923c6532309491632881b8a4870d4417e5241936226ec38c8a1696132c240dc49b18e2a1c5c4d8523f8346112c20c519b8c9a466a293c4870916149a320c5fd0c82242291ec48709121a1c33f86050b2213d427b808b0de948ee1f9878b23a148e6243848b0a5d1cc683690090e6241ba91ac28b045d48ce31787eaa19b01cc1804d99842a0b541768f6c881f103c3184a118f2e4332502c653091616946cc455f8abe15642b58a068abf28442af8a04a337180c8cd51a38f8a122c2d28653144b06743184089890e1224044860d09ed282634b922d1412202440a90e91449443e146910e944b28cc501878b07d20c1c51291a30bb2183c3058977141e15dc9198ced132148ce31a84af246627c28d1ca25095e27c41f4878b0b4a008c244801b0bce44743af92311322468c91a8167246f) (ReplayFast.packedGroup 6 0xb0a48dd0bb07191d6e763923b0ff61ffc3ad86af24450ef60b283bc8f132024613453190123142280c15b0f1e0f8c80144a58dd61b9467443af957a40b462041c5818e40b455e81c5085e1ffc38e850082df1944873816e865f006400f80de82df05a432d81bf01d6080c54a878b029e14c4282816f212a4ce42bf93310c1602fc393891b065e1fec217844f08e6071c3dc885f205a1bc448a88ed0afa17d432e8bc90c722eb49ab8c64865f189c04c80df003e366c2508ce882df15f40df80eb0cb605a41018a950a621e2c282814f0ca20ebc0cd816f085e113c239920d1d8a2184816884511da197431c832f0ff2189c3178789183a180425287b918261b242a986010f721b1c8df805b12391e262df8c36865f0ebc0b7842f241a40b4476865d0c722184882884510be24540a7819b1d8a196c0df80eb02d2080c23a8a950a62141422e86510e3a1c9439387890cfa129499d8bab0c22031419747898e4e1c944e7933d141e283465b87890d2d273e4e78789186d05be1d780eb0cb605a454a85310f1619443fd87ff0f9a1f3c393816f0cba2f2431c89ef10c221145d58c13094a307699e8cb698271f3c3e6933d141a28225d5c9cf094a30da4f7d29d269e12944e7416f952a1e2c3fd83af029e23b4816929d0ca218bc2fa816f00ea2024614416f91e224540b744a58eee12921d7c1bf01d6196c0b48203029e17d42e38651075e10bc22789ef0caa23b4478902d122a1f2460e819500ea05ba4f7c14f0c2e18e40e18c2118fa14de9788860875f06fc075865b02d2080c54a85310f16171c32887fb0ffe18bc3e687cf0e4e14dc31c863513de27c464183af19d2129630084a4952b43a454a49e38ab649e2054c62d015116ce2f685b28a471c3c29144cb8bf2132a203c5f9080d22ce2bd88b286d715841b549bd8ca642fa0afc5ed02bd16b62f885ac8a6f197447b8847029e03ac2e386510cb614dc5d589bd0d2e4224358934a937b278c99e89bc97570f0c1f885b7219a2e2a29bc9e5267a2702298ca950f1606fc32d80eb040617d40a7853110be40b448a88ed0a6e182c6098c81089e11cc3dc86f1175618e42be865c97572eac9ab8c609903182c3c587ff0ff61f3c39486e507d21ee2609c60b205a23b43c580c70ace465499a86550e3a1f343e786390ffe11cc3dc86eb0dca1c8c4e745378a6240b44768a950bea14dc2be8655179218e42df8ccc8a6f40b447680c70ace14dc8ca86550c721c8c6144531952a1e2c0df865b01d6080c0a785c71902066c8978535241a070421780c70ffe1fec3e78c130e520f7436286cf0a621ee2640c57d261220246405309829e031c0e081c70c2e10bc32e87ff11da1c749844a958bea053c407933703364dac54a9331212a4d6405f81c1265f40b4476857d0ca92a569b5933701d6203c9a6932f0ace2a52997d02d11da19749979358a69b053c9a6536ba66e203c2be936b10c240b442288ed0cba18e465e933d18794dae897935f901230f29a6c19b1862070299bc5c71033203c4048c888f1318042fa876d0f1237ac3da8131266d14de2bc80c70a6d03060608818869717541a55323902a2a022e3c5c70f964422618c0c7018a30c28ecc56726e647622e3d35f03e207bc40485c7102a2a0a2e3c8150b8d14e606393230a71171e404935f101e07bc0f8936b0fa2068c328934d0b8e328488085a3194e2f24476902d184e36240508c508b8f1e2c3e888870e3a171a443c7d117bd0ce621d8339018a0ca230cc88710c1171e3fd842f018e159c99a85cb0b8e26ac30c90f8a6eb0a141ad4537896614da9b9c56703894dc60d191bea6df2054653536d902a32829b5c81526c14da636787289c7b0ba471e53678f1a1ee29b2c6e50f712a562be8a949c37386c07c8edca6c7295c03a8b9ea6bf20549af439b87b60e6a9a8c0d126a14d7e407935f03ea19443e887eb26c21e2c457842f0b064d8c4048ae8a6c7053c2fa880919424d6c6135361901232b29afc1a30ca2196c0df82030fa2112c24d92a1083617743ca870b0c621414394535d90122a8a954d2a917914d6e2b280d10e4646540e34c8d8aee32329acc6390c6a33629abc07326ad4bde2be88709bd71804523439b8f1e0e2c3d987b50d66176430583bf073637aa0b7d2f702dd243603c890ca6af0f240ba491b8036008424480df0a99071655e902d018e071c0e285cf12354d560a781c6a6a705240dd534587d64d12980c0c526014a462c39290a6a310ec0e34c3f888230fa867c5a5219d4d3e54e912f186d42ee85d838894f715dc2be8a7aa69b15f4541534b8a5e14ac2828598a50b084c9425349894214a29a3c5050a9d4d16046909ca687034454b53418c56188429653318a0a15fc99843bb8ca20eea99fc5e100c931060638500819b04f406645018a02173c29d4c1d983a3624620533d818a453299dc65105fa1ae4297512f833644ba99cc5050afe2ee28c9c075020514de430902d11aa23b48c98536a66f0f0c88a52a9a55223b2197c441065d4cd63fc87fb0e3a10bc8ca81c50c2e186432a88f30a712aee31b8abaa6671e5c22787fe91f3031c47c53318ca2127c294432f865e0aac193532f82960aba8cac861205a23544769194a25f0314897532d8c9a052c8c3532ba5ba14a2703ce071f1a09547df4c8d8aca32324d3cc9d134e)) (q (ReplayFast.packedGroup 6 0xf94035880b1819075e8a981d727160f9403588c3271a2044604538d87ca2054035538b87da4e346048c0b100e4e2a9c6c3ed271a4e1c9c5538d901a4e2e1f2806aa4c7202c40a8c0a83af0f941f6926307ae01ac40881d6a28b0e148c341d78c8e01ac4058c0d117e0e148c3845b03ae07948a2526387da498c0355389901a201c60453879816204c606407d82a216142c48bf114ca4284428902d1b1201f29c2c6370ca9498e4088f2f902a302203eca25163d00ae0b5802b00f93cb602686c104c608fa0bdc05502f6023a277c129053213bc93180969c5b3cb47178e2d05b638d2788cf111e3a0b6c78a4c0f9e5e0bb46074f2f9e5e0b4c7a25235807e48d29c1c5e10f614e061c081b2a6ff0a243d94f2d9e5a3cbc16c8f449e5b0bc416e8f2c9e834df47a087a51eb94df63d0879f1e754dee2648090a6f307dc22f53778c161e3c1f09128a6d701fc2f348438af625ec0628841108640b446085cb038d4d863c7860f1bbe43ec3da53098966158c29d53018c4e2f7a444c88911ad4b7e6a187e31a994a0e3c588ae9bd71dec6f54f698de23da2940c78b1c09079e30783ef031d07560ab81e703a949d60fe9308a43b1b1c37b51cda39a41ec9804be3a25e15cc5f1518b8442462a8e6c43b250521fe03a90a108de040a0efc1df10fd212e329815c8e13052c425450d8e1214325facbf52501465e1f4860b0f1644743dc87790ede129493a50c783f211f2843c1f901453f7e2ec8a249edf19448cb4f698c1613f27b3c651230936ee328931d0a5d31063298c409837084c10783b8883706a43e884570835304614b86f697e73f7c7d983151dd52f965f28f6504c6381a5f2c21504de381a5e2cefb1b3a135477c4bc3805e36ea5e0c247240e4b7a596c3351b352c96407936081773d9c05d4b23867a309a590c68b06e510c65928431165a10cc5904431886210dc5914bbf97e602ea5ddc4d5239926060ce89831302426a592c43517c92c5628d91cc90df0bbc353886e9573306c592843f1821296e0ad815708b5207e40f8bc2923b068c20890c6903f247440f8bc711cf202c035481f91ce2f143ba88be88a7114c40f491d91ce214c5e248e791ce07e45de48e7a43a2ae448e88c90c862eec2fc91790cce19a452d86070aaa160403a8bc5177e1b6c2599123117a40b455e88e7162a07b45dec81100d524765de921d15721d845e2891d14b615d47b48bc70c8a028c1cf8bc117761b6c03a86ab0262421a7b4c76110062f125b3c0a118c246643fc43258dee1bd43c7832485973da45b382cb1f913da67b78f8305a23da2842c0730be24214906534f900630ea943c00f06e5414e3d2905284d709ac12f8f60a4233ec41298f7ea3e718bc0dc50538f42414a8c5c34d235e0a7c02b918a835700940d59286a26315bc0afc48f02bd43e62598563018e43e26f2c1e722612a7630783f522512a6e34b86f50faa1dbc1b88f18831307449084179831205e42f34a99830600f414a8109256d0b8e1718f8f0d4a3e2a171c6ad0d4e41920ebc7c50ca606740f283190ba6175c2ec87f91cca13b2093c1a903ae0b8c0a481270372029c8c14a7d889247ca390c721153229f48a98a9c94fb29f44018a9a94fb1c8454c934f10a629f2390c809101e2a744818a9a83d3078c3909196814b11440f48157234a076c6f285d701494a063df842325014d3e874880b153919de33b8696944b191c51252338c8e181c512c1e50ccd21fe0ab814307de21fa0b8c151079a05c24d9c6532465125e3e28653092e1ff42ee8797144a116a400c9b310014d36303878b0f614ce63c587fe91271b2c44947118b4a169c31286270e214cde35884aca66b144c2698498a66313a425353098c1219aa200c40108550eb60318248800f17641d68006a60b1a0c37b424b8e020aca003c007049601842f34f6d93fa28b44038a288127005400680929c6f0054006808e85ab0b547b682f105b638da350c7af09e21bf210ec6a104394bc60688155038d42862fc90a0a4f318dc2b9865ca3af078427651c9833a07725b7c1ff16dd36ae6d5874d1b6907be0f791d6826f048c09b51bda34e12e42cd51a78c16181c2cd5193901e464a8cac80916bd464e4048bb2a29b200c5ae512d96be20245ad50bf900631a285dc0a7058d42268d3810083230a9c14f8057049906368e48498814b06440c68053007a0292840c19b02aa10fc0e4500383ee028a63ec04b005203b403d42e185c231f22e7c7d12609172e2e585cf09b93dce0d487d116c2486c20d4ec783c60674326814b036d391e5e1880f178938f60ce90ce8ba301dc2e84e3987aa11ea4d6c44f0f2e18044d64d9b84660ca2666c6470cc532de2a5854f098a037a641c0150491320630787b485c706740ec42e185c6320416f82e11d1932061718e6f05d646f2171c2ed05de0b8c7334c7d98fa320471c82f1237932061738e3c98fb3dcc72382e51f05318638682c09883451c3f54c29957a40b447c4c1d8af645322bcc5792325304e2b98be31b110f2e3c283cb220d2eae3cb880095d702843cb82c70e1a1fe254ac1e5210128363e887f884f70e9c13d49ef881a338a13dc27b0489273e0758a7b0af6323a48ecbbd10062f1c90f83190f8a1914051917115d6175c3348bc117761fe42aa85890db6123c38e8bbf092212cc896470f8e1e) (ReplayFast.packedGroup 6 0xd4c04381fb238643420c5c051014a08048bc91710146062c5b786210c12239c1ec903121a60d4c04381fb23860a920c5c89f1196062a30cc3d90eb602941009171228a028c60291791372123c47380510c321d9437e90d300f24b1230cc0a50402014430c4a659e6e42b425386b11e81239e05281f911cd26ee4018a6491cf02940f6875b07b2196c4dd8b1d157e175c3028609093645145618bd90336239c40f844103b21ad453141d9829e03140ec81c891cf0f644dd80a5157e1824561875b0c0a45140f68b1d11ce0cac32d805117fe15845608bd107921d941a98a63103e01d439192f2958317642eb90f1089e4ab41e087cf26d12afe3b480a493771d6c1ec8051137648dc86349bb814a1d6c1e6919f258d26e64018bfa9347175c3fc48e7814a07e402884809097200c58f47c98b1249d2308c0a5092a184433447758bf201d425b475b8f8a029432287ea88ff079442543d988fe0f6405280510eea497a1ecc06b014a181c51283d910162c7a1ecc051014a497c303878b0f721b5c3af806b233e3b9c09787c9234216143ad880b158a29945f8807507b21dec60347c9814a467c303812f1dce1554028878b0f72202c5628a651802053c1a480c7038a2104428810310fe01cc8928bf08eb7202c5fd45ab892a190435884e90ded11fe42980a4889b18f4473443783ea1202187d10f0715076683d8c1c814b43a43e48abf086e3cbc4dc89bb00a243143c580a514ca076458f845103d645d44d141d983b243144dc89bb0aca15dc600919717e1076686284af17b61e2c4dc89bb0c6a16ac0288bc911da40b429a8bd3089e1fec3178bc7089a1d6c18740a5a18a12bc5ed86350b5615f40528b1f179223b4816912f178d02963c5845d137226ec0288451014a45cc56286111b2a19740ec847f17e223dc05f832b108e15e2226c45d158a1844439844d163d2afe21b8abf180e2b042df8c0c9583203c3e44abf8f92240c3f3877d157d298631b8c1289b3136446949b58f8a44220fdc1fb17b91f2621b90e9181510de3eb9113101210da2d0c01b0046059c73944378f1610dc3eb80510b420c143e48a61136a498c03586110c3126d602885a1223a182c5f6878b060a44343d984371582207c3eb876500f2498c0358611095e45d45eb8b1b088226d41e49237179d26d63b28051136a1b2c1238249089e015c6f149b5903e01444da8233179e26de22783c0936b3eb43ee8fa48f931f5c40f8437158201442d087b3223a182c5f689b501d61e2c182926306ae01ac30884af08fe1f245eb49b5936e26d4376807d24c61f248ab806a8b431f5c40f843715821684530926300d626dc4da878b00a20cf45fe8bed0c1636543dc87fb0dca1bc42278765048e0d5c5e7823307923e525fec7d7103e10dc56085a114c2372c931806b095e2f5c4db89b50f161f243fd87cf1f562ff439388689f5715ec40f871d0966032429d88d7108e30726f4c075096603242b18103224214ea6e5c5a114c210dc560881f136e26d43c587d700a24ce45ef8a0d17ae36545f687c9885e498c035857b08a22c6c0cd933d20f61f226cac78b0c1612943dc45a18fae16847974bbd9bd2372c18e8d948b431dec21b805108ba184423d84370ef6117430880510b421d9430cc353090116862278bcf0b421a0c25782c117ae10dc3bd845d0c222b0440f8051079208cc30c8bdf0c4218bc92281b717ee0dfc38a90168c331b143678fa90e7e3eaa2d0c81f136e26d43c587d70b421d943bc876f19d2498c5ef87fb00d60cdc38e90b5085e114422784af17fa2c6c5e78bd701a208cc30c90808b431f5c797835308ba10dc3c580510902168430848e78bda16d221bc7d724c64a2403543f784d6370a199c44325e1075e2c6852c80fb1e2c99c91490ff501465de805103ae0f0c898860707ee0fa41f788e7144a181c8b6876506aa2c7c32d881f00d62f4c21b8233158a0ccc3c58f9908b6283438e86071dce04bc2aa807d14ca300403992f291cf01441f488e6a2db481c98092bea2632ef402883e91e5f498c0354bbd9206014252fc3a7240d227e02284a887ef0f6c028436782a24d5a0f9d10722da36220edc89f06ce4202028c05121d2444a0ecc1db03b21794317917280a301440eb81f308ba467c1fb41f383e6075c3b2806b233e191c3b4839f0cd23cbc35090d3177a45e404b913114be4b1e4018ac4a2632b0c52fca5f1b692ef60518c050c8e0e7c8a290d30cd2467c3b2927d2262200c5618bf900f22ef2602cc051006301a8a2cbef10062fc2898d2c717f5431e5e8880317a53cbe0f98e47917e30261c281b2977b1554355888f826206ca25ac48f1c0507ce25a81f303f201aa0f9c4b500a2075c22e81f307ed12d625a8bbd21d2223a5ded38900d607c456188051581223e562938703e201aa271c57310e112d625a90e9218912d60b481d700a20fdc23b84730eca0f0c86381f503c630245e78a61163617ec0a8878526ae391c4288899220d0f6631d913080a30f545de805107b22b0a028c4e303ae0f540358765078612d460285f100a22c740a7888f17b210d446d908510be298c48a817500f22fbc85c8f2e911f194c8a2888e80a3014427152f3818e0ebc97944e3a7160f54035417389c605ca98dc07303364c6a9c5c80b102230320ebc3ed03ae0f945de41d783ae))) (q (q (ReplayFast.packedGroup 6 0x2fc1d7871d16c1055e0ab81c113da157e3e8896c82af255c2658157019227320abc0210036038c0ab43af940a28cc31c865d11da2af42af4157875e26344ab815712ea28a42658567038227b45028a330c7219744768abd10021c742afd17b142a19443e8855e900306a43e8845710010ebe0ab84cb038227b4514895712ea068c2b387d1219e18cc32e88ed075e4dcc38e8f2713ba110c4e6415792ae07044f684cb090e055c4c680c7233e28a42b3919b14462f24476902d075e23244ee9329251227fa464c71d1e4d055e0e089ed02ae06a4010801b08ae258a0e0d0e903811ef634686910d2a1a1c33f865b14110706924919f038207e449b87bd0996004c010801b12ea25e44648a0b03da26348bc89570122038403a80c71b1d25e63de89370382275c51181f90c8e28cc2658a150e2a121c1cf92d11416212c247873320d125de10080a292bf1d8c510494d829e421249bd22d12be07043de86910cfe191c0fc89d7073e4b444bb89370f023d044c28f5c926f07040fc8647073e24dc4af89790f4a25344c2c3e50db61b744ca494d837e132c24380130042006c9268f3701c202447578dad018e13544a6497983821ef449b81f90c8e0e7c96881bf0996008400d924d01c23adc06380d1127d25de32381f9073e004c00d875f0f3e4df41f280951b6a2c244018977141e01e44cf495fa512070249bc1c1143e07b449b8803132124de3de81c1143e07e432384cb0026008400d917712be0e7c4c292d10db625e4965893701c2024403a8d9f019225f24bcc1f90c8e0e7c4c286db22ee257c009801b12f202541e880791c8e379a50fca1f14cb203c4c54a1f838233b42f28451231e1ffa50dc7231d75281e323839e892f166429641c183821ef41fc848b0d1a1a1c3948497101627564088a328b87052c2e149ab8bf60f4498d498180f2380a4b7c0791b6925ae3b189f8838307044a487bd090e1a3434886950d0e19fc4b58a09247a4b444f981f7200645e49158f508c8348941c3864092d707044a487bd13fe1b6c4f9923d245907063de89ff099625ac8cf896712de122c32285a50f8a18c40ca85690026006c4c080c7029e02940e089f310be21842dd88e511aa27d4281917b117e26ac399875f0f2e1e9c4ea496f92de27fa4ebc5fd24a125be4018a0292d71ef491689fe92d3182c1f8912892c7038c0ee493392ee01d4507491b83364ac243fc05105ab366416a47bda492467c43f87bd10a648cc4c147bd90fe132c48d89331256155442989670f7a4de44a447bd890e1dcc4fc863b029e140c0cd855d0a721ef438e8bde9267214c501819b12ce1efc31f855d033225222aec14f0ab9246e0cd887f0996258c063893310a6259c0a785692232218446a88450b76246a4b1c9330c0e190c4298a1b129124ce42989f4923727cc25980750a761cec081487f8996121c43f8a0713ae10d40cd92490c0e202c50f8a1912ee258c3b9892b0f1e246c4b78555029a1c1442e812f1266031c532896912d529960cd86570a0642a493549698b7625a487c871d17c1287e5039249233e0e4c3038a1d8f16168250dc58f0cc528668cf9248940f205443f81df246625ca4fbc80b12ed275e40a898b10fe467c4af487f90fe48cc92449878f16261c531487f90161a3434886950d0e19fc43f8a08932f15649c2487f932e236c430884510be245426581690c0e3b9c0978555120625743c580c710fe16845079377133e49fc8a849979206264243fc14f018e21fa4c3c8c3039e117a4b6c6470346433a48dc78f14c51f1e3e5855e8997132c4fb87c7102228723e3c4cb13ee240c4058a1e8dc3028470285a08b831dec2e0455f8352433a265c4cb21d2287a265c55f143a132c4028a1a8997132c308c1f90c21132e8748a1f0abe28744028a1b099607b44c344cba1d2287c2af8a1d090e16f450c87630d2219fc3c0864703f21f1c4eb81550cb21e14011837300261a1c00d919f12da0e7c1e68a07099604c448d83e5132e1be404a86e100f238423e3c7c721e6287a2e0c6030b811f1e3e38a1b0abe201450e47c7889e1f1a531c6071ce5157e2af8903143d26ee6078f109373114423d455f90a6202450d40898aaa02242af48eb8c4e179a473c7331e01195684486548eeb053c3ba48919d061e9475248578c8a198a425c4b3091e23aa2d9c043045d05ce2f681730b65207e1c187b0854f0a9c557807516e90a9e03980771591081e10386c307290a7614e9159054d14de29b8d8881cf1f1407347c783f238e23adc44f0f2e0f746ca87fa8c33078492245c1828e1702308c647252518260a38dea896f123c44843d981ba475a052c0750bee053c25b87a50c31021e2fc8b6a80a30f643ad8051271601aa028c8e70eb60f640528051010e30343048a63040245e48a58bf88c130f6404380a503da2c74473845d0c12190c5b78611158616045ff86190b762fba30cc0c7029e15ec3e390a08c130f64043875b181a239c052805117f21c540fc8f3c83f7175c3b44087814a196c40f8087031718143b440878eb602940f6884b010e26ec06288e707b245140c592c7029e428442b88451839062e1ec875b228a0294473805103fe2dbc92c8643180a26e42478a64810f1d6c1ec80a500a208048bc9171014626e48a28c05091e1864963860916de18840c586fd088a) (ReplayFast.packedGroup 6 0x17745064857810206bc0d88475021a06240e885490fea18c42e9892b23ed020623a810d06b60a5c14c81d10102174c30e85df0c4e063c1018857127e116a42bc1d108ea043404085d306b60a5c14c85df031e080c2ee861d12562832040c96110ae11d4086835b03a2080c1468359010223a242bc1d108ea04344b0820306b60a3414b829906b2215c84e805b11d3037c05382fa90af11d4086835b052e0a341c4885708ea04341ac840d11d125de30f918690af11d4086835b052e0a640e8896104062f540c4897710ae187c328928c90af25dc0e8810d24ee11d44b091270312007c42b91bf0b364a5c65b497788ea04341ac91dd11d1258623a810d06b60a5c1ac866f03a249dc0c48647003e037c02d89610bae181c302896308b60efc84189ef11d1258e323918692c3074408692770c8e007c06f805b00be11d40c485e7224e068c3f9c7f30a7e198a00fc015003e008424e493f8b9a24ae87b866290af11d40e8862f03461fa62e6845a8f8b00b410b44118d5e48a215ec7f50c610ac63818317047a0af4158440f8822103a3b9c28323d11d867478f8505de4152293ce211cd1106620c90110e7e404a20cc72d0e66403a18cc1a90831070e61980c52685039e044924901ce149c4e340e781ce27444b1924901ce274440588531385039e9248089090e19143e290cf032a039c3c5892b130e1dcc4618a630b0a25f44e4842f029a271431d85ed0386123c42e90990fd216c2073d24901ce1a1c33f89cd0ec2272449f88570c0a2714379856d063124fe07389cd0ec2272492480890d0e19fc2aa8585138a1bcc18cc6db091e0c623b0d2490c8a1f148678487035e489218cd249090e418c40886610ed2270a073d2490112121c009801b0ec2117c3228319243e27348e085fd01ce19a44b089c51392162436d848f127e02444b6c0751c051d864e889630ec249224b2c6db1b69258e40189cc86770cec4e1833d12910cee19d8349127d19d633a82ac800f1794003495f88622ae2437c03310dd251622b8f7286d712cc1b541718bf605c2052c5f90149138e31b84e2926f1e5c5b348f38d4a4cd2353c6430d4d192e010864a919307d47e7481d80ce2f0a143c287241d02a631280a8900302b4981470f815a1c3a3e3c5270111020e1a680828f7b1c2c96c4521868214821b5c5ed06d51a9e0fb916e835b06b44d7464b803e44aa309c14b21b517de0f081b28ac711045fa455f85c2156617e805089971944326891284d3027c5df425d8d4e3902128c26904a23dc412e8f8c84a3095c128900884d33efc7ce82691ec9131e26384cb1f3e09cc1388dc68997131c6e08f9504ea3ea2263c4c70996096c12e8de68997131c6e882631fe9131e12c826104be376222aca37147215d457943af9eae146c7a7430b86163f0c1888ed086170c2c1848f0483ff0ba40ff830b0612387a0ffce53062238520eace491ce20c8c70b41c59f42404c1918ede8383132426340dd889203748c0410f92be28b2074c221135102260449248814b158c40e40898abe02240e080a510222782052c0e9037e02243cd81c10996008400d80a5026207144f292d10bee158436d924903aa03844a280c7103a043c75b41d593ca17dc259820112ee45e44f4836b13cd0716044818b24590296044922d038203a4044879b0996121c91289e90c8e467c3b481f912ca181433489e525a2155436d8f51014a123c4a2916f13cd043e0ff896481d302240e081d5021e27ac07486471c7a0ebc4f087c503890ebe07481c1021e07540f689ea83ab03a40ea81fd83c638320eac1d5021e2814044879b1ed907560748fdf01d2115c54a41c5900e27c2087c10f01d104be3c2815111c1043e044879b0382132c243848b0b4a1224010801b102604bc4f0924f0352494c3e587c708ae38143fe89f50c96175c2f2871d0ab2184c0ee80e3020e07f408784f6825f022440281c1025e43a44f8412f889206a4010801b1c1a38140f585e512c503a60448a65038225fc0748a05132103a60748983100e0222074c1c10c2225fa044c3af0382022422a897e811307542af80e9011207540e0885313c103a60ea80890382132c07487bd22b6259430381c5025e25120e2c78f018e15a41a481c51082040c039807513264ddc4f247bd814203a60ea81c101d2157c4e940e981d2070422a89c081d3006c343824d00420ebc074843908ba02240ea86070382132c348802301a211541b9845b1dc63b341cb82331dca264c1fa8a1c88ab157c0eac3af0f7a02240e084cb13d6200422a89cb1316276c0aa84af13fa0754509935110c2235496d48018f7a07044f592830111159e05a8e9c875f1ef404481c1075e48cc4f543afa50202220fec9f313f212444798bc882af1b7c891408982ae07044f681fd131a02240f08f6683fb02240e089ed1ece02240ab81c113da07dc2e38a2883ab1f4424585a503464442044c3af02ae07044f68089145207546f2898c83ab055c0fe84cb038227b44e681d50d1a0084343801b037e03a43948a1a811307044f68157075e285424380891bca466c5118bc911da2af42b341d5817e03440ea898c875f28540e089ed02ae4bec51483af03ea20021d7c975038227b41d78801940a493a1d7c4cb0bea265c4768abd0ab207044f683af0acf263426592db13990ebe2248b652302)) (q (ReplayFast.packedGroup 6 0x2ad45c3815121d2464c5d781ed1622362442f8915140e42845cf490987ce0f9404b49078c561fd42a9475d86e21d72324c6490c02242245ac805170d1c6e93c814f120d136e35289e5116a1c6a218c43112be136c21e8443166d136e61f8b2e87d73f5c3cf8fd2848717e446089150486136a18cc4570631042e029854502160faa4f2c6a5006a12621f5c0a701c506d62a2859481af179c06b810d0c52491206bc5e701ae0434314861d022204240da85a324e20faa06bc10d0222179c68c85e713ca0444312861d0a52042427b810d0cca035c66f8d1709a6145464588151961035e2f389e50222189430e8529021213dc086866506a2337c68b84d30a2a2fac6588caf01ae152c8998e2c93cb043467949d18f12274461149e1842227bc90b49dd8752179a0e9c6b3051a1bda02dc05b03a5274e359828d0de927464058c3a939b27344088803184d2736612880b18790ebe1d78e328f1320543c444cfa182133c2f585f11605272e4048b02939310f459349a99352370a4e3c80319311dde30089c70eee1ec2486c5771219271e35886af121127164078b5e8a0315f453a415b8a02456c0ad49a993523eca4e1c6210ccd10ce21d84331675270618a831d1f6d26be7cb83232001247e17a82f7923e0142165c2f7059601420adc7cd0f9e189c0ad83e30c1e377c6ca8bcb0d8e4d824d4c26f1ec1063e307911e831306240c78d7493430fb48dc49958d624cc24c9c2e91ac526166bb8d7d0f46356a2a1c7e31af1118631285a30c3a2c5c87584e90a590e9e2d385a51341062628a8188856309f4900422d845a014210ac25f056102f63f18ce480d722e441e80bc80af085468d86290c3a47d42a18d2b1a6233e4172806b00ae34bc17c85431a56085468d920b0eca09cc69c405780d6015c2a18d2b1a6233e417282151a3618a430e822107ca09f414981bb1a72348469782151a3617742ef85d3070e0dec69e87b71a5a0efc3d1839717a101ae2a18d2b1a6233e417282151a3601ac115c22100a101ae67c8ce10a8634ac02b8d3105ca0be42a18d2b042a346c3b2827504b609c469c8d211a5e1acc36583d5180608ba02bc5431a5634c467c82e5042a346c02b800b045600fc113876500d6338413a825b08d2118469c8d211a5e34cc1d3920880af150c6958d3119f20b9410a8d1b041a18a42ee861d0ba626144bc838706f60e0469781b908d201ac110899300ae338407c8271149e07dc5cb880f23dd015e31486250b4a16a402b49939a5e34b42a18d2b0bba177c69083bf020f09641cb8b7e80af015c012808f020e02ba4c2c14312f1150e10a8d1b132a08844c982151a3634ec6988cf9130a338431486270c4a18744d48d3d0fda1f8c4d7897906f634b420e8b8f07f634cc2a18a591a2a046469b852d0a2e2e9a4d7c2151a3626a4697898519c217742e9825f04ee348469c86cb0d6648124d4c2151a36265e314861d23b526566988d3b19f20bc4028498592f2085468d898500a60a2c08490191a29261610a8d1b12f20e1c69e8993007e083431486270c4a16942d185a90c3a02bc69887ed1a7600943f18057130a348469d8cf91a5e085468d86250bba177c30e8d350a5e146c1bd83bf1a5a0e5c62e4993842a346c4c3c38112f1261658b90eb12ff13ac296497d88ee0d6a4bcc6290c3a06ea49fc4c9012d24866d383a08fe7189c97e45cd809603cc03d45498d5e248210ac21519f234c4175854887d718942d1861d07d5152617d80508a8703b407c8d0d1a2a007c69543eb8a5a12a21efc3df1a3e0b6c68d43df85da0b4c69d43b5859a3a3216ac2d5076a395416d8e66876b0bc416e8fc885ab39bc7e582d91ffd072e1c382d4831f146c6b541898a2e35ba067d07b12f5007e0e8810d031211d42a490f70a7e007c22d87d1141a17942ee80cf039618c432f820303620ed40c743b7845a0bea1dad34506b5063e32f86510b35033e0e88475003e04342a490f708b628342ee85e50bae1f440c4853f00a6033c10181a30c6206c40c7810d04060fac1ad40cf83a211d400f810d0a9243dc22d8a0d0bba062432f81a30fe5017e2d192a6803f04340e8854921ee173423a810d06b606242a4854303a2043487b818100be033c00f820d045233a20c0c01b0042037a00fc1890a92150c02f8979003e24fc15183b5076e23aa00fc97900be074408685490c4249dc23a866104060f7c0c082a3003e4c324bcc54903a2043493b84750312014c4bc818703a204340c4847524ee152402989790c4e150c50849798406161404849618bda2dc249fc3a9075623aa495c92b0aea15c4543492b950a15f465847e98bc21fdc2a54549821a074493b84750312152410181430fd2188431587f5003e32da3f4c7e907d620fa3f4c7e902860d641ad82210712103417d47e98fd247741ac835b04420bea2a4c05f031211d408681d10c8e0d641ad86630442174c84185490fea430c31892cd261a068c97682a2882339f42088e8091d3194429648579926123c65344118a2639ea040c017003a037a02fc475021a0d6c146835903a2215c02f845b05f6029c575405f88ea04341ad828d06b20bec0e8810d014e037c02d805f08ea0d6415c840d0fa248640c48081036206bc867885706b623a431287f30406060498f829708211fce02d805f21061fca474c7d10c62) (ReplayFast.packedGroup 6 0xd241a38b96868b0d1453f435d85920d72597d141196615b465f4b298ada2a3a153c073054d2c7e51c807715d92c760cd92e49637148c86a468f96361a3c6644b1b8e2e1c545fb48f98cb220cc42e88d111f11e4e7a287931e292c3673c8b099eee0bbc8144ad38e2e1c6464d4ad18dbe36d2492c3371b3523762238924844b089402844d99ba603b476b449191ba13642484ac9a2ca1bca562cdad1e3e095478949e595a2123c5694207840e21f20f3c1e710c126de31b8be29343239485148f38ef226823e9c797136d001e2ef80068ebb146c4f2427b8fa61d72017c02f11e5017602e827a8c9700543254ac3822243da560c3e523152afe22591b4824f4c9c093408387ca020a55cc57b267904be2fd812e955f019c5f2464f8dba193a0f3c8d503cd29d66188b2901922d4a0f3c50303cd299665e82af19950f1658383c518d5298e1a7805087530ea490e460980e636b22e0c6010f61079e2ab8d84828f0fbc3bd910d0ef618240a385c107de079c8db87b28cef1f5433b4a53902a202c6644a5188ba26744058cd6949b15340444a4b94960e2a3c9c2ef1c5d087e10f83be894314ac29684a10f25292e7838388875b160483e421f8bce087c1d64a498c860bec297852d0b1643aa51fc7b521f61ee251bc80d153d24be2b0892e946b190c2c0913e945b044c084918094430b0c006822e943f175c2ec8dce943b1f3c85d4a1b8d8a46344114a139016336a4d7c9af1dad231634288c482b7056c5ef4a1199d22f7a507d0b501c927f64058aa0868b0d241a28a5493e3202c64349e99f661cfc7da48d78c161ec2462c68b0e5120ae40a880b18d1055e0ab807910562312469c2331f751a3e38c80508d131a2434787288eeb4a3c2cb44dd8af617e403a80c70eea1ccc2bd84b32612234c46b88c1108e13743a6810293cf1b143dc49b998c22f7a4d1c80916b124be068892e933f1acc35b87b683d704c404340dd83d603724cec80926dd25864b08cc121d2202466249658c8e0794334496192c232548748cc510a6200c661496192c2204466149619016240c662464f8c9e2eca4afc95f12c23e041788e4492c30bb41778e8a92bf3a847c882eb209d055e2fc807902ad24ee01e811c9273187c31180ae921f232411748e58912122c2a5808885ab0b54028482186de43823d3c2c50fd51d962ea93828be718ec4b043b598c21faa167c5f3076a3a441678fe4876b0b941668e6285ab0b543b287a7059e0ed23d3c7651fc20b94730476585ce0ba41688e5887831e3c88683c08deb1e3c1e0456b891e15ac4d24537865603fc0798e1a8a673d6c7a984d11ead0e7e0de8764861b0e7c225847d069a0c321cfc05108963d2c2258532861b126c3ca80a108961f445e08f23061a0e7c7168050873f0284225839f1e8611ec20a87dd06f23d32186c49b0bc20284950844b1e4612bc8558537061a0e7c7a187df1e950c361ab91332522489c37e8589022e0c3411a453793a63d2439f8f4a8a6738c41788f4288bf1acc37a439f895e43a41a68351037a14cc1cf82f3056e3c5c718825504ae36c47a492c11e8e383407892cd1d650e7e87484af073e460c949845f0466203c634453394de08cc53a445f901e30ea1cfcc3d046631aa186cf1b04ae098c6d4424793464afa0dec45f037a11ec225844f08a20d34123839f251214dc2be880f0a662adc5bd8b8f1626464c439830d0c6a2eb2299c9030a664c942678b8716f22c443a9ca61174914de944839f048e117c0de847b0896113c2288351069a2e145878b8d15662ec429a885f11ca240c3f38533175e1d7c49c83cd0f4e1ccc79f439f848e117c0de8351069a0cac944847b08a20e7c23d844b089e1144217880310122ebc4cc8b8513362ddc5c68ab30f1614d4062819b10c207644878b9d232e182c0728ba90f723ac42b487230dae1f7c3a9439f90122c3a123c34d037a117c944824708f6113c2288803073e214c5bc4247837a11ec225834d22a62e3c1a681bd08f611448a98b1306a2091c22f842f03362adc0ec8a071741091e1238b7a88bf4a24410439f8c8e2dbc1cf8669216215545888ab5173e14dc5c342a780ea2c32123ca4922ee117c55782a716f1069e1dc86cf048d038e02980e501c6069c8d28e36927324e423d8451089e203c5bb8b85161e0f340628f3922fa3aba49cc57d0aea2e8a153c32b140e025c37e81ed24e648dc23d842f054e24e403a8b81161a2e2c6c48151079a1e14062885f10c23cd479d889d220a43d249ccdad0f4a36d2153cb75054e2592410c351069a28d41a68351104229540de885314ae48dc5038a4b0dfa49ec1e68f3a90430d4445588210e4122ae0a581b290430d341a88821147e292431a8939149a22ac439493986a20d3492384af14b2201452b48ab8aee29442b28a53127624e4407919714ad20860de89b88c9f1b6c5d04533936649121dec64f0fd9091e12382490f2e0ef225dc80916f508d625d8235175d12ee8749193046f200c5d841bd86a20d3416481bc846b43a48c941bd87aa0f9c23883c312be203c40190e9046a26744cf8247240e19e434181bc846b11748748ab714b22ec45bd8b8902a217ec05181ed0f0a2eb4589859d0cb2110c0628d891e863c8c759885f085a08d411b80e5122a20844558533214212ea4afc3d507ce0fa41e18b7914ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ba5f2cf211b5e095478a4be197c2203c4018aa097c34d7454f4bdd964a4d7c61c4b25901e4d3a515c47108ea095c0de4a13a1d227ee59289fb142632a24fdc81117d924ae495880b102a28aa495c9fb101228021fbc57b125509ae13583f71f4909ae5ee825504d63dda5eecdb904a637825e9cbd30e5a2f567c18fb504aa37ca5e9cfb71f0a09546fa4b9f973e412c39f9048973f1d143a5904e96f72dec826872d20952dee39c874520a91fde23a89ba86970d2c7b442578fee095c81382531f012db67bf82551f61293e527904509ae37b2527c4d109a637c218fc31f149d2d9e9038249002a02846714b5380ae343c18a8d2291fb1e3c313808f012e182c47e425784ae1fda564cfd91ef60b5c81f425784c2095c7bb49a9870211dc0d947898c4247ca184c30920961e247464321864226a2534ceed1c320bbc75e4a4f9ef640fc2e6c2ef1d0915162a285cd05de41541918eec93831fe45068c609373423c63087fc910f221c4dc457f8afe3ed2190c32104ae098c6dc487f83862caa368d2d3049a18ac36887f886433e046f882551f650c4e43f83211f6e0c4c7f1487f9fb2410418b8fae900f1fcc95687ff0bae4afa3fbcfb31ec209b47d2432186420c6c7c947898a2a411a3a8c48f197517367c283231d7915fe72582ef1ec1151674783231c310bee17d887e863b412c7bf82ef1d110c2697f85170a263a1a165c2cb1f6e3e4c18e8eca85970b2c4e083171ddd0b2e7f183231da50a463858b6c8237046c7ff857f05961514148855f0b9a0c2407c45cd8b9a157a165c11b1ffe15fc14885450236157c3c582ca86e719441b9934a859703e473390e91ffe0b2c36286b3215612645bd86cd94a6326c4048c968933194491c846e8527146c24c4291823615142af8fff05222f8c2bf42919ffe157c14980f91a860a442bfc73f1ff90a4638586c50d660a4485586f308f2120425e87f708a2113c22581f1058e47742918015003a15340b38ac885273ffc39f874521d23ff47fd86c50abe1acc14986f31ba603e45b090ab1cce3b5c2c380ed100d136626c8e668a17048c00442cb841a0844165447d8e1642ac94882c686131acc47f86c5041a12bc38590ab058e00848cb4095802a003404a42c18eda0c1208dd0e90a8a046c32882c126220c2407c870b0abe42ac3628bdc85830c24160855f01f21e2c30391a121561b149a6834587061ee219fc6c50d9a2122160c0f90e16157c106865124720c2419f878b095e0b0416385230c964cec23787290d8a2f6219fc34504420cfa237c6510a0a1c9c85a8ce90b4e0a3a19fc05106820cfc53443f19502200c54143098abe03e45f08be50d8a1acc855857f0de5046e2a2811b061203e4429819917c21b143a38d630676191c3c5870b0abe0fc45cf87fb0d661eac5eb90ab0a1627821f8c70b0422181c323878b24be48843dc83870fea0e9c8c387bc8613046c2a283f117aa0c245a98789102a202419b8b9a87e303e42a2811b0e160c243c58345095e0b1c00a801d07d211e4240844f08a207c43a3875117c2059c6b192bd20950d161a28789102a0cdc19e8a4e861303e410883090332214c323833b0e8e2f846b186c50dda42ac6748b670f790c2623e830907e210da184c0f90abe1d1c3a88be120961b14148827f16c240a47da8eed08de0c243c48c228b9b12bc5e980f888fb1d1c3a88be12272412a08dc5450abe046c5f18be0851f2f5c3fd411b8a8a157c07c811b0e161d1c3a88be120961b1435986f30b0a1ca208dc54501f2157c2e6811b17de0a445f0411b886e07d4147811b08fa112c8ee45cd849e151407c870b0abe1d1c3a88be11d1a412c149829117d645f42cd8df308f23bb4264844b0b9a2fd616482c097e319e48c64b25902a2c925f7c747205211bc5928ca917db200c6554beb900e0cf44e64be58e8e1d44825481f903e1ee25f1c6b310452f863a3874d209d2f765ec8bdb8c964dc41634bd9870e0e043d94bd7881e1ef25eac3e9086d13b61f78c8080ff01fc2764b8b87b61eca403c807171508ee49b823a8df31b1435986f897a708848cc4191853e1b3c0c84bd189d212b22a2c5451ffe2f3e3969000978f13547fc4b7b8a36145c7fc8b7b1ff52f0e04e80b8875b0eb42ea91a0977f075c2dc43738b7e43aa096c12d06e52eee014807a975316fc58b4ba38f761ec25cfc381228d016e053805a85ab07e40d940f381e6360c0778d9681f30be416a40f381e603e470c453f8a7e103c85d4b978fce0e1c6204a37a33e062c04b481383a2080a403c8071546204c5504807900e28da5c5ca831502201453f4b818992165235fc6bf0d863eca0c9c65103251f5626484aa81bf03ac06f42c584221f5416245458e8e1cec82a40e3822e1514561835b08a2038a5bfcac316c21b3470243c785e61c2c510439f852e0d6c23b839e817300a407691e3078e02e2149c4f305252c563528b1496f713a48774a8589e62dea416c57d150917360148b75105a173224cc035177e1262035c03505d2146c035875c85271b141499134950b15c45424b7b822e166a34dc69b0a362eea542c57715092dd604e91f896e30e648464b6b87ca12025b3c64716cd04ce358813303752d9e773878b00e12d966268c2304662e5a5b0c54521552d4e9708b97066e308a59bcc971946123c6474345868a) (ReplayFast.packedGroup 6 0xfc1234281850206ca184ce251d0e16bc74842cb8a961fa426191368583078c0d9428590260a6a140c1bb033a080a135c809150509263598324848f473c40f40f381e61362107c5e5267d074e7ee91b31d1105de5bf91dc82cf13242cd411ba07e007c7a240db81f603d470c405580aa23ea05cc04d177502663f580938c4205da031c62317d1018608d809901260184142827905022e7c5fb87b305f61c2c3c5823b0f720d3c30591a70ca22f6c2dc934a80c3024c04c811b01b60bec0b3820f0d9e481c5f5824907ba1e3c005806300c2091c30581d301721ecc1a89214848f24844cb85e6841f036c17d8093041e046c5fb8b7b0d661b2c0e9871109ca47ec1d080610649059e06d82fb172e024c04c811b06b6091c36792070492018c0308167173e04640d9837b0735059e359826b064a2ea43668d631a02146c6af40db8126046c0b380da84af14bc3ba40db8132024c08d835b16ce091a049c0990236036c0498c3f0126036c04c811b1862024c06d809902362fdc5bd89a9030602e43058c3303270e1c88e41838d660d4448740b986e6166a049c0db0132046c17d8093069a0d4c028857f180a014412782fb17ee2dec3b082990de21cb42cd8d631d1a37cc28781930136029c05c8a6881270bec10880db0132046c0c184af0f1630cc2918ce3233200841a88093173e48ec5158e370ff62e8c60186210a5e11dc3d98d950b71024e257919906a20b24671802123ba148c3c582110d8a42ac12b8093180611d43fd807d0f9a1abc23b83c10255024e279809284af15342ea84bd147e024c5b6839e83070bec06d80990236060c5ea888683072dec5fb80db0132046c5e98a8509e6045c1ab84ef07e6025a06dc0990236036c0c1828d051227a45f787b3172e1e2c3dc85d906fa0efc15b8397203a1cfc80d418381b6046c1ad8355172e0bcc4e881830236026406d835b172e091c3c589d106aa0bcc35988ff0c1609ac12b8119022213940d98b530bce0e1c1c0910c84d7194491c84a084af2ea418486cc81b7026408d82fb0422036c48182570e1609ac1a780510e1e466416189370afe068c94187d1081a008402f8c01056e0e5c16083ed17dd0b0610880991206095c08d82970de211bc38f90230d990ade4158531189909ae17d821101b6026412b870b0f1609ac5cf83ed0f72469c3288bff17b509ae17d821101b6026448182570e161e2c08d86c5052e1bb48558a0909321a4446586cc84af02645fb8bdf0dce1bb43e787cd1411036e04c811b06b6240c08e80db0642045c5cf40db8132046c1ad8903023a036c08c811717c9094e8c28bfc823b47ac40588151761036e04c82fb02360d6c48182470d8a42ac2c186cd01b60c243d586c50e16084424386b114123044948807d13de225206dc11b06b60bec04c8903048e1b1485585830e161e2c108825304ae0c2424386b1141201f416080db0b8a04340d940db8132046c1ad89030f16091c36290ab01b61fd41aa825706121ac408e86f708fa25dc917411d8e1606c40d790cf023a0adc3dd89e084af294c5c8411d8a4611f485e8a3e81b706cc5fd811d127648bc06d91cf147d091e5bd8bdf02321e2204cc11b1426026412382791916201c5fb42478132284c08d82fb048e0a141a6823b17ed091e04c811b05f6284c0b3cb67048d0266509811b01320d4c1a881f50366059c5cb89a900862f7423d822f08961acc9098183973e044418a41678236284c04c835103050266509811b01320d3412b820d051a2e5c5cf8bf717ba059c18a919922661c2c24d80210452435a12bca1302360d340c1c05105f615fc1da8bdd0a8a466490d831e8133284c08d90e903060d5c5ee82f301322f8c5cf831502cf45f47b790f681330d5c1798bf716f60c4c99987f305961bf44e984f108a202043ca86c7251202640b341839426046c17d823517e609ac12b832108ee06cc0c18e3719c6208e1bb923e84d72fcc17d86fd1046286c25e86b104d611dc0d98bfb1b762f945428a990a992fee30f91850a4509ae12992c104d52fce5f98bf6873706cc1c3839a96cf1b3c5b3492192421eca403c6cf240e09243cb8061181e0f543cb844f23d9091e3f9880717f6091a645c6cb13a5310635987b2987f0a3414487b3070e30ce3c58c0e98631e2c6078387186211dc23887890ff530c688e87b30c16304e35988fe981f451c0d98c0d88ea1fea605cdcd1be60b746c14c07870246fa250d311041a1acc36288ff0e52163434584a0980b12bc8cc4c03837a101413586212565300680e8e7505de3dd25ffc2a30f6647443dc803d0c02182c04890b7269511be3c5870b04221b14376846f0e512e8e8d38ba32379232e17d821117fe0a8c3dc8601234e182c465830897ff2f2c37882c10b361c7c1844bfd880a338a18fc44b063e29a25fdc6210c5e11d40dc44ef86a211c423a8a2b04d606cc6dd91e109dd151695092610a890ed64de865307690c5618a89e897f3348c6ab83971a9d2fde5f6904f0e5a41425f9cb7b25822f4a18acbf30e7e3f8418a8eec97df40a439f902697db1ccc39f9054848f4ccc1234beb96f62e7c14286cf23aa481c124844f0f2e018c3fd862b0e0e4082129cbeb0e8a3e0c7da825320512fae908902497ab06f423a9338897712ec5bb4b6d96da1d145ea43f383e20fcc23d4b6d96da)) (q (ReplayFast.packedGroup 6 0x2ecc5af8c89154633641bb8b0682f70f9406e83c314e62b5c6318c47170e2ccc4a68441182d05d6087837907ce0f9406e83c322d205d40fc86470cce19a45038a370bae1a840bd8b111552290c25090b3068e37c46ec87dd08e238443fd862f053505ee1f281f90c8e19a433386a10bd228dc50380dd078605ec0db81bd26c636aa0dbc3c122d62b4463d417b95be10fc55a8a3b068e24241e086fd03e62bba0baca9f160633545d78c8506ee2d6a087c43d06f20f941f3810f058207e432386670cd2281c51b88030d42193c62c8b8912de2b62087c37907ce0f9406e810f10062d7459d8a4516262aac0fc86470cce19a451b8073068e1b743508dd908e205d46fe410f8f0a0de41f383e501ba0f0c0aa810f100606dc1f383790f0a0554087880308920e04098817b098606f417e44c3a48a06541e180dd0bf61e1447a907f087e3082224c3e706f21e140aa810f07ca03741e18803036606de0fc8c871542335c1bb8bb082f70f9c1bc878502aa043c1f2817b1762296432386670cd2281c51b86a10c9e438c5d0417b87ce0de43c28155021e03741e186dd036e05ec66b41b787ca191c3338669140e28dc350927d25762a444c08a8a82f70c341bb8aa0821f0f940bd813110062c1451e8ab71602043c0fc86470cd2281c36e859d0bde16042aa8af10ba22bea0bdc3e510062c1451e8ab703f2191c3338669140e28dc1a386dd036e175c3508af10c5e1fec03b817a86f30f9c06e880f06f210f694f838124850de69ac865b099e20641228be1265e14d48ca4377887e2532186c30d19090cd619a8b310882305219ac43f13910c364018c8683e71b7c6fe817b88e237620bac43d165505861b385c920fd037687480dc824f12fc261859481bb184406e410f90a607e451e8af7160e062c0518af1259e2c0206ec3e902ea233c22483e502c2078c5b1925703e63b1c0938fcf0cfe1a44044899b13b625cc51480e7021e1e0406e823312a605ec0398dc883fb17c42da4175947e112c0ba90fd06ea185c17e417588960f540fe81f307ca0f0c1f48175161e2ddc5d78b8514aa053c3c284431b12217c44e839d06be48fa0bac1fd03464d4c1f48169264e07cc1f283c30fa248fc24d87fd1456433c5e0882106ee0de42eb85e50bba17843c18025237e1c2473284cf00ca019c0ba89e916b505d60a7817510a22264160910717b90b0650d8c6683fb02840f983e503fa208c8b341fd83e211dc5598a3915962a9c19a8ad483e707f40f9412783c6112409382c083e702842b981f309c62cd42e3830c89c707cc2b981a307ca48fc1bb91bf253e0c345228b1309c62d3a186c4af0bea203c18641f38ae607cc56c81f1157d07ce2b9923f03e60ddc94f41f3a47e112c1f283c3115e1e0c1bb91c7159e2adc51e81f315550cd61198443066a03147cc92031db115ce1f485730c2f11dc48745738c2e1d4c51f83e5116a18e40d183c3247e0ddc8df880522be29cc62d857321991d4e51f83e50c2e17d4951880511a6295c5bc8b1102de1d4a469c61707ca068c951880508e61f4491f8bc106f20ddc8df80610fba293411988d31f460cd45214a4d985a138c53648d38886234a30bc617147f07d4487c90f247d185e1f381a3247e0ddc8df8617100a2b5a30bd23f06f2112c1f38617115e175c38484cf100a2aa45668a6115e9105e2fa8d89082e0d9a515c021002a003400e81aa93d312bc4f4914c9437091485f417196ba2c146c4841702e1171e2e38f66861b31ac61e8ccb0886298418681f5154506ae99381aa93fb0ba47fd49e9901243a44e249e18aee2a5c8cb8a8a93bb0d1c19e8b7292ef43ac2dc838a8427084c106838a848b2024122493b8e564032340c2130d0208343498781071519562b9865482bf18ec0af44918aae1242063c55b018d24862f6911a87ef03ac1fb418386a6060a48dc02916e9243e1bb81b291f71c2c4f041578bf2055a134c2dd04d1136e28d84da91c309ec5e587b6848b203c6354161a40609140b0910286971bc41a548898fe618c229dc5e514b61fea193c327111214ea46bc14f1d8923361f68779176d232e78590070b5e4052463c77900f922564ce8ca2910f4664443482b8ef61702409c19b0aee3b12403c651220204523f4c635186d195631b80b50ca91d8e1198f9c8ac7066c2b1929c8ec3110461e4617900a28ea290c3e9089e306c5da410190062a22063c341016a031c28181010a42210430b8c288def0a543dc46ed90062a02248c48f0bda12cc248446588ca17ca31fc2331f41179e0d393328aff46644dc4567a15a1c7c3d9451d8a0612cc2ab88e1118e147228fc0b50e320404466851e8487090c42f45459476200c51e4531867a1c8c6f4452995ce200c57440b1816214a202cc059215d13c648d907b084d13be2c7852a884f15a421344d98c7e066c2ae417380f205ca250cb4700ea290a24cc76312c1122e2bd807506b2375a1d5c3ab13b911be2ba87190acd0fce07b80fd1afd0f7607d8e1687830f04039807715dd0f06544807914750ed61da8e1f01f63bfa1dac0f501da3a7a1cdc1190b310c86527832084d709ac40a89fc84d709ac53f428f8b4e1f34147437386e6203c991437394fe204454f434f8fea2f5a192c78b11ad0c868248def09aa410a18fccaf165d0c56328932a862712242458a4c848f) (ReplayFast.packedGroup 6 0x18bc0a04161a5122c1a0acc95d12b20204257875b135a29e41bb8a8b10261c820a0d3530b7e03748df837f223a1ecc30593372695043e04088cf0f36200c08789c516b9043e040810103e2200c06e80a1101e2a845828c87187603144d58bb1069a4a62080c0dd246d020606e80810202214c0fc810f02d2281c0de92c9146e1bf40a08c5707822b420a0c80307a21b7494d8de6821f040404080dd02c2277c56c8141028647140ac8863250a426a080c08103da0374040885303f204048cf8a07037a4b2451b810f079218245458a6f24e6067a087caab147a2c1c5679273021e2b82080c0dd010207e4080817102c1033e0678d8882e306f49648a37079218220b0c08102c2214c0fc919f210e281c0de92c9146e49f437e8803078206da0b0c08103f24914317862d0c52191c06e908708f61da42eb87f9069e2922080c08110a605840b8854501ba214c0fc8a07037a0b040cf810082e3467c040416181ba02040fc927281d31f740304083a51228f2040c08101ba12bc918928901d2020c5988a7115aa311460a912f10c221140b08ab918a9058606e9231166229c42578c45182a4a248978861108a2b544ed89d903d6465c9578073084e317a041c081095e037491880e903e64a242df808315422d745828cd702aa17c40e3885f122a0d9c5d881eb069a088465d817102c1020e25780dd24624a242df878b02ea2d5c5208b271312262c553863d02a205ec5a28075033e2c3c0de834d044223340b89267026206c40a485ad05ea020c3af85230dce04ac1478a1082f7262c4c48b2714821e2c3058969232e45b458780e516a20f2411980c91d9105d625780dd246207cc94485bf02aa05d40bd81c710ba217c43088a32132245444e8845039207ac11b834d044205c49338131010e0bd463c8cb505521efc0cd85f10c7a16d43ee8408846f2e7455c8b7683d706f494480dd24621e2c305896905fa19c42d087b50dd626648cb88c7142211d485582f883930f241b385c90be2441c61a417b82ea055425780dd246207cc94485bf14d61c8431e817b150e01843ee819f14aa0d341108171038e499c42e8131213207f20cfc24f079201e411980971b8220a49039203177905ee535894f12a61e2c3058969232e45b452a80e515260f2411980d11d9105d60aa84af01ba48c40f992890b7e1e2c56e8a3915962bf40cd80c5039221744309099220a01843ee817515da17cc2268af3026246fc8a3819f0ff2499c38e8221124a2aca0bac97312e21e2c4b4919715662be43918b2c81d3020425792890b7e037491880e910122b6460c8c49166a31940a7819b0882140476240e9810212bc94485bf01ba48c43c5880902ea15f40748aab16b2054431a8bc925ee23c45898915069a08844b48171169205860f5926681d30554074817b037a05bc0b081db033610fc4398ec5186d06ae25d8b8f22862eb20bdc4170fd221c2074c0e903362b820bac4af12b2291451e8a6f06ee257453c872102aa17d40cd935b13c23b120b8c017001e024414e41618bea2cec610816f02f503a65558a3d159e110c0aa8b010afa3b12040c0e91d8e4a240b880e90c9a03740308175046e321454f8a2918ce336c5818b5b144e30e40cd85350f7e1f8442f8915029606ac66388270aba1dc43bf8ccf216a02045d783c902c102060a580dd069a08849338017001e020414e86d101220a7c17f84e9212508de074817502e24a240a5880915462d7c58385f507d205bc0d941ab8296319c8df82af033e32e493385f904420d9c5d7417582960374942864d0b46068c91f87d108964ae49b8935306e20dbc86782b9104e173c0d5877f235a4a2a0b8c0e91d8e286c407914d02e2037440780e902962f840a883cd0f0a2f742218d8910be245444e90dd073a0d7c1c48221046d05c6407928902e903a612280dd246203a414d9289099e05c45518b5f160e30f420b8a611766332c0b792c882e3037491880e910120a6a074ca1b01ba4a24267880f02ea200c5508b5d187605c46c4813110be2454491836700ce03a45d8429ba5122c0c54f84cf16b6336c66a863d18ce03743408c39088603146c4885d10be21844519099122a21141b38baf069a0884525835f0536321420582a905e90a6e61c8a290fa2112c95c837115820ae460e86ef1971071e906829b038d03a607491ae87d3332c5af8aa3191226dc61e43e796360b1a1eac659163a48321e5c6e726cd0de6244848709e90dde53c844114dd0b064018a6c848b091416043358ef60c1c3d9878d0b550bf63c6860b26c907ce19a8b39066a307c2218c44837b06f40f9429b983e29dc0628b3883e7037424041db8c6e18d44b041b795ea2bfc57786df0969037687480dc828305048e3417b94c231fa087c3cb018a076a06ec3e903d20f5408781b702f6043c06e8245210e319a06ec10f210e05ec89680dd07ce05ec0f99169021e0f0c14d8cdb19122a8c67585350262217c816891511da428493c8a64853703741f3817b03e60f0c14d819b0a6a0f9442f891505fa2a7c5d783670b9241fc61c42fd8a6a17d431c932f26b90a6e40c8c8483e7272c583417b821e05ec0dbc14b253d05ee08790871436043c843880f229a0f94407817b01ba200c0a88aa122aa321a0bdc3e7101e05d64018b04821f10f408783e507ce03741e1817b02ea))) (q (q (ReplayFast.packedGroup 6 0x4c84028445f859224da22ac2c9128911361648c6088930b24930443d85921c3a219c2c9241510b61649212884f0b248cc44178592486a205c2c92265102616486fa87ef0b2458c43e98592216a1e8d0cb00a10f061648dbc8447088c02842f385e6014215cc2b900a10aee15d8050845f0b24117435585920d521abc2c906ad0afe16482be86b30b241ac431d863a26821ced28113f50e2666d842319090de6365845e861340a43d1904e85d30ba418482e505ce3a6475485af1c4d0c2646582f10a4d0ba6784830905d23c3c82385af20ad06ae385829c8027004c0d542cb80260b2a1bbc01323210b1600982c486cf004c9b5407f802601fa1a8c01314210d3600986768677004c454432f802623ea194c0131b2901f6009807c863b004c5f3431380262a6a186c01309490bfe009922285f3004c5e540d98026036217bc0130ddd0bd600990b485c3004c43442c38026435a160c01319d10abe009849c854f004c84d41a58026069214fc01321490a760098696804b004c012429b933e16ca0edc31d03b60bb41788e428527403c7fe82f11cd909b600082e100a1090e17682f11c7508de89982fa8463323464785611939088653d89cf14fd0876356803b04da1344369821c84034aac58241db9f1e0bac74e40dd81ba1e4a073c71701cd072638c871718b9060640c830c81cf1c645a74091a4da02442b28569151d02469368a8d0afa32fa044c211041a3ca417b40238c8e07948bf4021802608448a7401b8f963182009c0130d1a1a4434a86870cfe275c50440138026202c009801b00462752009c0e70042006c044895d0026280c00080510d22008c33f8781142e02d49208ea88113492435a80888027492404486b50042006c4ae8a03000201440118a332492004c33f87c72482285c05a81db0c2a08bc3d082891d01008601081811006000402887170cfe49240118089090e1a1c0488589247a080437985331415024692487c701220004028802312ae02d43ee8e8c83030084011896b13fd0086010802301ce200c50a40e78f8e4922010c0230042200c4ff40218cfe006c287868d0d22008c3c08021000201444d8905705863fbc16c8ea88123008c24c8a1480e306740f287988037006c34386950d2219fc3468a090112122435a809100e216048578965030101c60118a15102227d200dc02301121a3434886950d0e19fc504864525c61bcc35a919f003601c4048c1f92495006e34386950d2219fc3468a0901121914971919f0026006c35a8091140a008c24388111416255c4f68975144615b42478075234637b44c6846b0486236a038c01300360244011848713fe27e44f9896712921b6c247896c8047492401180890b12181c18988e50f161f2449486e1021a477407c4023804628641108967120627da011d2490c8e439c9248647216207940448a190f1606040e480e71dce15542d280710c0e4684243823125f20884011894913e6260c50189f500ea031438a8da08047004c0118021003608dc4058933086649940628072846f202c4ae423589a237f2118c60714320224009801b011e02442c286f106f10886429924883d711b403041db8d1a008416182fa8393039c19d8001066201420e3cc7118da123c63741bd8ef2267c1c841b78fa2068c8ae891d083906ae1f688e082f70cac0bd819e834f069c804900f0e5e40420d3c1a70e821cd480941a79276402a0cfc7310e7a1d2483a417b8e6e1d3c83841758e761d1c83a40d3955e381c069892c82e305c470982f11d8505c617682eb1c39037606e82ed05d638d206ece2905e23c72000c00106a2037421b41618c3e4c720acc67b058d05061fb882d16522a1a087c78d13cd04060628c2e800343a400040838d4a0a4a040c32f0302283a000c0dd010200040fc923680e74c549aa4001810201cc04188cf021e2d7c5ae8a45131e26449448aab01ba15f422793330eb614840a091ab034e469c000408380e6043c04088cf00c21f744048b5b1312262c5209289154e113c4d6875b028246ac5ab8b45054e2d2c1fb8b0f0dbe057a000c097054e0002039c17100c2043c164845d00e610b445688b1102d01ce0ac8171020212bc2df8081010605a406e844f0282422c60d91ab03b61884317857d0bce06ac32e935300e623dc47e8001108e166c4bd80e70eb50566041814f02e205640804083820205c404185bf095e4a245808ae1159e17ac0a089b715ed020e0b88082820305c4040810f19b62a8c0508101187a2064062819b02c21c6c0b78cca82e3067c0b48809010205ec03087dd0fbe0374467844f095e4ce40a0908b183646ac23c85bf0e3a069c310862f06564d4c47e81b702e205d4062912f08822184882832904621f4c2ec852103023bd20dbc4af12a629ac53b8a8f0e421d6c220920d08ca2a1a0cfc80902f60374040844f095e4a240a0908b183646ac56e8acb12e611546ca8ab3012e11042cd8b1f1bf505ee040810f014204040f88809153e30e46428b03033611040bd81d9197105ee0878809153e020461c810103e22c0c0508c85225e21844228a29144e113c8789333067a46ac310862b0f9a08d4039897b084e15542ba8ccf198e4d2485a41719856039c5bb857502e214820bac9eb171a14843ad83f702e301cc8d380008283194404080dd089e4ce484591ab034e) (ReplayFast.packedGroup 6 0x16264863912f20e041c381c9000208ac3408107000a0d0c0358d4525be0ac428d8cfa8563326c5d383cf02862bda035c4c90c7225e41c08387039208ac3408107000a0d0c314861d062201ac139827104b20fcc25d86cb056202f605e8cf080d70c440838005039208ac0008979070e18e40358657172101ae18884c90c7225e41c08387039208ac3408107000a0d0c2348d5f0c7a0d240354311899218e44bc8381070e07241158681020e00141a1800109920e842348d5f1a02146c18843a199362e6c13982710742340c6b68ce709e606221d0c5130a36341468384f319b90d0e0008d571a8235646ae87e319fe146c64d8311974e0d0c035410792f20e1c313861d0fd9001634081c9000a015c6a589790702356c6b18469070e35f42ee85df06f6041c1df822b0002168c5b38d7b06222e5413983791aed0c4634081c91a9625e41c08d5b1ac611a41bd81070bba177c1df822b00020e1c2e987b70dca224c1588d1319de0c441388b72800b25e41c0837b020e0e4c34081c9070e00141d08d5a800b35346a18d3f07fe00148f843a192f20dec08381c91ac60e4c6a9846907fe001487641078d020724115800112f20dec1c08d631a96356c6a984690742041c69343a18bb6174c1d091ff09f51a060e4822d045600044bc837b070e0e0431c84c9041a18a431385dd0bbe18741798057083a1fb4340868f077e020c6b18d5b1aa6342469383ff072e310c5be818904be13cc677468f8c52176c30e85d30d961c443b9835b09ee09a608c81b8810709a46af80831a0109a62ee85df077e1a3c34887e30d2a09a467e869319ed1a566a88d250d270ffc1cb8c488d2335c41348d0a8d1f33fc1348d588d0325e41c386270c3a07243f6862906f60bcc20e805704560e0431c84c90d221a3c34046918bb6174c27d85dd0c4e1dcc3fc468f8bba174c3db82610d1a09a46858cfd19fe341c31e83ff0f463222346c5dd0bbe0efc2e987b71ae235646a88d251ada1f8c343c3970f4631aa130c5dd0ba61edc6af8d671aae35846808d230a361e8c1308ba4839319fc2e985db12f20e041c3837b042613ec14585dd0f6e18e40e4868705e20b746af8d671aae358402b851b0f4621545d282611a451a1e4bc8381070e0dec33f82131ac61a04339885500ad084e35982128d0325e41c08d5b06f6354c69383970bba177c1df83870bb6174c27d87b7130a35dc14585ad170d07264bc83870c4e18743f6867f06f60e0431c85dd0bbe340467e8cff1a1219cc02b8855077e33dc1cb81c88cff19dc6808d0905ce33ea33bc6771326350a33bc2e505e2352a339c2db05b23422338cd431a960bc467d4269806a146c134875c8cdb1b5438846578c7a146c327cd710fc6357a31ecd010fc6342a041c09f010518e6312861d0a5d18663db89fa8c2f0a343dc461583f20182308cafd101e2bfa175cffb05d63dc2304d2f518d117ee3d08fec8bf30be4151410182022c9c0648b508be73e2474a82eb207d02460a08db3012117c681482dd1cf1179e71680008ba3191c2e887988bcb194492285d1a30a068415f45c98aaa024484981408b6716ac11745ad9ab6098469345ab808606ca012c5df0bb616a401240658baa176403242d385a62b2213bd04f1be609dc81445a59d3a0b647f445a18ffe1ff42eb89c28487090c58644a19ac634241758d1e835b128425287fb081617740d6456f8ade3a943d08e7e8adf1e7c44845698ade15a22a2c54505e20b647f5457f9bb615ce1788d8087bf19b43ce83de8adf257c3d2824384863a041758f788ad3257c8d487a5161115162a28e570abb0b6c74045458a8a0b6c3d28ea08a8b1e9472f4543a0a6409c3cf902a882710f42268413057d05c60b88a6885a7150c16d82d31f11150e7b582ed1fcd006e329801b0fd501ce03a807282bb07840ae453d833a186229bc46b00c1081e103824084f71a4c13d45218f9e148214dc38105350c3e1a0830e8a3f46ec48f451d84c22dc2286c03b261d06ae10881aa87bf195c28e430f8aea147a147c791051d0b2e165837682af15840ab421384260c3a0f3c1e726a901ce2b7807285a3015c16882cd05b6352a168cd4305a2358a0e1c0eb10fe070c5aa402580ca009216bc3df00ae358c16b8d1c8977349c69487e31a450fce31386250a1a150c6b043dd80a6008207fc0ff004e0fcc1ee427b85c209ea1eec4bb1b2503fe1ee80fe827b052409e80248a673ee47c482551bfd0d8e74e82e71cd50ace14c810906b50016872885906c20d8c002867305650fce1f98537004d14366bb863087e714dc1f941ab8d8a06aa245c53d0a1902c641b891a80b30d0432184c901d605a42828581091602c402980588a4f20245a14521a13e2f7a280cce315d512ee07b80f11b010f7607a84ba81ff386c07f83dc89eb15b464744e38c16164a268c5710aea29fa0bcc1790405130e7d087451f3912ee29b8e1b01da39aa1a9c10d01f100de3528036834f0fb417c87b2833f0d4c216417b834e05ec3a1819e80a34b5402842c985921e9a11bc2c9046d006e164801a85370b2414d41b7859206da000c00100a112d61648886894b0b242bf448b8592122a250c2c91371127616489c084770b2411d449985921a3a162c2c9058912265248050890f0b2451043b7876e0142236c2c924690c3e164830e88cb)) (q (ReplayFast.packedGroup 6 0x4be1c3914681af02f428f40838332497c1f68082817b1c2c48f4083817a020c9a680d717be304c2af40d7817a020c9a687d10f9e035c303862121621f3c3e88627017a020c92f934d00d61fd4239812f0a3e116c35983a8825f073c28f86c70d660d4206bd3391826147a05ed25f269a0a5c045862112fa42c2045c83f2115020e92f934d00d61bac378807d107e1e2c9a686eb0dca01ac186807d06a203e4855832f014e0992035c211041a0bea01bc3ed06b500d60359289006a020c49890e912b62034402894712aa00042578037128501ae0358946810724d403581e9128d01ae40a803580d6255401a890312b500d601a880b128d01ae01a8811128d00d601a894100d643cc4ad406b92a2214c4018954806f158c49e403592a2120c2cf84850c8e07e44298955210e1c842f781ed16de24d4498818b124e1964097894b0aaa22f487f4025804a189c2ee8c0d006d0096314861d0376020c2d1800521d600d4312861d0a5e258403585d3004a0a2c08b809702fa199a012c0430116168c00290eb006a189430e852f12c201ac1068037023200940da835906b60bcc112827904f9009610680af004a0d6417940af84f20d6a045c5a3000a43ac01a85d30c3a020c312852f12c201ac04585950232199a045c0830b4600148758035051a189430e852f12c201ac2c4835a8107168c00290eb006a189430e852f12c201ac2ed85dd0bbe174c2cd859301ae154c04585df0ba6176c2ee80050b4643ac01a86250c3a14bc4b0806b130e166c06b85930aa600142d190eb00d6189430e852f0b26083431385a70bba174c3dc89fb0fca0bd2035c1891a0634242898d04806f18a430e81b8804b18a43128024806b072401a4025815e009201ac0351aa618743148d63006e015c0dd88551a4e02f44c38d5b072e0bcc10585a3000a43ac6b78483070e0c44354875900d60fe486f8897104a21e41ca80830dfe102468940bd8b4e1b0c3608d7b1aee1acc0d540839a4e013c00285dd0ba6090411f8323049e16b46bd829b0df235da035c759072e109c2248d7b1a261b0c191804f040e1bfc5fa40379ac6354c4c38d5b0b4600148758d6f0c4a187429786290c4e0aa424483ff083a000423581c6806b189430e85a3000a43ac29786290c4e01ac42a8057083a12244bc83870fda020c04f80350e02357c6a8864f06c900d613c83870002215402b8987006a146c01b8d5705621f6c6b340838b46001487580bc80d7092c4bc86250c3a168c00290eb0a5e18a4313806b05e6015c20e83870fda020c05ecd031a0233f431e83ff25dd020e313862905e6107402b85dd0bbe261c1df86250c3a168c00290eb0a5e1fb404180bd1abe1a546ac40bd8bba177c1df80350a3600dc5fc8c5c8107189c31482f3083a168c00290eb130e015c30e87ed0106027c32b84bb017a00a43278037042608546ab42138052187431482f300ae001426a803707e63594045c28d182501ae12589790bba177c4c383bf0c4a18742d1800521d614bc314862700d6022c1d08387072e1fb413082f11abe339428d8c5318ba135410983f284c3168c00290eb1a0618f462e848f18b1092e4bc85dd0bbe261c1df86250c3a168c00290eb0a5e189c2e9828b070e1fb4125843307420a6c130831105e21f8c1a1424b930e0a2c23083870b46001487586290c4e00041798057083a020c249848f049600dc67e863d07fe31fa125c5dd0bbe0efc0028d571a9e348c1cb8b8318960f3c0a189e4806f027c86c8835107a439440d824b006e0ffc3f18d5488c30e1c03381310bba177c1df85a3000a43ac6818d5f1aa235c46928d5905e21a343f1839700021b5c1588c590a2e1aaa1d0ccff05e2355a045cd4f05e233f2035cd2305e233da002c3a1000a022c1fb800100d61f5c2d18b170c4a177430e85d308c214b42c58469070e1862234c0050b462c5c31491be84fb176c2ee866c811700142d18b1708d209f4146808b06b208aa244c6731ac60b74680427d84fa00142d18b170912118415244898c4a18744bf446992f20014000806b0b462c5c1c385bb00c21f74188cd0b05e235f213ec06b04f209f400089790cee0e1c31e8d0884fb18a430e81bb0b46001458b827f0bb6174c13e84fd0b1601ac3eb85dd070e0c421ded31716462a0a035c99700d60e8600285a3162e18a4603406b80d607261bd89788117176c2e9858d0115041e62883cd15d101ae2d18005162e189c03583bd000218942ee861d0ba6118429687b70b1627ea035c06b065619dc08382e71a01041e19586771a1101ae00286270bba177c30e806b020e0fdc44d83a1042609e43f68d5b1aa626141df81c91a4d0e860358d4a820f352c2d18b170c4e0ef431485dd0ba60bcc6b18d5308c2015c20e87b7130a0ffc644406b8b46001458b86270c4a177430e85d30fda01ac6ab8d410742000408343a185e233fa035c6270c3a1fb42d18005162e1ae42ed85dd0bbe174c03583f7113619c4109846d04f213f41df858b06860bc403043439a1633f4683868719ed07261cb8c6a80d701ac0e44311913627ea0e4c0010c4e18743f68005039211846a685dd0ba61edc6a487a31959072600086270c3a1fb42d18005162e18942ee85d3020d01ae00086270c3a1fb400285a3162e18942ee85d300d6041e179846109121862035c46b1a85) (ReplayFast.packedGroup 6 0x8444dd4149829246720d6c7d10359052611f82df05ca390a097c31f063a050204dc7e713f624ac04d87cf0f9a069c8a38149048e0d542af409b825e0bac04d835885d704bc3f389fb0f161fe4205800d0abe0bac1fb824705d22f344ce8a5119450bae3f389fb025e07fc3c587f9096a103478c870b05d90a4e030841f0469026e3f389fb03fe24ac175855f01362f7c1e0870d228e1f3400681a7048f08bc1c08c4081371f9c49581ff13f60bac2af80eb0f161fd4385823b13a2102c25a845f002a026c20682b71e320bb4243811d07ee1acc1968233048e0a4c6df8e491f421a6c7cd42ed8fce27ec49581a685d71e2c1aa849d096a1fd4385840d1e32069a097c7e713f603e417d812f06a90b562068b2117e90b4625082ed05e233d2164c6230c52068c20942b1808a4cda14dc42d01f109fe700851b1c11084e4038bde83ff01f44fd41f385ea37720eec07509e1049e322812683a7074c2d282f105b63972097c28d26fd034e069811314b90256186832480fb422c461803726720254097807d03e61de44ce88090ebe24ac3e682f526da15940ee891083e71dec03e41dd8262451a09ac3ef23a101f69418095102a230c404812f18ee00dc495908b0c5e1e2c03e899d0c6a04d43d983250f620f0c649860f0aee2ba40ee8b430336053c7628301087e01e462883e1023907762bb85d90c6a287c0ee81e1017e2f2413588f111ee16dc03a88c1108e172c3a68578826b230c0978095006e24ac03e899d00c22054404908b0f9a18ac99c870725061b5c17f830d05f207cc34c86b1192604740ff857704262d0c0648e0b0d9a2ba442b80790d5604c409a85f70cea166c7c54213901220546498577006e31dc315821301921b3203ed08b0c421e2c3bb807d0b81084e5e488ed205a18dc01b853518a2063c574887313a104be000908b267207fc10681f3025e422c317862104fd0256845862f0c424ce404a800103fe08340f9821304ff47d43d94213825e422a04ad08b012a451a0f9c7cd0e0e0c3417c8c12812b00dc461892b21161f3499c8707012a07fc1c38381034e1ecc1948c12812b00dc461892b03e6050c04a855e83e708b403e8bd8812b422c3178621006e4a0c46181b912561f3431593390e0e09fc36282ff061a0be411683b7023a2d9c8ee89d1058e42ac1ad809b012a03ac0ae81190a9a178c10982b703e608cc2998f6310de393213fd08b118600dc3c59283267207242ea85d90c162f643178621037218ac38382fb23ba47241638203002a04640898a6323ce4d042a6811d063e034a11ac81513e107fe99c9283084e0bea0eac1d51bf6416426a905c83ab07546fc84d720b507562698234838b07140ff89af05e207520e2c30b038906a61728d8a834b0b9c2b9416f8e4218440b789a283230b1c6718fcc82c7155429585c881b3187c3288774817b16642cb84e1019101fe2b884f480a30144113822b017a109c03f80d903a238b206cc20d06a6036205ec22b041a1e2c22b81a908aa0c6420d81dd06fa1c2c2ec801280a30fb40b18a63017a014410881a508a60c640c8837105f1069685d81a482c7058c38582fa82c70bec2af83ed042210242058427002a003422b8319145a058c1b885f8834b01fc53180d680ff08ac1068227084e01fa0b1c90108b2058c0d2407f83c2067403f89390371040e13f83788193194429740879fe23fd426a8dd0810b1e2c07583bd184e32ac2be8a010b7e329c2f5863525522d0c0ce81df15d219740a8887111de23c45cd9099118224541f68103017e032465080851926021c09881bb0c3e19442cd8c9b0a9a12c425b408587da1e2c305889b0de2425425e88f30ebe1dbc17a85b121261dd484b848d0c4a12e40428366820732ac2be86350cba23dc42388ef213217ac07581030af2019c649860b11361bc43af81fd0b6204c424681bb0ca212e213ec80918e50986307826084cb1a14189426187ea0f2a125c151010d09062178bab086108fe1758e6a842b1e6c1b940938c5618845df809284270f6c37a42078f1e181c3dc41fba28e2da20f6c1ed03f63f541788e5683f70b642ae41ed8be23f420e4c7b9070a1ec20e3c5f3038e0bc41768e3e838f17347bd4127937a0b22035c05b00d60e0416a406b8abe016c000847108ee16841f282fb00ca175c3ca866b215616241ab405b83f6049c961847500b619ec03585e6836b150c0da82db0bf60faa035c49b17ea000202dc06b00b64b0a0dac08320761e7c81c40838f4a1e8483b405b80b6020a093c1f908f5020e17d806589360004213849c80b7016c3ff87f908ea18bc3cc405b800211b43b481ed0c8e07e433487990b6616ac56182a704f2019201bc8530c0e016c0cc808300d6049c3bc81b505c200dc303805b03320f2c1ad41b58f161a0c1a8835b2156062c17d41278c8e42c4773860700b60664041806b0f1646840da87ff17be007c3e78907024e0b820dac08300d61c9439382e083170a2430b418987da44a20bec2990ded016e323805b0abd05d620c874d02e9016e30380830f160d1404186b700d601f43d5817d0c0e198c0cc877b0ede062414e84450d8a1b2436382fd0c5643ac07c805b0aa614bc2ca41898d060d440d580f882fb020c03585a70fe605f435783a7035602f4168822b000a304a0bec0830f16181c3dc83830abd)))) (q (q (q (ReplayFast.packedGroup 6 0x481d8ea920c20b647f788551f8a0e64122405d800e0dbc1b4837506fa013c1bd84750365013e000847905aa03a4167403f895e001a01ac1b308ea07ea003c001000e0f9402e8007000211dc4d480dc800f000401f800703ea037401a8e2c809349e405a8104800f018487480070002012423d81e3094a01f472d8819084627144078760809300fc23a81b302c243a400084510bce037411f8449084e0afc2f28065096a10b41c38015009217841468553009e058c5f08f4114ea3ad201fd28921d2001c00084370902078c01f800100bb03e4216855e8093089c11484cb162e052c157403f81f20afc00a8449084e0fa401f80490ee9013e06c8256809315542af8229044e03e41f480890ca214bc157848d02620e1c0a589a5095a05bc27484eb113622dc152878d049900fe01288e9012100960128031806227f4744403185e20d8a012c0610037402c1728e9c800f0004018801b000200c40038025096a0002018c5e7000203e48748007004a11d403e402599b60e2438b8002800f43a4012826d00021e6c0038803164a06040f48b5d08821fdc169400784da00045fa801b0d16001c22f84a508e204aa012c79b000201241f28227045200c42268427057e1124055803f009e009401a828d00c2001c209856f099603641788163010640d2027c0010062113415f80ab007e1124213879b02ea2c9408181c4807f1af432991da806301241f2803f16d607c423c8001089e43a4018403f80920f943cd8001051a018401f854506fa013c39f901721d20602027d03905b63f4a01fc049051642440008061051a09e41f287a5036a0df48748001040238b41e68475077200fa024c001172e0fdc216804906ae23240c181f51b7608bc24c86b7010600044d481ec80630184100803f079a00c416d82cd1fed012614d8000807f31a42118c44800f0fa42268bf50592001a01ccc69160a0f3466d4035833e0002018cfc705ce3f52015c50925ad00a61dd91be8043155c28184b30b3a18ec24783de80131f4450e400780be4ad2001c0610c8e0024873800700c2000c17f806b1505001e003806100060bfc03586ec8013202c03080070c8e000c17f881121ce2a8a003c03700c1000e03080031ffe001c77680ef1d19001e00381e51e89001e004800720aa0bfc87b4009800600a47ff4003848e00d477680091be60acc001904e8013001c82a80351dda002474682ff01f6412c1ad8177001708ac17d4003806a3bb400390550006042c071828b05f5000e01a8eed00a6002c7da802b000e41540048e8d20963d1400f903f00723e0c17d80331232477443383f90ece2164188829520520e6428e80310006411c1b08041203a0dbc010403985fe0a2c01f808f030e3334030403580123a340058fb505fe03c402780ed20963d146f9803505160d6a01ac00720aa3a3417f8d631f060bec019802b06b60a6414a904f2052085c43387670a3a423481f8397203a27bc0568319069d00c62ba821c80570bfc127835a8017001c82a82ff0ee637cc123800b015e00ac77680ed1d1900ae3678b6105f5002e00390550ee6002c6f94029a09603f4746400ba09603ec7464007800e1cec7ff40079e8a02c4003831d05e5002617f8358800f001c0588fe100120a24145828d04f240a46f9904f1f6a1afc0268317047a21ec43e882f11c6002c01490470d3e1354371802b06123c3c1c390568053001c05880470d720bac0158f0f070e1a7482b400b81623f84004828b1be609e47da8317000e08f443a8039051a0a247a287030a1e3a3404f82b50016007c5e18eec80173f8418b8007047a21e44509029016240fc1fe839906fa0dec82b8f0f061205ac1e940099e8a18541884007800e0024127826e8013001c058800900160bcc7f0400b8162001c0148eed001237cc7468755110a20ec48d4009849e0bfc1ae8615135216cc3598276800f3ffc12780071be60024814827304b2413c8fe8fb4801302c40038df3007e00a47768fff1d1a03bc12782ff00160e041ba8f0f203a048c105803101de00d404e910b107221340048137009205a4047400b8706093c17f838107ee0ba42e18720800f3ffc07c824f01621c74138827504b640a48278fb50d661b2c1438c830702001c11782c500162eac9044007a07e093c003802901621c74000837503f6451c8e482408053093c08d8df300520b7c7ff40298162046c6f9824f05fe00a43378fb504be40a44d4835a8053046c6f980b11d1a00a417f904f04ee098c7da885500ba0dd47f0903f203a10541fe82090e06027c1c0831b14ce0ad44df8f0f00d2142c441411b849e02c417f803f256e467c03040b19f0602c408d824f04ce37cc2af826f86260c42133c26f04ce0954181411b8abe3d1408d831d85fe18541ac43198cbe018208dce8d01623e0c17f8319209e19bc1cf8fb523a640a4058811b1f050c6638e8bec86230bfc1ad43039ffe413c3378fb4842f085c7c1411b8606046a123c06103f23d12058ceed1d1a157c18883191be6091c17f835906b64dd41278fb523c602c443a43198abe0c4417f829906b60c4e17f8a3700c10c46399904e861713242dc418d89a614540c68c7c8603084438586c511fe06ac132847c85ff3d14176c1f700c10bae26484d50956411a16fc25b04ea3ed4449904e848f01ac030423f841a) (ReplayFast.packedGroup 6 0x1cfc38a8cab18ee2ba46498bc911da23c481688c1241a137c5a1807503c209aa055c00113f6180430586cd1eae027c39f8f54813f000459b880910ad00fe00089fb234e00fc0444097902a32ea048c8151609023e00081ff01360edc116840d071e0e2c0d88006807f00044fd860b0b26274449587250e4e0b848d386010c1e17640ff87f50aaa0f6422d83db06da2e2c2b382f5034e304c08e809b0716035c1db88810232045c1298633007e14dc562403f8002018401f8cab166e1f743ef906a807f000401f880918ee21cc5a14089800227ec0ff87f317be02242ea84e30f9e188448381110a7e03e2044c00113f62f7c317862104d2022a036c00113f607fc49585970b3601b40448bde80db00044fd878b12561c94393806d05c213b2044c001097a188431780950652241c1f7828480bb00044fd81ff125601a402e85970b3601b45ef830d065220fc0ba406d800227ec3c581ff12561c9439382e10f621ed43758007053a080c0e785a70a81017600080690aaa27ec3c586cd125616fc44a863b00da02240478039195631dc57480f90abe1c2c4e88ce317ea21cc1168b43103e23fc948805c811f2f7c045d1470abe0e040c94089800227ec08c80890f122f7a044c001023206cc098806d0d9a27ec2df88950c7601a408e855503fe24ac01c8cab18ee2ba44e888731686116402e83d9056e161c0a683c902e6324a036c00113f616fc44a80eb00d204742aa878b0d9a07fc050845713a2283404182b7240e08cc561811900da06cc6558b43026215ac7958e2b1d5a032c58a89a48107000405082b713f61e2c50689d10b7e1b34041808908ca0474903855f066e08cc58b8e491f42146c7cd40898002028415b89fb0f1628344e8892b01362b4c19887790ede0bd42c98189023a481c31f4083800227ec3c58a0d13a224ac04083ed08ca233488e87b915a60cc43b786f120160bd411840818002028415b89fb0f1628344e8811d240e0cdc11984c280f3000403087df10122cfc0358ae50fba1f844fd892b00da41cc3bd87790ede225417a8c9d25b603444688efd2132043444781fc80db000403087df10122cfc03587dd13f624ac561811900023d7c75c87790ede034417a8c9c80d700041358203018a0cf47ab8f3315863ae201cc00113f6202403087df0fba07fc3fa871d0f1624ac63985bf084622540358c23007209ac19e806d0e4a1c9c17087b5202a0fb4045406d80022024611826b067a27ec03087df0f161b342cb8c9d2016212c1ad8c8f07da05f41a5403988b2017423287250e4e481c170803880d700044fd81ff0b7e22542ce8061101231cc0348ae50fbe1f743f087d90f1610bc366892b167e066c0a7806b0f6241cc754899520d614441ea406b800210bc3bc876f05ea269a034c00113f61e2c366892b00c2183c03c806b0fbe20240ef81ef02860fbc13584d1037a44743b782f5020201a2035c00100d601e4036889513f61b3465585710102077c5a14081800231dc0cd800119561c7431d89fb0c1e07fc217892b17923b1443b88ed02aa2af415b888b07c6063c650810f0e4a0b8203ec00103fe10bc655936d23b22d0a03cc00113f601ac0ff814300022f7c310815b24b6116a036c001028e27ea035c1a3028a000436681ef09a209ac05082b713a207fc22b889500d632ac9548b4280d700044e886cd03de09ac26889fb0f1628340ff8457125601843ef8809167e0314034c60f0f16050c1f781bd223a1dbc17a80810b2e3bf202ec78b10d617dc0ae88c517e204f40e480d5035624e2027c0010bea2d0c0a7935a807f2024000881515d1001e00089fb000e1ebc02787091f9e00fa02dc40d05f5013e00086cd13f6001c3d787091f9e016c489800113f60f6c15b83ed023a013c0ff405b80021b344fd83db056e0fb408e81ff0d62013e4e8828704663c94795851b1c5500fe9228dbb00c61ac45e8403980022d947e24035a1560bea003c00113f61e2c1e183250b821ec430783ed07b60adc000811d13f61d940038895006a202431a8c93121a2ba201ac00100c2323c65586df0fba3d72003c1eb101620545828cbb02a201e436f81571e6236d46688097022e04240b0854c800300040fa805d000207d4035890f000d0006000803908ee00d42af403980d6001c48780018002016c003844b25710006027803500b6001c2af8a7d034643a4108803f0002090c0e3806105a22f84457908f01421f443c887950e16201c11d824506ae2f7401c844307320bdc07385691ca202d45a640658cf64c1201cc1410b36076a01ac04f00d2001c95c800100d2001c027803500ca06b400381b1007207ec239838c806b01a4003837d070e0e0c01a8069252a001a034c1f900cb000471680650ba20002032c007270249ca02ec47b009f01ac225800680933bdc3998ef280730df43f3800706de0da41ba805d00c2013c01f837d06f60d7c1fc800108ba068c9968a7d0376471c0d981f50852133c32888a7114a2c5c4468039009201947408e831cf61a8c2d7876b101e335a032c2f100ca40cc4b0406585e202d4819872080933c341788e228073012401c405d800211e416a80f8809307d4000832b138a4c644078ccb146228bc5518b0715761954024806d02d623bc06081970249013e03087dd0fbe0174003836f06d20dd41be804f007e)) (q (ReplayFast.packedGroup 6 0xbec5ef82fd2155017632881b3237e451c314862d00c62f7c1a7811901f1016e00080510ef21dbc005865112061e2c0ff892b00b64dc48df9147050218a4316819d00c62f7c30783ef069e0bd408787b905f602f424b853b08b61bc4124405b80021e2c1c385b90abe182c0c4835a80a300040058651120624ac2958029019236ec1c383850a0e157c170811905fa4d2a00ec0010016171c40a85268017002c32990e70015004e000835480170004009855500161b344fd892b003a00e402880ad0ae2445a028c00113f6002c00e80390ef21b3400985370b7e3f3c4898c091e7a144c79b4039800227ec3c580070f69007600086cd002615c4000801d0d9a004c2ba826b03c2002c4fd878b03fe24ac2ad856d1016334465d805b0f0e1ec43da80950dd60f6c5ef82f508b61c94132401d80021b3400989fb00161e2c0ff806100fe156c2b8874503123274655805b0fba1ec43da82871f8a0f6c5b24013800227ec005801303d614dc01c83ef03de01b400e835b1fe500e600080130a6e07ac00586cd13f607fc030803908ae116411a82b713a210842df809114a2054431d80510ebe016c27f81310bee165c00e811d22da0d6c3b140518002002c4fd878b0f621ed4003806f03c201b201cc0390002004c3668815101602445ae814f046a1c1443088d500a2016c66892db13a1016e00089fb0ef21dbc005892b015a0bd4044806c80a300044fd800b0f1607fc3da803f87b602ba01cc0010d9a002c4fd8013102a202c5ae878b12562744506803f10c2235496d8cd10e4a1c9c17080390f621ed4036806e807f000405082b713a2004c40a880b16ba0ccc6c48cd104d600e600089fb0f1628343938725001624ac13d82e105ea1ec43da809b045a01bc00380258232157a009c0010072004c63b8cab00d227ec0ff842f125616fc4ce804f08b20adc042826b004a02245ef803f012e0ca438f808e804b00044fd803903fe10bc034801318ee32ac2df899d009e116415b808504d62744574800b00a20474903805d04660f247d3806f0049013e0008ae919562d0c0cd88d68027000401c8cab00d22ba400589fb0f1607fc217892b08ae2744506804f19421c9439382e100261ec43da805d00dd00e6035800100b6002c4fd83ed0072017404b405b800220244fd800b0f1624ac88e87b90d5e01ac183803917be0d4419486e70e3e2cdc02e805a80d7000403087df00d227ec3c58a0d03fe115c00589d110122cfc03586cd00f2020a037c00113f61eac003809b03fe007404b8a5f023a1b3403080ab00d202c4050845713a2020415b82030466007c089807901d63b3c7278dc515d2027403780b6816300044fd83db0002001c4fd800b03fe0adc05781e10072021413540ab800227ec3d5800703fe297c08e81eb102a202c05583db015e0784304835b098502be000845a81570004405881513f61eac00381ff0fea111452f811d1256028422b89d101022d74304801f1f823b3c72780d10a3633447de925d0e4a1ac414e409f80021bac17d855f06020d6a04bc00113f6002c4958bdf0c4218bc01f830d0f5604cc8c4808f80021b3402d809f102a202c3a88a5080b741943969066807f00fc39f872d20dd00fe838873320d9007600089fb00161e2c495801d17be1f3c3e682f91091007600089fb119a0072012cfc10e7e3efa00ec02505f600040ff89fb00161e2c366892b0e16157c0be81db14c609ac00e806907ea098454e8537223a40dc83c8e7d053a3ce43b6851b01da007c8568ef8803b0004366801d0366094c32685c5075d007600081ff0e16157c4fd800b03b6298c495820308ae11646718523003a0cfc14e828f03620fb49334025800227ec005878b03160094115400b800227ec3c586cd125601843058601007e1f4405089d1141a0adc02d88c50b260c7c5f884a70016023c04b87b306fa068c20e81f3015608ac73b80af072e40bc81b851b082102be72782f11f8102ae00089fb0f1600fc506805b118a2fc43e88601011e002c36689d101420adc3058593063e129c04b87b306fa068c20e83c70101025e00089fb03fe0fb452f811d0466393c7e0851b1f79023e000803f13f61e2c506805b118a2fc4005860b063e164c0ff84570baa174c04b83ed0f5a001c0bc8a5f011e047204bc001007e27ec3c58a0d00b623145f8800b0c160c7c2c981ff08ae02843078097040602ac08e9207011d02ae0ed8464812f00044fd860b00b60c7c2c980ab0a6e3ce2005c00113f61e2c506860b0f5223fc0d5809b0015023e069825080cb007c2a6405b800227ec01f892b0f162834392872705c2016c13d829d0c02182c04d808f045a461c44f86ba80b700044fd878b141a1c9c392827b12560a7417081ff0f5e1acc02d838a807f00044fd860b0bb217540ff892b007e025c0a0831f244e0f6422d83db015a026c3d9846507a20334032812f058e304c17d40ad8ef21dbc17a8bdf0c560b2a04bc0b1000227ec3058601015e00fc36680610fbe025c0568537205e1ebc39f9062815b00044fd860b0c0202bc01f86cd00c21f7c04b8f4f0c1e17a40568894816300044fd860b0c0202bc01f86cd00c2419404b87dd20e61eb481b846b013d025e00089fb0c02182c42b8a51091e025a057cb17215a129c44f871f09520e3c33e8b8b250d02b600081ff085e) (ReplayFast.packedGroup 6 0x3ac05e415581d60d5a000c58f000105462c48000829b07dc000406180c20002010c5ed0041051e5e2806882870284280408ba1d2022a04cc9b30131039e1a480e682831324253413d899212b209cc4c9095104de26486fc806313f4018413589ee00c2099c4e9006104be27580308257127c0184127894600c2092c4e10061048e3748030823f1394018411d89ce00c208dc5ff006104662608030822f12fc01841138c8e001a04cc653013216ec8df85b90fcd042e0188591000104262c5803081ff03fc08f800081e70e941d140dba33e001a05cc0b9002502d607680b48197107c00940b98afe06940d440b59d2e361c74d84f9016901ee2c2803080c307840ce8799000d012e30680308087068c20e402f83aa01a2012c0eb0195004e01281090086207407980030216018408181db005e134c45c88310172004c06d81710096045c03d40138cde004c0658e4b049e03ac026807a8173000c01788b91062134c17780fb022605c433780131ec2093c05c41138d4a045c0c6406180c2010c08982fa822f093c009410b9d0e0bbc7be404380c2042c02181090206044e07980cb02321742085c0f3051a0d5c084806103320a3437e89d30b22181409c404381e6010c14683570d66042c08c85b2821703cc021828d06ae042401280030226074c269810b0061010e08480f30206010c06541139d0e0b747ed4043823238b2012cc0b01e6360c00182ef1b7204240128ded00c21904089828d0d660d5c11784ef001a010c4b081271b4a16bc6fb81992275044e001873f1be1042607980cb0212011417681b28213044c08581090951044e17688aa822315ec6f781110af63ba2088c0f501da3a22087c4fb006104361a0857b1ff5042e85c806081e7018407980f903ee1742084c6a700c103ce00080f301f2105c0018341179d041e9718030820b374c5e38ffc820713e419080308117023c211808a81bb048428640b589aa00c2000c0b522a6000205ac10301ba02d2081c903000300fc05a8811007e0002080c4bd006103be2248191057642ea074c605006102d607480b51016454c55140e9953e205405a40e58d4e01c451a80e4800300041f840e780022772071c0010a510376000821480b3000402c40d98002273206ac0010861034e0009306819b00041ad40cb80020d6205ec001040502de0008c50816b000454040b18002327a056c00115c502ae0008ca4814b0004650409f8002329a04dc0011959025e0008c9a812b00045cc409380022e6a048c00115cd023e0008ae8811b000463a408b80022b6a044c001184d02160008ac681070004612408180022d0203fc001167901f60008b4280f30004552406f8002313a036c00118ed01ae00083c5195900162d1800521d501a627c803080cb023401840638b7600c202ec50500b72ee401840579bde37ec1fd890a80a300044e3404f887644f2018c031101643a40188007006e204465e403f806e001a01cc5db0c4a34646b480651a8d00c60038001006e324440190e9192500ae0008106804b37b428d8d82803b00045c98b0b014a2ac200dc0310036000a005cc3b233e2b3a003c00114260004003800b0ef2026a005c001004a001c481878b1256002c030809b0ede00e4149801d084600aa01cc65103461f44506844503560d3414f837d05ad00ae000827c803b000448185bf112a0094003809b0f521eac0ff842f1256002c655801d00722f7c1a883290dce324c2bb803f0a7a07bc015403f80022f7c1ae808a80730004481801d18ee32ac2df8895000e026c3b7800b0ca200940ff842f12561b1417a81ab053a274465082ab0aca015c290819d005601f40f7826a803b00044818cab073a0072012c001000e026c0058007000219443c581351056009432581bb228e0a0431683bb17be075c8758236804b1e2c41581c903960dfc1c2860b087a25dc29740078002240c0ff800b00a2001c0128001237e06749b88b8b08b50096000800700a2240c3c581ff0016451c5ef80390f6a182c0124039a37e06749b8803e804b0e441158c12800f01444818025000e1ecc01c860b0c020ac46dd800a805700040274025800204c402889031256002c03483c302fe018c01580250c9222548b1805b00ba32ac5748c930e962f244d288f109aa05b2012c001120624ac028806900c600940354063864a02543788bdf0702027a015c063004b000448180690016194402881ff12561d94364806d00561acc9a580250a5500ae3b286c90bb619443c5838105820d44608802b065e247a036c6b1070230442af406380d205fc098805100c601ae2df8001008a240c0d7800b00a21e2c0ff90eb056212b43d886790ba6157c00f82132682241c1cd40639206002c3248a5122c6018a034c13100a2240c3c587b5060a1ecc64085e90c161b5c158805d00c7202c005865100c614f49a540638002024429b800b0406245c40a8cbb16ba33442b0814f222a12cc48a8f5901a2274202ec00103fe10bc005889500b632ac5748c930aee24445e488f111822454203807504d614f400e804f809e31da02dc001001601843f087dd0b6a236446f8abd0fde016c1018917046224446478b3f193a24bc4e8405b800207fc005853d08b209ac11082b71222323c1258ae480a3000448181ff0016014402d858300ba0e1c1c280930b72))) (q (q (ReplayFast.packedGroup 6 0x14ac00282fb0ca244fc1488063000d032608c810e810f0fe4043401387f2004a036c0d500d902ee1fc813e815f03c4036409d87f203f2021c04300d902561fc80ee81170fe4045409387f2104a03bd08f00d901562e7806c80a73d9c036403387f21ef2014c3f90a450076457806c80331f440364015834601b2008c3f9015d003e066855e801b03dc00080ad000e04248cf801d001e0044006850701910046056800702121604038919f003a055c4da80f7044a2fc42af829901ad003e00c801101d50036056800702121604038919f003a00340ab89b50ca200cc1958295001e1984303918500da03cc092811d1d6211ac757400f803a001c08480ad233e055c019829505320a2c4da86510052003c01e890526e2005492a4029803a02b40038109233e03dc00080c90c4a00a2019c01d015a001c084919f02ae03dc0b8402985860152006c05301d60034070401d800e01c42c080ad23ca26d4014801d000e042407b8001015a143c01b803300ee202c4088bb280ef024c4018094806701dc1a380cd1b2636dc6ea8d810066143404e80ba8053093c00e8007233e01c42c081090ca203dc0008555015a00a406483bb214e0bec2af862505520cac1f383f901e6032c4538447020a364475e8ebf1d8601d43ef84cd0e5a04745678afb08c60c9a082c7c504323682065c0cb000610ac405842481971cfc39681831dde0a447754087a33e01b401b80d9024a04744088cd30a622c1a014d1e50159007607b801d000200a200ec01d01ee08ac06680ac803b001c0658661021203dc00080c90a0e0074043822b026d021e3598381041a0cec1c387b4803b03dc00080f90262001c8cf80710b02042405681751bba0e0415284c7003a0d24082846b010d032e07b80011b75004e00990e900da032c211807d0116077405241259016200c071808103ba02c208ec0a500fa137404740f7815a00942af80f90cfe03dc15f844d0ca2432207bc67f0ca2068c0dd837b036d02b60bb80ac81332fc446281ab013214aa072c0f70a5502b6328852d02fa058204cc00505f501a6093806880c71944031814d02c205ba031c00100e2018c05f9347013203ca031c0630af601c48cf865b000202b424a83ad013204f48f28041008a3ba46ce8963023902b635880e501590476005806c80ab0154075411b92c601b2085c5fd0c0602f203dc6b102f5005610392668003001c000811d144a042c03d8133002a454c06bcbf723ca035c07988e71e0903ce0e18803006e29d206bd1e50e5a1cfc3ef81c31e0500560008133000e042403d8647002a04740858125025e00143448bf1118a046c16087d10fe223ac36780d7019a0a8c0a180f30259050e000800700f600140848647002a046c5f8862f02861eec0dd4143871e05e42e2411b85f603c43de40158fe62fc400a40d58346173a024c64d028a02f40dc40158b4617144bc4001800e191c00080150616461c00080150616191c0dd81a1000a0bec011813e8003191c002814d00020bec202918503660b1c022867b0fa9005600291b105f6191c00a8405230a3f3c163867b0279005600291b105f603dc323801503460ae43e89353027a04e433c85250b021ca444440158fce198417d80710c8e046c2c080e5019a04fc00a800d027a19e43588bf10382383c3f990c900920f5c3cb92ad07160ec4475404997ee02bc06a80490fba070a09fc21119c6050c16380af0cf60dda08dc139028200340ac40f7800a157a078c8010346103c2e74017802e04fc15740d380f6001a023c1cd03a203da002c007233e06240788b170d72011c3ea811b000a132c0c5818d239601ec0a580230e120df4309822b031e4cb48a391e501a605943cb821e81a7034c8b0820e831f0834157418d83161ae402384cb01e22c5c3ea811b0cc5062e0788b170312062c0ce8178831703c458b80bd115506260788b170d72011c3ea800702161252078c0470d72001c32180f1031a06240c5418d800e190c0b380070d72011c115813d031a0cd409b418d8d72011c00380f10c86063435c8047027a063c3bd877d01b608ac0ab80cd0322064c03b8075156a200c55b419381ce37620c8c6df0db62ecc4058094831f1ae4023813d2362001a0c6c0010cc5062e09e816683130e0c1c08a4682ff03c43314113822606ea091d1e50299045e14680cc81fb148c0bf40f7952a001a078c0e90bfa04f2056ceff1df61cac77e40a1822e048c0874085814201b2035c08500d602b439c80f081eb0a6406640f181e203dc73880cd05323a8c3a08ea6815b021403587391c3e03f477080cd05323c0c3a08f04810b155407d80f5076a1cbc70e406b80d61cbc04280f11b1502163978da080d736340788da280170ed403a806b08422bec391800a80d702b43918084805700ac0354187a57201b20c1c7df08550606493800682ff47742a5417d829a001a0b9c647029a05ca046c61f25b901b60038037011a001c0369153191101b6405806c811b2044036c08d000e200c8a9806c82f319340a581ba82e703a40b941778002001a080c1010aa105ce085866482e308ac2af416f800214b209ac03124de04d20b6c0e9144905ae0f2800682d304042a6416781d2042433141638f7e1362075c0eb26f505760758b8082b703ac0b340e181d603820abc0eb127d033607580cc817b) (ReplayFast.packedGroup 6 0x7c05f8349003a10d40cd905925d2146c82f401d801a00042ba8181003e006401590431efe40f421c801d020637bc3378fb104aa013411c821a803b000400685750302007c0df801d08cd00ae011800d000215d40c0801f0856229c22380250a1a118c82c4025801a15d47c58e43001a15d428d8f8e803b2a640c2811b017900660068001004615d40c0843b00320074015802d005e0334012801f049e3e1c82c903d0242086a017c00d0002008c2ba83491ff640147b8814901b900b6000843b030200b400f811700d600ba016c00d000215d41a48e6b001a00042ba8349001500ae000800d018a10ec2ba81810692066c89791cd10c221149898067001600340008575019a007c017829708cd0076000800d00320d242ba843b007203140c086591dd23b7477c8d111de20334012824f007a3b0410d886710da1d9c427802b033644bc00e91cd10ba06bc0d885190a2200b4419802908063b52015c001001a15d41a48edd004a00aa01ec00d00020d242ba8edd022e01ac0a3400f801a008c00285750abe0bec007801f014e093c7c3903d1d26417c06f80b304ba1314436809d0801006600680c5091a0c3c0028181003200f42ac801f05f602742f08094807b003400080c50aea00648978861108a4c4c246830f000a0d2421d803903023b747788ec1019a093c3e2886710da1d9c427801d035e06c4016802905f500b615e854e803b000400681bf087603142ba8ef100220e4c8978861108a4c4c882885f1182066c8e680b30692023475581690a9e153400e871d096204ec19c8f2d1241006600680c5091a0c3c0028019005700340008023069215d476e80cd1d823ba4015842b01ea0a0c4538efb11ba3b3a00cc00d000215d40c0843b069200e400c802d25ce001a016c61f0c9a016c03b8057003e01ea00cc019002a001c323803c8057000400680230aea0d247748edd1d82367421580cd005a229c12787568047202c0004021a5fe003200ec0730019000601f80008017003480f900a8003001c8a9801d0002002c0038647020e1b6c0108085233e200c07180b7004602240a6844300ea210a010d0e90041008e006801d00160004003880301c64c6401589270146054404f848f1165008606d801d0016000400386471006038c08380210111007600e800b0002001c042919f0c8e041c04180910043021c009401d801a00040038647020e15b48cf8091001601bc0098075019e020a009c14d0025002e0038647001617f451280811006439c03e400b8002002c03880808017191c08388030016008403a801d00fe11fc04f4021a33e01e423f808e803b003436d856d24d2057c098875f004622fc03e400b80c205340a88aad00f90006034800d0016008400390e900ba0104323919f1006038c333814f029a000404f859d0c76010c0ca819b003a011a021c00d0a06156c29c88f90e3a4baa000c00d0c8e198c333814d018e00042de400b8082001c02590e9233e020404d80b10122002c0368043029602aa005c00d0c8e058c005801d8bba0072020c04b000e467c02085fd01d2008404080b1012202ac26e80428043012c8748065001a001c874805d01d217f48cf880301c6027c0a784910e5a008202ec8030149010602e8041000e012c32381230ccd017600390e90c8e467c2ee862701c6199c331814d0aaa01a402e80a5100602c2034c04b21d20204032c80300f901760068503029e4a92021c00d00da05cc098836a8083001c8748043009600343238667029a198c02e801101e6036419e8065012602ec02090c90002035c3e69147023e15241d983ab0716045c76f8edb1c2e1c5438984da80cb191c333814d0cc6017407c82fb004a0334106800500d6045c11180a10192035c15381148087001c323801900d2010c08d837b05f5012e00381e500c2191c334805d02d900c6025806500620004087406388de0032028c0630301004e0a88180801b004c02890e90019004e003881121d2014401b801280a3202c0284087833611040ec4051800e00dc0284059808a0162036c14d036501ae14580cc80831fd41a790c90081002e005806c80d3002c05740638016056a02ec00b02b90166005813880af002c0a04055801604d2029c00b24dd01460058050808f002c02a40418016122a01ec00b1cc900d600580a88037002c3dd40138016332a006c0970017002c07b800d000e018c295400b800e00343218a3517e2002c0bf801a8017004c005800d00d228d407b801b000a011401a80f7002602b400d800500161b3c01e832b0542039a01ec0ad146a26d403880870235006e006852a802700340098041007a0c52009c00d0a5628d45f88643001a05fa005c00d015a002c06580130172006a009c29702a9002e00380530ca2059c0068ee7026e0a6433185d5015a15ec4b2919f0cd2196c1958047136a015c00f90af0026049408e81110132002c83c4057815a15ec4da800d00ae119c03a80e280a7194402389b5001a02b40038167233e2594029810d0846107c04580590239014e00680e4808f0384023800d0ca244fc04c4047815a03542bd800d00ba01ac8f2804700a5038606a80b981c202b42bd800d0a5604ac0948025015a0d04006855f017203fc07d84171cde1cbc73840e1815a0bec07c828d02a90356065800d0036009405640cb801a)) (q (ReplayFast.packedGroup 4 0xe000800d069215d4001846f000a002400680030aea0604237800505e6003c008800a801f007c0068575022e01ac01e80b5004d002e006802b20b100260058e6a80070bec0c08015036206bc00181bf001e002431581690a9a01642ea8024801f157c0668181002a06c4001801b035e018c1088019037e1fb400e800f002e151c010810b004b198c02440218002008c02281bf00b2014c01880bd102200dc61e4017808a2684080801700b1003e00080230302157c0318003037e007c007803517564c2a00ec0450c62017c85e85db0b5201642a683dd00a90056000818100c6000c0df8979228e02340898623002a00cc21a800f0a9d000e2af8063003a000a008c001085e10d40c34003801a15d4008802100050046006857505c6018c00c80111f163be40618e97016603b4156827f019a219c07a8283049e1d9c83191df1f7900460318011004610ac45384470a1a0092008c001001a15d41a484350336004477e851b25d10046000800d0336120c2ba82e300c619640088d731f1e081401d850d10ce03040a9870510ca00b428c851101da0bec30d827f00521f043e180f502d222ec36c906c805b00342ba8e9c802300340008435005a15d40df851b019a00441eb846b1cf900b600685750057417c28d8e92803b000400685750302) (ReplayFast.packedGroup 3 0x10e9000e007c000816b000201c4030805100050006003919f000600040098009000a002c01b8011001e034400640018006005400d8075000225ec0044001908240b400080088007001c0b980e9000600145128019003a002400f800110c2235400b80370021007e01b80d8803b001c00dd19f000a00dc0074009800a00dc0044001809e000200cc023038500360f3800c802f278c00640158ada0032008c02319a5003e0118b06801710ec000400980462d7a001c0d3000e454c00389650046000c0038005006e2d7a001c00302fa0602002c8110001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29036 : (runProg 6 (evenMask 217) (s29036,get4 s29036 0) p29036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h118 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29036 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R Z3263 u111 111) 127),(R Z7657 u94 94),(R u1 Z8 1)⟩,⟨Z823,Z4582,Z823,Z823⟩,⟨Z1474,Z5492,Z1474,Z1474⟩,⟨(R u107 Z2271 107),Z6863,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z175,Z3519,Z175,Z175⟩,⟨Z1020,Z4865,Z1020,Z1020⟩,⟨(R (R Z1677 u94 94) u128 128),Z5736,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R (R Z6997 u70 70) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3793,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1150,Z5045,Z1150,Z1150⟩,⟨Z1890,(R (R Z6066 u70 70) u94 94),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R Z7163 u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z604,Z4214,Z604,Z604⟩,⟨(R u90 Z1347 90),Z5354,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2077,(R Z6719 u70 70),Z2077,Z2077⟩,⟨Z2993,(R Z7456 u94 94),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,(R Z7719 u118 118),(R u65 Z30 65)⟩,⟨(R u90 Z920 90),Z4676,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1523,(R Z5540 u87 87),Z1523,Z1523⟩,⟨(R u109 Z2316 109),(R Z6905 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3585,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1038,Z4896,Z1038,Z1038⟩,⟨Z1769,Z5772,Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R (R Z7027 u70 70) u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1166,(R Z5223 u87 87),Z1166,Z1166⟩,⟨Z1967,Z6350,Z1967,Z1967⟩,⟨(R u56 Z2793 56),(R (R Z7311 u16 16) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4316 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1388,Z5388,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6744 u118 118),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3065 64),(R Z7508 u118 118),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3392,(R Z7773 u94 94),(R u65 Z65 65)⟩,⟨Z962,Z4779,Z962,Z962⟩,⟨Z1586,Z5654,Z1586,Z1586⟩,⟨(R u109 Z2356 109),(R Z6939 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z302,Z3654,Z302,Z302⟩,⟨(R Z1090 u87 87),Z4961,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1819 107),Z5823,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z7076,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z496 78),Z4003,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u56 Z1217 56),Z5274,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2028,Z6454,Z2028,Z2028⟩,⟨(R u56 Z2852 56),(R Z7360 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4380 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1411,(R Z5425 u87 87),Z1411,Z1411⟩,⟨Z2205,Z6796,Z2205,Z2205⟩,⟨(R u45 Z3124 45),(R Z7553 u118 118),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,(R Z7813 u118 118),(R u65 Z128 65)⟩,⟨Z998,Z4808,Z998,Z998⟩,⟨Z1627,Z5691,Z1627,Z1627⟩,⟨Z2479,(R (R Z6967 u70 70) u118 118),Z2479,Z2479⟩⟩,⟨⟨Z348,Z3716,Z348,Z348⟩,⟨Z1107,Z5010,Z1107,Z1107⟩,⟨Z1864,Z5978,Z1864,Z1864⟩,⟨Z2648,Z7115,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z556 107),(R Z4068 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1275 u26 26),(R Z5313 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u56 Z2055 56),(R Z6582 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2949,(R Z7402 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z805 78),Z4516,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1448,Z5466,Z1448,Z1448⟩,⟨(R u107 Z2238 107),(R Z6839 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3174 64),(R (R Z7601 u94 94) u118 118),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u56 Z3278 56) 64),Z7673,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1490,Z5500,Z1490,Z1490⟩,⟨(R u107 Z2275 107),(R Z6870 u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z185,Z3543,Z185,Z185⟩,⟨Z1026,Z4873,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5750,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7003 u70 70) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z385,Z3816,Z385,Z385⟩,⟨Z1154,Z5193,Z1154,Z1154⟩,⟨(R u109 Z1925 109),(R (R Z6086 u70 70) u118 118),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R Z7229 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z610,Z4234,Z610,Z610⟩,⟨(R (R u90 Z1354 90) u94 94),Z5361,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2084,(R Z6726 u70 70),Z2084,Z2084⟩,⟨(R u107 Z3028 107),(R Z7464 u118 118),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R (R Z7737 u94 94) u118 118),(R u1 Z36 1)⟩,⟨(R u90 Z924 90),Z4700,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5557 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),(R (R Z6917 u16 16) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3602,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,Z4934,Z1042,Z1042⟩,⟨Z1779,Z5780,Z1779,Z1779⟩,⟨(R u49 Z2530 49),(R (R Z7032 u70 70) u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1173,(R Z5232 u87 87),Z1173,Z1173⟩,⟨(R Z1991 u70 70),Z6394,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7315 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4331,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1392,Z5398,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3092,Z7526,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z88,Z3403,(R Z7782 u94 94),Z88⟩,⟨(R Z985 u87 87),(R Z4785 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1601,Z5661,Z1601,Z1601⟩,⟨(R u109 Z2360 109),(R Z6947 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z310,Z3672,Z310,Z310⟩,⟨Z1095,(R Z4970 u87 87),Z1095,Z1095⟩,⟨Z1837,Z5830,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z7085,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4012,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u56 Z1221 56),Z5283,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2038,Z6474,Z2038,Z2038⟩,⟨(R u56 Z2856 56),(R Z7372 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z750,(R Z4400 u87 87),Z750,Z750⟩,⟨Z1421,Z5443,Z1421,Z1421⟩,⟨(R u43 Z2213 43),Z6804,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3139 109),(R Z7569 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z147,Z3489,(R Z7823 u118 118),Z147⟩,⟨Z1002,(R Z4816 u87 87),Z1002,Z1002⟩,⟨Z1636,Z5700,Z1636,Z1636⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z6975 u70 70),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R Z352 u87 87),Z3741,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1111,Z5019,Z1111,Z1111⟩,⟨Z1875,Z6005,Z1875,Z1875⟩,⟨Z2664,(R Z7139 u94 94),Z2664,Z2664⟩⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,⟨(R u90 Z1281 90),Z5319,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u56 Z2059 56),Z6606,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2971 u26 26),(R Z7414 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z809,Z4532,Z809,Z809⟩,⟨(R u90 Z1452 90),Z5471,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2242,Z6845,Z2242,Z2242⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7619 u118 118),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u56 Z3282 56) 64),Z7679,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4624,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1507,(R Z5522 u87 87),Z1507,Z1507⟩,⟨Z2294,Z6876,Z2294,Z2294⟩⟩,⟨⟨Z189,Z3555,Z189,Z189⟩,⟨Z1030,Z4881,Z1030,Z1030⟩,⟨Z1745,Z5758,Z1745,Z1745⟩,⟨(R u113 Z2518 113),(R (R Z7007 u70 70) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z389,Z3830,Z389,Z389⟩,⟨Z1158,Z5205,Z1158,Z1158⟩,⟨Z1950,Z6145,Z1950,Z1950⟩,⟨(R Z2731 u118 118),(R Z7294 u16 16),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z616,Z4248,Z616,Z616⟩,⟨(R (R u90 Z1359 90) u94 94),Z5374,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2093,Z6733,Z2093,Z2093⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7479 u118 118),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,Z7749,(R u1 Z40 1)⟩,⟨Z936,Z4723,Z936,Z936⟩,⟨Z1573,(R Z5569 u87 87),Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z6924 u16 16) u70 70),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z251,Z3613,Z251,Z251⟩,⟨Z1065,Z4942,Z1065,Z1065⟩,⟨Z1784,Z5791,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,⟨(R u56 Z1205 56),Z5253,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z1995 u70 70) u118 118),(R Z6414 u94 94),(R (R Z1995 u70 70) u118 118),(R (R Z1995 u70 70) u118 118)⟩,⟨(R u56 Z2844 56),(R Z7338 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u78 Z710 78),Z4340,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1398,Z5410,Z1398,Z1398⟩,⟨Z2176,(R Z6771 u16 16),Z2176,Z2176⟩,⟨(R Z3099 u128 128),(R Z7533 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3432,(R Z7788 u94 94),(R u1 Z102 1)⟩,⟨Z990,Z4790,Z990,Z990⟩,⟨(R u127 Z1608 127),Z5670,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6955 u70 70) u118 118),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z320,Z3682,Z320,Z320⟩,⟨Z1099,Z4993,Z1099,Z1099⟩,⟨Z1849,Z5845,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z7091 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4031,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1241,Z5293,Z1241,Z1241⟩,⟨(R Z2047 u111 111),Z6506,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7378 u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z758,(R Z4416 u87 87),Z758,Z758⟩,⟨Z1433,Z5451,Z1433,Z1433⟩,⟨(R u43 Z2225 43),Z6819,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7588 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨Z156,Z3496,(R Z7837 u118 118),Z156⟩,⟨Z1006,Z4844,Z1006,Z1006⟩,⟨Z1656,Z5711,Z1656,Z1656⟩,⟨(R u49 Z2495 49),(R Z6979 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z357,Z3760,Z357,Z357⟩,⟨Z1115,Z5027,Z1115,Z1115⟩,⟨Z1880,Z6022,Z1880,Z1880⟩,⟨Z2674,Z7146,Z2674,Z2674⟩⟩,⟨⟨(R Z588 u16 16),Z4102,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1287 90),Z5325,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u56 Z2063 56),Z6646,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u90 Z2982 90),Z7428,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z815 78),Z4548,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1457,Z5479,Z1457,Z1457⟩,⟨(R u43 Z2246 43),(R Z6851 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u127 Z3248 127),Z7645,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R Z7699 u94 94),(R u65 Z26 65)⟩,⟨(R Z905 u26 26),Z4652,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1515 u94 94),(R Z5530 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z6892 u70 70) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z193,Z3572,Z193,Z193⟩,⟨Z1034,Z4889,Z1034,Z1034⟩,⟨Z1754,Z5765,Z1754,Z1754⟩,⟨Z2522,(R (R Z7018 u70 70) u118 118),Z2522,Z2522⟩⟩,⟨⟨Z399,Z3854,Z399,Z399⟩,⟨Z1162,Z5214,Z1162,Z1162⟩,⟨Z1961,(R Z6270 u16 16),Z1961,Z1961⟩,⟨(R u56 Z2750 56),(R Z7301 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u45 Z633 45),Z4294,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1365,Z5379,Z1365,Z1365⟩,⟨(R Z2100 u120 120),Z6740,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3045 107),Z7504,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R Z7759 u118 118),(R u1 Z44 1)⟩,⟨Z957,Z4746,Z957,Z957⟩,⟨Z1578,(R Z5578 u87 87),Z1578,Z1578⟩,⟨(R u45 Z2332 45),(R Z6934 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3641,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1077,(R Z4952 u87 87),Z1077,Z1077⟩,⟨(R u43 Z1802 43),Z5808,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),(R (R Z7064 u16 16) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3986,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1209,Z5263,Z1209,Z1209⟩,⟨Z2020,Z6430,Z2020,Z2020⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7356 u16 16),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4362,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1407,(R Z5421 u87 87),Z1407,Z1407⟩,⟨Z2201,(R Z6784 u94 94),Z2201,Z2201⟩,⟨(R Z3103 u128 128),(R Z7542 u118 118),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3439,Z7797,(R u65 Z118 65)⟩,⟨Z994,Z4797,Z994,Z994⟩,⟨(R u127 Z1617 127),Z5678,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6962 u70 70) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z331,Z3707,Z331,Z331⟩,⟨Z1103,Z5000,Z1103,Z1103⟩,⟨Z1858,Z5860,Z1858,Z1858⟩,⟨(R u56 Z2634 56),Z7110,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4042,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5301,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2051,Z6542,Z2051,Z2051⟩,⟨(R u49 Z2902 49),(R Z7386 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z774 u111 111),Z4494,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u90 Z1442 90),Z5461,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2230 107),Z6824,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3162 64),(R Z7597 u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨Z161,Z3503,Z7846,Z161⟩,⟨Z1016,Z4857,Z1016,Z1016⟩,⟨(R (R Z1673 u94 94) u128 128),Z5720,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z6992 u70 70) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z365,Z3765,Z365,Z365⟩,⟨(R (R (R Z1145 u70 70) u94 94) u118 118),Z5037,(R (R (R Z1145 u70 70) u94 94) u118 118),(R (R (R Z1145 u70 70) u94 94) u118 118)⟩,⟨Z1886,(R Z6050 u70 70),Z1886,Z1886⟩,⟨Z2678,Z7152,Z2678,Z2678⟩⟩,⟨⟨Z597,Z4192,Z597,Z597⟩,⟨(R u90 Z1337 90),(R Z5337 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2067,Z6682,Z2067,Z2067⟩,⟨(R u90 Z2987 90),(R Z7449 u118 118),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z819 78),Z4568,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1466,Z5485,Z1466,Z1466⟩,⟨(R u43 Z2251 43),Z6856,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7653 u94 94),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u56 Z3275 56) 64),(R Z7658 u94 94),(R u1 Z9 1)⟩,⟨Z828,Z4584,Z828,Z828⟩,⟨Z1475,Z5494,Z1475,Z1475⟩,⟨(R u107 Z2272 107),Z6864,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z179,Z3521,Z179,Z179⟩,⟨Z1021,Z4866,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5741,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6999 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3794,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1151,Z5048,Z1151,Z1151⟩,⟨(R u45 Z1892 45),(R Z6074 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z7164,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z605,Z4216,Z605,Z605⟩,⟨(R u90 Z1348 90),Z5355,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2079,(R (R Z6722 u70 70) u94 94),Z2079,Z2079⟩,⟨Z2999,(R (R Z7457 u94 94) u118 118),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R Z7734 u94 94),(R u65 Z32 65)⟩,⟨Z921,Z4684,Z921,Z921⟩,⟨Z1528,(R Z5546 u87 87),Z1528,Z1528⟩,⟨(R u109 Z2317 109),(R Z6907 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z218,Z3591,Z218,Z218⟩,⟨Z1039,Z4901,Z1039,Z1039⟩,⟨Z1770,Z5774,Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R Z7028 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1167,(R Z5224 u87 87),Z1167,Z1167⟩,⟨Z1969,(R Z6366 u94 94),Z1969,Z1969⟩,⟨(R u56 Z2797 56),(R Z7312 u16 16),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4328,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1389,Z5392,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6745,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3067,Z7510,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3394,(R Z7776 u94 94),(R u65 Z69 65)⟩,⟨Z971,Z4781,Z971,Z971⟩,⟨Z1589,Z5655,Z1589,Z1589⟩,⟨(R u109 Z2357 109),(R Z6940 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z305,Z3656,Z305,Z305⟩,⟨(R Z1091 u87 87),Z4963,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1827 107),Z5825,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z7078 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4007,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1218,Z5275,Z1218,Z1218⟩,⟨Z2029,(R Z6458 u94 94),Z2029,Z2029⟩,⟨(R u56 Z2853 56),(R (R Z7362 u16 16) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4384 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1413,(R Z5426 u87 87),Z1413,Z1413⟩,⟨Z2206,(R Z6797 u94 94),Z2206,Z2206⟩,⟨(R u45 Z3125 45),(R Z7561 u118 118),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z7818,(R u65 Z130 65)⟩,⟨Z999,Z4810,Z999,Z999⟩,⟨(R u64 Z1629 64),Z5695,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6969 u70 70),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R Z349 u87 87),Z3719,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨Z1866,Z5982,Z1866,Z1866⟩,⟨Z2652,Z7120,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z557 107),Z4076,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1276 u26 26),Z5316,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2056,(R (R Z6586 u94 94) u118 118),Z2056,Z2056⟩,⟨Z2958,Z7403,Z2958,Z2958⟩⟩,⟨⟨(R u78 Z806 78),Z4518,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1449,Z5467,Z1449,Z1449⟩,⟨(R u107 Z2239 107),Z6840,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3176,(R Z7602 u94 94),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u56 Z3279 56) 64),(R Z7674 u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4612,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1492,Z5501,Z1492,Z1492⟩,⟨(R u107 Z2276 107),Z6871,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z186,Z3545,Z186,Z186⟩,⟨Z1027,Z4874,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5753,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z386,Z3817,Z386,Z386⟩,⟨Z1155,Z5198,Z1155,Z1155⟩,⟨(R u109 Z1931 109),(R Z6094 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z7234 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z612,Z4236,Z612,Z612⟩,⟨(R (R u90 Z1355 90) u94 94),Z5364,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2086,(R (R Z6727 u70 70) u118 118),Z2086,Z2086⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7468,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R Z7739 u94 94),(R u1 Z37 1)⟩,⟨(R u90 Z926 90),Z4702,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5561 u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),(R (R Z6918 u16 16) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3603,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1044,Z4935,Z1044,Z1044⟩,⟨Z1780,Z5781,Z1780,Z1780⟩,⟨(R u49 Z2531 49),Z7047,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1201,(R Z5233 u87 87),Z1201,Z1201⟩,⟨(R (R Z1992 u70 70) u118 118),Z6402,(R (R Z1992 u70 70) u118 118),(R (R Z1992 u70 70) u118 118)⟩,⟨(R u56 Z2841 56),(R (R Z7316 u16 16) u118 118),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4332,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨Z2155,(R Z6767 u16 16),Z2155,Z2155⟩,⟨Z3093,(R Z7527 u118 118),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R (R Z7783 u94 94) u118 118),(R u1 Z89 1)⟩,⟨Z986,Z4787,Z986,Z986⟩,⟨(R u127 Z1602 127),Z5664,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2361 109),(R (R Z6950 u70 70) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z314,Z3675,Z314,Z314⟩,⟨Z1096,(R Z4974 u87 87),Z1096,Z1096⟩,⟨Z1840,Z5835,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z7086 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4015,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1222,Z5287,Z1222,Z1222⟩,⟨(R Z2043 u111 111),(R Z6478 u118 118),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z7373 u16 16) u118 118),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z752,(R Z4404 u87 87),Z752,Z752⟩,⟨Z1422,Z5444,Z1422,Z1422⟩,⟨(R u43 Z2214 43),Z6808,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3141 109),(R Z7574 u118 118),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z150,Z3491,(R Z7828 u118 118),Z150⟩,⟨Z1003,(R Z4821 u87 87),Z1003,Z1003⟩,⟨(R u64 Z1638 64),Z5705,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6976 u70 70),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨Z1112,Z5023,Z1112,Z1112⟩,⟨Z1876,Z6006,Z1876,Z1876⟩,⟨Z2668,(R Z7140 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z579,Z4092,Z579,Z579⟩,⟨(R u90 Z1283 90),Z5321,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2060,Z6630,Z2060,Z2060⟩,⟨(R Z2972 u26 26),Z7415,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z811,Z4536,Z811,Z811⟩,⟨(R u90 Z1453 90),Z5473,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2243 43),Z6846,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R (R Z3208 u94 94) u118 118) u128 128),(R Z7623 u118 118),(R (R (R Z3208 u94 94) u118 118) u128 128),(R (R (R Z3208 u94 94) u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3283 64),(R Z7682 u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4632,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1510,(R Z5525 u87 87),Z1510,Z1510⟩,⟨(R u45 Z2297 45),(R Z6886 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z190,Z3557,Z190,Z190⟩,⟨Z1031,Z4884,Z1031,Z1031⟩,⟨Z1746,Z5759,Z1746,Z1746⟩,⟨(R u113 Z2519 113),(R Z7010 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z396,Z3842,Z396,Z396⟩,⟨Z1159,Z5206,Z1159,Z1159⟩,⟨Z1955,(R Z6154 u118 118),Z1955,Z1955⟩,⟨(R u56 Z2737 56),(R Z7297 u16 16),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z617,Z4272,Z617,Z617⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨(R Z2096 u120 120),Z6736,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3041 107),(R Z7492 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3363,(R Z7750 u118 118),(R u1 Z41 1)⟩,⟨Z941,Z4724,Z941,Z941⟩,⟨Z1574,(R Z5570 u87 87),Z1574,Z1574⟩,⟨Z2329,(R (R Z6926 u16 16) u70 70),Z2329,Z2329⟩⟩,⟨⟨Z260,Z3620,Z260,Z260⟩,⟨Z1067,Z4947,Z1067,Z1067⟩,⟨(R u43 Z1789 43),Z5797,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z7060 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z463,Z3976,Z463,Z463⟩,⟨Z1206,Z5255,Z1206,Z1206⟩,⟨Z1996,Z6418,Z1996,Z1996⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R Z7339 u16 16) u118 118),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4348,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1399,Z5415,Z1399,Z1399⟩,⟨Z2177,(R Z6773 u16 16),Z2177,Z2177⟩,⟨(R Z3100 u128 128),(R Z7534 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R Z7789 u94 94),(R u65 Z115 65)⟩,⟨Z991,Z4792,Z991,Z991⟩,⟨Z1610,Z5672,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6956 u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z326,Z3683,Z326,Z326⟩,⟨Z1100,Z4994,Z1100,Z1100⟩,⟨Z1850,Z5850,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z7098 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4032,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1244,Z5295,Z1244,Z1244⟩,⟨(R Z2048 u111 111),(R Z6518 u118 118),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u56 Z2863 56),(R (R Z7379 u16 16) u118 118),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z767,Z4472,Z767,Z767⟩,⟨(R Z1437 u26 26),Z5452,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2226 107),(R Z6820 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),Z7592,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z158,Z3498,(R Z7838 u118 118),Z158⟩,⟨Z1007,Z4846,Z1007,Z1007⟩,⟨Z1657,Z5712,Z1657,Z1657⟩,⟨(R u49 Z2499 49),(R Z6980 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z359,Z3761,Z359,Z359⟩,⟨Z1122,Z5031,Z1122,Z1122⟩,⟨Z1882,(R (R Z6038 u16 16) u70 70),Z1882,Z1882⟩,⟨(R Z2675 u120 120),Z7147,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z589,Z4104,Z589,Z589⟩,⟨Z1306,(R Z5330 u87 87),Z1306,Z1306⟩,⟨Z2064,(R Z6657 u118 118),Z2064,Z2064⟩,⟨Z2984,(R Z7430 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u78 Z816 78),Z4556,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1458,Z5481,Z1458,Z1458⟩,⟨(R u43 Z2248 43),(R (R Z6852 u94 94) u118 118),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u127 Z3250 127),Z7646,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R Z7700 u94 94),(R u65 Z27 65)⟩,⟨Z906,Z4656,Z906,Z906⟩,⟨(R Z1516 u94 94),(R Z5532 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),(R Z6895 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z194,Z3574,Z194,Z194⟩,⟨Z1035,Z4891,Z1035,Z1035⟩,⟨Z1755,Z5766,Z1755,Z1755⟩,⟨(R u49 Z2523 49),(R Z7022 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z400 u70 70),Z3855,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1163,Z5217,Z1163,Z1163⟩,⟨Z1962,Z6298,Z1962,Z1962⟩,⟨Z2759,(R Z7302 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u45 Z634 45),Z4296,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1367,Z5380,Z1367,Z1367⟩,⟨(R Z2101 u120 120),Z6741,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3052,Z7505,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R Z7764 u118 118),(R u1 Z45 1)⟩,⟨Z958,Z4748,Z958,Z958⟩,⟨Z1580,(R Z5579 u87 87),Z1580,Z1580⟩,⟨(R u45 Z2334 45),(R Z6936 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3649,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1078,Z4956,Z1078,Z1078⟩,⟨Z1807,Z5809,Z1807,Z1807⟩,⟨(R Z2574 u118 118),(R Z7065 u16 16),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3988,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u56 Z1210 56),Z5266,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2021,(R Z6434 u118 118),Z2021,Z2021⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7357 u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4364,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1408,(R Z5422 u87 87),Z1408,Z1408⟩,⟨Z2202,Z6786,Z2202,Z2202⟩,⟨(R Z3104 u128 128),Z7544,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,Z7798,(R u65 Z125 65)⟩,⟨Z995,(R Z4799 u87 87),Z995,Z995⟩,⟨(R Z1619 u87 87),Z5684,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,(R Z6963 u70 70),Z2435,Z2435⟩⟩,⟨⟨Z333,Z3708,Z333,Z333⟩,⟨Z1104,Z5002,Z1104,Z1104⟩,⟨Z1859,Z5866,Z1859,Z1859⟩,⟨(R u56 Z2645 56),Z7111,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4043,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5304,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),(R Z6554 u118 118),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2928 113),(R (R Z7388 u16 16) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z775 u111 111),Z4496,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u90 Z1443 90),Z5462,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2232 107),(R Z6825 u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3169 64),(R Z7598 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z164,Z3505,(R Z7849 u118 118),Z164⟩,⟨Z1017,Z4859,Z1017,Z1017⟩,⟨(R (R Z1674 u94 94) u128 128),Z5722,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2507 113),(R Z6994 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z3771,Z366,Z366⟩,⟨(R (R (R Z1146 u70 70) u94 94) u118 118),Z5040,(R (R (R Z1146 u70 70) u94 94) u118 118),(R (R (R Z1146 u70 70) u94 94) u118 118)⟩,⟨Z1887,(R Z6054 u70 70),Z1887,Z1887⟩,⟨(R Z2679 u120 120),Z7158,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z599,Z4196,Z599,Z599⟩,⟨(R u90 Z1341 90),(R Z5338 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u56 Z2068 56),(R Z6690 u118 118),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u90 Z2988 90),(R Z7453 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z820,Z4570,Z820,Z820⟩,⟨Z1467,Z5486,Z1467,Z1467⟩,⟨(R u43 Z2252 43),Z6857,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7654 u94 94),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3276 64),Z7667,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1477,Z5496,Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R Z6865 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z183,Z3524,Z183,Z183⟩,⟨Z1022,Z4868,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5744,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7001 u70 70) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3800,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1152,Z5049,Z1152,Z1152⟩,⟨(R u109 Z1918 109),(R Z6078 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),(R Z7167 u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z608,Z4220,Z608,Z608⟩,⟨(R u90 Z1349 90),Z5358,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2080,(R Z6724 u70 70),Z2080,Z2080⟩,⟨(R u43 Z3009 43),(R Z7458 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R Z7735 u94 94),(R u65 Z34 65)⟩,⟨Z922,Z4688,Z922,Z922⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5548 u87 87),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),(R (R Z6908 u70 70) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3598,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1040,Z4927,Z1040,Z1040⟩,⟨Z1774,Z5776,Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R Z7029 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z429,Z3864,Z429,Z429⟩,⟨Z1168,(R Z5225 u87 87),Z1168,Z1168⟩,⟨Z1970,Z6374,Z1970,Z1970⟩,⟨(R u127 Z2827 127),(R Z7313 u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u109 Z657 109),Z4329,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1390,Z5394,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6755 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z3070 64),(R Z7522 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z7777 u94 94),(R u65 Z70 65)⟩,⟨(R Z983 u87 87),Z4782,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1597 u63 63),Z5658,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u109 Z2358 109),(R Z6941 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z308,Z3660,Z308,Z308⟩,⟨Z1093,Z4964,Z1093,Z1093⟩,⟨(R u107 Z1828 107),Z5826,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4008,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u56 Z1219 56),Z5280,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2032,Z6466,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R (R Z7366 u16 16) u94 94) u118 118),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4388 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R Z5428 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2211 43),Z6800,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7562 u118 118),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3467,(R Z7819 u118 118),Z139⟩,⟨Z1000,Z4811,Z1000,Z1000⟩,⟨Z1630,Z5696,Z1630,Z1630⟩,⟨(R Z2483 u111 111),(R Z6972 u70 70),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R Z350 u87 87),Z3721,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1109,Z5016,Z1109,Z1109⟩,⟨Z1869,(R Z5994 u94 94),Z1869,Z1869⟩,⟨Z2662,Z7129,Z2662,Z2662⟩⟩,⟨⟨(R u107 Z558 107),Z4080,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1278 u26 26),Z5317,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u56 Z2057 56),(R Z6590 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2968 u26 26),Z7405,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z807 78),Z4520,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u90 Z1450 90),Z5468,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2240 107),Z6842,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z7603 u94 94),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3280 64),Z7675,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4614,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1503,Z5506,Z1503,Z1503⟩,⟨(R u107 Z2277 107),Z6872,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z187,Z3546,Z187,Z187⟩,⟨Z1028,Z4876,Z1028,Z1028⟩,⟨Z1731,Z5754,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R (R (R Z7005 u70 70) u94 94) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨Z1156,Z5199,Z1156,Z1156⟩,⟨Z1939,Z6118,Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z7253 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z614,Z4244,Z614,Z614⟩,⟨(R (R u90 Z1356 90) u94 94),Z5368,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2088,(R Z6728 u70 70),Z2088,Z2088⟩,⟨(R u107 Z3033 107),Z7474,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z7742,(R u1 Z38 1)⟩,⟨(R u90 Z927 90),Z4704,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5563 u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),(R (R Z6919 u16 16) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3604,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1063,Z4937,Z1063,Z1063⟩,⟨Z1781,Z5786,Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R Z7054 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1202,Z5247,Z1202,Z1202⟩,⟨(R (R Z1993 u70 70) u118 118),Z6406,(R (R Z1993 u70 70) u118 118),(R (R Z1993 u70 70) u118 118)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R Z7323 u16 16) u94 94),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4336,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨Z2174,(R Z6769 u16 16),Z2174,Z2174⟩,⟨Z3094,Z7529,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,(R Z7784 u94 94),(R u1 Z91 1)⟩,⟨(R Z988 u87 87),Z4788,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1604,Z5667,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6951 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z315,Z3679,Z315,Z315⟩,⟨Z1097,(R Z4976 u87 87),Z1097,Z1097⟩,⟨Z1841,Z5841,Z1841,Z1841⟩,⟨(R u113 Z2612 113),Z7087,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,⟨Z1238,Z5289,Z1238,Z1238⟩,⟨(R Z2044 u111 111),Z6486,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7375 u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z755,(R Z4412 u87 87),Z755,Z755⟩,⟨Z1423,Z5446,Z1423,Z1423⟩,⟨(R u43 Z2216 43),(R Z6809 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7576,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨Z152,Z3493,(R Z7833 u118 118),Z152⟩,⟨Z1004,(R Z4823 u87 87),Z1004,Z1004⟩,⟨(R u64 Z1640 64),Z5708,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2490 49),(R Z6977 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z354,Z3758,Z354,Z354⟩,⟨Z1113,Z5024,Z1113,Z1113⟩,⟨Z1877,Z6007,Z1877,Z1877⟩,⟨Z2669,(R (R Z7141 u94 94) u118 118),Z2669,Z2669⟩⟩,⟨⟨(R Z586 u16 16),Z4096,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1284 90),Z5322,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u56 Z2061 56),Z6634,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2975,(R Z7419 u118 118),Z2975,Z2975⟩⟩,⟨⟨Z813,Z4544,Z813,Z813⟩,⟨(R u90 Z1454 90),Z5476,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2244 43),(R Z6849 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3209 u94 94) u118 118),Z7625,(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u56 Z3284 56) 64),(R Z7683 u118 118),(R u65 Z24 65)⟩,⟨Z883,Z4640,Z883,Z883⟩,⟨(R Z1513 u94 94),(R Z5527 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6887 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z191,Z3559,Z191,Z191⟩,⟨Z1032,Z4886,Z1032,Z1032⟩,⟨Z1748,Z5762,Z1748,Z1748⟩,⟨(R u113 Z2520 113),(R (R Z7012 u70 70) u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z397,Z3845,Z397,Z397⟩,⟨Z1160,(R Z5208 u87 87),Z1160,Z1160⟩,⟨Z1956,(R Z6242 u16 16),Z1956,Z1956⟩,⟨(R u56 Z2748 56),(R (R Z7298 u16 16) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z618,Z4280,Z618,Z618⟩,⟨Z1361,Z5376,Z1361,Z1361⟩,⟨(R Z2098 u120 120),Z6738,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7502,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,Z7754,(R u1 Z42 1)⟩,⟨Z953,Z4735,Z953,Z953⟩,⟨Z1575,(R Z5572 u87 87),Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R (R (R Z6928 u16 16) u70 70) u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z263,Z3635,Z263,Z263⟩,⟨Z1068,Z4949,Z1068,Z1068⟩,⟨(R u43 Z1793 43),Z5802,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),(R Z7062 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z474,Z3983,Z474,Z474⟩,⟨Z1207,Z5256,Z1207,Z1207⟩,⟨Z2017,Z6422,Z2017,Z2017⟩,⟨(R u56 Z2846 56),(R (R Z7353 u16 16) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4350,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1403,(R Z5419 u87 87),Z1403,Z1403⟩,⟨Z2178,(R Z6774 u16 16),Z2178,Z2178⟩,⟨(R Z3101 u128 128),(R (R Z7535 u94 94) u118 118),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R (R Z7791 u94 94) u118 118),(R u65 Z116 65)⟩,⟨Z992,Z4794,Z992,Z992⟩,⟨(R u127 Z1611 127),Z5675,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6959 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z328,Z3684,Z328,Z328⟩,⟨Z1101,Z4997,Z1101,Z1101⟩,⟨Z1853,Z5854,Z1853,Z1853⟩,⟨Z2626,Z7101,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z531 43),Z4039,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5296,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2049,Z6526,Z2049,Z2049⟩,⟨Z2893,(R Z7383 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z772 u111 111),Z4476,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u90 Z1440 90),Z5454,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2228 107),Z6822,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),(R Z7593 u118 118),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z159,Z3500,(R Z7843 u118 118),Z159⟩,⟨Z1008,Z4847,Z1008,Z1008⟩,⟨Z1659,Z5714,Z1659,Z1659⟩,⟨(R u49 Z2502 49),(R (R Z6983 u70 70) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z360,Z3763,Z360,Z360⟩,⟨(R (R Z1142 u70 70) u94 94),Z5033,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1884,(R Z6042 u70 70),Z1884,Z1884⟩,⟨(R Z2676 u120 120),(R Z7148 u118 118),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4112,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1335 90),(R Z5331 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u56 Z2065 56),(R Z6658 u118 118),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u90 Z2985 90),(R Z7435 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 Z817 78),Z4560,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1459,Z5482,Z1459,Z1459⟩,⟨(R u43 Z2249 43),(R Z6853 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u127 Z3252 127),Z7647,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,(R (R Z7701 u94 94) u118 118),(R u65 Z28 65)⟩,⟨(R Z907 u26 26),Z4664,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1517 u94 94),(R Z5533 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z6897 u70 70) u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1036,Z4892,Z1036,Z1036⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨(R u49 Z2524 49),(R (R Z7023 u70 70) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z401 u70 70),Z3858,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1164,Z5219,Z1164,Z1164⟩,⟨Z1964,(R Z6314 u94 94),Z1964,Z1964⟩,⟨Z2787,(R (R Z7303 u16 16) u118 118),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4306,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1383,Z5385,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6742,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3057 64),Z7506,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R Z7770 u94 94),(R u65 Z63 65)⟩,⟨Z959,Z4749,Z959,Z959⟩,⟨Z1583,(R Z5584 u87 87),Z1583,Z1583⟩,⟨(R u45 Z2335 45),(R (R Z6937 u70 70) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3652,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1088,Z4957,Z1088,Z1088⟩,⟨(R u107 Z1815 107),Z5814,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z7073 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z3995 u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u56 Z1211 56),Z5271,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2025,Z6442,Z2025,Z2025⟩,⟨(R u56 Z2850 56),(R (R Z7358 u16 16) u118 118),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R Z4378 u87 87),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1409,(R Z5423 u87 87),Z1409,Z1409⟩,⟨Z2203,Z6787,Z2203,Z2203⟩,⟨Z3105,Z7546,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,Z7803,(R u65 Z126 65)⟩,⟨Z996,Z4803,Z996,Z996⟩,⟨Z1625,Z5685,Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R Z6965 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z335,Z3712,Z335,Z335⟩,⟨Z1105,Z5007,Z1105,Z1105⟩,⟨Z1862,(R Z5954 u70 70),Z1862,Z1862⟩,⟨(R u56 Z2646 56),Z7112,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4044,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1253 u120 120),Z5305,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2053,Z6562,Z2053,Z2053⟩,⟨Z2942,(R Z7390 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z776 u111 111),Z4504,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1446,Z5464,Z1446,Z1446⟩,⟨(R u107 Z2233 107),Z6826,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3171 64),(R Z7599 u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z165,Z3506,Z165,Z165⟩,⟨Z1018,Z4862,Z1018,Z1018⟩,⟨(R (R Z1675 u94 94) u128 128),Z5723,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6995 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z369,Z3773,Z369,Z369⟩,⟨(R (R (R Z1147 u70 70) u94 94) u118 118),Z5042,(R (R (R Z1147 u70 70) u94 94) u118 118),(R (R (R Z1147 u70 70) u94 94) u118 118)⟩,⟨Z1888,(R Z6058 u70 70),Z1888,Z1888⟩,⟨(R Z2680 u120 120),(R Z7159 u118 118),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z602,(R Z4200 u87 87),Z602,Z602⟩,⟨(R u90 Z1342 90),Z5352,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u56 Z2069 56),(R Z6694 u118 118),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u90 Z2991 90),(R Z7454 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z821,Z4572,Z821,Z821⟩,⟨Z1468,Z5489,Z1468,Z1468⟩,⟨(R u107 Z2269 107),Z6858,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7655 u94 94),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3277 64),(R Z7669 u118 118),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1484,Z5497,Z1484,Z1484⟩,⟨(R u107 Z2274 107),Z6869,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z184,Z3540,Z184,Z184⟩,⟨Z1024,Z4871,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5745,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7002 u70 70) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z384,Z3813,Z384,Z384⟩,⟨Z1153,Z5054,Z1153,Z1153⟩,⟨(R u109 Z1924 109),(R Z6082 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R Z7182 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z609,Z4228,Z609,Z609⟩,⟨(R u90 Z1353 90),Z5360,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2082,(R Z6725 u70 70),Z2082,Z2082⟩,⟨(R Z3021 u63 63),Z7462,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R Z7736 u94 94),Z35⟩,⟨(R u90 Z923 90),Z4698,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1541 u26 26),(R Z5549 u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2323 109),(R (R Z6913 u70 70) u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3601,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1041,Z4932,Z1041,Z1041⟩,⟨Z1778,Z5777,Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R (R Z7031 u70 70) u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1172,(R Z5230 u87 87),Z1172,Z1172⟩,⟨(R Z1990 u118 118),(R Z6386 u118 118),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u127 Z2830 127),(R Z7314 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u109 Z659 109),Z4330,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1391,Z5395,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6758,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3076,Z7525,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,(R (R Z7778 u94 94) u118 118),(R u65 Z71 65)⟩,⟨(R Z984 u87 87),Z4784,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1599,Z5660,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6942 u70 70) u118 118),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z309,Z3671,Z309,Z309⟩,⟨(R Z1094 u87 87),(R Z4969 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1833,Z5829,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z7084,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u90 Z501 90),Z4011,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u56 Z1220 56),Z5282,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2034,Z6470,Z2034,Z2034⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7371 u16 16),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4392 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1420,(R Z5429 u87 87),Z1420,Z1420⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3137 109),Z7568,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z7820,Z141⟩,⟨Z1001,(R Z4815 u87 87),Z1001,Z1001⟩,⟨(R u64 Z1632 64),Z5699,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R Z6973 u70 70) u94 94),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R Z351 u87 87),Z3735,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1110,Z5018,Z1110,Z1110⟩,⟨Z1874,Z6002,Z1874,Z1874⟩,⟨Z2663,Z7130,Z2663,Z2663⟩⟩,⟨⟨Z559,Z4084,Z559,Z559⟩,⟨(R Z1279 u26 26),Z5318,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2058,(R Z6594 u94 94),Z2058,Z2058⟩,⟨(R Z2970 u26 26),Z7411,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z808,Z4524,Z808,Z808⟩,⟨(R u90 Z1451 90),Z5470,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6843,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R (R (R Z3206 u94 94) u118 118) u128 128),(R Z7608 u118 118),(R (R (R Z3206 u94 94) u118 118) u128 128),(R (R (R Z3206 u94 94) u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u56 Z3281 56) 64),(R Z7678 u118 118),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4616,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1506,(R Z5521 u87 87),Z1506,Z1506⟩,⟨(R u107 Z2278 107),(R Z6874 u118 118),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z188,Z3553,Z188,Z188⟩,⟨Z1029,Z4878,Z1029,Z1029⟩,⟨Z1742,Z5756,Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R (R Z7006 u70 70) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z388,Z3829,Z388,Z388⟩,⟨Z1157,Z5203,Z1157,Z1157⟩,⟨Z1943,(R Z6134 u94 94),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z7261 u94 94) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z615,Z4246,Z615,Z615⟩,⟨(R (R u90 Z1358 90) u94 94),Z5371,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2090,(R Z6732 u16 16),Z2090,Z2090⟩,⟨(R u107 Z3035 107),(R Z7475 u118 118),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,Z7748,(R u1 Z39 1)⟩,⟨Z932,Z4721,Z932,Z932⟩,⟨Z1572,(R Z5567 u87 87),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3606,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1064,(R Z4938 u87 87),Z1064,Z1064⟩,⟨Z1782,Z5789,Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R Z7058 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z455,Z3892,Z455,Z455⟩,⟨Z1204,Z5248,Z1204,Z1204⟩,⟨(R (R Z1994 u70 70) u118 118),Z6410,(R (R Z1994 u70 70) u118 118),(R (R Z1994 u70 70) u118 118)⟩,⟨(R u56 Z2843 56),(R (R Z7328 u16 16) u118 118),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u78 Z698 78),Z4338,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1397,Z5409,Z1397,Z1397⟩,⟨Z2175,(R (R Z6770 u16 16) u94 94),Z2175,Z2175⟩,⟨Z3098,(R Z7531 u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R (R Z7787 u94 94) u118 118),(R u1 Z100 1)⟩,⟨Z989,Z4789,Z989,Z989⟩,⟨(R u127 Z1605 127),Z5669,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2363 109),(R Z6953 u70 70),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z318,Z3680,Z318,Z318⟩,⟨Z1098,(R Z4977 u87 87),Z1098,Z1098⟩,⟨Z1847,Z5844,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z7089,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4030,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1239,Z5290,Z1239,Z1239⟩,⟨(R Z2046 u111 111),(R Z6498 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u56 Z2859 56),(R Z7377 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z756,(R Z4414 u87 87),Z756,Z756⟩,⟨Z1430,Z5449,Z1430,Z1430⟩,⟨(R u43 Z2223 43),Z6812,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7584 u118 118),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨Z155,Z3495,Z7834,Z155⟩,⟨Z1005,(R Z4824 u87 87),Z1005,Z1005⟩,⟨(R u64 Z1643 64),Z5709,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2491 49),(R (R Z6978 u70 70) u118 118),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z356,Z3759,Z356,Z356⟩,⟨Z1114,Z5026,Z1114,Z1114⟩,⟨Z1879,(R Z6014 u118 118),Z1879,Z1879⟩,⟨Z2670,(R Z7142 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z587 u16 16),Z4100,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1286 90),Z5324,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2062,(R Z6638 u118 118),Z2062,Z2062⟩,⟨(R u90 Z2976 90),(R Z7425 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z814 78),Z4546,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u90 Z1455 90),Z5478,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2245 43),(R Z6850 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R (R Z3210 u94 94) u118 118) u128 128),(R Z7628 u118 118),(R (R (R Z3210 u94 94) u118 118) u128 128),(R (R (R Z3210 u94 94) u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R Z3287 u63 63) 64),(R Z7693 u118 118),(R u65 Z25 65)⟩,⟨(R Z904 u26 26),Z4644,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1514 u94 94),(R Z5529 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6889 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z192,Z3561,Z192,Z192⟩,⟨Z1033,Z4887,Z1033,Z1033⟩,⟨Z1749,Z5763,Z1749,Z1749⟩,⟨(R u113 Z2521 113),(R Z7016 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z398,Z3847,Z398,Z398⟩,⟨Z1161,Z5212,Z1161,Z1161⟩,⟨Z1959,(R Z6266 u16 16),Z1959,Z1959⟩,⟨(R u56 Z2749 56),(R Z7299 u16 16),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u45 Z631 45),Z4288,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1362,Z5377,Z1362,Z1362⟩,⟨(R Z2099 u120 120),(R Z6739 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7503 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R Z7755 u118 118),(R u1 Z43 1)⟩,⟨Z954,Z4743,Z954,Z954⟩,⟨Z1577,(R Z5575 u87 87),Z1577,Z1577⟩,⟨(R u45 Z2331 45),(R Z6933 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3639,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1076,Z4950,Z1076,Z1076⟩,⟨(R u43 Z1801 43),Z5805,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),(R Z7063 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3984,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u56 Z1208 56),Z5258,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2018,Z6426,Z2018,Z2018⟩,⟨(R u56 Z2847 56),(R Z7355 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4352,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1404,(R Z5420 u87 87),Z1404,Z1404⟩,⟨Z2179,Z6781,Z2179,Z2179⟩,⟨Z3102,(R Z7536 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R (R Z7792 u94 94) u118 118),(R u65 Z117 65)⟩,⟨Z993,Z4796,Z993,Z993⟩,⟨(R u127 Z1614 127),Z5677,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6961 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z330,Z3688,Z330,Z330⟩,⟨Z1102,Z4999,Z1102,Z1102⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨Z2628,(R Z7109 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z545 107),Z4040,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5298,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2050,(R Z6534 u94 94),Z2050,Z2050⟩,⟨(R u49 Z2895 49),(R (R Z7384 u16 16) u118 118),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z773 u111 111),Z4488,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u90 Z1441 90),Z5459,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2229 107),Z6823,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3158,Z7595,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z160,Z3501,(R Z7844 u118 118),Z160⟩,⟨Z1009,Z4854,Z1009,Z1009⟩,⟨Z1668,Z5715,Z1668,Z1668⟩,⟨(R u49 Z2505 49),(R Z6986 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z363,Z3764,Z363,Z363⟩,⟨(R (R Z1143 u94 94) u118 118),Z5034,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1885,(R Z6046 u70 70),Z1885,Z1885⟩,⟨(R Z2677 u120 120),Z7149,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4116,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1336 90),(R Z5335 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u56 Z2066 56),(R Z6674 u118 118),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2986,(R Z7444 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z818 78),Z4564,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1464,Z5483,Z1464,Z1464⟩,⟨(R u43 Z2250 43),(R Z6854 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u127 Z3255 127),(R Z7648 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3320,(R Z7708 u118 118),(R u65 Z29 65)⟩,⟨(R Z908 u26 26),Z4668,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1521,(R Z5537 u87 87),Z1521,Z1521⟩,⟨(R u109 Z2315 109),(R Z6898 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1037,Z4895,Z1037,Z1037⟩,⟨Z1768,Z5771,Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R Z7024 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3859,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1165,Z5220,Z1165,Z1165⟩,⟨Z1966,(R Z6334 u118 118),Z1966,Z1966⟩,⟨(R u56 Z2790 56),(R Z7310 u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4308,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1385,Z5387,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6743,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u64 Z3063 64),Z7507,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R (R Z7772 u94 94) u118 118),(R u65 Z64 65)⟩,⟨Z960,Z4768,Z960,Z960⟩,⟨Z1584,Z5653,Z1584,Z1584⟩,⟨(R u45 Z2337 45),(R Z6938 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z300,Z3653,Z300,Z300⟩,⟨(R Z1089 u87 87),Z4960,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1818 107),Z5818,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z7075,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u78 Z492 78),(R Z3996 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u56 Z1216 56),Z5272,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2026,Z6450,Z2026,Z2026⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7359 u16 16),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z724,(R Z4379 u87 87),Z724,Z724⟩,⟨Z1410,(R Z5424 u87 87),Z1410,Z1410⟩,⟨Z2204,Z6794,Z2204,Z2204⟩,⟨(R u45 Z3115 45),Z7552,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R Z7804 u118 118),(R u65 Z127 65)⟩,⟨Z997,Z4804,Z997,Z997⟩,⟨Z1626,Z5688,Z1626,Z1626⟩,⟨Z2476,(R Z6966 u70 70),Z2476,Z2476⟩⟩,⟨⟨(R Z347 u87 87),Z3715,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1106,Z5009,Z1106,Z1106⟩,⟨Z1863,(R Z5966 u16 16),Z1863,Z1863⟩,⟨(R u56 Z2647 56),(R Z7114 u118 118),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4056,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1254,Z5310,Z1254,Z1254⟩,⟨Z2054,(R Z6574 u94 94),Z2054,Z2054⟩,⟨Z2946,(R (R Z7393 u16 16) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z804 78),Z4508,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1447,Z5465,Z1447,Z1447⟩,⟨(R u107 Z2234 107),Z6833,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3173 64),(R Z7600 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z173,Z3517,Z173,Z173⟩,⟨Z1019,Z4863,Z1019,Z1019⟩,⟨(R Z1676 u128 128),Z5730,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2509 113),(R Z6996 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z372,Z3774,Z372,Z372⟩,⟨Z1149,Z5044,Z1149,Z1149⟩,⟨Z1889,(R Z6062 u70 70),Z1889,Z1889⟩,⟨Z2681,Z7160,Z2681,Z2681⟩⟩,⟨⟨Z603,Z4212,Z603,Z603⟩,⟨(R u90 Z1343 90),Z5353,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2076,(R Z6713 u70 70),Z2076,Z2076⟩,⟨(R u90 Z2992 90),(R Z7455 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z822,Z4580,Z822,Z822⟩,⟨Z1471,Z5491,Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R Z6859 u118 118),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R Z7656 u94 94) u118 118),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29036 ok29036)
