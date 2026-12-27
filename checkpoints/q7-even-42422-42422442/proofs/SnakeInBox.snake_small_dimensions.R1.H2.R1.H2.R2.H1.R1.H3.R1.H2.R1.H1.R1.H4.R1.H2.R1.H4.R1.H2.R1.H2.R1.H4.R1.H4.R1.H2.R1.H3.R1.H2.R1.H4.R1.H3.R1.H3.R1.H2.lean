import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s31315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 6125057704176870785044) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1008908582051905594) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356260913) (lf 9297996775047603634216) (lf 35738356260913) (lf 35738356260913)) (node (lf 1013431976446263456) (lf 122606687060006) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 92918464454789) (lf 3350935) (lf 855774093315080228) (lf 92918464454789)) (node (lf 59926672416811) (lf 6715299469142098378768) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 7379562420672666271798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621353596925313064) (lf 129756532932668) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 114910844690577) (lf 3416479) (lf 1062946276330897456) (lf 114910844690577)) (node (lf 12953460909) (lf 9371954874934276915216) (lf 12953460909) (lf 12953460909)) (node (lf 14027448525) (lf 7822338331533634011208) (lf 14027448525) (lf 14027448525)) (node (lf 1958095) (lf 7674611221371986198536) (lf 1958095) (lf 1958095))) (node (node (lf 10805797013) (lf 900827138461597726) (lf 10805797013) (lf 10805797013)) (node (lf 1405158271937331240) (lf 7084306415907579953182) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1777877) (lf 14965735436) (lf 1777877) (lf 1777877)) (node (lf 8523849851) (lf 91263223513100) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597579) (lf 3473689) (lf 91270202982438) (lf 1597579)) (node (lf 26940786663433) (lf 1008911880586788928) (lf 26940786663433) (lf 26940786663433)) (node (lf 1597507) (lf 9298077839840896450600) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 950363986388828202) (lf 1892547) (lf 1892547))) (node (node (lf 909820593553129611) (lf 3408207) (lf 8707908128071660404772) (lf 909820593553129611)) (node (lf 59927477723149) (lf 6346436645261274316816) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 9371873831031705026614) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1071986468652433516) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876947) (lf 774708755769425936) (lf 129749620326456) (lf 10268876947)) (node (lf 11879653521) (lf 9371702677753190219800) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 9298113888429124780108) (lf 1745107) (lf 1745107)) (node (lf 130857723101360) (lf 1044909887320457224) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 105014166282383) (lf 864783498371137576) (lf 105014166282383) (lf 105014166282383)) (node (lf 855786745484361882) (lf 9297978755151535980574) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827037) (lf 122606285078542) (lf 1827037) (lf 1827037)) (node (lf 8389566525) (lf 96761050169356) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 104464342564924) (lf 13221568645)) (node (lf 97318121824421) (lf 927853684363739212) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 8264979109117012951084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 950367285326413872) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431691) (lf 3375457) (lf 1071947978161750054) (lf 113809185431691)) (node (lf 11879637135) (lf 8264961079325340647440) (lf 11879637135) (lf 11879637135)) (node (lf 8707854109071898132676) (lf 9298077849736501100602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 792721504474628104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268893319) (lf 1008885487811190800) (lf 1044949469739221052) (lf 10268893319)) (node (lf 16443138213) (lf 7379535382582227583000) (lf 16443138213) (lf 16443138213)) (node (lf 729159) (lf 122604673400840) (lf 729159) (lf 729159)) (node (lf 1675407238955302996) (lf 738668406630367244) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 15100813457) (lf 900827139401121836) (lf 15100813457) (lf 15100813457)) (node (lf 35738356244511) (lf 7822338308443889827870) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 1004399483859370004) (lf 6510321749) (lf 6510321749)) (node (lf 140204578824383) (lf 130849266171916) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 765702100364902436) (lf 13356032135)) (node (lf 1400875) (lf 1144027565989544014) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 9298077842039919706156) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 14965768248) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3309933) (lf 936842186350592042) (lf 44531361898505)) (node (lf 1071953479747289230) (lf 7822320286348798918672) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8191291231262545068174) (lf 9371846814931498893376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 8781388844198808289288) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520954912905) (lf 918823944382414872) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 9371846792941266337816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827015) (lf 1062965519663857672) (lf 1827015) (lf 1827015)) (node (lf 2089207) (lf 114359947362316) (lf 2089207) (lf 2089207))) (node (node (lf 10773348921001831055364) (lf 927848737836482614) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575583) (lf 7527046293573482151976) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 950356289404665892) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 6125057700878335901710) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 8707655917696434176020) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1144016570873266234) (lf 15503532199) (lf 15503532199)) (node (lf 4362592305) (lf 7600923341861002149928) (lf 4362592305) (lf 4362592305)) (node (lf 827427) (lf 1044957720237375526) (lf 827427) (lf 827427))) (node (node (lf 6198790635083801870468) (lf 3342661) (lf 1062939679261130788) (lf 6198790635083801870468)) (node (lf 33538124898317) (lf 7600743184681767469072) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443753096) (lf 8265006136212335362102) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 1044957721847988286) (lf 15638257865) (lf 15638257865))) (node (node (lf 936845490254913678) (lf 3539327) (lf 1044931877553012784) (lf 936845490254913678)) (node (lf 11879653521) (lf 7379409281792660979736) (lf 11879653521) (lf 11879653521)) (node (lf 15101206735) (lf 9298086864632337252424) (lf 15101206735) (lf 15101206735)) (node (lf 16040960209) (lf 7231916385199915925512) (lf 16040960209) (lf 16040960209))) (node (node (lf 120957017735316) (lf 954852741804097566) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638710399019) (lf 9371702681051725103134) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 122608297689100) (lf 15101272217) (lf 15101272217)) (node (lf 16980599027) (lf 801734195516096524) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 872488965) (lf 3440927) (lf 1062942981286101034) (lf 872488965)) (node (lf 57727112241161) (lf 1144019869408149568) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 9371873823335123632168) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1044951123436044330) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 3375445) (lf 8560054953404329705510) (lf 9887797121270128132100)) (node (lf 130304007577765) (lf 7379454313390888255504) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 9372080996614564446262) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 792708304429219848) (lf 7181262891) (lf 7181262891))) (node (node (lf 1253525) (lf 878304191582781456) (lf 1098982770468175928) (lf 1253525)) (node (lf 11289668611578869858322) (lf 7379472332187444281368) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1744981) (lf 9372081008709192351820) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 7674701293364533772296) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140627843072142) (lf 1008898686447255592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126002723126591642) (lf 9297996769550045495326) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 1004399483456716814) (lf 1810587) (lf 1810587)) (node (lf 139105067245805) (lf 1071953475719790604) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1105927) (lf 3162411) (lf 129753110380604) (lf 1105927)) (node (lf 128104984289447) (lf 1008918479804039244) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 7527136367765052981292) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1062972119417978928) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124972175) (lf 3514795) (lf 8781695105466144456742) (lf 113810124972175)) (node (lf 16040468623) (lf 7379535378184181071888) (lf 16040468623) (lf 16040468623)) (node (lf 1062970472097464516) (lf 9371873833230728282170) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788191944442740780) (lf 936836692550746120) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671546503) (lf 1135014318145765392) (lf 1071984262045827132) (lf 10671546503)) (node (lf 16376021156) (lf 9297996766251510611992) (lf 16376021156) (lf 16376021156)) (node (lf 778311) (lf 950352988990685192) (lf 778311) (lf 778311)) (node (lf 16980549875) (lf 1062927584632881164) (lf 16980549875) (lf 16980549875))) (node (node (lf 319523) (lf 927848737165393964) (lf 319523) (lf 319523)) (node (lf 69823350956063) (lf 9298086841542593069086) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 122606553661476) (lf 8389369941) (lf 8389369941)) (node (lf 1148555359906676926) (lf 936856480001851404) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 40133852209157) (lf 3277113) (lf 7674611236765148987428) (lf 40133852209157)) (node (lf 90068884532266470469812234) (lf 1135023665269669972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874249) (lf 9371873825534146887724) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 127558314950712) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398541) (lf 3285391) (lf 936842186350624810) (lf 44533509398541)) (node (lf 1450033) (lf 7822338300747308433424) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (node (lf 1648386740300103782) (lf 747672308961034248) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1269787) (lf 954870333587488792) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 9371864807339775852568) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 14966587404) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 765702099425329164) (lf 16577880247) (lf 16577880247))) (node (node (lf 125905692598437) (lf 1135014320695902262) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911309471) (lf 9297933724652820332584) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 122606552842276) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 765690006005432334) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 747687708834709540) (lf 1335429)) (node (lf 15503515783) (lf 918839888039215168) (lf 15503515783) (lf 15503515783)) (node (lf 4362543153) (lf 9371810772940340330536) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399558) (lf 3424585) (lf 1044925280483246116) (lf 7379454317793767399558)) (node (lf 26941055082509) (lf 9371630615761105649680) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 9298059833138968330294) (lf 5167996939) (lf 5167996939)) (node (lf 15638241449) (lf 1044951125180874820) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013756563) (lf 89619861889040) (lf 7674728336952530599984) (lf 12013756563)) (node (lf 1450129) (lf 6346436649659320827928) (lf 1450129) (lf 1450129)) (node (lf 114912724066449) (lf 9371900862525073948744) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040730801) (lf 7674647250169005228040) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302559) (lf 1008913529518686238) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 7600833264370896437278) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 122609505796108) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 882798990016725004) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 936845490254381104) (lf 1409392645)) (node (lf 31338833158153) (lf 927851487487967304) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042086981) (lf 9371954888128416448552) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 1098994318964588586) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3359063) (lf 91263492096038) (lf 17043571204103)) (node (lf 129754184655018) (lf 9297915697060171284496) (lf 129754184655018) (lf 129754184655018)) (node (lf 100344237589254090412032012) (lf 7822284280641524072506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 882780298318807048) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 878307490117713936) (lf 882809985133166652) (lf 14295408773)) (node (lf 12550856883) (lf 9297933715856727310360) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 9298167932724164952142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 8560172030501967134728) (lf 16846315699) (lf 16846315699))) (node (node (lf 12953329823) (lf 1144006675268616232) (lf 12953329823) (lf 12953329823)) (node (lf 68723839311917) (lf 7600923336363444011038) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728715) (lf 122605076447246) (lf 1728715) (lf 1728715)) (node (lf 139105000128732) (lf 107756703383564) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 747687701855387684) (lf 4765048839)) (node (lf 128104447385737) (lf 954876381639639118) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217785703672605851654) (lf 9298023798844391161900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 116010422566962) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706439) (lf 3211625) (lf 7231916403891613597738) (lf 13892706439)) (node (lf 12819193999) (lf 7379562399781945344016) (lf 12819193999) (lf 12819193999)) (node (lf 61028331806735) (lf 9298167921729048674362) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 6493992579054663139336) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1253401) (lf 734173610880778264) (lf 8707800055974254477374) (lf 1253401)) (node (lf 1499191) (lf 7600923333064909127704) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 122604673761288) (lf 1777875) (lf 1777875)) (node (lf 2007269) (lf 1062930883167813644) (lf 2007269) (lf 2007269))) (node (node (lf 1368227) (lf 1135014320024813612) (lf 1368227) (lf 1368227)) (node (lf 69823216672799) (lf 9371900839435329765406) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980386013) (lf 122607358967856) (lf 16980386013) (lf 16980386013)) (node (lf 8523849793) (lf 1062963868517138444) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 792723698129174564) (lf 40134926082057)) (node (lf 15772000427) (lf 1135030262339436640) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877768) (lf 9298167914032467279916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 134154579509304) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 3195253) (lf 1098971775351881770) (lf 10035389090457605750792)) (node (lf 35737416572945) (lf 7822347307946563190800) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 9298086860234290741312) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 8560036922513145774088) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302683) (lf 1144003925751349272) (lf 1302683) (lf 1302683)) (node (lf 1107989974220161174) (lf 8265096191712208519192) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 122606686879756) (lf 6510288981) (lf 6510288981)) (node (lf 16443580633) (lf 855774093314916364) (lf 16443580633) (lf 16443580633))) (node (node (lf 15369347237) (lf 878307492936286266) (lf 15369347237) (lf 15369347237)) (node (lf 140200551866527) (lf 8264961092519480180776) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 1071979317867429924) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 882783596854050830) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3326229) (lf 936838893184614436) (lf 1335431)) (node (lf 31338833174565) (lf 927847081589628992) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953567392) (lf 9298059825442386935848) (lf 12953567392) (lf 12953567392)) (node (lf 1876163) (lf 116009885696042) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3375437) (lf 8560145024297365651492) (lf 2885804043)) (node (lf 59926672416781) (lf 7084261372214724771856) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 9298077847537477845046) (lf 13758980235) (lf 13758980235)) (node (lf 1908905) (lf 1062977069569114216) (lf 1908905) (lf 1908905))) (node (node (lf 46730922074117) (lf 734173610343907344) (lf 104457765879864) (lf 46730922074117)) (node (lf 106114751766673) (lf 7527028270378879615000) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 7822347340931912024140) (lf 14027399313) (lf 14027399313)) (node (lf 15638077617) (lf 1062924286098341896) (lf 15638077617) (lf 15638077617))) (node (node (lf 10551960982613777367054) (lf 774711505823563816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911211163) (lf 9371720695450234617886) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007691) (lf 129757338238988) (lf 1007691) (lf 1007691)) (node (lf 9372081034555501134010) (lf 1071950177184858124) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 104464342564920) (lf 4630683653)) (node (lf 57728186064937) (lf 1135017068199903304) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747322053) (lf 8264961094718503436332) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 122607358115888) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961376916589078724614) (lf 3539287) (lf 882796790993616934) (lf 9961376916589078724614)) (node (lf 12819243179) (lf 9297933711458680799248) (lf 12819243179) (lf 12819243179)) (node (lf 130305886871749) (lf 8265042167208377647162) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 639585917903945736) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 936856480001851452) (lf 3691192343)) (node (lf 16308920467) (lf 8264961083723387158552) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 9371954912317672259668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329300565) (lf 8781587002582412951560) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10805780625) (lf 864785697394393132) (lf 10805780625) (lf 10805780625)) (node (lf 1423205656064114732) (lf 9371810767442782191646) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1663131) (lf 1062972117136277518) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 107756703416332) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 8560036937906308562980) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 1135020364117164067) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 9298059827641410191404) (lf 13893165191) (lf 13893165191)) (node (lf 9003074085041038983332) (lf 1044957721042681906) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 3342697) (lf 8781442906086034505770) (lf 9346855575561)) (node (lf 16040583335) (lf 8265006115321614434320) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 7600959383852160712768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 7231862342004387381256) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573028832560988180) (lf 878301993096364056) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638441930775) (lf 9371810764144247308312) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777815) (lf 950367282642059272) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 96767761055756) (lf 2023543) (lf 2023543))) (node (node (lf 55528088969221) (lf 864791194952532022) (lf 55528088969221) (lf 55528088969221)) (node (lf 140200686117051) (lf 6715389554328785485864) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 14966587452) (lf 1810645) (lf 1810645)) (node (lf 3162371) (lf 792721504877281294) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454791) (lf 3277117) (lf 8707655926492527198244) (lf 92918464454791)) (node (lf 1417261) (lf 1144052854756982908) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 7527109351664846848054) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760168) (lf 116011630624828) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 114908697059465) (lf 3449251) (lf 801737494722134064) (lf 114908697059465)) (node (lf 1369129474381414416) (lf 8265096187314162008080) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535388905489) (lf 9371900858127027437632) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911055) (lf 765686707202113544) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579283) (lf 878304192522305566) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558569) (lf 9371954879332323426328) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 122607358050316) (lf 6510288921) (lf 6510288921)) (node (lf 135256306680024) (lf 1071946878649925644) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 56628540153895) (lf 918841538850160698) (lf 56628540153895) (lf 56628540153895)) (node (lf 17114325151) (lf 7379535391378320605224) (lf 17114325151) (lf 17114325151)) (node (lf 123709622460577) (lf 950357389050527782) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195149) (lf 1062927584633257998) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 6494019607249497178132) (lf 90119)) (node (lf 10847144912192639614982) (lf 1008913531397734458) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592317) (lf 9371783751342576058408) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 1004407181648838694) (lf 843877) (lf 843877))) (node (node (lf 110511187370117) (lf 3375425) (lf 882795691481956388) (lf 110511187370117)) (node (lf 33538124898341) (lf 6862873421732043227152) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560226109437932765320) (lf 7527136373262611120182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908967) (lf 130856044576828) (lf 1908967) (lf 1908967))) (node (node (lf 792721505079378056) (lf 3359103) (lf 855780690384879664) (lf 792721505079378056)) (node (lf 11879686289) (lf 9372080975723843518480) (lf 11879686289) (lf 11879686289)) (node (lf 114912858316945) (lf 9298077857433082495048) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718443) (lf 8560054936911655288840) (lf 17114718443) (lf 17114718443))) (node (node (lf 14832378005) (lf 918823944785068062) (lf 14832378005) (lf 14832378005)) (node (lf 1405158271937216536) (lf 7379454321087469649950) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 14564368537) (lf 14160461836) (lf 14564368537) (lf 14564368537)) (node (lf 8389615675) (lf 91263491948556) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3522841) (lf 91270203015206) (lf 1597587)) (node (lf 57727649128487) (lf 1008913531800387648) (lf 57727649128487) (lf 57727649128487)) (node (lf 565315) (lf 9371864816135868874792) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1004407181917274154) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3440975) (lf 8781695104366632828964) (lf 42334217707533)) (node (lf 97318390292645) (lf 6715371526736136437776) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 8265096208204882935862) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 87970057125896) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220755) (lf 878296495001272336) (lf 130849266171960) (lf 1220755)) (node (lf 12953460881) (lf 6715389545532692463640) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 9371900864724097204300) (lf 1728707) (lf 1728707)) (node (lf 130857454665904) (lf 1062924286098374664) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 8191075032088930599054) (lf 878307491728326696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004372998078634) (lf 9371765731446508404766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810643) (lf 1004392886386851854) (lf 1810643) (lf 1810643)) (node (lf 8389500989) (lf 882802288551657484) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 107762877497404) (lf 11074183301)) (node (lf 92919941079177) (lf 927853686511222860) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 9297996777246626889772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1004410480854859824) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3408225) (lf 8560145025396877279270) (lf 87420906365063)) (node (lf 16040468647) (lf 9297978747454954586128) (lf 16040468647) (lf 16040468647)) (node (lf 990906280989769924) (lf 9371864826031473524794) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429720636300764741676) (lf 87970057486344) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282175639) (lf 1008913528579162128) (lf 1062963868517138492) (lf 12282175639)) (node (lf 16443138197) (lf 7600896311467144855576) (lf 16443138197) (lf 16443138197)) (node (lf 729111) (lf 122606285029384) (lf 729111) (lf 729111)) (node (lf 16980549875) (lf 792711602964119564) (lf 16980549875) (lf 16980549875))) (node (node (lf 15101075617) (lf 918828892922937388) (lf 15101075617) (lf 15101075617)) (node (lf 69823350956091) (lf 8265060166213724373022) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 122605479067668) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388927) (lf 134148203708428) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 765702100633337892) (lf 7305658333200028598407)) (node (lf 10994520700901422022666) (lf 1144027568137027662) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729796874309) (lf 9371864818334892130348) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 122608297689144) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398543) (lf 3342701) (lf 1062942977796014122) (lf 44533509398543)) (node (lf 1071961176731369614) (lf 8265042144118633463824) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297806) (lf 7600977398250670227520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 6272640657369000624136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119307817394313) (lf 918841536568459288) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104730989123407757334) (lf 7822338305145354944536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 1098994316682887176) (lf 2023647) (lf 2023647)) (node (lf 2023655) (lf 127554087092236) (lf 2023655) (lf 2023655))) (node (node (lf 10773348923200854310916) (lf 1008906383028650038) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 7600833269868454576168) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 1004399484933111844) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 738668408241160206) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 855765297222058004) (lf 1106053)) (node (lf 127004935774343) (lf 1144021520219095098) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738222010417) (lf 7822284270745919422504) (lf 35738222010417) (lf 35738222010417)) (node (lf 876647) (lf 1062965521677123622) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 855774093315112996) (lf 7379382255801213173892)) (node (lf 59927477723179) (lf 7822104113566684741648) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663051) (lf 9298023804341949300790) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1099000917376532542) (lf 15638257833) (lf 15638257833))) (node (node (lf 936845490254913672) (lf 3178881) (lf 1062946276330930224) (lf 936845490254913672)) (node (lf 1450153) (lf 8264852997332330070040) (lf 1450153) (lf 1450153)) (node (lf 14027448465) (lf 9371873840927309676616) (lf 14027448465) (lf 14027448465)) (node (lf 16040960177) (lf 7674638242969750470664) (lf 16040960177) (lf 16040960177))) (node (node (lf 14765260954) (lf 954870333990141982) (lf 14765260954) (lf 14765260954)) (node (lf 33539064487979) (lf 7084324430306089467934) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777865) (lf 116011630624780) (lf 1777865) (lf 1777865)) (node (lf 16980599019) (lf 93462246801420) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 96767761121328) (lf 1409359877)) (node (lf 31339370061861) (lf 1144021520621748288) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 8265096200508301541416) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 1044957720505810986) (lf 1597603) (lf 1597603))) (node (node (lf 9887797121270329483268) (lf 3391829) (lf 792724797640802342) (lf 9887797121270329483268)) (node (lf 96768634470564) (lf 7527028265980833103888) (lf 96768634470564) (lf 96768634470564)) (node (lf 59928820162573) (lf 7379562422871689527354) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 74770548883464) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295441557) (lf 864770297587589136) (lf 936856480001851448) (lf 14295441557)) (node (lf 11289920815357227327522) (lf 7600833261072361553944) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135043605) (lf 8265096221399022469198) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 8560145008904202862600) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140077751713934) (lf 1008913530189774888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 9371783745845017919518) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827019) (lf 950357387439915022) (lf 1827019) (lf 1827019)) (node (lf 139104664527069) (lf 1098975073886666764) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 936856485370658884) (lf 1006706695)) (node (lf 128104447402121) (lf 1135019267223158860) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302198343) (lf 7600923344060025405484) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1071979318672736304) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892722831) (lf 3539297) (lf 6567833617236861780010) (lf 13892722831)) (node (lf 12819194023) (lf 8264979093723850162192) (lf 12819194023) (lf 12819194023)) (node (lf 1062970472298815684) (lf 8265096210403906191418) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16980484331) (lf 1062937482117349384) (lf 16980484331) (lf 16980484331))) (node (node (lf 12282224791) (lf 1144003925214478352) (lf 1071986461069115452) (lf 12282224791)) (node (lf 16376021140) (lf 9371783742546483036184) (lf 16376021140) (lf 16376021140)) (node (lf 581655) (lf 1004399483054063624) (lf 581655) (lf 581655)) (node (lf 16980549861) (lf 765693303332175884) (lf 16980549861) (lf 16980549861))) (node (node (lf 352291) (lf 1008900885470511148) (lf 352291) (lf 352291)) (node (lf 34638576148511) (lf 9371873817837565493278) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 122606687879206) (lf 8389369933) (lf 8389369933)) (node (lf 1148553160883421374) (lf 1044942872669356044) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 22541666230281) (lf 3309881) (lf 8560054952304818077732) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 1135023667417153620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485877828) (lf 8265096202707324796972) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 129756532932664) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 3342703) (lf 1044928579018129450) (lf 44533509398537)) (node (lf 35737416605737) (lf 8265060158517142978576) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 9371864829330008408128) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648378493627318350) (lf 7010510420318724866056) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 2080595987) (lf 1008895936929988632) (lf 2080595987) (lf 2080595987)) (node (lf 135802505322663) (lf 8265069170114444247064) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 116009482878988) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 792723697592205324) (lf 17114783975) (lf 17114783975))) (node (node (lf 11342749829) (lf 1144014371850010678) (lf 11342749829) (lf 11342749829)) (node (lf 140200551866551) (lf 9371720700947792756776) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 1004407181514620964) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 792711603769704462) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 765702107344224292) (lf 1597573)) (node (lf 8486322021408760414342) (lf 918841539252813888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806208975238779568176) (lf 7527172394363048755240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 950356289807319082) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399556) (lf 3457353) (lf 1062939679261163556) (lf 7379454317793767399556)) (node (lf 59926672416805) (lf 6346391609265000529936) (lf 59926672416805) (lf 59926672416805)) (node (lf 99740291179273090748661770) (lf 9371846809433940754486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241481) (lf 1062965523690389572) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 139651063988259) (lf 8707746005082144538672) (lf 7748434236364146507923)) (node (lf 106114751766697) (lf 6862945483724127797272) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101206733) (lf 9298167929425630068808) (lf 15101206733) (lf 15101206733)) (node (lf 15906709713) (lf 74770817679368) (lf 15906709713) (lf 15906709713))) (node (node (lf 10551960965571011592206) (lf 1134996726899245086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550665754) (lf 7822194193255813709854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761883) (lf 127557509644300) (lf 761883) (lf 761883)) (node (lf 17114816699) (lf 936842186350477324) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 1062946279820984368) (lf 2483134469)) (node (lf 57728185999397) (lf 954873085252239432) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 9372080988917983051816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 950357389721616432) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3408215) (lf 1044926379994841126) (lf 43432789811215)) (node (lf 129753983303844) (lf 9371702673355143708688) (lf 129753983303844) (lf 129753983303844)) (node (lf 100344827939109294114947084) (lf 8265006138411358617658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 936823494652559368) (lf 16846282987) (lf 16846282987))) (node (node (lf 1745045) (lf 918823943845543952) (lf 936853181466918972) (lf 1745045)) (node (lf 12282388627) (lf 9371720692151699734552) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 9371954909019137376334) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 8781532959386884407304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15100813471) (lf 1144021519011135528) (lf 15100813471) (lf 15100813471)) (node (lf 1423172670715281452) (lf 7822284265248361283614) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056403) (lf 1004407180038225934) (lf 2056403) (lf 2056403)) (node (lf 139105000063196) (lf 114354578456588) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 747687702123823140) (lf 9597689991)) (node (lf 128104984289417) (lf 954876383787122766) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 9371810775139363586092) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 122607492333618) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892837519) (lf 3228009) (lf 7674638261661448142890) (lf 13892837519)) (node (lf 16040583339) (lf 7527136352371890192400) (lf 16040583339) (lf 16040583339)) (node (lf 61028197556295) (lf 9371954898024021098554) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307900154029) (lf 738665109437841416) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13745439023113) (lf 878288798956634136) (lf 9002947964452679057476) (lf 13745439023113)) (node (lf 34638441930803) (lf 7822284261949826400280) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 116007604027400) (lf 1827033) (lf 1827033)) (node (lf 2007253) (lf 90170691190796) (lf 2007253) (lf 2007253))) (node (node (lf 1400995) (lf 1144008874291871788) (lf 1400995) (lf 1400995)) (node (lf 11732696719620923932726) (lf 9298167906335885885470) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1843421) (lf 14161281080) (lf 1843421) (lf 1843421)) (node (lf 8523620417) (lf 1062977062656868364) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 79790579942186610048679940) (lf 3178813) (lf 792723698397610020) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 1135030264486920288) (lf 12550758539) (lf 12550758539)) (node (lf 99135754527527676485861384) (lf 9371954890327439704108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 134155384815672) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 3228021) (lf 8560145027595900534826) (lf 10035389090457605734408)) (node (lf 11215908654132547092496) (lf 8265069165716397735952) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535523123217) (lf 9371873836529263165504) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943823) (lf 8707610875103090622472) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269907) (lf 1144021517937393688) (lf 1269907) (lf 1269907)) (node (lf 1107986125593821334) (lf 9298113859841822457880) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 116009885581324) (lf 5973385289) (lf 5973385289)) (node (lf 135256306680024) (lf 936838887815544844) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 8412490009117514285188) (lf 900822190994817082) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 9297978760649094119464) (lf 12819292319) (lf 12819292319)) (node (lf 6510321745) (lf 950352991003951142) (lf 6510321745) (lf 6510321745)) (node (lf 3227913) (lf 882783596854083598) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1044925284241702948) (lf 1597575)) (node (lf 22542605918217) (lf 927848738507571264) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624206496) (lf 9371846801737359360040) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876131) (lf 122606955462698) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3391821) (lf 8707718976887310499876) (lf 11476787339)) (node (lf 33538124849165) (lf 8264852992934283558928) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772278987) (lf 9371864823832450269238) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 1062977070374420584) (lf 15638012073) (lf 15638012073))) (node (node (lf 1243006692703223812) (lf 878288798419763216) (lf 107756703416376) (lf 1243006692703223812)) (node (lf 12953460909) (lf 7822176175558769311768) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 9298086866831360507980) (lf 15101206673) (lf 15101206673)) (node (lf 130857723298000) (lf 855758700152324104) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 86441664369572064459407374) (lf 878296496611885096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528610987) (lf 6863008537417445982238) (lf 138001528610987) (lf 138001528610987)) (node (lf 614427) (lf 130856849883148) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 1098971775351734284) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 107762877497400) (lf 4630814725)) (node (lf 57727649128457) (lf 1135017070347386952) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907840344261) (lf 9297978762848117375020) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 116010288382000) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593089371192508422) (lf 3359067) (lf 936839987327369254) (lf 9961593089371192508422)) (node (lf 11879669903) (lf 9371720687753653223440) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323589) (lf 9298059835337991585850) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 7231763262812585050120) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080563219) (lf 954852740864573456) (lf 1044942872669356092) (lf 2080563219)) (node (lf 133603213631667) (lf 9297978751853001097240) (lf 133603213631667) (lf 133603213631667)) (node (lf 9002984002601856041108) (lf 9372081013107238862932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675407238955417700) (lf 9002947931467330224136) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12953329817) (lf 864785690951942188) (lf 12953329817) (lf 12953329817)) (node (lf 1423205656265465900) (lf 7527172388865490616350) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056347) (lf 1071979316391034894) (lf 2056347) (lf 2056347)) (node (lf 8523800687) (lf 114354578489356) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 8707610890496253411364) (lf 11208351879)) (node (lf 1044928033423917192) (lf 1135020366734786638) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 9371846803936382615596) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 1062965522482430002) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854093) (lf 3178861) (lf 9002803834970951778346) (lf 26939175854093)) (node (lf 16040386703) (lf 9298023783451228373008) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 7822320312737077985344) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484301) (lf 7674584199774221926408) (lf 16980484301) (lf 16980484301))) (node (node (lf 84628054252196339615170568) (lf 878304192119652376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638307680295) (lf 7822320290746845429784) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 950373879711924232) (lf 1728711) (lf 1728711)) (node (lf 7986896951) (lf 10737877004) (lf 7986896951) (lf 7986896951))) (node (node (lf 10773096719422698307588) (lf 878307492667850806) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12953575607) (lf 6862963506918730334248) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 122608298491966) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 87970460139534) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 3326269) (lf 9002803831672416895012) (lf 110510650499207)) (node (lf 26941055131685) (lf 1144052856904466556) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 8264979114614571089974) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 122608700391484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114909770817679) (lf 3187075) (lf 96761050234928) (lf 114909770817679)) (node (lf 1369129474381381648) (lf 9298113855443775946768) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750395921) (lf 9298167925027583557696) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958119) (lf 765686707470549000) (lf 1958119) (lf 1958119))) (node (node (lf 12550660251) (lf 864780749256523806) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558553) (lf 9372080980121890029592) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 116010422517772) (lf 5973286937) (lf 5973286937)) (node (lf 16510681304) (lf 1098968476816801804) (lf 16510681304) (lf 16510681304))) (node (node (lf 10846928731713944436742) (lf 927843788759089210) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9371810785588751548574) (lf 7527109343968265453608) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1013431976714764496) (lf 116009617260582) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244301) (lf 1071934784022216718) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 765693304540315668) (lf 155655)) (node (lf 12282306727) (lf 1135009371618508858) (lf 12282306727) (lf 12282306727)) (node (lf 35738356228145) (lf 7379562412976084877352) (lf 35738356228145) (lf 35738356228145)) (node (lf 876645) (lf 950367284655325222) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3547567) (lf 936838887815708708) (lf 110511187435657)) (node (lf 24741897609229) (lf 7084234350616960499728) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 7600923349557583544374) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 130856849883196) (lf 15638257865) (lf 15638257865))) (node (node (lf 936836693155233928) (lf 3383707) (lf 882802288551755824) (lf 936836693155233928)) (node (lf 1450157) (lf 6198817661073102192664) (lf 1450157) (lf 1450157)) (node (lf 14027448521) (lf 9371864833728054919240) (lf 14027448521) (lf 14027448521)) (node (lf 17114718415) (lf 792708304966385672) (lf 17114718415) (lf 17114718415))) (node (node (lf 10738679956) (lf 918841536971112478) (lf 10738679956) (lf 10738679956)) (node (lf 1531963) (lf 8264898036627138740254) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 14965768204) (lf 15101272265) (lf 15101272265)) (node (lf 8523833403) (lf 1062940778772611084) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 792727003643379754) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 1135012670153392192) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 8265069178910537269288) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 950367284923760682) (lf 1925315) (lf 1925315))) (node (node (lf 9887652990688889487364) (lf 3457359) (lf 6494019617145101828134) (lf 9887652990688889487364)) (node (lf 130304007577771) (lf 6862945479326081286160) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921869) (lf 9298167919530025418806) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960523) (lf 738665108095467528) (lf 7449960523) (lf 7449960523))) (node (node (lf 14295408787) (lf 878301992559493136) (lf 882809985133166648) (lf 14295408787)) (node (lf 1466419) (lf 6862963498122637312024) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 9298167931624653324364) (lf 1990867) (lf 1990867)) (node (lf 129757943038128) (lf 1071931485487333384) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 8191210140627843104918) (lf 918841537642201128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004372998078618) (lf 7084387480700872769566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810635) (lf 1004393985898496014) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 1044931877552914444) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 114359947362364) (lf 13221666949)) (node (lf 128104447402149) (lf 954875282128011340) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 9371783753541599313964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1044957720908464176) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956871) (lf 3440993) (lf 8707718977986822127654) (lf 9731956871)) (node (lf 12819243151) (lf 9371765723749927010320) (lf 12819243151) (lf 12819243151)) (node (lf 1062963875027697860) (lf 8265069188806141919290) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429788191944845393964) (lf 87970057519112) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10671546515) (lf 1134996725959720976) (lf 1071971067906097212) (lf 10671546515)) (node (lf 16443023509) (lf 7822257240352062128152) (lf 16443023509) (lf 16443023509)) (node (lf 680007) (lf 1004392885984198664) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 78069352218636) (lf 16443662549) (lf 16443662549))) (node (node (lf 8265006124671624741008) (lf 918841537910636588) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356211743) (lf 9298077834343338311710) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 1004407180440879124) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443678942) (lf 936853181466918924) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1122313) (lf 3178809) (lf 7010528450110397169700) (lf 1122313)) (node (lf 10994736881380184383522) (lf 1008922875703066708) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535120437257) (lf 8265069181109560524844) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 116011630624824) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 3162479) (lf 855777391849996330) (lf 26939175837705)) (node (lf 1071961176731336846) (lf 9298059812248247402512) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125265038) (lf 7822338327135587500096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298226494919463764140) (lf 6494001586253917896712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 972865490711134356) (lf 927831143637172248) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 93696104730988573316399126) (lf 8265060162915189489688) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826967) (lf 122605076070412) (lf 1826967) (lf 1826967)) (node (lf 2023607) (lf 129753110380556) (lf 2023607) (lf 2023607))) (node (node (lf 11611218085) (lf 1008913531129298998) (lf 11611218085) (lf 11611218085)) (node (lf 140200686117023) (lf 7822194198753371848744) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 122606552809508) (lf 1040479) (lf 1040479)) (node (lf 3260675) (lf 8707601871202370748430) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 882786895388966932) (lf 1138821)) (node (lf 12282290311) (lf 900825489529700416) (lf 12282290311) (lf 12282290311)) (node (lf 4362575929) (lf 8265006128515753967656) (lf 4362575929) (lf 4362575929)) (node (lf 942183) (lf 1062972118746890278) (lf 942183) (lf 942183))) (node (node (lf 7379454313395251101828) (lf 3375433) (lf 882795691481989156) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 8264825971336519286800) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 9371810780636921724982) (lf 5302231115) (lf 5302231115)) (node (lf 1908965) (lf 950373883738456132) (lf 1908965) (lf 1908965))) (node (node (lf 3422724115) (lf 3211649) (lf 1071953475719888944) (lf 3422724115)) (node (lf 12953460881) (lf 9297870665461944008728) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556937) (lf 8265096218100487585864) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040927441) (lf 8560081958509419560968) (lf 16040927441) (lf 16040927441))) (node (node (lf 14765211796) (lf 1008893184392323102) (lf 14765211796) (lf 14765211796)) (node (lf 33539064487963) (lf 7379472335485979164702) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564270233) (lf 122608700391436) (lf 14564270233) (lf 14564270233)) (node (lf 16980598971) (lf 93462515236876) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 96767761154096) (lf 2483101701)) (node (lf 26940786647049) (lf 918844288233209928) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1071972721200316458) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3424597) (lf 792724797909237798) (lf 1171471)) (node (lf 1062946280693907620) (lf 7822176171160722800656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928551661581) (lf 7527136375461634375738) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 74770817318920) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 864780748316999696) (lf 1062957271447273528) (lf 14295441557)) (node (lf 11289920813158002606098) (lf 7822194189957278826520) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632900) (lf 9298113889528636407886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 8707718961494147710984) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805829785) (lf 1134999476013858856) (lf 10805829785) (lf 10805829785)) (node (lf 68723839311931) (lf 7379562407478526738462) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056415) (lf 122605076414478) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 97860561813516) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 6272640672762163413028) (lf 2617319431)) (node (lf 97318121808009) (lf 1135019269370642508) (lf 97318121808009) (lf 97318121808009)) (node (lf 6912811079) (lf 7822284272944942678060) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 1098994319367241776) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3309923) (lf 792726996664057898) (lf 10671480971)) (node (lf 11476983951) (lf 9297996761853464100880) (lf 11476983951) (lf 11476983951)) (node (lf 1695823) (lf 9298113878533520130106) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 6125057697579801018376) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282159239) (lf 1143993478645571600) (lf 1099008059235991612) (lf 12282159239)) (node (lf 134152365310100) (lf 7379562404179991855128) (lf 134152365310100) (lf 134152365310100)) (node (lf 974871) (lf 950357387037261832) (lf 974871) (lf 974871)) (node (lf 16980549845) (lf 792714901499052044) (lf 16980549845) (lf 16980549845))) (node (node (lf 417827) (lf 1008913530458210348) (lf 417827) (lf 417827)) (node (lf 69823216705591) (lf 8265096195010743402526) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 116009886548010) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 1062957271447273484) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 40133852274697) (lf 3326265) (lf 8707628904894762926116) (lf 40133852274697)) (node (lf 12550774955) (lf 1144030864524427348) (lf 12550774955) (lf 12550774955)) (node (lf 99135164195684672269221896) (lf 9298113870836938735660) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 130856044576824) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389073414974177288) (lf 3482023) (lf 1062942977796046890) (lf 10035389073414974177288)) (node (lf 26941055115281) (lf 9298077826646756917264) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 7822347334334842257472) (lf 53331750412365) (lf 53331750412365)) (node (lf 1648386740300103758) (lf 7231871349203642138632) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 2080595979) (lf 1008913529116033048) (lf 2080595979) (lf 2080595979)) (node (lf 855784546461073558) (lf 9298086838244058185752) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002143725928598) (lf 122606552645644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783927) (lf 90163711868940) (lf 17114783927) (lf 17114783927))) (node (node (lf 15369314469) (lf 1144021519950659638) (lf 15369314469) (lf 15369314469)) (node (lf 12819325087) (lf 6863008542915004121128) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 1004410480049553444) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 78069352562702) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 792723705108496420) (lf 1138823)) (node (lf 1384489) (lf 927847081589604387) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 7822320299542938452008) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925349) (lf 1004399485335765034) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3539273) (lf 1071946878650122276) (lf 1006739467)) (node (lf 33538393350157) (lf 6715326490739862650896) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 7822338321638029361206) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 1098994320709419076) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 734170311808974864) (lf 9002893910262034235440) (lf 1220629)) (node (lf 97318390276241) (lf 7084306412609045069848) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027432081) (lf 9371954905720602493000) (lf 14027432081) (lf 14027432081)) (node (lf 15906709681) (lf 936823494652919816) (lf 15906709681) (lf 15906709681))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124557991190806554) (lf 8264916051025648255006) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 680011) (lf 127558314950668) (lf 680011) (lf 680011)) (node (lf 16846315707) (lf 1044928579017981964) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 1071953479075741744) (lf 4630618117)) (node (lf 57727112224777) (lf 1008916278633300040) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 7084369473998944649260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1004400585250062384) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794827) (lf 3424599) (lf 1062940778772758566) (lf 43432789794827)) (node (lf 129754184655012) (lf 7084324422609508073488) (lf 129754184655012) (lf 129754184655012)) (node (lf 100344827939109294114897932) (lf 9298023806540972556346) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 1062924286097981448) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 918841536031588368) (lf 1044939574134423612) (lf 1237015)) (node (lf 16308953267) (lf 6863008534118911098904) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 9372081009808703979598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 106113677910169) (lf 878304193461829676) (lf 106113677910169) (lf 106113677910169)) (node (lf 11658900736126696767532) (lf 8265006123018195828766) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1728667) (lf 1004417075643023374) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703836) (lf 129749620293644) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 7010510435711887654948) (lf 11208302727)) (node (lf 792726454291169416) (lf 1008919577168183374) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503794375) (lf 7527172396562072010796) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1004407182454145074) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600770206283894702214) (lf 3260777) (lf 8560081977201117233194) (lf 7600770206283894702214)) (node (lf 16040419471) (lf 7600923328666862616592) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 9372080998813587701818) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 738665109706276872) (lf 16980484325) (lf 16980484325))) (node (node (lf 31337759285257) (lf 774708756306296856) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796967) (lf 8265006119719660945432) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 122604673794056) (lf 1777863) (lf 1777863)) (node (lf 16980549861) (lf 91270202834956) (lf 16980549861) (lf 16980549861))) (node (node (lf 1466531) (lf 1144021519279570988) (lf 1466531) (lf 1466531)) (node (lf 12953575611) (lf 9371954882630858309662) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 14966587448) (lf 14832804045) (lf 14832804045)) (node (lf 8389402689) (lf 1099008059235991564) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 79791760605864921497911300) (lf 3195197) (lf 7674638258362913259556) (lf 79791760605864921497911300)) (node (lf 15772115115) (lf 1144037461594194016) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035269) (lf 9372080991117006307372) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 116011227922492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417992841) (lf 3277173) (lf 8707718980185845383210) (lf 88520417992841)) (node (lf 1369129474381414440) (lf 9298086833846011674640) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53331750412305) (lf 8265096213702441074752) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958123) (lf 8781397851398063046664) (lf 1958123) (lf 1958123))) (node (node (lf 1269899) (lf 774708756708950046) (lf 1269899) (lf 1269899)) (node (lf 1107989974220062870) (lf 9371900836136794882072) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385241) (lf 122606955347980) (lf 5973385241) (lf 5973385241)) (node (lf 16510779624) (lf 1044925280483049484) (lf 16510779624) (lf 16510779624))) (node (node (lf 1368103) (lf 900827140340645946) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 9371765736944066543656) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 950356289538883622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 936826793187835918) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1062939682751217700) (lf 1204363)) (node (lf 57727112241189) (lf 954868685058244672) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624206496) (lf 7822338313941447966760) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 116009885728810) (lf 1925351) (lf 1925351))) (node (node (lf 11476885643) (lf 3457357) (lf 8560226089090658467876) (lf 11476885643)) (node (lf 59927477723173) (lf 9297870661063897497616) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893197963) (lf 8265069186607118663734) (lf 13893197963) (lf 13893197963)) (node (lf 15638012073) (lf 1071984269629177960) (lf 15638012073) (lf 15638012073))) (node (node (lf 1243039678052057092) (lf 756694357259911184) (lf 114354578489400) (lf 1243039678052057092)) (node (lf 11879686289) (lf 8264898033328603856920) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 9371873843126332932172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 130857723297968) (lf 882780298319200264) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 88521357615247) (lf 819747502097350696) (lf 88521357615247) (lf 88521357615247)) (node (lf 102816351084699) (lf 7084369466302363254814) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 134154579509260) (lf 1007643) (lf 1007643)) (node (lf 8389615677) (lf 801737494051029004) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 114359947362360) (lf 10000343173)) (node (lf 57728185999369) (lf 1144024267454660680) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 9371765739143089799212) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 122607358148656) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3391835) (lf 1044926379994873894) (lf 87420906365067)) (node (lf 16040468651) (lf 6863008529720864587792) (lf 16040468651) (lf 16040468651)) (node (lf 130306960662733) (lf 9371846811632964010042) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 7674485120582419595272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 954870333050617872) (lf 1062957271447273532) (lf 3691241495)) (node (lf 8929061901273685835922) (lf 9371765728147973521432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 9372081019704308629600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403390463279188) (lf 8781695088973470040072) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 15100813465) (lf 878307491996762156) (lf 15100813465) (lf 15100813465)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1004393986301149204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523735103) (lf 127550328635404) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13355835527) (lf 3195187) (lf 8781397866791225835556) (lf 13355835527)) (node (lf 1044931881915957384) (lf 1135020364117164099) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486430125394151096454) (lf 7822338316140471222316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 1071972721737187378) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 3195245) (lf 801734196187250730) (lf 44531361898509)) (node (lf 16040583311) (lf 9371810759746200797200) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967695) (lf 8265042170506912530496) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484269) (lf 8560027915313891016712) (lf 16980484269) (lf 16980484269))) (node (node (lf 10330573028832560988168) (lf 864780748853870616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93694038668630720082395158) (lf 8265042148516679974936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023635) (lf 1004417075240370184) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 10737909772) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773348923201055662114) (lf 900827140072210486) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691372703) (lf 7084324435803647606824) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 1004393987374891044) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 87970460172302) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261111943) (lf 3211583) (lf 801730897652367396) (lf 110512261111943)) (node (lf 33538393350187) (lf 5829855753602429288464) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035209) (lf 9297996782744185028662) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 127557509644348) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 97317584773257) (lf 3219847) (lf 882802288551723056) (lf 97317584773257)) (node (lf 11215908654132547092496) (lf 9371900831738748370960) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750363153) (lf 9371954901322555981888) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718415) (lf 7010528434717234380808) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 878307491057238046) (lf 12550627475) (lf 12550627475)) (node (lf 31339772715033) (lf 6346436652957855711262) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 122607492284428) (lf 15101272277) (lf 15101272277)) (node (lf 16376463576) (lf 765703198936973324) (lf 16376463576) (lf 16376463576))) (node (node (lf 10847144912192706764834) (lf 927848738104918074) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1581121) (lf 7600896320263237877800) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 122606687027238) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260685) (lf 7674728318260832927758) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155659) (lf 3326223) (lf 792714902304587796) (lf 155659)) (node (lf 11342766215) (lf 1135014320964337722) (lf 11342766215) (lf 11342766215)) (node (lf 4362592313) (lf 7527136365566029725736) (lf 4362592313) (lf 4362592313)) (node (lf 942181) (lf 1004410480183771174) (lf 942181) (lf 942181))) (node (node (lf 110512261177481) (lf 3227973) (lf 1044925280483213348) (lf 110512261177481)) (node (lf 59926403964965) (lf 7526956208386795044880) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 7822284278442500816950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257833) (lf 1004410481794383934) (lf 15638257833) (lf 15638257833))) (node (node (lf 936845489248256136) (lf 3506559) (lf 936845484885508144) (lf 936845489248256136)) (node (lf 12953460905) (lf 6346391613663047041048) (lf 12953460905) (lf 12953460905)) (node (lf 114912858284177) (lf 8265069196502723313736) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040960233) (lf 792708305234821128) (lf 16040960233) (lf 16040960233))) (node (node (lf 120957017735316) (lf 927848736225869854) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638710399027) (lf 9297915704756752678942) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843417) (lf 116011227922444) (lf 1843417) (lf 1843417)) (node (lf 17114833147) (lf 792726996127137804) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1089541) (lf 3408159) (lf 93469226270762) (lf 1089541)) (node (lf 57728185999399) (lf 1135014321366990912) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 9298086847040151207976) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 950373881993625642) (lf 1925283) (lf 1925283))) (node (node (lf 9887797105876965343236) (lf 3539279) (lf 765703200144965670) (lf 9887797105876965343236)) (node (lf 130303739125925) (lf 7084306408210998558736) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 9371954895824997842998) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 765686706262343688) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876933) (lf 837759150552727568) (lf 1062953972912341048) (lf 10268876933)) (node (lf 63225878470707) (lf 7084324427007554584600) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728659) (lf 9371954907919625748556) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 7231979435594699227144) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140627843104910) (lf 927848736896958504) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004372998013082) (lf 8264979101420431556638) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056413) (lf 950352989393338382) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 1062946276330831884) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 127554087092284) (lf 13221798021)) (node (lf 97318121824393) (lf 954875284275494988) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 7379562415175108132908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1062965522348212272) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671497359) (lf 3473761) (lf 8560226090190170095654) (lf 10671497359)) (node (lf 16040583345) (lf 7084387473004291375120) (lf 16040583345) (lf 16040583345)) (node (lf 1062970472298815690) (lf 9298086856935755857978) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 110016824868412175078228012) (lf 855771899257929736) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159251) (lf 1134986279256612880) (lf 1062977062656868412) (lf 12282159251)) (node (lf 11946721428) (lf 8264979098121896673304) (lf 11946721428) (lf 11946721428)) (node (lf 679959) (lf 950350789967396872) (lf 679959) (lf 679959)) (node (lf 2007283) (lf 936826793187459084) (lf 2007283) (lf 2007283))) (node (node (lf 303139) (lf 927836092177694764) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 9371864810638310735902) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 1044957719029415956) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443547838) (lf 1062953972912341004) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 40133852209159) (lf 3211577) (lf 7231889378995314442276) (lf 40133852209159)) (node (lf 10994736873683535806474) (lf 1008922877850550356) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729259970569) (lf 9298086849239174463532) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 122608700391480) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 3244399) (lf 882798990016872490) (lf 44531361882121)) (node (lf 1071961176328683662) (lf 9371846788543219826704) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092016033906830) (lf 8265060184905422045248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 747672308692598792) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 927848735823216664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841255) (lf 9298077831044803428376) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 122605478772748) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 747687700647411724) (lf 17114783987) (lf 17114783987))) (node (node (lf 95119098552453) (lf 1135007172595253302) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325111) (lf 8264916056523206393896) (lf 12819325111) (lf 12819325111)) (node (lf 778271) (lf 116009483075620) (lf 778271) (lf 778271)) (node (lf 3285391) (lf 747675607495917582) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1062930883168141332) (lf 1204357)) (node (lf 15503646887) (lf 900827140743299136) (lf 15503646887) (lf 15503646887)) (node (lf 4362575921) (lf 9298023796645367906344) (lf 4362575921) (lf 4362575921)) (node (lf 942187) (lf 1098994318696153126) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 3408201) (lf 936838887815741476) (lf 7379454317793297612932)) (node (lf 33538393350181) (lf 9297843639466133225488) (lf 33538393350181) (lf 33538393350181)) (node (lf 7181279307) (lf 8265042165009354391606) (lf 7181279307) (lf 7181279307)) (node (lf 15638241481) (lf 1004417079266902084) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3342721) (lf 1098975073886765104) (lf 12013707411)) (node (lf 1581233) (lf 9371657641756916432920) (lf 1581233) (lf 1581233)) (node (lf 14027432137) (lf 9298113886230101524552) (lf 14027432137) (lf 14027432137)) (node (lf 16040927409) (lf 8707655911099364409352) (lf 16040927409) (lf 16040927409))) (node (node (lf 14765260948) (lf 1008893184392585246) (lf 14765260948) (lf 14765260948)) (node (lf 67624059232307) (lf 7527046288075924013086) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777817) (lf 116012436029452) (lf 1777817) (lf 1777817)) (node (lf 17114816755) (lf 855777391849848844) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 855780696961564720) (lf 4630585349)) (node (lf 57727649128485) (lf 927851485340483656) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 9298167911833444024360) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1071979318270083114) (lf 1876069) (lf 1876069))) (node (node (lf 17043571204107) (lf 3473749) (lf 8560081975002093977638) (lf 17043571204107)) (node (lf 1062946280693907620) (lf 8264898028930557345808) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 7600923351756606799930) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 855758700151930888) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220741) (lf 864770297789153296) (lf 1062963868517138488) (lf 1220741)) (node (lf 11289920815357025861650) (lf 8264916047727113371672) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762089264516544363790356) (lf 9371900865823608832078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 7674728314962298044424) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805829777) (lf 1135014319756378152) (lf 10805829777) (lf 10805829777)) (node (lf 68723570860077) (lf 7527136360068471586846) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826971) (lf 116008006680590) (lf 1826971) (lf 1826971)) (node (lf 139105000128748) (lf 4026990604) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 6494001601647080685604) (lf 2617368583)) (node (lf 128104984289445) (lf 1144026468625399884) (lf 128104984289445) (lf 128104984289445)) (node (lf 4899528711) (lf 8265006130714777223212) (lf 4899528711) (lf 4899528711)) (node (lf 15906676933) (lf 1099000916437008432) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480967) (lf 3178857) (lf 792726996932493354) (lf 10671480967)) (node (lf 16040419495) (lf 9371783738148436525072) (lf 16040419495) (lf 16040419495)) (node (lf 44535523139655) (lf 9371900854828492554298) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726061) (lf 6272631650169745866760) (lf 15906726061) (lf 15906726061))) (node (node (lf 6715326495144419672198) (lf 1144021517400522768) (lf 8560226103384309628990) (lf 6715326495144419672198)) (node (lf 16375906452) (lf 7527136356769936703512) (lf 16375906452) (lf 16375906452)) (node (lf 103367511432038938879508502) (lf 116007603994632) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2072821) (lf 81367887151116) (lf 2072821) (lf 2072821))) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 9298113863140357341214) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 122606956314666) (lf 15101305037) (lf 15101305037)) (node (lf 8523849825) (lf 1098986069003108364) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 40134926016521) (lf 3359035) (lf 8781415881189735350308) (lf 40134926016521)) (node (lf 11611234443) (lf 1144030866671910996) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527523827993837576) (lf 9371900847131911159852) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 130856849883192) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3178869) (lf 1071950177185005610) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 9371864802941729341456) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523155985) (lf 8265069192104676802624) (lf 44535523155985) (lf 44535523155985)) (node (lf 1648386740300070990) (lf 7674593206973476683784) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 3959676955) (lf 1135014318682636312) (lf 3959676955) (lf 3959676955)) (node (lf 1107989974220161190) (lf 9371873814539030609944) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 116009617113100) (lf 1777753) (lf 1777753)) (node (lf 16577896681) (lf 90163980304396) (lf 16577896681) (lf 16577896681))) (node (node (lf 11611185285) (lf 864793393975787578) (lf 11611185285) (lf 11611185285)) (node (lf 17114325179) (lf 7084369471799921393704) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975)) (node (lf 3547567) (lf 855761998687174670) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 90170691387428) (lf 1204359)) (node (lf 26940786663461) (lf 927847087293972544) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953567408) (lf 8265042157312772997160) (lf 12953567408) (lf 12953567408)) (node (lf 1990885) (lf 950357389318963242) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3342667) (lf 1098968476816998436) (lf 2885787659)) (node (lf 59927477755949) (lf 6862900443329807499280) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772262603) (lf 8265060179407863906358) (lf 15772262603) (lf 15772262603)) (node (lf 1908937) (lf 1062965524495695952) (lf 1908937) (lf 1908937))) (node (node (lf 46730922074131) (lf 878285499884830736) (lf 9003074054247129382960) (lf 46730922074131)) (node (lf 11879686313) (lf 7379454317788934766616) (lf 11879686313) (lf 11879686313)) (node (lf 15101206729) (lf 9372081006510169096264) (lf 15101206729) (lf 15101206729)) (node (lf 15906513073) (lf 1044909887320424456) (lf 15906513073) (lf 15906513073))) (node (node (lf 10551960982613777399822) (lf 1144021518340046878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 9297933719155262193694) (lf 105015911276715) (lf 105015911276715)) (node (lf 679963) (lf 129756532932620) (lf 679963) (lf 679963)) (node (lf 16846250171) (lf 1062942977795899404) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 10737909816) (lf 2483200005)) (node (lf 31339370061833) (lf 1008916280780783688) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115943859833552900) (lf 7527091331768779194412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 116010288349232) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 3473751) (lf 855775192826740774) (lf 43432789794823)) (node (lf 11879669927) (lf 8264916043329066860560) (lf 11879669927) (lf 11879669927)) (node (lf 130306155323595) (lf 9371810782835944980538) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 720654014831771656) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 927831143100301328) (lf 1062953972912341052) (lf 2080579607)) (node (lf 16308986035) (lf 7084369463003828371480) (lf 16308986035) (lf 16308986035)) (node (lf 8117540287063797563540) (lf 9298167936022699835476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 8707800026287440527368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 106113677910161) (lf 864785690750451747) (lf 106113677910161) (lf 106113677910161)) (node (lf 1423205656265465914) (lf 9298023791147809767454) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2056395) (lf 1044957718626762766) (lf 2056395) (lf 2056395)) (node (lf 139104597410012) (lf 104457765879820) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 7674593222366639472676) (lf 13355786375)) (node (lf 1044931881915957412) (lf 1008919579315667022) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503843527) (lf 8265042159511796252716) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 950367285460631602) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3309929) (lf 8707655929791062081578) (lf 1187857)) (node (lf 12819161231) (lf 7822284257551779889168) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 7527172407557188288576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676941) (lf 7010501413119470108680) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330573011789929414664) (lf 878296495538143256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638441930791) (lf 9298023787849274884120) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 1004407179635572744) (lf 2023641) (lf 2023641)) (node (lf 16980549845) (lf 93469226123276) (lf 16980549845) (lf 16980549845))) (node (node (lf 1351717) (lf 878304194132918326) (lf 1351717) (lf 1351717)) (node (lf 106115691405471) (lf 9372080983420424912926) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353237) (lf 14161281084) (lf 16980353237) (lf 16980353237)) (node (lf 211114554818624) (lf 738678309348737038) (lf 211114554818624) (lf 211114554818624)))) (node (node (node (lf 84122371432583) (lf 3244349) (lf 8560081973902582349860) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 1144037463741677664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 7084387493895012302902) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 122608297689148) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015049) (lf 3252619) (lf 8707908131370195288106) (lf 97316511015049)) (node (lf 1369121227708629008) (lf 9371873810140984098832) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53331750395977) (lf 9298113881832055013440) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 6494019600652427411464) (lf 17114718439) (lf 17114718439))) (node (node (lf 1532059) (lf 878296495940796446) (lf 1532059) (lf 1532059)) (node (lf 9076653868811560468630) (lf 9298167903037351002136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 116010288283660) (lf 6510288969) (lf 6510288969)) (node (lf 16510779608) (lf 1062939679260966924) (lf 16510779608) (lf 16510779608))) (node (node (lf 30239321546759) (lf 918836589504331834) (lf 30239321546759) (lf 30239321546759)) (node (lf 140200551833759) (lf 7084387486198430908456) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890896033) (lf 1004399485067329574) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 1044913185855340558) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 792724804620124198) (lf 1335435)) (node (lf 31339370061863) (lf 954870336271843392) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953452704) (lf 8265060171711282511912) (lf 12953452704) (lf 12953452704)) (node (lf 1990887) (lf 122606955495466) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3359055) (lf 8707800041680603316260) (lf 13624500363)) (node (lf 59926403915789) (lf 9371657637358869921808) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634004080183119200394) (lf 9298086854736732602422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1099005866588143720) (lf 1925227) (lf 1925227))) (node (node (lf 1243039678253408260) (lf 878294295977984016) (lf 127550328635448) (lf 1243039678253408260)) (node (lf 12953460905) (lf 9297915701458217795608) (lf 12953460905) (lf 12953460905)) (node (lf 696403) (lf 8265096220299510841420) (lf 696403) (lf 696403)) (node (lf 1071986469257216176) (lf 936823494652952584) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 88521357582479) (lf 837761900606865448) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001260109995) (lf 8264961087021922041886) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 134155384815628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389566573) (lf 96760781733900) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 127554087092280) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 1144024269602144328) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8412670172896167502018) (lf 7084387488397454164012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 1004407182319927344) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3318163) (lf 1062940778772791334) (lf 9731956875)) (node (lf 12819243175) (lf 7084369458605781860368) (lf 12819243175) (lf 12819243175)) (node (lf 130306960629957) (lf 8265060181606887161914) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 1008895936393117712) (lf 1071964470836232252) (lf 10671562903)) (node (lf 12013838485) (lf 7084387477402337886232) (lf 12013838485) (lf 12013838485)) (node (lf 729171) (lf 116007603634184) (lf 729171) (lf 729171)) (node (lf 13724936101522781798484) (lf 87970459795468) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12953329809) (lf 900814494413422636) (lf 12953329809) (lf 12953329809)) (node (lf 35738356244535) (lf 9371846796239801221150) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 950352989795991572) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 129749620326412) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 6494019616045590200356) (lf 11208417415)) (node (lf 1044931881915941000) (lf 1135020368882270286) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 14160461880) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3260781) (lf 93462515351594) (lf 26939175854089)) (node (lf 1071961176731369638) (lf 7527172381168909221904) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092566125297862) (lf 9298059838636526469184) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 8707601867903835865096) (lf 15906480301) (lf 15906480301))) (node (node (lf 88520954929289) (lf 878307490654584856) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123407855654) (lf 9298059816646293913624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728663) (lf 1044957718224109576) (lf 1728663) (lf 1728663)) (node (lf 2023667) (lf 104464342564876) (lf 2023667) (lf 2023667))) (node (node (lf 88255274378863047984037892) (lf 918841538581725238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117047) (lf 7379472340983537303592) (lf 140200686117047) (lf 140200686117047)) (node (lf 2072797) (lf 950352990869733412) (lf 2072797) (lf 2072797)) (node (lf 3219847) (lf 936836692953399310) (lf 3219847) (lf 3219847)))) (node (node (node (lf 84122371432581) (lf 3244351) (lf 90163980468260) (lf 84122371432581)) (node (lf 26941055131661) (lf 6346364587667236257808) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 9371783759039157452854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059530792) (lf 127558314950716) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 114909770817673) (lf 3391869) (lf 1044931877552980016) (lf 114909770817673)) (node (lf 11879686313) (lf 9298167898639304491024) (lf 11879686313) (lf 11879686313)) (node (lf 114912858317001) (lf 9372081002112122585152) (lf 114912858317001) (lf 114912858317001)) (node (lf 2089199) (lf 7231889363602151653384) (lf 2089199) (lf 2089199))) (node (node (lf 12550627467) (lf 900809546275553310) (lf 12550627467) (lf 12550627467)) (node (lf 35737953443865) (lf 6862945487022662680606) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 14160429068) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 792724797103849484) (lf 2056315) (lf 2056315))) (node (node (lf 10847144904496058220550) (lf 954870335869190202) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356260921) (lf 8264979106917989695528) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013431976714698912) (lf 116009617293350) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293453) (lf 936836693356052500) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p31315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1e0e68437000a3c2c78f840b054e23c4780463980c215b221bc437008e109c0028f0b1e3e102c40a8f3b1e6e1e9462e81f10c721b1c25084470e7a14a42bf873b067e3c443948aa30e7d1cee6ad919e8d8f00147858f1f0816205479d8f370f4a18e41dd887710f21f8c3f388f311be1b1c307873a886f3c7c40a8f3b1e6e1e9431c8eb31e5e12b421b87e711be1b2221bcf2f1d663cdc40a8f3b0c7200147858f1f08161e9421b8ebf067e3c4439488f50e7510de256803508461e9431c852b077610dc443887698bb3c7c40a8f3b232e236c79780431d7e14ac62e48f18716466c47883b4954723cc3f188770775236e00281cf03e6192c328872490eb1a8c0e58097095a236a40acf1f1d662a8c0028f0b068a0d0475f8f151e2200c420581cd021a0ecc439887510ee1f6c3ef87e310b6215c40a867d05ea0df408d4aa3a31e3acc0028f0b06823c54788840b070e3ca416882cb1d7a041c77780db043e0d5455183db154d46be47e8856a31f00147858f0103960d0478a8f111e3e3acc205838b2329236e46d826691c7463c13347ed8fda238a8d6c8fb107946ae3f18840a33700148cd8f0aa3530bd48d3c83d11f621528d2c40f05e9466e759809704fe098a244c83f048323f442540058912001415f8f28800b12248cd82410009466e0e5887e848321fc08ec3891e3d00160028ebf023a122412091971e5e466c79d852b0c7e3c5478f83ff0f420edc3a0c8770fc623cc3a0519b8912001475f8f1506823acc7888f1f021a0e1c1a983ff0652216c3ed887307660a2443fc2b71e0112262448f1e8cfb043419444898cfa3ca42448f3b10fe0e1c1a08f1090ff3bbc33e8f2923363c0478a83ff06ae072415e82bb1e723af4330804f040621043f1887f07a71ef41e948618fce21828cdcf150cfa3ca41ff8eef03920e247599195812e0a241d9826311e323bc439467d9e3e19f415c8f0105123aca46ec30b061e2f7233ed189233646542448f3b1dde047478a83411e220d541c58c3507ce30fa244ceef000a3afc08e87350cfa3c7c2448f35049e465c797852b0e2a3172244cf1f0f423c5431982270cbe122433c473d884e011c32b84428e4f109c02386570889122608e8f150c660d5c79484891e22001475f81cf11a21f7c43a88dd11e21d0439d85290a56183c3938f2f084e011c32b844709423c7c39e8f370d8e0a2c8cdc2b91e011cf678f83511d6646241db83bb070a0a2419e8f01003a1ac413b467d9dde001475f8f150e7a08541278f350c66197c8cd85290a563cbc21380470cae111422f867d11aa1f9c43491890701466e777873d049e3cd478a8633042a3c7c8c4838110ce1f7c47887a10e811cf608e8f15232e3cbc31f873d1e6a197c113919b234720f43ed88cf0cf1466e78a82270cbe205e0e481fc8fd71fac40b473d800a3afc08e91971e5e14ac39e4c5d9d663cbc6ad8f37098a12b41508c5d186f176429e48ef91f6212239ecf1f1d663cbc39a87151e6e13143d284ad0542318462e85d90f6d12260e480051d7e047478a810d0e520d54196885b0fb623bc24491971e5e18fc295873c89133c541aa81c90e52001475f810d065a21743ef883f042a093c79a865f03f9001608e81cf0086122479b865103e6093c19f83451e6a3c7c7888f3b0c661e8439481cd000a3c52244ceb323363c04021811d1e2a0cfc1a28f1f1e223cec15087a5039a1ca431c8c37232e001610a8241049e3bbc79a83550e7623bc3ed883d10b61224002832c986f3c4435f811d1e2a073c79784c5095a468c0f98241049e3bbc1aa8c370eca0dcc2ac8778a347047478a864b03da3cd45f08227233b0adc777519b812e0a348ce8f1e899715641ba44c58996169426248e1a2ee063208ed19b1e5e195c1548f371e3e3acc1518f0103de025c3518279233a3afc08e8f1106823cec31c8f3b0f4a3afc01880970d4609e46ad91a30d8e02a447087ff917e1ffa8d1c4270942110c22391a18afe467e2ec8538823b00c4213809703960e2c086826910921f6c3fb8811015204742508529088d467635181cb067e0d147888f3b071618e43d2872904d221243ed88ef0e75466e75982a31e02025c1548f370d46072c78f82790c7612b401a919b1e220e2c134918fa31e21228cdc03508460cfc1a08ebf1e7614ac054843723331fec443c8f7110d463e3ed918ea32f073c023865703e5465620a8ec8a32723dc41a51918d76027c13b518f8fee02a246dc6c3109223ec46d518d9012462e4828824a29f453c2019140a3133c7c2068f14a30f013432f81fea30b17a42fc87c50b6e137a8c1c8ed1125030e06181a2a303088c10b8edca2ff17a48bec5870bf9068e0b881a2a2d717ac8b5517b8392071c0e5904c9b0f361c6c4856ca2f31e5c3ca862c8913197c10044838912155424146b5884e14cc32984468d671ad435985bca2ef05cc0ba8024a2eb230c340c901115519fe34086030cfd12c624684b0a2e71e2c316425b839e074412d5171825a059a8b7c5eb08a6125427f84e0a2db09b41d3516b88a613928b4c7930f91459e24a84c0a2cb05748b1c825120a206a1d1c82d1192241a1d0c3a30b760e828b0c65d0d4e1baa370c14502f206aa368c6d10dc218b28afc17b034945761e29158a2b705c40d25159827a06528abc1cb071209928aac1c703bd) (ReplayFast.packedGroup 6 0x356c6ae82490e5e3c7c1ff8c3517ba0df41ab8233164e3bbc79a858f0cd6084c161806100be3ce42b687610f7a314a131cf15000a3b6c0e382191dde0b0475e809904c51cbe19883d284930f4c1c280051db6071c10a91cd1e020924777887f10c9092610a91cd1e020f4c1c280051db6071c1248f350c6e0b0c8d98f3887a73ca408e8f1507a6085478f83ff237a475441888fb107a0c1c61f838923ad0f4e3978f29023a3c540028edb038e476c10c919d1dde3c041608ebd01323c7c1ff91bd07122c94131837d10960b0c47e8f3910fa0f4a8edcf29023a476c7808f1f237a0e245ed51dba39a47668de8f1e90ff23ec41891d48e5f3ca478f91bd10fe1cbc78091cd233b3c540028edb04324672397d1bd1e2a0ffc08e80051db6071c6ad8d5d07122f6c10c82331dde3cd433582c11d7a026413182c310963ce447e887d0e5e0d441e9472f83aa084c00b806100be0cf42c7872f0ad921fe1838f1f237a3c5479483ff023a30fc1c48f0110fe08548e6d1d5106223ec41e91cc90ff3c5408e91bd07fe001476d8bdd187e08641c4887f1ddd234e46981e2a3a7474c75e51cda39a3c528ebd1cd1e0146c635391b0a36f3ce475e91898d4e474a08ed1b71dde0b0475e91891e0202648db8eef1e3e0afc08e51d5800a3b6c0e391d4823b09e40028edb038e3ca41c48263109223ec08e8eb2a36f462478082791e2a001476d8219236e0b1475e91c7809e071c8eb81ff0c06182c0ee91c723a5475e0e3883d107e23ec47e88311096077430291d2a36f001476d821904f2071c79483571e3e46dc47d883123ab23c40ed51858aaa155c8c2487991d221e28e9c09904cd46c633091b0a3a3173429c51cf8b161a743bc51899d663c7c13c82a51e6e1e8c0028edb038e18f40198f1f03c620d447b887723120eea8e6c0051db60adc15c8eef1e5208643f751cb8bbe1ec28e4c5d70f6146de41e8849236d455e0028edb0506071c8ab82631e7202641648ebca38f23bc41851c5a35a20c28e1c455090d470610e8eeea37f0a1475951bd800a3b6c8ddc29b1d6546e60278202a36f0e2413282630c16000c10151b58cce18b28d9c6a704ca213447b883503b9455e353915691e70a4475948f1800a3b6c469c0331d65221e04a80db01492196424883d04ca098c305800303fd1f8e41a88f710ee0eca08ec097000a3b6c01981c710620474133860503c5047641880051db600cc0e3884d0fc6217c08e8eef03b61f6e10c8f14823b20c40028edb00663ca408e8f350fb63c4433581d1000a3b6c0e381e30c5e18f432086431e6e3cec797872d084e2056367862c8fb720c40028edb0066071c1c881e30c0e0cac351c3531e29047641880051db600cc0e3863703c500c60308212800b3c7c0028f0b1e2a102c351811d0c16181401882451e6a205410a800510ca3c2a0bfc7e311a619e208ec0310d46091479a87db0cba3ce478f811d02fe3ca23bac7750aae1df23edcf1f00621a8c1228f351e2a205410a80051e16102c3ed83411e7618cc432c2f50cf21f9e42c87df91ee234a0bfc2d90d4504763f38f01023a05fa3edc7e71e023c441c5817f806200147858f1508161f9c78081cb102a085413288f1109105f60bf817d00491b1e0e5838908024652351c7e71dde3c040e588150062085478a86c70d463c441aa81fd107e1f7c425885d1e3e0e2c443860f04c91a8e0028f151e1623cc36387e71dde3c0440a8031042a3c7c1a08f3b10ca3cdc35187a523621f6c43983ba90cb00c4002825d0e0e3ce40028f0b0fce3c540188865102a08547808eef0d8e1a9c47891b1839620f442481ff231f000c1334865800a104478547f991fa1fe2363cf1f1dde198479c860b0fce3c040e588150d8e0994133811d0132463c79446c7800a3c2c78a840b0d8e00c410a88490fb621941c046c78fce3c543058eef0cc23ce41ab8f291e02072c40a86c70fb621241338099231d1b1e78a8eef06aa3c4478f83411e7621cc0028f0b08162054363519b9e72463e16e8ebc98bb0e2c78f4aa38d4e3ce247ac87307651f663ec80088fcf00147858f150fce23ce2058f1e8fcf23cc79487e7039223cc7948f15102a00c410a80051e160b4475e91a90ff923c63ed88f091e723cc3ed883d1e2a00c410a80050fde3bbc12282cf0e4523ce40a8031042a001478588f190aa0bd246fc0db05e5236e1c283b31e3d221e0e4835506551ff63f7804f1e521ff40ff485b907a23ec42a82f28fbb1f740044823839207f40ff835b009e3ca41688ebc902b00143d7c7af1e151ff633082d31e711fbe0e4835703fa07ec330804f1e720b5475e47e785963bba25cc4bf097216f2018c0051e1600c43d7ceb3052a3c7a3a0c8fb10b51cfe0ae87ef104500c60188f148e7716dc263460990be23dc42644378f5e169c3db40319e3e205479d80051e16102c759843700621814304863f1e5e465c1538f01012e099c42487db10e63c7c79d86c78f420eea018cf1f102a3cec3d0803080bb01742b64031886e194475980051e163c7c20588151e761b1c39d88db054e0cfc7808ebf0396025c01883bb10e621dc43c87db0fc61f9c42488f30ffa099c054860f09421cfc294852b1e5e111e21384468e7700147858f1f0816205479d804700863cbc75f852b0e820eea363c8151e221b1c46d80430695)) (q (ReplayFast.packedGroup 6 0x17f242fc1270b0e2f9c42f87d517d21e1c3d84b7da2c60562588c13710952a860d7915a90bf2f9c2ef885e905b20b45be88ab8ec217b41fc80938dfe1f2a048c0910016024a416c761105a21963c388ab17d11ebe34687ae905b2a844328b11105a2fa43b088ab824e1f543bb858717cd20b609b85e70ec217b409387c7077a20b4412890511821ec42df85d10bb62f9c5f084fb04c520b62f3884b033220b45ed48658b1e1d840938776905b17b40598be307de1c143e641d98cee1dea093c8ab0e9e2fa40938beb105a2f9c2c3886517ba07643b085ed1332266c29485d3036607043a387510bf62df45508d5b0f5e144c28b85090f961f145f08bdf087e2f8c3c98791085e02cc5ed86e5075a1c741628ff2987f1bc45f2c7470ea218b25ecc7610bda30fa416c82d10cb07640938beb0ec217b44cc899b07b22f6c43287cb0f8a0ef420a83e507be1cac3c38b7d17b22fa42f3816f22b2209442481bb120a2f9c58888c10b8a15e42fa84e90e46191c3d7486583b221940d88b7c90cb049c5f583d917b607644cc899b0bce21240dd81bf17ce2c44550813710ca209448288c10dee1bf437886a317c62fa427a85c504c521960b785e7032602cc3828be283b3049c5f585ed03b221945f341d9824e2fac2f68be5077a3afc5be8eef17ba0f041e28bdb03b22f62780c33107413bbe5f283bd08312f965f28b7d1d7f3afc416c82d17b93afe0938beb1d7b0f9420c4be58e9e2fa42e2812717d620b45ee83d917b605bc2f087611332266c3a987470ea22f9420c841f0ae20f7c5ec9159104a241446085f50f5e0c8c3bd8aa10b1613f45ef4d5d8bbe1eca6adc6f10dee18b262ec58f02c920b63ea882c987f1e1c2ef87b30f8a1aac37b86a29547241446049038bde0f740a581a48187052406147fd837a219a093c82d0ffa049a47fc76511e7162c34b877a8ffb21243fe8be6909317a42c3884891e3241448148e38d2e1c9246dc78d11a7176c36d87b291931d940a588ad86620dc2424c1c3109122ae3a98be487d70fac0ec41278fa22f72090c127024200923edc5e90fb521fe2f4884890cf17a4432c5d322f9217e3ea8be890bb240447f484b8bce0f040b781949093174c2fe484188e620f645588359202223a416c74f17d1208e47c88ac8ffb1d3c3e78be88fdf22ac480881c87b31e4c3b085ed07b21f1a3edc5870c791ebe3b085ed0d0618b43c886f10f891ad62f687870ec21bfc3e246a38e861d2c3164673919220b231ec5d10bf9181e03280f087a72094482888287231d841a9c75304d716043bb42638af217d20efc03b03bd07f62ea84390a6d078e33986710ad907663c9876d0f8d00c60e88673006104760028edb023a3c2c4798f1503b23ca408e8f0b1e3e10040308f11000a3b6c1a9822b23aa20cc47e8867070104760028edb03c6047431e86371e6e1c5479a41e383b23ca40308f11000a3b6c0e3860b03c63bbc1ad81fd1e720af41648f011d7a0e440278203107e23f442591571e3d07f60308f1103b23ca40fe83871e3d07f60028edb038e078c777860b00c23c440ec8f2906b61a9c78082bb1d7a013c101883f11fa2174307832a83c70adc1618aa31e0104760ec8f2900c23c4408e86a303b23ca40308f11000a3b6c0e381e31e720af416182c91e023bbc75e8391009e0264135884d11ee21043ed81fa83c718340ec8f2900c23c440028edb038e198477782b705823c0475e8391013209ac42688f710be0caa08ec8f1000a3b6c78f91bb00c23c440028edb03b23ca41c381c703c620c447d883d1092099408e8f011dde0aec1ad91b91d7907660028edb03fa3c048df81d883fb07f40028edb05720b2c78582171ddd07660fe80051db6071c0ec88f7109a098c78582171dde0b6416b91b683b3076441a80051db6071c46941d990be018478880051db6071c30381d91d7e043462e832e83b3001476d86411e76190c79781fd03b218140e380450d6a1284759809711c507f60028edb038e07f477782bf05960b6416b8f0b1e023ce475e827b2312213447b883523a907f61e981fd1e02001476d91d5238e20c475e88fb05ba46c479c43d383fa3c0400291bf1db507f60308f11000a3b6c15c82d31e163ce43308823107a23ec41888f323a901860028edb038e3c540308f0b04561ebc1e9883111f620f44328eef03fa3ca43f78f0105a21ff475e47ef83fa3ca44328eef0f5e0f4c41888fb1e2a001476d80611e1608ac8d891c7233507f64328eef0f5e0f4c41888fb109220f478a80051db60184785822b038e0d5c3f781fd03f63c04305918e90fb162c3bb486590ca3ca43d783d3106223ec42480051db6071c16582d905ae46dc78047af80c21eba432cf1500c23c2c202887d1e020b3475e8eb31e2a001476d80611e1608ac432487d9e2a01847858405000a3b6c115827b07a620cc47e885705e9219614880db07a61f8e179872fa35e20ca1e9cf15000a3b6c0308f0b04564752030cf1f237a0182124c09d0b79018603082b91e0209248ea883111f621240308263858e2a8c0028edb038e0b148e9424980c23c540028edb04320afc7774061a3b2018208ec2b722ae3c02030c06107fa0f4c1c2811d1e3e1f8c8ea411d870a3c540028edb04323bbc15b8f0104c6212447d887307fa236a030cf29023a3c540ea80051db6) (ReplayFast.packedGroup 6 0x6928aec5e722b945a62c791f8a2b7072c8c440c38bde030a0d1c5ef03453b6e2f69168887f109c21f4445884e1112399c5250e65044e293811283e7073c0f9421383a2084a2ffc5e90bfd17f62f485fc8bf717a42fd453d8a4214f229bc5210a6d14ee290853a893f10ac24f4441884e1102221c427088513862f584e08c0317a4300445d8852117213bc1d304ed138e2f584e289bf17ac26f44e58bd61392273c5eb09cd1f362f687cc8f8b17b43e247c98bda1f2275fc0051db50cf60ea833c835317bc0d44c358bde456a0d2c5ef0349069e2f781a68f8f17b43e347cb8bda1f2a481c1b1120526663c391cc913f1d9c75f489183a64642370c5ef0dc1098e44882629127174c2f481c1133122462e985e9164e049c2c38bdb0bfa17ec55a81b309d201ac5c585e717d6463c2848c471892312c2bd844b091a02cc26b889f120a2234404881b08e203c411c81b3247e0572432c041098516fe33b877488df04540c34263989e2c9c09389b9137a11bc44982628a6b1e443c786f70f5e2f943ba4263989e2c9c0938ab500d626e44de9231188e024427e8ec31aa2071413187650ec21d8c3af8c3518a604e43e78f1118a216fc2e08c4d0e9a2192131d231188e15e42f089b9137a14d478882630a9604e44628c3511f2224423886770eea1eb43a8874718a21f3c62983f71ab61f2a29ac9b9137a17042e28c4d18a2160429a5231937226f42c586970ef61d8462987cf247a31428d8c14b22fb0fcc0d5c5ef035511be6278127137226f4237889386fa30d43d68c510f9e314c3bec7650bda1bfc1fa87ca88df26e44de877d188e01c42378c4d0b02176490f8c510a6a1d343b1875f10cb45f43ba446f8efa311c4dc89bd0b8211bc62987cf18a21eb62ef874f23621dd2237c5790bda1d84432815d1e22208427b84f10f5a23b46248c4b0aaa11244498bdf0ef610b433b846e8efb26e44de858b0d2e14643bd877d0aba158c2b387610ec61d7c23f848718a6194c020807b0f9e18b48bb8c510d96177c918523f826e2e2a29cc5810a7148f62ef858b0e9e1ddc3ba87b10ec61a4c90645398bb214840998538933717b44cd4865826e04e45c58865186948ee2d385bb031948e62858515189631242259237885e11b291ac5dd030d48ce0c9859b09ad141e2298507090d14e63a98538a2af1cd43b94f3982723c462bc85e102ba3ce413147ad89d213dc2788c491e22312a29ac5df0a421d348ab85350ee6474c0988649241a1eb42214b7d826e2df2918c6b30e3548be34b8772a45b1d3c3dbd1d30f621edc90648658bda0fdc432522b81fe0242914c7b7244a1eca913c5d90315489636591b28f6f1b543aa87b6a4471d84910c7cf18a5487e2c089b9137a1f3c62987610eee1dec3a287aea43b1cd43ba518f8bd2463a41ac44b096211b441a889aa4371d8490cc7770ef6485e3a387aea42b20f423552138bce04dc0ca521189e247c2907c81f02b948363c587890c59482e2dd87b4a41323e444851e7a3ce1dd2903c62d0d461d7c3b952038daa480a902c57b02b947263a791c8a4071b2c31652018ba22faa8ffc3f9239918f62f4863ca3fb1d948fdc74f0eed47e63b2877aa3ef1d3c3ba412d8b0604b28fad1e1111914be28f852ea3e703c444888f9101547c62258470a3df16048ab51ed839e0d228f5c7610eed3c2e1a48f0b06951fa600488bf0fd104b63ab812ca3d3191431651e78e0e10da1f5c5ed07d5479628f81150a61266e27484f509f6312c4cd8c489e17010c0f9488588a63c2a407c885101d478e40f880a9deb3cf4770821d1de94786482889ea3bf1e348eec74f0f61476e035806f1651455e290915683fb14840fe51d98ab215ac3bb51d78bb61eb636d87aca3a71d8c3418772a3a3086c78251cd8bda1d843e351c9886e47243bb51578e9a455a096c5210bae04b28e4c6d50d963cda8b5c50522d50dbe097802486db0db42b5836ea37f169c2d483a4a37b1164046407fa2ee061a03bc07f00ee00928ddc323083d468629091a090e3240443851b98a3e10bc2964863920a218a381c703236546de22588b1920a22c42a751b38ece1dac316519f8a42467a5f5c5e90a2e16142fd4be98bbe0622452c8ed11492f9e036815c97bb1d5c8e4499b8dfa114c24a84de9333146c2ff412d825a14e2481c171120520b629285bc824f2f744248be7024e1dd44168beb1332266c3e78be90bbe46c6341917d235f1e243d8519d8a1613928cdc7650eed463e2e785130bf545f634691630c5945ce0368156a09710bc82551638d961e2c3d651598bde45628afc57709fa17d28acc3d722bd455e2eb8538a07314848e8482f910a20ba5eecbdd024e1dd44168beb1332266c3e887d317d22f9c2e885e90b0e1a3434185fb0eee1c4c3af91730f593cee2dd87b09e73231440fc8f9103d3cde3b1875f0c59049609280249e53177c78ac78d0f613c4624a8f0b8dfa137a551c13907962df2412caa310492df62bc85e102de2df40ca4eef8f221e3c3164ebf8a4a1e3c399482d905a2f74049c7610bda0f8c0494c378a4230da5f1c5210baa14e25f0c5210a712f7e2ee8503092a130a550d039081640ba432c14b1541217e2908534905b1d84093885f0ee617b443287c5105a1c1c3868bdf17d21f545f381c10c012f7e2ef87ac90cb1d844324bdb8382))) (q (q (ReplayFast.packedGroup 6 0x53447645078b0e17ea0c3c4df0aaa17ea092c1150319030636d8724810323048c5819280cf313c03384e904c61a64190808118a21c9436d8c4909ee13b46238507189502061318067189e0c8427489b9137a23f476480790102021c62384f109ee312c62484950bba2f7c8bb84c70212061c36b80c1024a1112764c26300ce0c84274810a91fb313c03384e904c63b2462586990a0e311c27b8c49092a3f2407a88fc9f93313c7648c4b00ce098c34c8507188e13dc624849504c61a64283832100ce13a42ee8bdf098e1b5c3f882630a5211140f5825e8a0f021c2c585069d93019c274826309e2311c043858b0d3a121c2b388f29377177447048bd885e14bc2578601913a22ba288c5c7085e485429740679126019a0a9c5d3117905160a2802480ff177c0c74067989e054c593807f1376231440f857900ce180403280f90a22055a4ddd1890b8626ea300c7f1164e15e403f82630b8217d446186810a6214bc39a842d0c02311c21789bb8a2a3122300c58b0d3a26ec242415382a6313a2dfc0a10049054e3f88b2702a605542bc807f0b8217d446292090a3248e462341538fe201fc0338b270b82054c7618f1101f2144609a813703462e2a0a9cb270af217042fa88c1231614a408a806704c601940a9851102d205c45c58193015a0c24081451180ca01fc0338263246a1a6428c8321207e311c7e48467207501fe033923300fd03262c2860080ff01fc0338fff019248c203fc0c9189a2c9c81e806704c626e44de811502aa3b2403c80810bb201fa089c333022505b645b86788193313c064904b0b822c9c2bc806704c63b242fa80871186231462386812412207c29881570e6a152c2df40c9989e170459385790bea098c032904b11861a042978511189223048f0918b00ce03240b68b8aa09714a481e806704c62c9c4dc89bd022a055476480790102021c8bb8c47246a412a91ec49509bd412e6248441209548ce2e985fea46304cc62647e38fc645528eac48d09ad46762cd84d6a32b05140894461907a11b2064c8c111864784340852f085a14442308c49188e17745ef84c301920414625848b015a135a81ec06720790e3e1c7859e8fd31e1c3e446118fd21842030c061000a0d22228c4510c21461e2c285faa3031fbc0ab515f840a0dd23abc5d902661d5c79d818ca2231bf47f8c7870f89135624684d49d770cfc12283729d670cc41b649bb8ace1de24dbc5670ef51fde0228442819311242258c4b0192125427045bf8b7e11c2288c42d085e311c230c69d0905019e1318215164e26ec4db81af03822e2c62781370af2118407d80ff020214e462680670b82462446088c523164784904881f02ae045c08c851118923f2428c8c47085e3c247588ebb1d6611b2288c0d7137626dc25085110a06311c625844b11d202dc05a87d90fee215405382f31d511fee35f871c80cf2c9c2bc89bb136e31342e0918911861a0428a8c491f921464623806700d210bc2978155022e43f47f887fb1f613f261318bdb04be1a7479cc649087d2f6e0f681eb088d11862308539164e07046278579035e2e2c09b8263137626dc62685c123122314904881f02ae045408b811917b6312408e80f50102021c07e8441188e10bc23691111f923ff4759c44f0ff7221c04a87e10ff52f6e06b8215137226f425085dd17b601e404088e097b7475475988390ffe02aa3f8c539189911860e08c4f035e2e2c29c8b270af231342e091891182230c8c591e10d021fc4623816d189210bc297852d022a055439a912b0e7a0d3a0b6cb270fe2311c034806700ca04dc06b8263094205b4297842d08c22f7c62588e9015a0c24083416d964e04dc4dd89b702aa045c7d980ab0ff61f840b6809503251fc60328b27026e035c1318215137626dc22f858b0d3a141c24384831896112421688e90a5e02d405b802b022e01d43ee87f0921f114c23f48f78b0223da482c5cd0bf924061be8f3891fb138c37e922091f7015c2b648f98c9a193c3b9856708fd23de2e685fa91db051c01248eb895e13548f0889891d3178c91948e58b1e486a46cc1cb232921d61468874910b141444248cd8bd6467245fc5e122bd077e32181de917b17a45ed467d844246020e6c1cd0cf922ce1149186832f179c0cb41fb839207ea196c1cd06590cae0e6832a865f07341974329839a0ca20ffc1c903fd080e0e4820284cf072c1334269839609a2132c1cb04c910ce2118432886b108c21a41dd838e077226bc5e309ad14c628f85308a5b147c296419b8bce066a0c9c5e7032506662f381988f7f17943df44db8bc6136a26ac5e309a913662f184d883c3071c0f041db838e076a3f0c8f70fc11fce47b87f28fbb23f43ee481391fa204a419c8fd10652276476889c901b23b4406484791da211a445c8f91115226e48088b29103240444d459f920a167a437c90510dd124e44084929177220448748b9910223aa45bc88111b12226440888888a322fc2284805917e20123fac8bf0fe921a647488688fb323ec3ec48b591f62392401c8fb1005184646686108b3f22ec2cf48b3917a167a2a7c8b70a9d225e45c854e911722d42a747e59166153a249c89709251146445845080131f9400447e18fc200228e6c65f040307241005191827a06562f38194a31315e42fac5e10be906960b881ad027e) (ReplayFast.packedGroup 6 0xf7e2e0876107b22c940b7878311ba4a3c4aa8b230b160f7c59487cb09fa22fc37386fd11822cac8f0844b0166136a46ec5ed0b82178428f88272316226c460848b252622fc27a8b29110a2caa339c9b9252a23743398067120f0c3c43fc3db082d19ce03381b1188a30f409b85e700ce06fc28f887f188631c461c8c5718e6172403687810eba0f4455b8c410ade05bc41388290ce6226c340881f1116241c245815d0892112c3df837d18ca1b9c09384df0d3214043ba8c5f0e6a46e2621c5c1251622fc4608c6f2536462c4208c4298df2adc03348dd91fe4a5403381b111ba31165ca8b970f9e49e246ed29511ba30f66368c6b0f9e31ba46ec1370bce162c94a80671372147c46e8c71187231cc34b85c90f021d741e88ab7188223cc3ba856f02de159c39a8827105219cc340889b1116241c29687bf085a134c23f850518c92ade1878ab691bb04dc2c585c10d2e23742748c4511e61dd42b3873508fe10b429688a92316310c2b788411879311634b858b02ee23cc3ba85670e6a11fc24386530082019422391810bba049246ec6970b82162c94988f30eea230446185670e6a462c340852d085a1214032929b10822374621cc450f9e310a94dcc3b0f9e30f246ec0671202237455bc3d5082d21fe43f8ab90f9e2ada94cc761252f1bfc3e552958126019a949c5c10be94a4637e84de8d2b1a543ba528f8f9e210459983d916494a362179138a51731643e78c5a92af09cc106802492ab255c4aa876107b22c944208b2307be191e3e387cb23d61dec3c8878f0cca191c31652899dde1f12943c3cb02de23048c59190a50b177c8ef41ed83da095a941c64d25031aac316527f860e105a4ddc00d1375166e059859b09b149f634e877aa4f7064c0b4818ca4f306c45cc527784ea0e9a93ac0b301d949ce0598192a4e317742de456f82de15ba55bc1bf157529fe0df8a7e937326e4596857918d526e62ba8571165d21fe0df8ab68b1301ac48040679372019c2c4887f00ce06f44dc526f8c9e110a936c45d0ad9180605988fc896b14b430084b4a4d7171c25886010a5949a63c1859e9147228c0c95267a316065a932c7930f99498e22984dea44b1b54912504b891a167a629c75f0e6526e682589b898a3482446285f4989f16e426349bd8166065a4dccc4f00ce26e44de8c510f9e2394629525f8896135291ac58f24671a643bd4bdf8bba2f7c24a9167888a193c26340cf8356033606680cf00493136280916698971d843bd4c498f0e311e3b087c486770cec3994b8b8aaa15a40b34b278b1e059a55ac657088d266e27d85f4918f229446348ed91da14c2482c52f11db1a0446185f49147152c26b4841879605bc8c8459b8b36064a411c78d0f65019e82580668fe310bc2e388410a5d15be1e792128193177c0c5406798a20324274882300ce48cc627406780ce266c55a40c990462c9c064856f0aea15e46268905189d032606487f088c304dc059815704c7207c45140c998a2497c2e4882304c6032462388ed0ba617fc28985091892312c217844b08c214b2476cc510192311c4768b8b02e2098c2e48823189e17d446186810a5a14c42178115246a3122064c823019140ee3b088f291db208c4768867189d23b659385c924be04dc1319181022a17d446186810a5a40ec623842f18921774476426384c61cd4930c6990ee9497e4118067156a2c9c0368c470193032481d8c4e8193145c0645247889602cc92388a2a30346042985247a41211c290cd20908d923b60c78823a09631443f885c9164e491c623857b11da13a413186992432313c2fa882311861dd42ee86810e6a46e4624521984c61a6428f8b27248e311c2bd88ed09d2019c55a85f90a1206cc3bd8c4b17161d642f1844b016604dc90c482384c61a642e48b27248e311c2bd806711da13a42f885f5038a23140b88125104549762db84c8a4b7177c0b88124a48f491c92d503b84c61a6c2c5903aa4b731442c588ed0a2e313c131869b207521b6020808a82db05b44364823964e15d4411921d0a614966029808aa4af04dc92ac0b311d1494e1f8924ea4a31d4c3bb524f8f261f1a926c7c70f8a0ef4373819909b2492e452882aa49348342de524784c61a748fb51e58e6a4792922c9b70909490e1f9915ea4831da419a8732a47f1744283523989361bcc26f48eda42a23b2918c42d0985488e2e98beaa44305ec0d5521f885a11fa41ec473028f20f42964113828e044a90cc88b114720a445188e8a42b174c28348eda09623b28bec74d086d412e4dc89bd0f5940fe2a5846ca07b02b48be4fffa41a1ec2476cc4f18a223b47ff921f189940ee911877a9fff098c34c85c5164e15e40338ab5189213ec2fa88c30d023ffc623842f243a14b27ffc067156a312427d82630d322c9c2c585c50af217d446186810eea1cd4296842d1f9326dc23f48ed989e31440338ab511da266e27e8c4713364882764c499098523b603381c511da3134627921f18a123b66278c510bba05c447648fd8896135a476c2630d32171459385790bea019c55a89b9137a23b4623806d0eea04743a387510f9e314c3b08d5b24321c8c3e28555048e19d477748ed84c61a6446186810b8a17bc59385792442162c4dc89bd0ec21de439a852d085a11fc2ad84550ea22f9477784970b79019e4498066829b)) (q (ReplayFast.packedGroup 6 0x2fee369862c86ef013c32f81fe81db09e42b185ed0aca17bc0f28d6901da0a9c987837717f62e245fe8d9b05a60b3c6c483cb06ea2fd25fec5ed0bd630a42f78b891b3236143508bfd1ae20b2c1668d891aca0e1c05984d11afa2acc6c880ff26452ff62f685eb185217bc5c486610dd2239c45a91ab10aa07fc40b82f7016e30b25fdc27903ca03b498782a71b320ddc98e85610ac615942a983cf1b0e0b4416582d31aca35c46cd804f0cc207fc3508845234e22e405986ea86ef03b40f285e906ee09b45ff437781da4c3c1538d6903ca09e41368bfb17fa4c8c5fe8d4106ee035c07d8d6500964c6c16582d31ae2366c992c661234d4c6e2f68c030bde2dfc2b185651b120f441b88bec86ef17b460185ef16fe158c2b28aa501be359416682d106ee36241e88bec97fb17ac2f780ff154a4c6c6b2809b26212fee2f58bfd0b5616846c884c717f503b66b481e50b5e16b42f685ef1aea4c9c0328d852652045419f8161075235f4992838b16fe300c58981370af2055c410880d01da2a943e981bf17ed03b62f58bfd263613d407653298b5e16840c653279aea07942d785ad0ac6154c6c29329264e0cfc1d48d7d071647ec60053279b024c9c6a085ad0aca16842a98d6702ce05543d88b1ea6534c9c6cf87a11b094c9e6c28d411aea16bc2d685650aa60d041a281671b020ea46be8d6702aa0e2c58953239b0a36646a085ad0aca16842a9833f0682359c3da8d9f02ce4c8c6c053259b0a35d42d785ad0bd20ea46be838b17fd2fee2768bfaa6471e940aa8b1ea6432304949531f8ac6154c8b8c77b0eee1a0c5f24c2d8bda17a461885eb185213d42b28553108220ac8c5880d118203b40329293185a4c7c2bc917116414c7e2f685e9186217ac61484f50b5a16842fa85c50f6630ca949c57125254c762f785e9170a17b45c485ad0b421f3c3d98b86a63717ac2f78b7f01662ff298ccab3155e1f3c5585317981a30242768c06a62b07fc989c67b116e2112988c05301a94c3e1518d78a61b15842b185650aa635e46cd82c71b0d090604c824105e54c2e0948184a61300cc0ed435f86be39a471c822f1bc937be2c7877a86bf0d7c72282331bc50d7e11582391bdd0d761af854d06b94c1e2c5858f011d029e01a84332332029a981c09726054c160199154a6071a9c17b82418482099a980c04f0cbe469e17b91a703fd4bee1f092faa5ff06ec0c252fd889613c426b52fb836e4ad297cc5810bae1d3442f52f78df2115c26f52498bb6492297ac4790c920104222527589de49d225ac57309694bce322864d0ee54bc62a0854b0bea20940ca52ef8bba0632976cfa120e60a7c88552eb8082192423c8442a5d303fc2614f17825614da76ecf17210e41641128edc9e2f3c5c10c82311de13c5e78b821b21654b9e19192b8a59b193c32984369dcb3b94117822304763b32772d2cd046a087477252cda59a3b42972d07b05363eaa971d2e321223ef41489108a5c74b8c7d2828f1ee94b8e14d829520ed4b8601e808ea5bf4b7c84782851f754b7e14482831ee53e4e8748f93053641a296ec34f25b7043c19e52cfa5b64b3c7c682871edd4b3e14692cea5b73efc849828521d94b6696c8289053641b296ccf9705063dda96bc21d044641ca96ad2d525ae43d41448fc6a5af0a2c1508f8ea5ab44dc872828d1f6d4b4e0b0808891db15c44764c6f8ae231ba968cf5705063d4a967c29f20c54b36114904ea58306c496052cb89b216462c885f4a59306c420d476b8f921f2c3b58eee89bb1c9426e871ca58f176442f52c582ee0632060c50f01814a8e95188c28b2b20ac45288290bce02cc225888b0b2a135a961c177031515fe1048674893b127401241fd89ca138c2b485b90355063e2bf81fc82631764098818ea58305c40c552bfa2ee489a3e3d1b30f95031605f80c5004906160c285a9031d1c0e3e387030f914a9e27e92a6a57b22dc41d52bb8ab215a424251958eba0d820bcc179232906260b88188a57306fc20d47e38c6e1f8a46bc7f511ad4ade36e87b2829309b41d041458292051295ac0c7034d4ace1f080c703514ac61f287c6a36f178c8db4c439886066a25ac5c7085e12d2230c44b08c14abe36e82b4a5534aa495892af219e0a6c7c352b184f60a441478f8ca55f0a0c1428fa0a5534aa48398f6b0512417a954d2a91ed20a5483152ad84f60a4c14790eca5570a0c143910aa55309fc13e8f6ea1b7443c7d5828921b54a9e0368f1088c301b423052a58b8214c2951c88109654a8609c8158a53f10bc29745ff8a1217fa94ec313056909061208856a5373cfc75b80e51fb14a3e2298505090d4a2e34b88f313731dd42b38751090e26e423f47558eaa10da93cc6db1899476e37e923ca3031a0c3ba4c6f904a4a4a632c5db0db6130262fc58b0d2e11fa29ac7610f8e14d43e54c578a2a041a45ec5731179315604d8024988b034c27343df80ce070c1ef4c43a496136a53fc5a50bf50f7e0338a7f07bd30f63a7841718732c1c21b4a7f94fe2cbe4e589cd0f5929fe0df8a7e965b1c04592c50109c52c1e38a877494ff1d3c3ba84370d321a5c38986db024e024453f91db00c213ec27e8c5494ff248449187ac937301042234955885616f2339c6ff1db50f7e03381b1137219cc5968b2f166229fc58383df0f9e2cca46ec06f01e1) (ReplayFast.packedGroup 6 0x7541b383331bba36341a0833f1ace059c6de92f51b6e399c10f8e069b5b09e401b81dd22c218242f685650bde154c71e8e3f07f636b40ea8367066638446c68341067e393c0b38dc125ea390c6dbc52b143e01da6d6c5ef0bda38fc1fd85630bd215941b9930d1c6a0b2c16c8da91c2a392c1dac3b5071632cc3e78cb68c1317b42f78dad1c7a38fc71c8e4507f6089c11e83511bee352c16b82cb05b20d9c0b08da91c2a392c71a86091b8136b62f685ef1abe05846e883fb06a237f416b82cb05b20d9c6f68dad047239fc72c8e2b1b8e18246db4dad9cc2370c6d68e1b1ca61826086915b071618241944dfd9c1237f41118e689c13087c11c8e089ba3398c11c8e8880ef01dc4394dc99b9237428eeca2b144e1f3c51151c78c420844012516d8cd6084a8b0c5ad0b5e09b41d493291d430cfc1554e9d80aa014c17041dd8b5e16b41de916d03ba39541de85af0ac615942d08e7306ea0dc40e8820d0666063419f812f004a09bc15540778b5e16ac03b4e738bda17bc4f88a2b079e25f2737ca9f07822b3a6d0c0b31b4139562f685ef266a39548d28d879b0e2ee272ad3350bda17bc5ce8c8d1c930f3c63b4e119bba38e46f182191bed37767088ddd045637f2708c21f042e379243ac63b10e938367018d571c0319ac6f8c055042536f66e1821f1b7937b674e82391cdd0ed68ad884f10f20ed41c4838b1c7e0d9c71a4dc99b96087c6ea4db98ac615941ba4d679ce6087c7084d5f9b72359c6af4db9847608dc7344da395ba1f3c56c4d9b89a245826b3c239047635426a0cde91c7a085c70040a581b202925bfc0d9009601ca46fc301082d00de5bf8301006e0aac397c5af0ac616842a9818d05e70d143bb403796fe0c041fe803704f209bc6b388df03ca0bcc16882cb05a61cbc6f18da91bee37b472542f385e638fa46fcd6704de2dfc180803704f2350446f8de31c7e366c98448df87fa1cbc179c5eb0bde37ac984883310ae237c1798db301ae039406a80531aad1cbe1fe82d105960b4c3978da305ea377442c919326111cbe6f88dbb26121cbc46f4da385ea21648c991ab261236046d14d419ace09c45bf830107fa00dc13c82a7082e0b4416582d303a616b42d087b31a8238f472487a31b9135062d085ad0f6635046dc8ea11c1a036c02793249a83074c17a8859235637243d18d411b6236046164dc9935e4c7a6cfc133031936362d08553067e0d045f04d6796fe0c041de841696ff367c5bf82ff03ba359a5bfc5af0b5a36341de916d16fd363672a82791ace0c0c4398ddb1b920b1415c82bf1b42373c8e38dca9acf367c72a803704f20aac1368d6705960b4c16891dd25b636342058de91b6237b46164d8d9bc636348e29308a5b737946d68dfd1bdb4c246d2d1c51b01359e6b38d9e83bb077471e83ff1c71367e6cf932b03aa395401b82790b5e16ac2d082ff056a0aac136826f264621cc06b818d025e048c09992db04ae095438380f5010e01e497a82e5004a4ba46d28a1f141e284c2178deca5b70754102820725b618a4012532ba6564ccc6cf438f871a0e3a99bc57719b54cce2b1855324652ed65dc87cf17694cae2d785ad264621cc999932b074a0c0c6b393358bde4cd45cdc3c9078e0f0c5cd53358bda17bc99a8c7f07822e8a99ac5ed0bde0efc1e28baa9acf359c71f4da580664c244188839235a1ffc6c680a5110e000c6d28bfd1b754cce72a85630aca0dc41b982bf265f0b2c15548738b5e1684997818c877321cc3d083b8a66310342078e38a65f17a42f7932d82520712995c5af0b5a17b42f783fb04da0ea2991c5a10b5e062a72ace550b5e16b499183a9067e4ca2993cdd91ba2102c6ea532384da395298dc01b0c5947767428e4b081639ba72ac1e51caa367e2d685a123ba367a72ac1e503de4c6c72a531d9cc2104471e407781ea01dc13780a0a637073c2d785ab0ac617b42f485650b420634091833f06e20dcc98682cb041a028401289b30fa626aa72ad31b03ca2dfc2d785ed0bde16841fd8e77031a0cfc7318e5508160e2c71f82a31c454c6e0f285ed0bd24c3e5ff87d318052dfe2f685ef16fe17b42f7930f17020f3c608530f8bda17bc1e083c317114c362b185ed0aca17bc1fd82d706e546961e883cd1749367e2f685e91b33303c60887cf181936565538aaf0fa62aca6c8c04d17f936362f685ef07f60b2c1a88d991bed361e1e58cb69aeb0fec15f83729ae301341004d67881e39da6a0ce8505a639da616ce01059639da0eec401080a39820edc6a704cd03b632e867a806f35c407682791b0a077401b8d7503b500de3208d9f0c6e36543218d8d005a00dc6a08c2d1acd07766c281dd1aeb20cc42b91a49ae315842b185650aa635c46bc8d750572361a6bac0ed1af235c49868d91106223bc8d682791aea1a9c8ad826700062ff498782c5057e3692987cdb30582380a6cdc831235a0b4416582d31b5237dc7258d81809e2ff26bec055004935c62d785ad077a45b40768d7d1af2364441891ad1b020adc15d8d711aca013c0fd4d81856e35c41ab8d809b33205c0fd8661009e392c16a8da89afb35f46bc4d91838e09e40ef81db03ba00b401b86370c8236546c68d411ace30b46cf4d7d8bda17bc17f83011aea36141c48b7f97ee2dfc1e48c02985b14cc97a40ed81da35b25fec66103fd)))) (q (q (q (ReplayFast.packedGroup 6 0x177476441df8bda22120e3c1c703bd24162b885c11209359609f8e52913f15f46b240c3835e030a24ec337113d116627284e308b21272729c1b522b123ae24688ea9c9f05ec2f7878d0bb616f2725c48d25f9391629184290b1e1d842b64aa1943e1f54535440195420ffc200902a9c8744847d784ad223538fe0d78171256938e60b892fa9c6b06fc8dd4e2f8e9e10da715c5790aea299a711c1bf2615387e2ee818a863306fc18c4e1b884e10ac2ee8515098538562ef8f3b031538462c092c69bb717646ed4e0d8afa173442f4dcb9b963bd4114823520b938263cc85bc9c0f109c21584c89c0717ac6dc424d849a07ca700c5bb0f65372e79e90c90436428a042c519010919f67728dcb0cfa41641168ef09bfb4b7c7c94df7860221fa6f6c31f0d32097218cc319083d37ae0358f109bd316ec8e54de583ae4b3c14e92d887330e642de4dbb8eda36ea6dcc5df0856148c6dc49bd879e26f26f1c4e918be31946eecddd09da13dc5184ddd948613c45164c65884e10ac6324ddb8b063c5a2c6c7870bda10ac29185df02e216f2240c5c309da12349519292810b109c21480850b1a12026ecc4270856176c36d84c89bab13ac9464dd1885610a49484dcf8a3202226e5cee51e1a41dc10d90ae98bf109c2148c5e9b93163c8fe4dc782de31ba6e2c42725f1370e1f28419836210626e0c5810a6d36f62c7852308521d946ddc1430ad931be63781949b731e346dbc1770b7936ce2c5927c9b631d3c2c791ea9b53284c2178a1e9b13293c51f842f14dd243e282890e9ad31b9c33b871c9acb173429b45338a6611126abc3ef249d191e2c387610c8d00de39780fd083e00dc07e872f0ac706ec20f4037806e355c1b385630aa649441ef4d5781fa352a397c0fd06ce00dc033872f1a9521ce56c8ce70acb13e466e41658df61bd431640fd86220c3c01b80fd05720d9c033887302c90e263e78cf081fb03f4731803706ce0c3c03380fd0bde0c2c18885651aae0aec15b8db31c060e245c080b3154d355e01b8367061e019c07e85eb0aca302415b83891c05159673b8e23051236221c4c227043208947448deb110e355a0b2cd691b9d03f61b385ed061e17ac07e8cf30bde2ee41c4831115ba21cc6d440fd871236c418783670bde36dc6dc8b9d01fa0c442f785e9038a359207ec1290aca154c0b3816501fa21ca6dcc3bd1b7136de18783bd06ce158c2b2837507a20ef42f585af0b5a395464283a7057a0aec1888abf01661ef46dd4db185860adc3de8e2e9b5b2b3c1e58ac49b53368415d8dce9acb37541ab8dca87130c3c2d785ad077a09841d385630aca39541ba803706ce019c2d785ad077a09841d382c3058235946d483891d0a0c443de85eb0bda17bc5dc8cf301662b726d4c5eb0bde36365d28caf01660c445634d659b620a246b24d699ad20a246ec4d85824600926bcc2d904b935d60ea81d3075135b635e862c9167013c8d341c9839222ca6b3c0550111357e95e86789aab074c13b862500493546394832e9a9735146bc8d85051e35b26a2cd451bc60a546f44d4585220a6c71e4c7598e21f4c63a436786ce3632426c7f3109916ae8fe83fa86cf0d9c2b18553265216ac1a187768b570ff42d785ad0b560ae41d44c2d82de484a443c64b04a2182601f81f28b7f092c70045ab8ac617b42b285ef1ae9158645a88ce876b20e43fa807286cf0d9c73b840d1cc50d9e20184071cc10d7e13f930286070ea41fd4037a64600dc180830310e50cce138826f238e4c6c10941dd8cde084a01bc72f006d01de3e78b4a806f01dc01b821506be384433581dd00aa21fc10941dd83ba0ccc6f182311a950cce11b822b1a89077671c8de5045a354203bd1610bde17b40ee83331c7e0fec71e8077264e00dc13c85e90b56384416582d705b20d9c70a8da91c960ed471a4333a2c2077401b83330b561582199c5ed0bde0fec1998dd08b5701dc99381dd0b7e16ac6ed45bf80ee372401b45ab8ac6154c10682cb05ae1ddc0f781cf0b5e16ac1a28113185a16fa2b0c1dd006e38449978e63045637aa03bd16103ba00dc2f685ef265201dc30483fb0666374471f407780ee4ca42f7812f024645840ee80370b5e16ac2f681d10ac238f471f8e3907f60d9c16582d7041a38d470a80a1071600944ad837f13e1158603b93290bd217bc0e2916103ba00dc2b185650ac2357c1998d6706e24c3416581070e260ac22b0c279006e07742f485ef00ee4ca4099888703a204bc09181c5042a16bc2d585610aa636b407f8055011e35546e8847f0596109c2df4d5580aa07448b081dd006e0ccc6aa826f05960094731840b1859355601b81dd22c20ccc2d785ab014200946c68c2d8bda17a42a98db6910f07d47308e77185a361411c823705ae0b6470f8e7f1aaa36c4742915b25ea214473d87ff006a221a03bcd8d00ed36b607a88729b1b4cc498e4d67867e0d9c6f58e630462355a304c5630aca384419f8372866708542f685ef07f60ccc71f407784f200dc0ee91610c1208542f685ef1b5a01dc1fd83339cc6087c11b8e0c80ef00dc6de81d50666359c731822b046e37ac6ab8d8d06820cfc03b92f5143e3a2c6e2852b1d0d36f62b285531b7a04a40b34dbd8aca158c1b981d10b5e17b42f4855302c2044c03b8db79456288c3e791fd144d359e01b85650aa6) (ReplayFast.packedGroup 6 0x130467f8cf9145217142818cf3189a4ed618893b4989b06fc5148579022a386c28a806502ae207440f8681118a48c42fa849909e2009403d8ce0898304dc2ee92c5025e048c46d909d037e1f3c2608cf68a071774962812f213a386c0bb8c4d0a0513062e081bf144a15e408a8e1b0a2a05dc2ee8311018a13040838cf100ca055c40e881f0d02231491885f5093213c4012807b19bd4eee27a918b23c24eb43de859aa43f1dd42b38735243d4ee60c885f1156e07129d8c06b27614ede2c08be29d671a5c241495786621774962812f02460f9c7598e1b26d6255c1d053b5818a041a9d9c071120101a6034811902ad4ec61be815ca2c304dc462881f1182462c8b0534f8f2e1bcc9a753af8d1a1dd29d6d1e1231602cc8cec199032e152c8ce471f826e0662260c701269e16dc280923d25ee10a48bc86d70982192438f534f8bd61254280934f24791a3e097818c8d0b1a3c342862ca757126405049558a4625529d4c6fd0b3903be17780eea74f2b449d2c4f519b14e8e27e84f115a9487e90f8b24a7434e6c0c6539f86161c72743c1d51d0d2c962e0852c86df13d4679427384e60dba451c0ad0b3b1254592459989ea02cc8f0918b0b3a1664451527b816649ea9cec16f1082064c05680b319422cb624a8b2ca73717742dc84c8a463177408a92310a5d166e27a859aa73302cc9ca5397829a0dd2089c12302254e562cd854b09b545868b08156a72721940c6526380de11c227fc49509fe498a9c8c8ed022a4d0a9c7c06d01e14e362ef86db092a140426345919056462c45288c10b22135a9c5c5eb25ee20b29c4c30f0e454aae2db84c70a1e16ec2db92ab03194e1e27a85c30bea23048c591e1270d266e2e1899a989b140424a92f70bd6114c91c882d0dae10ec626482d8c5a45e441645938b2617d29c3c48d0166228a9c2c193270702b49a05381892a3b92965c82b2316229446092caa52312542809290a6ff2d245478b7316da05bc27a8c6ea18f176484ec13325893cd6285929087473cd484e821b218d066e1d1819a86cb0c941b2537d8c9e111a9bdc1771ae94de616882aaa5571324299c0450a65211645c884497bf0f9c95545038a062f7a9bbc13d078a06629bac103021602b427484d69cd30f24734407f825201fa9b9c3c1079232f29a9c33126a54dc61108d90a6df0ffc202902ca34b3eac8d2536d815a45ba820c40120814dae0ea81d30741475e3c391d6919b032c38088cca6d31b7c18e82b4a6cf112c275846ca6cb0fbc76d536380b6084a9b0c7c5093a356a9afc8a7105e064a9aec12925fd21962ee85b910ca45da9adc5b903154d6609b813d16754d5e57d8ae5085e2bb28b3d167098546368c680f0a6ab05bc4de535387ce05222ffc5ff0dfa14242d285a709be159c3e2525f89d6497a3b6c2050eda0fd41ba53518872376a9a7c55b0b79486690c88c4a69b18b4366849704ea1af2933c6df098d220e9338882a6971464392534988961aea724c3d11c9148a63c39228a68f0f9c102830b05c91aee059848d0d754d16327843ea687177c96253418e02138a35dc19924964ce224fc6bb093d4cfe27784b0a67b02cc24685cb0bce05bc1e08783032e4324413854711354cee89c84ad1f754ce627784d68c0313e42468600a66b15743e253338ba60704961503987de19ca2bec57d207103ce27c80f2a30b202407845ff8dfa14242ff91850bf543262f390c8a6631db43e250c9891a02cc27790c903261514997c89b104d4cae246846aa453177c9148ef4a65316e40c652b78f0e4ada26ac48d23c2167c2a284d4a64f01c40ae532583c6084a704c6290c4a10ac7045323861e107a545cb1b00de2a2a5edc47708ea2f6a55ac04715694c7e220843f0e7a0104324825ea63b4b3421f51e3a3c603c296ed2dd06914c6e3588276a61b073c0e982aaa6074c0c1e783cb194d4c0e66983d118f54c060f282aaa5fb05bc3c18394a53b079494e52e98636107a6d6c72b0f312af66d683cf07a22af296fc05301114b6e5ba842f16c14b4e09b9272a58f1db43e551a1875e2d1a745c5e71d1514f62ec91a10a794ad63c387b2a56717642de52ab84da0b8a951c7010196138a94fc6bf096949f604d82e4a4d3115433a44cb83de0ad20b9c5570995044e0b98112a4a32b3c0598cc8a38f05dc19891bf031946ee187841a89671b0405184b29dcb141477251a7841e19d229ec73d0a793a1e0e783468b07160c74351a5a2ee03228b0c137022a49ea8accfab088139a61e283c118fd2e6e5cd8e691755432624680b30326492c26b4eb387ce3aca851cb9918d202cc55d46918d0e1a44777505da0f2124c86b4fab825e06127c9c4290a4615b25edcbdb04bd1f3616182bf0f993cf67d5852b1e993cee0ea81d106e53c5e882910f0a56401a786d1372262129c8994e69878239a277ac7871de31bfc3e2446b8a3e171c44d4147828e11aa772c70124c53a2e0b792689d130d3c1a3872d0679264e4c9899500493a1e095919e97c3174c5f04e8582960fcc0d44be18afa04cc5f04e7f82960fcc61a4e7b8b8e4a7a734c3bf07862e8a733c22326011fc62b987f08a2315cc28848f98c8a23e2731c1d1238d39861e391a49c8b00f496948ed8b8223b2249c27b2555109621284928ca717b472245338ca614ca72cc5df2585394e0db92b2910b)) (q (ReplayFast.packedGroup 6 0x230446288cb23164eb4904880f077a020c0b7884126aa0f040c98c8d19fe04d42a185470a961d942e28e8b06e20dd42458205041a304451485dd168a11b4670408391824eb41de88c52412462c21d858f037609542ee89bd02861d9479d837106ea45a43bb86770686059c1a0806500aa00dc93d8dbd0a8647c4470808316492e6e8f0918b27312d162c785dd0a1e1a5c62f87790686059c04188e091bb0bc446e4b439196203c462920908da2fda592d373195526f67348e49196d136e41592cb114a150426d49718166462c8f093ad077a1f2c373939488db01bc078846d05da10b492a806691f3054421d48a39cd22e6a41ec58b11f120d62b892a48de715c4592433b8ed20cea303c5731cf50cce0e883328be7162c945459589e61652098c131257d166e2b9883c8a5f13ac41a443b81ae06442f881c50126030221cc5c5117d030629780c102de06442f880d7038a14e42cd897312e22dd42b8843b271a181c5b78b61016610e48be8196887714e4297859b16ea17042b8897112e6030406b85f3137a22fc27484f516c22dbc2c58697087517ce0c885f1038a23048c58841120e2cf22cdd35f0af204dc29c852f018206442f880d7038a166c28788ff273a209c8c58681118226f427a93810d2e162c697921f11e5166e2bc81370b36125428092f70de6228c413882923161a0440f88c1137a17cc27e8a3f147a34449188be506961dd434c868d183618b4035833502ba0df464949bda52617d42e28d3a914704dc0b793848b3715e48f9918b0b3623042e28d752311166e68b84391a6915361e7816f016613d42a645918d121dca297d35f0a5d15364de92f10b2114be3e780c1079e1e1406b82550b3614e45b9852f11fe2cec9ac88410eba4dfc41784ff12121b9c3df452f8b820f3c3c2816f01ae2d7c2978b43117e31bc5b688c10a9a462c47887bf1146065a5a1c57702de10e44de459b818215bc4178909079e1e140c885f101ae071429c859b168613fc37387bf0eb223ca5a1c50f18be23fc34b856f105e24242bc87cf079e1e145a184f514b6327c3ae87bf0dce23cc3ba871b0ec61b345f24b43a31623043e792931a5a02cc93292ca8b3706442f880d7038a030429c856f231623042bc87cf0b36125428092f70de62d0c27e806d252629ac5348be50eea4c840304b438af215bc2cd86f3092a140497b8829103e209c34081371a1e17049188b43147228ec1a587750d321a3460c862d00d60cd40ae837d19212d0e51c8a3b17c9166e8c588c10b3613f421c92931a59166e684859b1a1d1bce28086cd0de60c3c390474b8aee10e22cdc4f5252510e627e80b32769030612a80c10872166c65e46078b16234c36d85b30b5a16dc2dd843712ae1d2c924459b832217c406b81c50a1e1a5c5048a0b061e1c8c3ba86fb0dea2f9221cc25501822d2c09b82550872181c9c68ccf0b36332221cc06d0af204dc12a85dd19aa171445f909d19921254280938322c1030612a87cf01822d249c6860716862d1405984f5252623048f093bb277a152c9c540c184aa035c0c885f1038a4d3c09b84390d2e4db418780c0a6db23fc2878c5f0d2e162c3e78ccd140a31f41e8936d11824a4c27a8cc70877125497b84ff121e1bcc21d862d0ebe23ca9b6c7cf23164eec0cc936d198d4d3e0c885f101ae071412a8539269d4efe91d91caa69f1f3c9a7935f8db638ba9a7c13701ae32ec66684fd00da170484e8cc70a020c3c380811d0e464c8634c809097f301ac5fc51f3985a45f61de830f082d26de2aa89b688731604287869708723f22303c6db22f9166e2e0909c84ab236c12a44d989ea4ef4990447181664d7c26c4255a07209540dd81b90b364d3c53c8a7b160633fc3038d35016613d49df8ca90eca45a491a88f30cee30cc9c482f100de15dc22591f308e14efe27a80b319fe04f41e28199277a23049498d3b26a24e242bb93b5889616429a7c59b04aa06ec9a793b50fa6289c3038cf0a69f166c12a81bb03721f4c56d80b309ea4d3c645876522d248d44798677181e4e240378577089611c444691e1277a4e2e3de84daa69f13d405987d3027a1d741e88199277623049498cf726a24e242bb8594a4ab1b7c264459b84aa06ec0dc85c50faa1f3c5158add1452181c67984f50b36150c09e85f5191a23143b29169241248d447986771822338403791f08c0f05dc2ee84950a024d3c9c5868d0dae1c0438d459b8b1e02cc27a909d19c2143c9a8869719f24a4c46088cb23164784407859b24aa1b9c2248723090e0ba430353bd89ea4eb2451c6e711454ee60bb92eea76b28943e98a78a713337c3e98d16a4cb1b9c9c4509d89ea02cc2bb88bf089623042c891e111d135d645f84f51a15255e3418956989b0fbc9324c158dfe311a556c2991edd255e3b1877a8a5f2a3c27e8b5e89832ab40368c1484ab13043e987d52072236c0c885f107fa07142ee909d1a762dec09b85c10aea14bc3f782548a5f1774962812f0246045470d851502ee4a9429792310e6a10b42db8499092e13146ba80250dae1b7c9da807903e60d243ba83370d0618b212ac5dd258a04540ac815706fe0dec03285dd258a04bc0918e1b0a2a0c449da895703a2073c12a899c898340e49dc81bf11b613045ac85038f9e2d5a260c1bf11b61774962812f0246427470d8515026e) (ReplayFast.packedGroup 6 0x1c2c7f84ae18b1e47222a5d15f1cf639a457c893d12761f4c57e87611fe244445ec854b0dce2bc443e8ae909da2b842bb925f22df231c2fa51618dba38ba8afce7b1cd22be42e1935f15d139a67348e7b95f61f4457e86ff1cf541e62848506915b1d9445645fd8ba617f2820c5d30b0e17f60d985fc9cf724ec49e8edb0ec23fc457d8e7b0b0e312a76dc7af0f1e311a73dc7d515f1317609f812918b9199e3d887750eee199c9064e018bbe3802734c5d1127a24ec2c3922c9b8f161c3b087729b631b5c3164da58aee112c27892190be935d63a886450ee91006820840126de40da6b6c3d504ed2d6e3b087ca9517148c29285b10b6635b2260ca8b098201c40358ae095172a2c5ad46498c921112428c4d110a135c636f84c480bf00c4109805f0ad907866d281e08acb159456c4d3b99ba13cc6774d11802a00340464cff81ba3d62666c015001a022265bd2cf25b20a841458f68996b441484682172171214604c915b017620144284cb18c6e0782196c3550659321610c81e0800707fc0018266987316ec0d54be786f64a825a1c57b17cd2c962e184fb23112ab6340846e954306bc0d14a6982e206aa530c1b92615046e086811a8937126c27343f187e205ec9278edb0ad60b540d5432da35a1d046b8860d065911be2378606892b177424a850124cd26f6025802901b201d2269c0e51d8911b6269846c90df49f413b48538d7209da411c74f18711e1e09e8dc68d5317bc0b889548d271d8c3af862d0d464eba2cfc6fd189116662e985fa8a8f163c3bb454580aa090c0474543a0e2421c111905089b705c40d344d389a6136c14782911f7d136e2698fa705364bb2269c29d053e0a4c7d0446d88da134c7b582a125d9134e14b8aac88db41e47bb82952125078e0f1926c86c71d741b1443d8bbe208a21dc30502ca1c7221cd23b0f6510962f185c320950e5696d8b68872713f49c741df8a8a134c44d419989ea4ef426d8197918206620c9c5d3038617f2096c761246904ae42487d100cd0306041938d0182020c096858f037617ac06b819302861d9491a88f3168a13f49498cf90a42376c095856d087a46f40b34193810603040dd8255032604b42c783931082209c3408197168a4d4434b8cf9121e10b490e86f2832f13f4949853919f104b604188c12316077c0b7812d0ec21bf49d487cb015a0ef40cb412d887606ec460918b03be232c40788c52412020c2ee938d10820e4c096876509fa23cc5a2412d908205bc24a85010726050c3b288f3168a15dc09683cf2706065a1c9cc8d0f9e322a096c12d19c212542808701247a138c22480ad08da065c60883bd22bd077e21d81bb010609542ee83930ec2125494893a903be48d422480ad195613f42bb8b428727095421d81bb0106064e65b87cf271a32d2096d16f09fe0b6c16e8374810710ec04184f509fa04b43e987d5032636c43b088f31a11064e27a858f14c2298c8e48d34825b06ec12a8a1b195e285c66c869722d204b44728cf2825b3214420882f12120f2c3c287cf0eba33c43df86e71649020e21d808303260e4c1ca92930faa10940968a5314a2152a212ca5b14be23921cac4390726064c04188c1231621043ea86b50efa327a1c9c4390326020c21d81bb0942150c1c988c1252616621c9c16f0ec2462c4378841032e065464280af026a151c1fa899906e233c419285c50f063a2c1ca83930d520ebc212443984aa064c4fd89fd010610e4663854b97b2475a21cc255032610ec0dd87d5195d064e0418761087606ec0598193087205bc1e08197275a1d2c26d88c10dce4a4c3ea87c50f0e152c9a88aa114d223922a5c7610f8a1e1c29c8d0e8873064c05980830ec210ec12a854b275a230494981990faa1d2c26d86e70f8a1e1c21c454b8106150e3b083bd252d10e665d93511999064e05980830ec210ec2c781bb087205bc0c993ad032e23043a584db25261b9c3e28539143e287466d854b0ef5064e21c816f0166020c3b0843b03760ef44cc859f25261f2c37384db0326150c2fa85c50a7233da21cc43b037609542cf9293196204b49a88cb5087232aa2cfc0830ec225c4460454b8d261a247774083887606ec041854b252616643e98d2f025a4d4469a84391a151666676812d26a233c421c8cd88a97095421d81bb0106164c46088c5231648242cc816f108206542a1854b0b3e1f4c65091690cee1a6434b8c2924c6342a212c42510a6099a2cfd18b108232148b486770d321a5c604926319b1166612a843b0376020c65787d31991164e2c983cf078233ca2c9ccaf07923322041c43b037609540598593025a020c9498599137a06643a584db0dce167c592c50f0d2e1b6c38d459f9a221f4c66d4599999e1f4c6584083816610ec0dd85e70bba230446288cb23164eb42cc9209101e0ef4041816f137a21049aa83c10326147c2b885c1191a04d42a5859f0eca0dd42458205182211b44798ce08b2702cc21d81bb164a4a4c2c989bd03321d2c5a2935119f333e43e987d51a7533e667b87cf19f12d169c487cf0faa33824dec3cf078214e467c4593964a4a4c059843b037609544de8b4503321d2c8b486970b252d1629c8ccf079232c24ded293016606ec12a89bd03321d2c2c99351199e32c43e88ccc8b2732f43e79388833306640cb85430b252c96059843b0376))) (q (q (ReplayFast.packedGroup 6 0x4dc4e548158db220524e2c2d1082d270e2d284e682b715cc0ad86069383036c75144d7889610bc246936723ea135a4dfcdc51391153e34c871c824f112c28f842f1162153c44688a5024d26e68f68f0a92ef3b54110905292eb00fc0474923843243fa490c74924811ede3b286388e9706bc70f46398b0e48ca2e6c7530af9064e09f9218824f4d9c03292ac80ff049c820807e8257052c3b29242824f049c31c807f032604ac5cb4193824e01fc2c3918f0b9a2e345c7897712ea48fc2e887b7139213a428d85090e6a2e4c5498b910b8e10bc2b9848d089614b493588a9115e47848c1933901b24d9a093c63900fe161c093918f138a270c3a580670fa2064c6304127824e18e403f858716461f444e6892312422ae40c9c5d12459049e093863900fe161c90a819300ce1f444dc89bf0a12319a4dfc07f0b0e485428489c6937318e403f85870326019c3e885d30942274c4dc8b29138226fc8e44b298b9a01fa4dcc07f17d63162093c4a100fe049c2e6c58717d6145c34b88f30b9a26e2093c07f024e1ff45944127824e01fc90a87fd0a122caa093c4f90c02229c417880f024e2c8e3a58066824f02cc03f858726ee23740938b2318c71d949194b2380fe1ff45914b338af645ca55dc57b08c1274e22591f2939b224c03f4263816613cc225813704c62d0a4e5c57b00da491a44bc1d1039e095a42ec51f112d18e631c807f0b0e17f403f858702a648543fe87610ef617a4284870d0e321df46348bd90f4f006400f80d522dd18e63a5806700fe161c90a87fd0ba6054c2fe8b33173204dc8c785170a12318c2038aba83c718e40f141478ae610bc275844b028d1d2e424807f90ba01fc3d389d30e951e9e4e689cb0f5a1d2a03fc74b0f4e01fa2edc5db24f131d618783d5083931ce2d386bc98e30f6c20e47a7837621723a5c7a718e6019c9ae885c832f02cc3a593bd032d31763b1875f18771c94941872296631a5c92241b5836a3172597c1bf083d27467828ee7042e3b4a42ec9d10f4e31cc033853910b927464e88b2e93a7019c3d389d293a31e9c4e8806713a71f4c4e989d50f5927461fe93230eae0f7a4e7c823083d27262eb85810e9a1eda42ec3df26451e9e35a87a710ba273c4e887750dfe3b6a42ec7a7139e274490b87a7187631c43b088f3139e2744294877b1bde155459887470ea221746ad867507ea08244e4812698e3273c4e8853498d713f46374c3b8f4e1ad461d4c698036008c0a78f92988316043bd4c3f8e4614543724b95a16608bc855485d8ea23bbc61f8c468ff739a477447a78ff61e9c4e589cd11c91e9e3be87a70ff71f5494a47a791562e5481c8c410f061bfc4e689cb0ec2024c6238b5b1db61dec03387910eea15542c083ad0e6a31ac63485c917ca209c33a885d057e1fec3d34c6d80e24812634cb1110822c8a61dc53918d914be217852e939331c461d8c5918da17049d984e909e213dc63391db18c1271e4e489c7239106260d6818898b70f5497341a982724ec20d3c1a9034e15ac2dd92b098a713ec2c448838b8e314a209c88308251fbe09a8e5282b71fbc0ad4abb966604dc0338c5b0322463c2fd815309d2142455d8c632146102463a4c639576316c631934918d131d603691e3168531ce63a87d50fa231ca46bc5c30be922e622f93451ba9201e025846700ea235c33f47d9817622e4403432d844a0cb20e5c1cb0132012c3ec48b5916a1baa0e4c2290cbe119c31d931303914b3e35f8f56a053087432f804f262935460868d509eaf40a47ae8f5705163d928d1c65f2345093601f824ca04f01049374adf8952039c56f5013a59e404c14d9026a59f0a2414290168a7b04cc29e5029a59e40a41449048a59f0a841469026a5974b2c967829504fe409a967cf5d04fa3d5a965d0251eb20a2481652c98c461b9295fd1970a7546764508827233949162c59244a56f407c80a821b1d8149f693e86069d0b031c74252ad889612349ba52a5891a12ca950c5df256d37d671b8e3306aa37d2945ce3b0f4a3932920c789248149f645491e124bd49ee3b09252a4db1b44717526785323c8a1e9c41307a62c423edc1c10fb549960368b43082203c2931c1ad18b949262c38776a33f04cc8cf523d826e0dfc8af52318b161dea49ec1b11279487e2c584868873177c21c521d83aa07441b640038cc21a9c0015057a43a415c11483a2a43b075c11a83a2a43306b40d151a3a34607fa8f9c3c9026e1aea8ebcedb0e3546f627b9292a377194c5154869847221a28d2c8910d62092413b51998e9e4982550c13f154145f67ac80d91d8136ee2e584b28153466405440a788ce029a4bdc5ed1b7523ee0b8897d12f645da0a0c14111f5417e146905ea2df07440e982e091931bf462343e987d223228b2d25f0aee170c8b750638b021112249d063255a124c8675063a0e6424c1409062a2bf01ac2ba916518594446007833c9cf7024476143dd87ae0f7419e4e69846208948294c5389f2166e217859a8eab1b543aa4c43889613cc0598c4297b31c3476d48d58c5a45e43a3833718a521a62058679070621a446a4afd835e030c8d24afb82860dc257cc3d524fd10661eb841895af1b047df493d87c246ea49dc93b15f2152c4248ad6927724ec57e854b01262b5a49dc93d12761f3c3d68afa95e30f849644ae9a44a) (ReplayFast.packedGroup 6 0x262c97c8992884b004c011802100361f3c4c94085810a288c27884270a26289c97c8a1f0b82177c0dc8e1b142636a42468425113222a425786f308de1afc39a920a884b109c97c8a1f0a3e478492f8e4b0dce02b46248aa1145625f43c2816f0849144e2898e1b142502160428a0e8b5704fc3e791ba8a27123451184ed084e376c50f87cf237604fc042897d1656283a238c7fd082611c4424904112f911c620985ad0a2616ac91f84e91092257c23887db126111c621392f9143e171c09b848d02de152c238877f0f0a1b9c6238a2a88d712340b785e30b8e11ac2a588270ade253a2d5c8490b551bbe2758b2a8b57289c0b7895f0f06172c2a588931261152e09b90c88a27104c4d388491425104e2d684270a96259c47684130b0e2ae45c685ab12de256497c923f0eca1bbc4b484e9026a212c4138153122e02cc5c7851312c52e3e0b785e3091a11ac3bf8785249a25ca5c6c5ad0a96259c476841315721ff41a885870bd205bc2f1842712de31a497c876112d225cc4208785104e269c99589629573104c2c385e912ce152c2d58ab918d21d843e8897295731f443be89728b571ff4209c96711da16ac2a585ad084e25b4209848d157229dc35a8a73267a250c0428a3709d62cac6ed8a669657172c28f842f0ae63a2c594c899115212bc591c79f0a592ae655c87d112a92ae63c2848d02de178c2e3846b104e45749aa89e512861d948b480850a8e19dc51b8735028d104e2a585ab12da259c47685ad1492386c4a180b3082629dc3e88dd914e5104e2c7816f0782148c214812d0d6a25ec4d58a7313ca0de417883ad08252a4e3e88a7692cf16ac2a5926312cd298e8b0807e94bf1f445394a438f0a1e0c53d4967a08225b2476c5ab1322152c3fe89528b5723b43ea8967132a1f4c2d5496794861f541e0816f0fa6286c5318a5f12cd298e6378135027a194c4f68dc914f5297e3b084271dea376c5354a438faa152c476895302de0f04213896f14364be43e9896912e631bc4cc813d07ea2562476c7d50a9623b42c6896f145b04fc32948ed8fa6152c93189728a97109c2a58a2d0af21f4c3ea8a4314f6259c97c8de32526231440f925b11da24145f3873513da1d9443e8dd91b11290e455854a945b152c8208a2d146314e45334a2d8a96410428f8575145a29cc51885ad146e112c0a885e30026006c52189e514ae250c04584f300da04746ec851c94af06bc7424a438b1a29dc0b8813906f61d74458881b02b22d0c08a8943035e2fa2518c69723ed28b62a590410fa222ac53b4a1b8b5a13c42748de318be28ea4e6d18326cd203628b8c5e8a9716b42a589cd0faa20344cb89910ec205442f68587145920364e687d50b5a286c40684e918be28dc27984eb128627f670d8a48901b27343ea85ad1436152c53b8b1110562034414881f104e05bc3c1815107fa008400d8a311492386c06a8943038a02cc4fe8fdf0a1e28da518c7610bda178c246846b14ce1604516c77d18d1286e588882b101a20a440f882702de1e0c2f185870ba648540a984e9145a12342358a1a945b28c44fe89a717d628b2518c9a71269286e99e8539127527364e68b11231623040b783c1026e16b42a583fd084e286c51892f91c56290c46b89ca94871ad453b49cb884e4be452189cb148d290e21392f91486386c529c42725f2272c49d4a438b5a008400d80d709ea02cc0cb808301aa4a4c7ef850f146528c60a885ad0042006c539857911ae293470d80d5129202cc51848d789da235a518ca7301ae13d49c38197038a293451d850f1fbd286e4e68b1110562034414881f0b5a161c2e9921502a613a450d894913fa2fac51d4a1b939a006c010858702a603541e085ad0a960ff41c286b5129e02cc8fe83fb13da0dec7f749cd8b5a152c4ca85ab8d6a265a2a5c7d30fa20f0c3c287b9070a178c2d58b1102de209c414882b103e20342a58a7312aa1d3c21b86db265629222a5c5870ba648540a984e90fa2178c2138beb134e27344fe89351292123497c846b0a9527f609b80b324c927362f18427147628b497c848d08d628ca2d5c15107fa109c009801b132a264497c85870fb6144c900898b1236022c4c2898100da10bc2d58f26934f161c8c749878a32317a4b3c42714de4be453d4955884e29cc97c8a66927317a42e9817712a91bbe3b286ee8b5b16b450d89391526295a49cc9cd12ce16b450d84270026006c2f485d31572298c3e88a5f11262fac8bf85131b724be449c8a31011606cc52189fd14a601b44c383c3247a10bc4d38f270f6e0fea55cc5d30bd227344b385ad1436008c00d85870ec23e4c55c85fd02a604d44fe8987029e24e45888829103e2fac3db8a31134e0dfc5a14ab987d6494c63445138a2631924e6c9cd0b5a286c549c7d30faa298c35a8a5e93c317a46dc49cd8ffa295a377c5e90b0e3e4a2d6c6ef14a618a4011884914ae273452f874f0bbe1ad49428a6313fa16b44f0833d069604a44b3813915264b044c34a93879a05bc4e545ad939a297c3a791cb0b5a4a144fe8e3512721ad4531884914ae1bbc52989031b7a47f44c389670b1605bc1e7813718d628c24e6c84914ae1f3c0498a629397378c63746ef884e4be42c08a5f0ea638348f586ef14ad27263b285ef02963e4a377c7cf14c51bb62bb92108c171bb430586ee938f)) (q (ReplayFast.packedGroup 6 0x19c50581b50fa627c20c4c79b127a019c3a58188832f162c24241898faa27c209ac935026a019c55b8928826b16b4033892912620624276842725f224ec79487352721020e70d8083026a065c46d8948832f386c0cb87d51261065e70d808307b21f3c4a741898faa252209ac083026a065c12a818901060e4c81c899687271f3c6ec899486b31f4c4be4197810640e40418dd918ea1aa20c4c083145a10ac2918e4f1aca1aa209ac1350106386c2d6842b0a46008400d81891c9e36e406a895304aa36820c4c08309aa144c4b94135810613542158523026a393c20c86a8826b006c70d802101aa16b4041801309aa23b40458135031202cc6d08eb71b7201b451d87cf147d06264cb898100da350c6dc8424826b386c04184d50be209540e2899707fa236c3e785888107386c03389290b5a004c31285230042006c47689f50bba02144da8277026a27c40c4895b011601b404185ef02e206c475e92cf1c121b6c765408380ce24a42d68021003603544bc80b301063ada0c4c5ad00ce24a427a84270042006c0da8ddb037603544bc89ff1b4202cc0cb85c11b7a3f6c84e835913ad04d604289b50bba23b44fa842705de0e4c08a88fb0baa256c4ff85c1026a06244bc43938fca21744ff85c10726256c09a8979145a194e3e98a0a826b42743e981350ca6282a1c9c8c123c2462c22584f524ae0e4c0b8897890bb109c42e47e589ea109c3ea92930fc90e4e2bb84f508c225e446288cb103e203c5998be7072604d481e89d691f723b44fa85dd089613d42138523022a17544ff92931182462c8f0836724ae25e40b88dd911563822476c50f18bd217697c884b8faa281a3f2ca0725f227fa3bfc3e316b517562ea8dc08edb26543ea897c8e9749ec354c6a90fa61f5453d46a9944e1f3c51544d58f2617b4215852302ee49c2259c13722bd120636e871c88e316ec0c5446ba1d2434c1479068883b06c4183841c88270dec5a143dd8dba01fa189c5151ae104ae3fe895e810b1774213842b24a9019e209808509aa019c1ee846b0626289c2e2847112be16b427a91891182462c09589db108222ac4be412b8eda04ac09a897d02de49ca238c95f0b5a13d44d1806b12021df44ed446b8126019a1eec47100ce104c0498a2286271ad4033c4d5010a11c420985ad06260f74033846b090212ca2c4c0c1132912ce1c2858912de15e42598539132a29ac2e0854c8b1313d41c283de89671894314879910962932240c5ad09aa0f742098471010a1f3c189446b8b5a13541ee841308e20214189846b0f9e289a235c41300ce4d7c50940678b5a13541ee841308e20214189842708d61f3c51392f9143e1d3c8b0843700ce1afc051848088d716b426a83dd09ea104c238808506260e141ef84b30eea19dc34b85130b8613d42bc9189118a48243e78a3b08d647c2259c3850826021426a85ad07ba13d41ef85c308e20c4c3a984b30f9e28ec2358a6b085e3692289c7cf12dd12ce2d68471010a1354209831307ba0e1406b84f507be109c00984290036162c34b848501120c7c20f81b10f0a49fc1de8513084911ae4b7806d14750f7e21380130c4a008430c92f91c5e1d3c8b092610eea273c13b81f30e2637f41ef43dd8b5a104c238808509aa0c4c31480230c32288c4b684b312aa29cc717874f08d6264461e916124c20f744dc446b8f0a035c23586db149112ce23884b30826288c042896d0b5a135418985391c5624f4042847112da13542d6899102de0f3c09b935510ba279447f8a3718861eec2ca44b38b9228c2189ca2b12e629dc27a83850c4a18a429c8a6f252623048c5874b14861e6453d8313149e1774354899702de4b4a189c4f52526230c44085c101ae123423584b3132e275448189ed0b1226cc1898af08e9714e453780d70bbe38bc3a791cb0efe1b6c527846b2582265a278c9871465135626a874b09e2024c4a744f19c6a13563a58413126228ac70d86b508e2104c5118a130b8616b44c38a0f09e202144af85e3144e1e0c455897d02de4624460918b09aa484c37383bd16b51d2e0428471082623b4511895f126215e448b897d14ae276c09c875d12fa288c2d68013003606bc47d874b1426178c21387cf144e4be42ef8a1f0a3e261c507844b155a1f9248dc8c111ad245e042841311da257c2388963144523b64768e35127a246a476c8ed08e216b448b896712c6250c42e89fd0b96171c4aa485d8eba04dc1e7816f0f0a178c2b78827105e24243df81df0a7238ac42e8a6692cf11c44b189e4922f245c476847112c6250c1868c7092c704dc1e7816f032216b42bc87cf2426462c46088d71396252470d8a4c922f23b409b83cf02de11c40df89430f9e294c4a448ed810a245c1868e3912a6258c476895892c70f34042847112da05bc09e87cf084e25bc50d92f918de25a2476c3db2571212e2ee86a88b570f8c46f453f80fe379465b43cb8f9e265a042d35d0a7e021423884130b5a004c00d8a2312620f2c4be88fb035a16ac0648a268797288c27a842702de04f41e58c6f1bb6287a29fc0850b1e11c420983850b5a148c214802100364d74511893113b6050c4bd8dbd139246ec739897d01aa1e146d085130182284a289c5c3091a13d42f1816f016646749c3853f1135021623884130b5a388c042446f884e004c01180210036) (q (ReplayFast.packedGroup 6 0xa4414c827f20d90a4e1498f7704f63e5a149c28105263da2278c4ad1d1913562558e92893f148495944898ae646e2240c5670f86137a237c46515bd118627c8f2e884b1f44690441d9f6610747da442199be10bc67b441d894e3ec220cc33506e5099e353826687371a9c04b82679b221224133439987360e621f7cfc1212a0a7c8a543eb8ed246d21f2cf3d1f45077e2a481de87bf00a45bf412784fa049a095c5cb0255051e2e38146816b15ec05a43d98b86314a00fc021003d0f5e0df8faa87a300fc2a24367813e127a1aecdd100cd0d663c9936081ef03dc9bc433b8b4e4aaa197c1af021101a62ba806886472f6c98f42e98b8e22f200fc01f13750b8e1e48e4884cb06bc0c242558a1e238a0dbc795067506d623682b500fd069e2ee85d9088d066604b80a88313421c114905082f74adc0c4817b20210626110821f13a105ee115902082d705ec0b58543043e089c83b417b82f62e541158233215d05ee828904f047241620b5c217043a248a09ac55f0b7904ae27792a4824f1a9c1c58264816f159c90f40b589e61182041c85f068a14da033c083109202d4033812712f2020c05b899712fa17a46dc87d11329049e04185d30106161c0a981350106161c2fd84e902d616b409389310166287c04189a7101a284c507857309ae01b4095416b824e020c2c385ad084e227c08a87fd02a6257c498880d1576283a09ac8490105049e0338127026a05ac3be8a0a82d704d404181270b5a17a46de84270026006c1f58973134e20343db8a4f147e26cc04784eb06fe01c4131894f0a3623dc6c48f2e826b020c09380670b5a1f4409a85e91b7a161c0a9880d134e27844a4896f149a274c51d41358b0e47f450341278106019c2d6812713ae04d405b89ec826b269c4ef880d13ba224c492844b23e61ff44ac4127810602d403385ad027a0f14093813502d6281c91f89a7101a146c4fc89f5269224a20b5c7d1141504d62c385e90ec21ff46344127a072020c2d68127026a1ff404141358b0e27844b7813502a6252209ac37b04c6203451d41278106161c2d687d10ffa25cc0938153129d049e1bd8263101a28fa05bc7931271020e0418067140602dc53b83ef0106019c50180b70ce629da05bc083016e288c0338ab7140502de04180671406297c1b38db8816b02d4041904100ce280c2f78db914e649ec54940b5a082020c49e8a228107020c09a80b5016e049c0b580670b5a282c0bd89f107ca06dc06381a682f705ec4c389f482f713b48b286e71892212a093c5ad010604d405a80b700ce05ec2f184270fa61f3c4f88a07130e0c8c0db92f913ea27fc2bb81890f761fbc093417b826a02d40b5c3ed1c7d02de03389f9016e49ec52740b780ce27e40bd87d325f6284a05ac1350106019c0da80b512f24d944cb8ab706b102d62d68067010604d44c38ddd036a06642f1825505c64d9417480b5141e284c51589db089615dc09e83d10eba235c460918b1162165c8c840b5810604d44c38ddd00ce16b42f184210fa6293c4898a3f13da170c2258577027a0f142fa88c1118a462c43191e1103e23a48c880b7016a165c0b5831111621d6c1eb897327660dec5f3815d00561f74004883f10c22ff4197835c87af28fc2bb8a4f0b8617d446091e1084e06e46ed8d89255a01946d242e9a6ca261c1748579026e0f5c1ec87d3149e28fc46b844b1182462c8f088e9015a4d1a1ecc1370fa6293c51f89b30b8601c41bf8f1087af04dc2bc81510026186400d8a0f1426112c2e188d7118223148c591e124120c4447480ad268e2f7c4d1808f03e601c48f88f11079708e41198ed085d30ba44af839382860f9c45642e9a6ca1f4c3548dc912e50b8e4f886530ec23bd442542558126261c12a8c5b13e909562f1844b0aee316c4fc8a0b11ae23048c58e2312b604dc97383bd07b6484c4eb85970eba22c20ccc98703324d9455b8255147e1f4c5074255a2ca0ba43e98a12836b261c03385ad0dce06640da806705d21f4c62d8a12836b261c6ee85ad18b614e43738987036a09548f088c111ae4a4c2bb84f084ab1b9c4c3925f0dfe1f4c51f41b5941e287c92f88c7252506664fc89f5031315dc92f91e1123504d604180670b5a008400d8135031203540da825505c606644fc8a0712f2170c3e7839283331b9c2d683cb07b21d8492783bd03321db2171c2e3140e4d941e5cab70d510b8e12a87cf05c625e49b28996872713d44fc8a0b0ec225c44608b25117e256c4fa86971bdd0b8e27a82e314161d84049897113e223043f242e3a0720e4c35482e90c4a186417182790d82028c3728f4887270f5435442e993f240e452742e3861e024c1718a0b04da275212ac0b312f2265481c83ca836b006c01080d5026a17c403385ad084e10a40da851d0b161a5c242806504aa02cc174425584aa0ba6942897884ab109c97c928509ea27e44ff92931182232c5cd880f0dce49d407880a305d212044da41b5884e4be427a8c5f036a02cc7fe8db51b7227e44ff842f13e906d63cd8427130a25e42378981085e3a3c6dc4189810609540da8189072629340da8d6503120e4c4b783d7026a170c1f489e918a610744d7439387ae30f212ac083036a17bc6dc80830d5249ec0dac18900ce281c2c6818900ce281c2d6813509ea06d412a83df13e109560338652836b) (ReplayFast.packedGroup 6 0x2f043e98935a082347a494c4251a3e1fdc3e98d228fef109468f863d8faa24a2212ca47148a161c2128d230ec248545ec877a884b10943fe8b630b0e1fdc31e923f240232540e085091a020dec49d82631a3124a635a8d208fef1fdc3ed893a8fef41045e087f705e21edc60e47f7879248fc27492010f6e14246808c1d1a3201bc05993ad230909ce1f381130fee471c1398f008fdf143c3f747ff8ffe2c5a1b5c36b125242441508f7492530a7414f8fbc86d73f4c850829b228d0da610e8ee683c70da41b581e281071cf4041492586ce16f2491c21d2161246e35184369227244c6cc49178fa62fd2489c91318661f4c61749138fa21f54618450396b2140c5aa490599f233d2481c4ab083924063e989ea91f7289451487cf1441227e4d887d3135111ae235889f051e0a447e1489fa5ca443a235d09720f60a547bd427b88d6227c141827a913f227c84748f78daa1b6c97c8f37008a21f493746338c661992476ca0113e613dc4fb48e98aaa155c33a48079e9a3aa40aa8f9e805f00bc40348438856210a46dc5a50b520282465d1051f460a2486847e78fce0bea463cefb21de4dc485348bd9d5a3f049b88f82916f09143359362915b217416f489f88d609f483a427ba1d209ec8834879885210ac26f806685270a4c03f4281850201fa42fc85f10f23e7c14b8fb490f30a8414a910090bf43ec7d7829922410f369818b9f174e0f345ea44898b8e1222421c4291086019a42ec70100ce059242dc5e32655212e3a791808a6f436c29b8fc304fe43c229bc29504fa3e6a289c5b725ee4832140c5130502212c13f853690970a0487682951f2d0a0614b829905023e32421c50b09c11a4e2c789570d461a4c2a347e59e6e1dda149c2930fc90dd63b291d906e91f963f28843053e417a421cf6b050e3e1a41fc76506e920ee27d8c22907323cc04848378d061a8a419c55f0aba0dc2418c42f09ee241240bc26d00fd20363b09230900b01b45c147ff963210bc58d47f7866208341b64337866e1cca3fac7d517dd110e221853a8337137c27086e7015a066c3df47ef91e61a5c05b4081964a04dc04047e5852641723e6c58b0ec248ba1f9c14b07e6033a3e3c6a3241a472a359c55d0d663cda2bece0d0fee15f23e1c58f23f51e4631d803508651db65738d0b01662efa3b4c6510552093425d82a90e4e465c12784868eb718dc11a91548e970a141448de68d871e3c3c88d5b0f8d16562ca92728cf7192426445f58bea3ba2339c00f01190c7618e807e8ac318c435086790ac21ba2332c04f2345194e32a8eee8beb17d485e46478faa2e7a321c3c1078a31f2320c2ab0c1b4aa403f4493855a124c03f46039e0e08a488445f5846a414a2f4ce0300cd17561fa864689e3163c8cd44d589aa13c474b45ad854e01fa2bbc6a1095a1b0a291c1d30a4a148c2bb45978f4a3a7a2c6c5b10a42168c55a872708ea131a2c4c27100fd15de35891e886ef088c1bb44d5895213522a4c21f06aa198440b44418b664cd21ffc1f100fd07be0f7807e87bf1e946a943b582c2375a1d9c889100202aa1c3c55d0aa20d5e1a28778861b079403f42f3a6e2088442d40018002377c100c55d0aa20bcc03a41fb843e0d545f741e181ea4b7a000c0011c310406020937c80eb16d42d1818c80e7199429285230c8a4a02000c0011c26387414781d7055601fa000c0011be616d42d985b10ab615742af82c30f9a0b0415f8e2d09ce369c71081ab074e01cc186810103c201d45d541e18f7a4942080c073061a0c042da85b3000237cc15f855f058206ac7108da70ab616c416184e70aba1f3470e81e1079e040485141e180e60c042af80011be60b042da82bf035615742d987cd1c3a01d45cc8101853635ca03ac0011be60b0c71682bf0f7a3882039ce1d000237cc15f8e2107fe16d42d983a70abe0b040d58da70ab616c416184e71c5a15743e68d8d00e61ef45dc40738b260f3c6e684d10166389c0808adc809b012c06f8074807710441c1400180020864290820110721fd401d86430c8218dc7128e311c524bd46b98d49006601341c3807500e6117c0aa85331b7d00ee000803b058a08040fd83551c2e14941a88527067a38741c2883710f2078201dc20103f60d5470b852506a2149c19e8e1d070a20dc43c803b03c3384c205828f076500ee10c820106ae389401d8da703c238b4163800083f7080441891ad0002086440b81fb0cc2013c71682dd1b4d0d5e41d88b710721fd43ff80010432075c2908d7300660ed470e829b06ae3524026838700ea117c22084a101550d5e29092f51c52197c1ef835708be19ea1abc5b10a42168c1ab43df8a4211dc22084bb056601fa1c3c0d9070d0ed60008219008201146a48dbf009a05541da83df070f03946d382c51c250d5e8b384408403086410040018432000441f8833040335cc984829b1c3900067108357043214841c38741106200048e682011c52180c642803b005a389497a8d48800308642908001009a32146588d490c8638a497a8e24870f387471083570aba157c0fa8375043216d42d985250a4e0e9c19e8e17102e0e1c306832a876b086c0168155076a32122a2c21b0cc236042a1c8450dd502ee4218805017514de13e8fbe8a27144c29b8f8705163e8229bc2a1051a433a289cfa721ae0a2488542938526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae7d7885f1e26448c8908e43223600a4055863b10021fb42bb41b98e7a19dc1408411120a2e5c0dc8103059a2e4c6cc41b9882206e42818631022a310c6068cdd046e1fc2621c83116892e5e6748ceb0f9e339a318c63102aa30e2318d00f1e9e12b480640838b02176404145f98a722ad22fbc697036a1cf42fb87210bf2212428e45f9836a0a0434c85f7082e18c432581cf0e421a0c28482cb0bf2247c76d8b19263117e65cb82370bf118c61688be88bef1a5c0da873d0c621a641408c450e42147439e8be9059a17dc62146318d3206d434b863098a748ec6234631899a0a0439e8631188b31147568f231e263c7420884ad15a53116622841113c20b2c2fc463197d20b343188c42988b2a9c56982371c8517e68588e4304422aaa2fbc73d01ca3e0c7d78fb91eba088420885f90bee30146038a93010610bc3fe8b1a98873ab47918ee91e263c7410f8411095a301a61ccead1e4612b478e4c1d9d5a03a40024bfd8822390a318c0e51f823efc3188f8297d32fa475680db1d710a06158828097f7499c7564be981be03947a24be781ca3c925f1c437068a10e25efc0d30389278620489e097bb1a8c79b8bdb8ef6155433a4bc1811a02442c7814097330824777423b8476088485e405980b203525c9cb93172f3ba45cac21f1e252e4e110823721612e460d081c4904b209459249d185ea27440368b1d8f9e306a17acb1d0f9e2c82001cefb1e4a3ba417a885910aa46ac4778002971f46a49b846639d7208ec7fb420d841a198a5c6cb8d1e4208dc88f4b8d847608e47894b83885e3c725bfc6c1160508b61168ed504764242116c22f045a3c824bbc977045a085c774412182420222330c65d0cc242f20e3cd81238a071a494c42912512dee253910496c703ac06f8ff48a8719842a18d9096ab074c8bc88528c631a843184b3382aa046a58cd20d1ab92c265598aa70fa22ac2422c65510b907fe02981fe8dd72f7455a447588ea1cf2331c113004918c69b888450dd50bde06f82f6886746b42a443b38ca20aa412640a9806a02a42194377806a0a6425683b30f2102ee04a8377009e02ea0ffc0f90119029e31884ad014d029604a80a480a3198c02881fe94374d9437b86f117ca127440a8a1a95931a0424447cb99ce33d42178cdc87f30fe437f87ca94ab13ac52a49d180d62c621dfc9d119a60efc6534aa5959201c45524b05950a2d340378b14900b2014584806f160920160358804963301b460b4b17951a01bc5ae4a97977a10bc5e743c387862a5a57dc16f265d1e6635c879894f301b42bd9209103e29e2574d2cf20911ec624b88911ada1ec256fc291202d2aee7d7907f050a437a4e5d0491396405a55ccfaf20fe0a7c8904aad8c2e4b22550d0951f820a1487744d389a63d72549ca93154e01c45684a9380da01ac6024a79a07e2cca537d0fb052241fa536cf07220e1194882463d860a18f2535cf0701b23faa52fc66103fe21143744a57895a410a529c1e504ad229600688a4948f2f8c39e4a458e6a4a7a452c49922cd20ae452882a939f01b40378b208f2b01b40378b128dd71984375445990f211623adc429139d00b6016875a8f2312b43c843378f2a0cda00fc015003d22e625088b890d319744344a4390f2475a51dc637205128ce032905694630f0491e49c789e6271a4e0d29b22fa037c4e04165a2f205949a648a5914a23f20a1c14302cd1d9e3b38ef091fb123447e49cf8c3218a44e74a2d95d21c5c1ae42af8db20aba18ac31500fd28ae214842b1251110e9db844294370b4c1584a0f8faa27fe3e98b029393272458049fd8faa29e24fbc0670a1621e247ec4eb11f907b644b885d05b207b2157c1f1055d27b65f2926091ef27dc4f645d780d60dfc0ae454fa5f2109c8f7874d0bae458c47b854e93f31f5463e49f78fa233e469b49f589ee4eca4f6ccf91a711386270806693d71b7c03f44d78ae613ac26b40c580ce03124f4c5e32095261e4c3834893c3104488c49df8e261c640da49dd9e6e45c24ebc7630ebe20524eac765249127461e383c318f5273e42e842b188a019a4e5c29f1eb927263e88afe937726ec3e887d31a4926ee69387d51a510c4e189807e936b1a5c48747438d2e162c487466d8d2e162c43e84870e461d0c3368c3a93471f444d14995932a1f443e98ca493471f4c5bb499599521f54653499196f61f545bc437986f60de4590498b8eca2bea4c3d1e5068d0bfe17f9300930b112c27591e123a91b8e3718bfa8a23112c275851091af230c46b47cb8f961f242b58c3893030ac403f42ad930240da149c2ad05252606208902c92f71f544b6425b8032074400881cf04b6095c190808a8e0b1c140338d5a92f33bbc62340f180da13cc0784895842e423a39fc73f112925c6300924b26a925a628592a292cf13e408e4963956a4912444c209102910d644484348f6316dc2dc83a48e0716942db87b0833705bc3c283cf0335144e28085db259a144a361c6c30e05256e4208bcc92b316dc261495394de29b4012493981ca40aa471c6df11c524d63668db09253139c03347f798ba1dd2369c6d304e309c4158463d8dbe1c72212c4251a3e18f469187cf1a42291c52287ac8c7b18f45e087f70126339231ec63d1b863392212d041178210944248ce48c7b24a45e08935127218f469149399252) (ReplayFast.packedGroup 6 0x1f2404e85a724764cb40c5487580be0c1403f8311188e22ac91d81291519194e85390bf1f0621d485c42038ec2311c3ba89b70cea194a03cc05f00f2080a090c053007a0482374c65f0c6e19e495e93048beb246c2fa429f9ff23d1414f8fe28d43422c89b835b853e3eda101c2b305760ae415b830506160c3c188807f06d614fc32f8c95043a424c84a8fe31ede422c350804f0f7a1ba447391ab04060d441ad907d196201740518b7e996312ac3e4801d092d32565ad805d16f74c645bd8ad781462b5a29fc53f217d3216848828721d5246e48d821d04523b5217ac2f5163d319e5a28c670fa23452635c637046a357c0164c699df6456c75c4b17962e13740388b4515c52c5e037806b168a2c5a5bdcc2f18661f4c607491ba1223c8410d90bc8fb344ec78e822921711ace85e9053046642c22b6c4e7032e14722a2cb09085e23da22ac45508ae1472255d03910a61f2203cc7190566074c15d82b9056e0c14187807f00f2452c8a18fbf1ff244dc85f80dd012a134402787bd0fb2182a03cc879095601e476d805c8a7f3e0c14f905285670acc29f451ba28612ae847829f1f7501e624984ab25d63f047b78ead1e8a3e0c350807889274cec25584a71f7101e6268854480bf02ac24987250a2e146c03c91092216017c3fe81b50d663e841408c850ad91ace05584930e4a017c37a86fb0a12019c63544938156017c38692148157017c055876f050102ae02f86f50df6124c380806712361bfc03c81b5221638f405591090e4a2dec7d0828118d20b542ee850f0a2a3fac3f28c850b1e4e6c3594b7b8e02019c37a84930df102ae0da910b0e1a1a5c05591070fca2dea642c7e5012244140538f0698eb36cc28280671e6d029e04a80d9014d31c625680a898d7124c4f64c6980ba12b42fc910498cf2d1468946659fd6199485640ab80ba31140554c6584363c1a535ca6b1f41318616982808adb0b547f5416381c23faa0afc16302be15b2249c1cf03a6124a62ec1cf13b9316e00a800d011d31663a2826a983b03ac60e407980f22f8c0da4bfd97fa085c111909097fb414c11790bc908b073c42246558c9619546e34bfb8c962ba632a87748d67073c3ba86b30ef5295e31a91a280f3017c52b8078951b07145744a5785021adc37d81b50bba381c0558775039e17747038be480f3017c37f8078934b411c8118e671fb9198e3ea8a8c80f3017c140876f00f113765488a8f0f9e2a3203cc281036a017c62d872500f24d2c28b805d09ba17e4167851705aa0b4c5fd8409163226946cc44dd8a2e311435b81cf13da020e2c5895680f3017c62d8725050206d439e80790106137406b889300ba0b3c52b82d317f61024584913d1f720a643314bfba26244dc2568fb6961317dc21789048cc72ff489d44dd98b60a0426e87fd01220b3c16a8be9161208ec3318bfb1dd2399c79044dd98ba1c9203cc1b50e7a017c62d872505021b9c26e88930a160174167807894af03ec7ae8a5720910e261c48cf280f3311406b84e9036a073c12e8e4300ca01e407c80ff082204c40c285f7120a045421787f118b22ff67f98e67217113760da8c5b0e4a0a0435b81cf09ba142403386f98df627b226ec1b50e7a1c9414086b700ba147426e86f9039e31143ba86550c5a1d145fe85f7120a2c642178c5f9f72036c7f94a0f9632283c4e44c5b850206d4386868d0d2e4854041843f00ba316c62f81af0e020b4c16a8f0d020e102444385f7120a09b46ea85938b262ec262fc2d50211316e62d840905a63c32359c6550d653176380851c98b72c6448285f709f24a3262cc42f24fa44f43608cf0834705140d14c458d5229dc53987d123b92e5e72a8e7696c705140d54b199b462b6a4d2cb1901b6269258ccfbd04463e0a4d2cff704463f9a3ffcd79082d03ae07580e51f751dbe16984168d732d8c78f80e31d7113068298fe3212218cc84b4497873e1cc419e4475842a0d041c1838121f205541aa8f07048642b21cac03f1acd078e0a6837280bf06d4390871d00be140403380ab8d061a5c24b405f836a02ac38e86990d2e020c3908475220a192c88581cf21f6017c5cb8b2f083e105c0dd80911e0e3e841408be3095a0b2c8568225134a2aac6108edb13a1017e87d871d0d061a5c34c8721221a38ec71e88930a121ff42e9858722fe019c0488b191db63c1c260805f200e060414083670d7216f202fce3b1c7a055429587ff072a443c11287bd0ede42b488181e300bd2e5e390871d08ea441488581cf1f420a045f184ad00ba3b6c5ad89bb88560b44494405d93762e5a02cc09b01aa016402e47e58a721c9a35cd1790d7236b43f24c438bba10dc21c87b30a664972055c72101561404033850f0e3a06d434184978c96310c2ee81cf0a721c9c264939b092e063479b862d17ca0cfc3994c438bba16dc91d84c9008604cc2224b93988e200691d8631868a1dd21fac3f5258d07fe2aa8557037319d494440ab8e3a06d4055872108fa09440dc8b2f26ba02420dcc2510e4200fc23e81ff145613a4032864b0cee073c76d8e2f010606e407f851b030a04541568b97120a1fc42fbcb4519b906e60ff8a2b011a024402b87fd0b1e147424d89dc815717dc59781b50bee1c8428c873d09d2146c4fb869901ae192c0e786831db62c6404181b9015515de3ea87d31a51)) (q (ReplayFast.packedGroup 6 0xb7e62385b70ec2110401f890504a204b4101880d24b224a20d0c04f18ca00fc3ec8463039e00c462282e105be014c0d080f90e461a6434b8683110e023c40a89d70e8e151a0d0c053188a00fc0e78c6718d206844eb88f3246a49620d0c03f00a6319c3ba8c45039e01fc1a2834125962e440d0923b22ee45a41814c69807e19440e781f3260e275c3bd4c678d321a5c0464c658fb2118c0278c65047609745c9891298cb1f642318031009e19440e786990e261a0c43c8979163a244a3ecc7d923ed180e32886dd233207ca11dc603047642b2627c5df0c17182c0c24c498e9e3852621d1050952441a3eccc4908c600c402786510d321b6c36586dd0e2601fc4438879171a2c74487897705f6441a231c031009e1f642314c3980864efa3ecc7150e2e21e410144638616013c01883b30552075c38a91970e2e120c41185f712261f642318ebf08ce450211dc60304752f9e5f38fc0983b09fc77d4bfda14e087c86f48c79f823e348ad8f44847708ec77448bd9e9e3ee42958fc285f70bec42c91ab117a09fc4634b1d963a3ba4858823721592f8e5f4827f21de439c5f190ea97d33f047dc8fbd17c719845f14543a15a433c8868f070d4e150a5c6cc1d1e0e3e84073910696c719440e786cb0f8d27468d980790f89120626f848108ae4a224d9ccdd09d633ba0dcd1b303711a468d98690809f013c32049af8376022a4d5c0010e96360a027c30b009d1a866ba86e4810348947f8404f809e1902001c2df07c600c436e931904f20f541f082e1015a0ff404089ab185e26a44eb856311e627440018f06810300c436f86dd04f20ff4350871313661f3c4d789ad170e30040408c2093671b7c36e89b313622e246018c230103275c0b78def01020bd2350c7230d2e1a84883811d21762e3c8a246a189fa1a82596d0911f7a0a148754ae9a11643941428fb6809f0c3c0274a2da0263d724ccc6970ac602424bbc90f0d2e303460384f7180924763ea8ab0912b177c44a490f8bbe227c44ac683106e3ffa41dd107112a42ea155cbfd215a4b5c884404f809e0aac41d485195d225dc856483b809e183231bc4fb180d114e3518ffe809f013c16280310e2a1c5c182831100fe029c35986db133218dc48e8dfd0db620ec4d48c1f137e13e42778c17184a114c90f858b0202243a41dc7d3107518de6068aa7180e304427d91330f7a4512305c18d02e20712027c30500fe013c7f48fe3050a3d12027c31100621c5c38a80a710a2247430590c12292013c84a460b8c6e13443058c25165a45ac60f84f9182d182e26887d309fa182c47387df235619fc6c090bc923b247455787d50fa62ac45168ab290a3303455388510c6f42ec8479141009f013c31b91a290a313ec27a8c070b3a3022053c0310e2a029a364d10d219e3fac428910689a7134c81646718ce24d8a35ccb8d221243ec11e8f06845b08b48398f07046a4422017cf071fd64414017910882c71ae40b18f068d8b192c12281f30016010c0a1916c8ca72d8c32946058d8a18143644a6b97d229aa348c6910f892f8e31a8678972b01b4762416382c6441a5bfc56b1bdd2dee4678355235a47325b1cb631f7603647fa4b6381ce03847a2424181be0902301c603044608847904b1d963a08845ca4b1d9e0e089487d4b1795b601bc66f4ae992ee31948394a8d849a221c5744a5f8b02162c393473b8b4e1cea48dc5a9189d06ae09f81aa920b17b401f903b178121d634b85f690731ef467e47fb9bde20e23c5c2c3057e2d6a374d1bf2585160e86f9121050e41fa055c0ab0ff642c2055c0ab043639a483f40ab9daa086478940318062160c05582b70565160e2c18031815600c42ee83050616465c26484c50b721c64318818c8b0702ac18782b303a600c4055830b06220af415c82bb0b061c6c2878c43014e1ace5ad89128b0717747038719098e13142dc849903160634022869716c61924299858303891a8658e8c188957118c25545f798ce17da101c1cf0405029e35980a7223e086484846539e3e3ab406e8eb88a7f45248ad8ff680bf31a4792403180be0c3c01843ef88c614fa018c05f00620b0c1f7453fa27612ae2348f1c87df017c185805f060a12ac02f83ef0061118e23184651e410fbe8cb83ef0e1e0af437f805d1226241432944ab80be0e9c01844939e8a3f9c7fb86e91fc511c6374865f18d63ab2237cc85228d0fbe21b85df0f661e2442283a7857a0aca053c0a70d6500c60188be300be0c2c018805f060a0e9a1dfc3bf21223b5411e907e877f0efc11882331e410efe88f82351e250e9e2ef87b30f1610f421b8e0100fe032421c82b307de09dc15d82b7002a008418882b9053e14fc72286a1009e1ef41d3836b0bea297c30291a2874f0acc0e98836814f089c10e907e8063017c187803080f3169c238403180f2017c182830b062201fc8cb84ab00ba11bc38d8b7b00620adc15d89050fb230e443a90bd217e3e0c0538fe6806301fc02e8b7b232e124c4828c390ca60b0415f92d500622a3458b92bb14d100c602e91691bb6163c01888f70ada121421785b70b722c245a283a7077d194e43a8652920b2ba412648f791ee2412249d13d1f720a34873446f8e32221c34b84931872450c7df846f227921d63ec8c390452451c2568fbc8957017c43a8311060a0aec15c83f90956) (ReplayFast.packedGroup 6 0x42e489d8c5f017503ae3e78a2480b316043a28772809f10a421584e0805b000c01887070e160aac016870100ce00c448986d50d56074c37d87c6805b00c400187070e160aac48986dd00fe1b6c36a87090d5609ec38086fb00ce4c5c2ef889f08a5000e027877f000600c401682a70ca2013c35881d3042e0944515800d03e60164101402d809e000c10b802d01d600c4001804f03a61ac4515825700b31914348402d8062016436c804f0006085c51581d30d6246cc3e28eef01d61b7c0d08edb0e46146413c82ab0926196c06b802d01fe071a016c2ab07c2106c17b88b310b2414c85e91930059085e1688b5a834300c402c86df0db2000c02780eb0d62074c51591b30f8a3bbc76d872308aa06e202cc0310006013c0d080eb0d62074c03f82510042026c10b82911db6016461f4291804211042f682ab10a2191438991b302121f143c78eef0d0a19a40af8c5a84a340e498d4217809e40e4515807f0062000c02781a101d61ac40e982771db60aac39180590dca143c6888a6b154e247455741a183a602044dd87e881ef0aec51581d305721daa075c003009e029e15c8b5a80b34b8c317864d08d610cc33282910981013e018800301d6013c02c80a70e46145435882a70ca21b9417d8031000603ac0278059014e1c8c28a825d0d620a9c32880f70dc9029e07580590e4600c400186b1009e0a9c3288251014e085c372850f0342097210bc00300620a9c32886b103a6105c6b68021042d029e12880eb000600c402786510d62074c1728c451e6e029a128c059000600c402782a70ca21ac40f9800d05be0164075804f000600c4153865103e600fc11d800d2636004c39789130db61d3c78a85a304a101661858058814f2f6c4f640598062000c02782a70ca21ac40f9800d00864c6c41193b90dc9013e07580a704ae029c01882a50dbe01fc07587230202352c2808067097a12dc287851505561b6c36b80030d62074c48993191e6e37bc048804f14d621bc0bb882d0cea155449e8058814f0c2c1878031054a1b6c05341c7a04e26948569073221a3fac0e39104854b0a940758257066d10ce7c186331e890cde15282e5066e10cc07582ab0632244a219c031066e000c13c82e501d60a94155891307fa4c6421981d3138a1fec51589d688670aac1f08be7083603945c78f8288373b5477484711e410f8615590ad20e611c4884433785ca00c400186b10d410a9601880030d620b9415286a0814f029c48942fb81fe0502172c0eb23ed0946018800301d61b746ca8a6b01364c6c79486b103a61b5479b878d0f561a8c33a817708ae249210bcbdd0ee903ae00180eb00621c4c43c8121854e191435881d30d321a0c79b81f30c5a2f940068337263503de0f9800d00864d0c98d40f58b7a1ea424b834881d71a64018871301d603d438a8121042e06fc20d80f70211085e07580310e2a266407a412180621c5407a80eb0006048434d8b2f00621ac438a81a1882e35b40068015135e107a090c0f5034200c438980030e2a03ac0e98879024206fc1f041a18062048438a80f501d6000c2ee92c10ac61ac466680911ada13fc98882e4824301fc018871501ea03ac32280030d621b946a581011c6a1c4c43c87150d62074c2ef8141037633341288d6d2686048417241418192396404e827681eb03ac01880030d62074c38986830e2a21e429181a11a8220ec17d814101ea1b7c975805d196a12a410b40f585f600c435886450dca1c54389887903a60f8407a86830e2621e435881d30c8a18b421985810e8a467a219c6b103a6191438988791e6e1a0c316871525ea221498d8b5505ca0e5c5f2873287c3042470f805310c9050634b85f70c8a1c4c43c8f370d3202445e0858f028200f41f086df00ba13e427b89c916310f8638988790c8a1b94181c5dd27250bee01886b103a6191438988791129085e7d08f83042e3dba128c6dd0d62074c13b91a5002a00343c48685011d04066f38e3b0522360a075c10110a200c400186990e2621e40d082510dba039c075931884a3000c080885100621c4c43c81a10d620944083809b05bf35b420b4251800600c438986990d62074c12886db01ce4c62128c71310f2191444a86e483431a5c01887130d32191435881d312261b6c4df890f180e25dc9a28c0b251a3012080c715006103ae0df810a81cf0404073910701d63c7a073c0e701d23c1a080cfa101d63ab2027c6b11ada026c535400384a2013c01880030766068439182df03ca000c0278031034209441d9872305be49841fe807f068a1d4c17d84bb02010bee1a0821506060bec856910921f64414803865f0c6a05b423a42fb84fe2f8c85390ef21be0bec86e43039f423f047c18faf17d23eb417dc433119d0b7e1d9803f0ca2073c0f9841f01fe1fec4eb801b00ce14140464251809e00c400183b3007e0684128841f05c2158c0f040038342024c0018e350341000e018804f034237b416f82fb047647dc98c80031bda29ac8fb87230476194403f81f3232e002c006841707c2035426685010a861b945f18be70d3e233c33088b485f70c3c0d042df8062013c0d08ded0e2a1c4c5c682df163a4c6216fc7150e262e3443c83fd039e1b6c36589bf0dba180c41b8ab5127601fc0218f17117a0bec13f8bfc8343013c63281cf03420b7c4fb8edb0405))) (q (q (ReplayFast.packedGroup 6 0x200460a40a594d60292083ca2b002a000c0e880310102029207fc02d0126017c00a8a6b01fe1ae498c40ff80be47da076c02d00be0054001803105b21c2437f8163082e029635c8d94805f017455a821708120682016c0310006074400a805f005e03b4515820904f61c8c05287751aea090c10386410d6218b479b802d0a4a1cac3a2923511e61dec2fb88f710da154c07f842f00ba1b7c25b84bd047503fe8828c5f141d03b612182cf0c8102961218284809f15142fb402f8062000c0e8801500be082402780a5005e29ac0768b5b141d03b653580310006074400a805f0412013c0528a2b005e0b2c320865112f2005450740a58e4628ac36a86db0d96153c08392070aaa162c9a2856c809f00bc0018209002a074401887090dfe013c0b18a0f0d5603fa017c00300be074401887ff082e0b2c3918775042a29ac052807f005e12ec3a98322814b29ac391825f1aea0ff410a82790d9e1b7c0f38c7524de03b202fc0310e0e28ac38a86990c8a000c335801503a21a5c02f8055012216fc63384f1007e190435882cb0c5a1cb44c5405f80621c543898163000607443838a2b1db6017c00a8a0f00621c1c51586450496000a02fc699000600c438a887f22da002c32282910d32000c0e880310e0e28ac76d8015054a1c54389887f0b7e058c98c916d0092017c32082cb11bd017e01882790e2a1c4c0b183fd0e0e0a9c36482f910aa215c47787f9118e017c0148237014a3fb2152c0310d32000c383866b1456074490189210c8a1c5436e916d00160a460f98285850a105a125c1d10d962252083c6a30e0503fe36a87c6802b0c4400a40338176339a00ac0ff145600cc00181d10062041c040877d0496005436182cb0c8207cc005803f0426315c128c61d0dc9005630986510426190400a8250849703fc00180310db228ac0e881070d9e46cc3e28eef0cd61b0c1658b930c8108ae60e8eac820f38d407f8a2b006600c411581070e4614540db86410d621a8428a850b036e19041b3807f1a96040401887750f561ea411d41b780060744018865103e600fc35c89131096057e365802c820f08ac03f80ff145600cc00181d1006219ac3228713020e042402a88870b7e19040808d4b0d620fac0db86e50d2e167422e815f25c20c0a0dbc6450d6218b432286b107d61a4c479883718b606dc98d422b9c6a03fc51580330006074401886dd0dbe244c02e89d711e617dc1158def0d721dec1e890270b0215141259104845700c436e8e3501fe28ac00181d113ae23cc2fb86df00ba00cc48986cf0db219ac3898815020e31649758545042e446c115908d07a2163c4ee424ba27608bc84640ff8066000c018870b10861c1c384810700aa0b3c634864080670c24019405980b23ab205dc9b309ee13b466c4033806601fc1488003006202ec121824b25521c8c358851501fe1a84018807f25521ac40a040bb80620a44019807f1086085406b810718ae1c4c28c825f0e7a00bc01886510d621b9400181d1041200b2017c02f0176021c16a84110fce18d433f867908ce1974792408785563ee2019c2911086085406b800303a200c413c86d90d9e1b7c15282430496021c813872301fe107c156803313a21b7c36e805d13ae310458440339f72423489d803322090a96018829100061b7c13c821501ae041c389851904be1cf4153802f054a104416ad1231f5e0d7c86f42a5842a035c3208107048a146439e80ed805e0bf442c88550fbe1fcc47788c700be0a94155863508ce03b44de8ffa855744fc1af90e6854b14fc875403380661f8a148c031000619bc355884303a227b2142c2cb0c8109ee6ba897884bb15542b392f2805b1a8c3ba400380061bfc016425989de13ec677423b9b6e4692101c4672271016677d82851da900b600180310e161c1c0168a530062016400187070eea1d1c4224059806200b436e80030e0e1c2c15580590db2071e3ba874710b901664d689b10f9e26a2016c031000600b4385841705ba00c40018709009e071c3288059007e07cc0e786ab0df1071e01880030e1601fc954802d00621c2c3b740598062000c383870b04ba016205dd0eb04fe3ef202cc0310006016432880bb0e161c24383802d171a08ec0f983d7263102ee01880030e0e47da02cc03100061c2c383823b00fe1c2412c80592552039c16a81072631016600180310e0e1c2c12c823b00fe00b438486ab0daa1b6c71a92a925c6039c0e9891f155626fc79b893b0cda4c7455484ab251900b605d80ad0062000c384870705ba0b54380806704061b7436c86df00ba071c0328053005a073c01f8c6910ba275c02c92350ef623cc3ba844711ee15642fb92590682068426b8371018e0e8445185928407000c38080670df602ec16a80310e161aac0e38641039e194410141c780061c0403386fb00621c1c38586ab047600b40e781c7039e1a8c8f3421798863e820d0d1331f6e12a489840bb8062000c38487070e161aac027802d039e19440d086dd0dbe017479b885d00b22ad447985f7017615147f941a1806200b432881cf00061c2402786ab0df60684101c03f13da07ca0d0c1a1000600c4383802d039e1aac384804f0df61c2c11d81c793da244a0d0c02d0062000c384804f0df62d8c018402d8062000c383870b04ae00b205dc8f70bee151445c91051f72) (ReplayFast.packedGroup 6 0x13a42458449099e066c57a43d799aa0fd4694436780ee0c042d583fd0b8a14e41b883d700061f3c3d08417083e0ef40608367231223048c593bd10820fac667436789d213ec27e83671a090fae5048a0b198633241a9835f19790f5e2e2813d157a24ec3e783eb0a3e1e0c0b78841089a000c3d08c6f104e13a434083d70de60454251845315dd113e75092c480ef0c040c885ab07fa0dc403b853908ae4d7420f844f16e603048c5857116ce23044cd407786e216ac1fe853925d24d7403b88410f9e462c5488b75118203042b8899b16d1115e9ae8a8e87a704e410a837d07a601ac04892a717761b7c78c445388a64bba22ac30115e1114e36f891a889f2d245868841167511362f38afb185907a63af8699112e275c21d871d03d20b6412b444197aa2104653436586ca261a087c34f021e0d22219c75317c1106e4608b248813170c2e0842487a32e8c58783d117110fd69438b2487df04dc27793ad0d76206c2a0815c87d71f3c56743e196922ea45668cd107b223e466043d78aea14c21e9c5c309f637aa1e8cbc707b22a7a1e1d2bf069d0f0619f8a470a75059e5bf816684e309c415a43a1802e19ca1cacdc90e9e1f0c3af92dd0ec64764181834b164e0cf4443802324d90dc61ea88de86bf14141af436791c617ca138c1f104e218b21afc8f30d2e1fda1a9d1bd22ea122219bd27d1ad21442191c93111c90c269d193a6860707548f642fda5ba19444dc42fb8f9e3232075c0eb145103be2e3859a814b13bc077405f814a017a17cc4990f610b8e17188d285bf157416f42f78cba158213dc3ab04f5077627581dc85d7090c1ca42e58c561d6a0f6c30b03d90b8e6ec851285bf15443bd4199851a066216dc769156900ee11c803a819b034c03380cc85ab1e5c93b42cfa5524c6c2364203885e080a156c4f718dd0aae27b8ad0854f1e642de42a58dbe145448d429186220a1e28a87210e461a0c49a42858ea21a5213dc3c105d60dfc1e9419d8ec2498434c8ef10ea2312c36187c10339097e57280711561094680491130a56445a125c571266d091e28f85c9113508b627e84fb19ad08ae4ad8ca283431ce40d041dd885e171c0ee4217930a2262102c7350409084e1be9326841f123422584eb11622264257420786fe080e0388202805700ac59940878ae6021a102c8a9091103be05993ad1012028c07741478cee1cd40a342038af61cfc9b341ff8cee1cd444141e78d02078e93087350911077622588ea83b3123437740f394f2202c03680f2836f15ec03684f9246d0686226844f0c2106765cc81fe82c707644e340f18166057c07840bb914602ea078c80901e1057e5cd87bd275901662e4805882633cec6be81e2820f015404740fba05e3d7c0728ec681cf3b0c49c8f5a817702ec6c38c8c81af2b7402fc05f153102ee1718e61173902961e483c2810f171c297405f879e2b1a02cc5cb084900c67528eb5050e3a9a017c9cf1835005615391968007000c00a82c10006005416686410006005402f802f00b20b5c0188087014a1df43389296814b194430486cf007e016c0e88c45260e2772043c05f005e00fc001801500b647dc98391fd116d00be001801505ae0b3407d805f05b600c43208107041e0fd405286b30eca00bc47f83530d7217dc389872714da039c4f08b18805f041c07d8003002a017c16d83f5059a190410780a50eca0b5c3598031019623fc1a986b90bee1c4c3938a6d13c200bc03f808700e2140c2c786c4805f03ec622800303a200c436786df102a03ec02e8c4500be000c00a82db0d66074401886b901fe3164389804f005e02ec89c40a58062035c00181d1014a00c2083c01500060b5c07d805f05b6016c8b681070d721aca083c01500060b34320805f0062194402d916d26c618840e882d70d8603ec02f80310dba06da07dc00300b20052076c5c313e902964909202809f013c02e408784563c1a02fc01500060b340438003002a0b34320803100060744104824501da005416d872305ae2d6c052805f01f6134c2008b1881f7000c00a82d705b62d6c01881d1041209140768c450eea081416680fb06820d141d08b97020e0714069819d031a17746ba86e50d5e1ab428e849f12c5041e91a856b164d03ee36789d70dbe03fc91a8bdf0a3903b60af80d78026180a052c003002a0b5c93f405f80060054166805f010f090c320405f8006005416b82db16b60164065806701ae0b3410a805b03a2017c052825f0e46145428c80fb00ba1cf4200808702622c22043c08722090296001801523ee017e10282cd116e190202cc2d7082d00b63098250802b00b40018059048e015405280310e2e0afc02f8015020e0244044858b007a010423f8569030a29a40e24059814a000c01682c314560adc15f805f002a0744018871706160c14329807f0f16365402c9197090603b458c85f707de453c101800481db19443658f3701d901663298b2d1bfa01645748aa1046a11a43de8fe315ce13448b58af681db1b540f987c30086313a052c30f005b017c001802d014a03b4083c05522d2163c4ab821281db00c400181d1002a017c01680a501da28ac02a8c690c821ac404880ff9aea3cdc47940ed80aa0b3c0ee9169072a1902052c0ff01da00b402f800314d6041c052822d0c820b2c35940a580be00b407f8015014a)) (q (ReplayFast.packedGroup 6 0x2324382879314562d6c5018b91075a2e520d6c2a5004202b451b8023149213e40f6806d010a004c00d808b084e186453989550bd210bc797919922c207cc0d6807e84af02b4010808d0fa2288a056c25500cd008e010806704aa250a010c08d00421e6c35480210b8a07b404686290c5618641ae870509d228ac5ad80ad077a4624460918b0e3e1f54136402180ce095c010894f0b3e2522010c257056a07b42bc80130c52008c31580210c32006c17e8a7b149a1c144cd8a2b16b6230405683bd23161c7c172899285fb095c15a85f1054a02340428067084e004c011802100364be42cf8953147e293c4188115189d0ad603384270852176c9488a7a84af1f4c12b42a580ce109c3a1425784ae0234136c2e512f9095e0f68579011a1f4c4988a271bb2284c4cd88c1231615bc2f489f083db0234042806712be09544b6825712de167c0f64257810a02344af806712f609562e9907883db1f4c4b941ad80420b3c38b81ec811b06b40468051084e004c21586250c320c1c0f981ed0dca177438b84c2835b014400980230042186400d81ad050235540f68af903e506b604680510c4a186415886e4811b312401180510bd218a4717874f011a0cf48cc82fc811b1d3c9df91d923ee014400986190eca30f420a808d1d7607ca042d30b035a06ec04241e5881e000a046c5e900420b3c03f408580ce17ac6de8629004602142f4833d05490216042825510f102160de8301010a04a491d84271bb60c242c78067084e004c00d89b51192079418b8719011a059a0f2c0670b1e109c4da801300360a0415a81e5011a2c9c2b580670b1e109c4da84e90bd636f46f7870d14560b4413680bb04ae000c027840d22490c262c78067084e004c00d89b50e121c4c38b8a2b02ce023417f82cd14a50c06213806708560c042ee850109850c0631286190dca0c040f6c07f056607b423643018c3218943728067002607cc34c8701273d059e2c781668563019c280870110f10a96094874f0695095e511897d13b6287c3c389f084ab1c04033424794660e8c8e08ebe80670c24019422b84563d041508fe484570a7414d8f488427084c14e829b1ec9084e7a982a12039083613e8f4b0a563e42104c2950512400c29590d083f33d647ae828f1ea507de1a083c083e3404c9688a2c83db0af415d8a2a805f00bc55941e98af6084a028c31900a1078e1528e1e819716949ad40c581960312028d16100a1077e31d8c70833746bc96e4149a31a1c7a03bd21d041a4e5a028cdf700a2070c974405188aa01442d58077194a2b0c5d081491932237c97483bd03762cec59288c1231630b41b88c7c82930ff406092e880ef01442d58077194e278c5cf89e515821e0418081e91672237c1b883bd18f605bc61688270d02078c64b85cb0a9632741af8c8f0a72328c24487a1000501de3e780510b560ff45d18ac526ba2cf446f92e906e20ef40608c7f1936209461640598232045c3f0405180a2016413c83fd00060eec43d88bb0fad016622a80770272054402885ab0a720c6c46f83bd06e205242f2875d0f02078c02c81f103da066c4c7898d179a2f0c5c28ba70a3e15d41be81a900061e8440d881d10c623c4458868106c60d843df84890a5a07dc0fc8327071e0e3435281df086211420cdc1f100b204e40cd8ccb1856299c532842504560df403583ef105234ac40f835f168634320cdc19b048d07b618d92610d3207943a381ed112e095c38e82d704121b3c51589ec848f147c3c08bff183e05bc22688410a96000c3d0848b104e309477286810912305a0cdc57506fa01ac0d484b3000620745018a01197e1a041f787a1198a12240cd41f180b21e0454d8aeb12762b2c420851f02de1134413885b00061e84245868115e612247728ae283c7237c18d86df010a1b4c9868255253a132c15a82b105a202440f887e504de0b2c4ee939b0aaa156497780631b0905261b888df077a14e45ea8b011a72334c420851f0b9215d40a4878302de113441388291a4e152c2458681103e34cc77281a91a2a078c61841498aea17245ea8149079a334c2208827105221c4340881f035230c40f282ff130e098419292fc82931774180814883370d7c65c407788aa01442d5831b11be4ba41de81bb16f225ac4b68b0b0bca1d743c0853916e20dc45a3816f1082000c3d08827105e1a04123890909161efc373807716ca122442d8b5d06be2daa03bc5390636177436f863d04aa132c33d405188aa0d9c09c8579033601dc2f085ab04f20ff45eb8a9d0eba237c1de8539179e147c2e08003077621dc43d91ab0fda0f445e28b2507b223044618b8710c622c434081e500a20d921e8c539179e170418d8a9d02a209e425086df0c0a095494e83d3170d0d9e22a819b00ee2c340f4c1bb25d1066e3e7819a82930f54136844f0291066e22a85390b8a01dc2d5899717a24d7418d88df00061e8c3d0819b178e0f441a981e911e62efa0cdc31b26ba2c3c54f86df04aa4a741e98b8880ef16ac1fe8191060201dc0a8857906ce14e41b8819b07ae107c060840907c215bc2a6918b11822c9445f8a4d1496346c1af8d0287c30c0420f8a0507c2281c60081e5050a498434c82570e8e222421d43d787ae23e420f419b8af204f42f08b03157a2b3449d875d02de1e142b7851f0b8231bc414844d1116) (q (ReplayFast.packedGroup 6 0x3cc1e487fd1126269c1ca8961122a02944b240f38fa241043fe80f3161a25441ca40f3824a1d5c09280f3208226241ca412581e61f448208539179d03ce204857b0fa2174c5f5889320821ff44d3852901e62a745e28a9700da13e42e382550b0e2f2424680db010e4d9c051888d111e01fc18291e11102024492f84af1e121b9c35f8f390e3903ce20485d311264104531856905de135c27c842f0146126409280f289af269c4c1839488131f442e98beb20822ef44bf8394871f10241c787b281b7135c06d80868ad324641ca43d18ffa174c5f5858700ff1a6414292610e8e096c03f83d0828f1d9429c893b0eee051c3bd4565882a0c141384381843a3baa0b6c16d07011386031802486270c4c39384e08ac70ec458144c38996131426183c30b721a3a2b0ca931609151e2c1854720c20a74871454785060a2c844439f873e1e62230c3e71e010cbe7058e0f0f4a37fa074c5b30b62151c2cb8e7c81c70cbc0718f3f01d23f62071c0e319fd108666f8ce908422b6c6078b1708c109a6037896681a3142438080d104d1154e09781230049153e76e82fd0a9e08c4114823d20a1153e1188edd1da6089c76641f9980a13e46034187830e07e414a8ade830f07e4816829b2029034638085090ba6034434785b9030d034606881d300ce174c1af4067824604bc033454da18a426c10d8f2c865314042d6426989ca138c2aa8a7e800f23bc3a083290656001c307826882fb05f41d445479d363a642de4545a08a3d8414d90188a8724ec568842f15a514fe12c8b1885f7322c17d8c888a7700f46e792e08a6b3b3c835906708ce17da197d0311ec2036c7ef42ab8aca13ec15540c7818e0cba26dc2bb0572136a298c71522d114be35884aa83bb497c0ee88a10f3e2b2219bc57110b6235a174c48d05d21afc19b45238d6e09da1e1c65103e627aa1cac74f003509e69428129072a47da0fbc5810ea60f0c1a5834f0d3a07da010c27900410ac613c8aac80ff0ac403f41e383c601fa167c279059d114e229807e878709e41e1405180a201fa016c2790059146e13c8a8c847709e411d451384f218220a0c27902810be613c82f888a3114403f45118c7a01fa157c2af00fd0bfe17f807e8893112403f4441888201fa282c2792349140613c931a882b105403f424d84f2093227fd2a100fd13c613c885287a30f4403f4495892a01fa270d36900fd134e9a9807e89a309e44434333866601fa267d2af00fd133613c89b8899709e48cb44c184f22242192c32500fd0aa6154807e85470a8c03f426f84de01fa0f9c27903e512ce367807e860b0c1403f44ab84f21b9213bc27904ed128e36c807e893f1d3497c92cd0af911363c2844c83ab07540e78129068d09c6138807e893338045228de8892f028c7da4493846a43ca236cd750e9e0e3c8e543c7875a000a0e4c3c7232903d61d88002813f42dc78d9131226a072489b409d80a201fc249829b041a0a546f0846d25521ac46a284171ada0f6c00e809d013e177c07a449380a201fc10692a908da1ac400180510386050214bcf59052e3d92106c74f04190f961f28f9d04fa3e221f2c2950512432a0aac15504a3094414a827d1d4d05560aa829505120f920aac80704fa3e2c0aa8f4a89032a0c589806f16810f9686681552005094675482891ded083602884370ca230e40f9407780ee083414a82971f9a3f542958f50841314dc1048f17117a09fc802852b21cd083612882a107c90826104820d07c90e761509150822304441ce8e8880ef3c5c45e8299201e44f4295914c8027004c03b4271802609c20cec01303390a460098290850f004c1434131802604c2090c013024106e600981b881ff004c07f447580261202040c013010111c60098b9888d7004c62e446380261daa0d1c0130345115e009897888ab004c4ee44518026286a227c01313d9059600981648893004c4eb444180261b8a21dc0130ba910c6009893484e7004c139442b80261f1a214c0131e6d0fce00983f2819f004c067442780261b0a20ac01310291026009920287eb004c61d4145802605121f5c01315c10f8600987ac87af004c5ec43d580262bf21e9c01311a90f46009843a86b3004c1ac43cd802648a20a6c013029905f6009817c8783004c29a43bb802648921d1c01311c90e3e009920c871b004c8e443718026486a1b3c01317c90d9600986a286c3004c3d7435f802623821aec01322ed0c9e0099178864b004c368431b802618b2012c01300490c661d78002862f0c5c118c29d04623c6410c8ef2846308c410d90b4862f0c6418b822505ca422218bc31720b50c6676f831785423a947b382251ed90c2618490a1050643da184c29d051641aa183c2271ecd0c06119821d1f010bf617e823312450bf6829822720fd095e28d8257053a0a847b942e5853a0a847b642b58026051461a42b18026255c40a42a5a3422dda136d06f05363e6212bd09f05363f42109c213139507b686a8f95052a43aa0bcc179019906b63c9937a82931c5c15940ad83a6073c986860c811b1e349bd4085826e1c7c0a488290822483a033c01303a63152011c29b20d5008696e89b9222207ca00dc013086e35d42e885870ccd004e2148067119a0ac401181ed004202340568a23054a28dc04280130036022c03386290c5618640d6825714ee) (ReplayFast.packedGroup 6 0x157432591cf03e505b601a84ad03321e4208fc6751515046e07c84ad1d2a1e9473c40f99b061e946ce407b8b6a16c4293807b01f20284012410d812e077a04ec5b50b4606342d885a30992157404e8345239e0f4204ec1cf0b6a16c4292855d0b461544264844125de0d142c8407d849e1dea024c29f0512102201dc74b050635aa01cc4d720ca0a6c2374027861e009a015c28f0201009e08c80270d62014415884ab0ca2193420b83db08d5009e1878641004e01441a2834102360f9401c809d1e963e1c32883fd05f200ec289825102aa00ac11b87eb10d60e0a01dc30f0c82009c0288651015a00ec35584ab0df60d9201dc30f0c82009c02883450682046c1f28039013a07ac10a82f91f0e06140df92ff0ca202b4238803b06be069c24c869905de197431a867910d2233c0aa91ad05d6152423a403b813a0c3c320802700a20d141a0811b07ca00e40c281bf038619041a28f4b05f204347c3923b0ca202b4024802d056212ac03e825102aa00ac40887eb065a21ac23a803b048a0bba03ec4d100a601f402b83f509361472024c049042a190432880ad0d9610ac3758687041612641778a5708e90276028830f0c82009c1a2923b0682046c14a83e50072194405684af023e177c04e86cb08561bac0c6821503d6196c34384b106ba4354024820b0c6a42945bd8678823f009c187864100a20d1491d834102360a541f28039030a06fc0e192ff0ca212ac35590d90ea6311c55a84b1023e05fc26e80a316d21f3c5b2411f80a212bc14a864107fa0554268851305d6047c10a90a50cba18d41aa816c82ff2a3c0518b6682370c3c3208027068a06140e1800280730c3c320802700a20d140c281c3007209f4001403983da0c3c320802706823e74028830f0c82009c1a281ed1e9a3e840c281c325fe48ec328810d07160be40bf84ab0d56105c3a98c4708e22ad446584230072046c2898251100e00ac17a8811044a072c23a82d71e85046e7a6803905f23e8432082150d320bbc32e86350cf2233c46887411026073408d835502aa090c23a417f804e0c3c3208fa100a20d1491d8651015a0ff43cd86cb041a10ac37583b7042a196c34388cb10ee0bbc31a817e83db01441878641004e0d140c281c30512000a08fc1ed051209fc884402780a20c3c320802724c20f42013c30f00a21904328802724c207ca013c051061e190429e92ff156a08240c281bf1276109405185370386009c01f81eb09c2201c4658f4d1d52047c58d863f00de10d440c44e180a20bb458d81550005135e574828908dd12c6465827f052a439a257c2950512433223ac4751ef91266465827d1f2111c62388f9885df3e541778fbc88eb3dfc13e8f8288e33ea413e8fc088df2ba47c782831ee10fc61f8850101360fe2147cd77051e35aa236c46d14de0a6c14a907088db3e7c7d7828f1ed911ae1a4839725b909b6550826d05120a0c7bc4469985e0ebc5ff4465875e2b1a1e5c23d07950a7e14f8fae877f426c7e3829b226d0dae172836b046608f475283bf05423b7a231c46908ca3f2a145cef31dd20a2c771444b8ca20c1e22181f28603406c7b1829b208d0bf617e830105360a24204822720990c0614f8301060d008613b86150c460082221c043030910462af855b0a4e13821e4c5dd07910f46328804303e50b961728ab880472cb4011828907a1102683083d79f160a6c86f42199eee08647c243d185063dd21e4c35d03150c26184846e873f3c3c1508ea88293052432043178d62194425542f99f163e7c13e8fae85df09f47d242e585ca3ed414d9088853f3e2c1418f6c84bb0adc2a740ab862e02aa011c0231f2908ae115829e842f163c4ab420f90ba1c72102c37f18d907a63b085d30b0e141c1eb877a81b323242db86fd1486036426f41e7919216dc37e850b1e6a290c06cc25d01b10726206800282bb1604221415b827207a20a3c2f900a10496398839e82331d3c21b884b01e70c0c23640f18bc6083a06fc61708d5036e0e8847081b311d423140b1a68a2ad40da40af89de10bc06d80e501be085c258408b915e2734457889d1152478421785c7267e036447e401190561c7a004c0f3024a04dc3e885d317d6224c2f289a704aa161c004801115da2bd4572857b089614e40a3893b26ae2b0c28f82070eba2ac4458820524c1004600485871126269c0088933071900464d388930ba62fac079812504aa161c004849f1276004428f83c90b8e12342269285124e0e32008c937071900262e9850709d2161c12a812501e60f243e88beb134e0024008849f084a022c520838c811715d4059808500da01ac8cc8c128023340c68d80f10822098a004c5d30a0e13a412a80f3024a0f243e882ef07a215ec0368085016202bc0088a5b14b22974036857b026e14e4696808b198e09cc64f837b02ba056c40d881d0232045c43186810012072424488611aa1022e518856f184e079c413401180da09542e98beb0ffa224c4d3849f263a0e5400c8011011a27ec528808b14c60eac5c143d18b0e09542e98beb1a1228bc1c642ef8ba6141c27480f3024a04dc1e489d323e64eb405285411036175c53187d10ba62fac1e88c18824b03cc1e487d10ba62fac44987fd134e04945478b6716be09542c384f916da112c05986bb275a4d644048c6311ba2c7a092ca6304aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2aea0e1c2e50609069688c9127053a42020cdc03302fd06665538c0d01822e020c9c00d03e505fe0488561023905b61168872827b13f427a84fb0bee0e249c0805c8277028c3608f76826334ec27e93a4824f18dc606411f80f62b7208dc0dd1fad04060d282c5032500c633e83050e160af41848031046a087414540318202046c1148ecf051a00c208dd04d051a3d9a086c227047a3b32053c6ff014e0aca080d05b214208a476f40f984a61dea074c0e9090103ce83891d1215503c604a813702722a52015c02b02020a5414d8de081d32a943ca8bf8817302e45af40e585720aca05cc06f163d02a62c3921503d202b438c8c4a814332ec3ca8acc813b01ec581409581262a1404a8a8f0cc601ec54890391506024c54285870bfa29f40b78095151e1e0c48a8539087624ec540915d104e17fc4d38a8910b62a1a049c07b01262a4204ac07b0d6a2a4203dc01b00521f4c3e88aff00064a1456580758756298a014c035125a1ee400d8b1907d61d3c8cc8755137e10dc3818aa70db61b2c569842910fa0aac04885610a864c74797851d0e261c5c38487731e623c24799855504461ef42738eed05ae3c9a00dc539242a24ec004803500362b6c4d38ad30a12145c56a8ad10a8607743dd80550052410454c40738b962ca2014c93b15b607640148ac680ab15cc28f85cb236e03c44548b22805304f409b8abf07262a1200dc009006a269c569892b125a17c400a879b247e480400d89bf0fae13a42848ad10e6a24ec2a1890b121a2b542b9848924d6147c40188a9115e47848c188fd24be4d9c02580950f7600a43ee80b9027646da01ac0350bbe0154106874f250a066c1ed8c3c80ab00d402a868b1c5e1d3c0794055a3ee00d2026c6b70e3900d642487b9061e4d7426e8907006a2adc026869924c2225c14289b70e8e217438e80270d9a10c4214857e809b2124001805126320df4236805110be009c36b86cd07860f44289800d04ee055201acac10f9e2b0a00ac035129a005402689470faa024c497404d806a1ad44a64035802a24443e783e1128d00564a08015125e244400481e9129900564248940800f001c2ae8551002a11e402a4015809a001c03a80150002148455a81cf0996149422084bb006a16d42ad8551090e01cc335807b25dd025e112839a80f715742af833f06e6039203ac0070aba15442c6805586ae001c2908ab50b6a4bba01ac0070996011c2908ab50cae073c2da85270ab6154416d80350546163423b805505860b0454593ab1cc501562da805505924eac20840558ab6157408f404d8b6a168c0c6855d068a473a01ac521156a16c42ad85a30aa20b6c263400788be027403a834502fe0144186810d006a001c02a804d1c824a2c03d84ad1aed01ee6748c2106fe04a45b3404d88be027403a8345067e05fc186810d006a001c02a86bf07fe073c2da85250b46013403d8239046e087c074832f0cd60c6c05080970b122a2a050c3df1ac5025e2df82d9106501ee026800702fe0c340288075068a027403d811b180d01ee026845f013a01d41a2817f061a043401a800700aa1afc20584051cf239d431d8981023603e4054809505a236ba026c45f013a01d41a2817f061a043401a800700aa014422f807b081639e46c184ad009901ee35f8ce9181e08e411b807b1b163a446ac847d09a901ee25384ad1b1e364c23e8d3e80ab014472f8e371cca39c43d28d7f095a33a4026cc2105e20dda01ac5b300ea05fc1a285a30f6a073c29283250d120662003c075067e15742af809710660dcc00382cb0001001e2ae855f00ea0cfc04b837306a204340bf830d068a010c0e78261000e00d472f8e711cd63944394838b00aa0cac03988611cda213c09340079c9a38ec719838b000e0ee201ac075067e09842ae855f012e0dcc0bf83450086117c0e7855b0aa201347408035090a11fc03d83b505d500d6130855d0abe0dcc41985b50b62149c03982d7014204c401a404d8aba0d4402181cf0aa2102c0b68e5b0ef209842ae855f06e620cc2da85b10a4e01cc72e82d70d4e0284098804c82db102c1c5800711e9025e0b68097000105b6086817f07fe0c340288075067e010c2d68e811c8e39ac72d840b02da07ec705416d8a4a149c19940558ab61544242847f00f601547228dd2812f073c03a8043068a0cfc0bf830d021a05b413089810aba15443bc81cf0a4a19ac20a404d9a9a36ac11b8240806b39e46c18d531d0636bc01a8097046e076c426804c82db15742a8877904c2260403980e504c216d42d182e1025207840c540e58386039471d8d831bfe354c0b68e82838735fc71b8dfb1a9e39b40b6c0970442099a072c05102da03946bd416d8b6616d413083a90716070c2058df502d9070e5fb8c771bea0d5411b8d4681cb38cc6a68df91cba039420582f282db2fb463b837f02522cd2086c17f07fe0c3403a833f068a027422f81cf0b6a16cc2ae855f0b460a8c154800107521ed40e1816d06e604347408e6b1cb6365c705838b06aa31e45f684d5044a11f46b0416d8cd60b0c545410d82da39e40868d8282db15742af8373039607343d281eb02da35ec0ef8d6e83d7395c70281df87160d5463e41cd9d2a05b46ce41cb9afe05b473241998aba06620e1c38700e906662a8877882ff15742a88075068a1de403a83450086) (ReplayFast.packedGroup 6 0x144c0f9800b001e010c90a87170e32059c2e99041258a0fec05d814f264a027a00ac30b061e0c1418880150062000c02c808d0e9e09e49af87031c5e1b2c1c6842b0e2e162c97b819a811b0c3c1858305181e0ebc0468bf680b30c14187830b07560ec402c8c01011b40e448940598e9e1ad4794930e80970ebc5fb40319342000c1d583b1133e02344d6401586220c14187830b0a7202e40018015025204bc01887150e2e012c00c81d103a6189c044824700b2111406a84ab0bba0c14187809912b2305206ad28526be23b41d582ab1421012e0188015024604bc09480330172000c182804b0091026629a82891bfa3a9423185f680b326dc90f404b8e2e1c2c38a8311061e0c2c15d86b101ee116402580ff0121012e15b80d5048e372c20187bd008333f41b78adc806300cc05c81c2802b02e402080310066000c088853906220c3c0258015077a100c5ad8b1900b20474770813d1071016620183bd16b62c6409d806f10ea059a018c2c30e1e00c2025c279189d00560888311060a059438a870b01aa00e415f82c51b96059c00a8ecf05123a9200ac247004645ec1149001209a3f84070804b0132366c00a893b012a016447340d585720adc06a416582ca0ae4840418180e202520b2c547060904ee1de840316b6140c0358b1881ab035484c41118e321c5c274830504ba021a020c0b900660c14020871705c901060888e870b1e14e422a813b25ea01040e386cd088d04ee01980b90222085c1a787470b1e3a1c1b888230a720c44187830b210604ec1d0804f02ca3a2209dc58f0d2e3f22088c311061602442c58697022213a44db818108fd044618880b900060c14187818306220c2c0488305061e1c5c287923b189e0acc60a805d057204d4201811102762c620c1c60b189e095c6fe85dd0a5d0606188830f0082069c305412785720aec53440b980660c14185851303e60c1c021800306160c1409f84cb0a7202e4093923b182a0c44182830f0616208c59881fb0842060405185771a4906064ff8afe824f02e41858305027e132c29c8311061e0ec459881fb024e2b4c2a182ab2255049e0518ce719ae08b4037800481730c2c182813f099614e405c83b106220c3c5988fb103f6150c3e5822d1f6502e61858305027e132c0e7853901720fac59881271f6104fe26585dd031a130c38b939a824f48ec60a830f009d02e61858305099614e4188830f0c16313c2ee8b311d563ec49ab806b017104466748cfb15b6322c1ec8b56821f0aec15940d5a0aa08a476b40ab86220c3c1858c0d154e13d427e812718124e0460240878a8e1c5c88e908505064382019c1ed006606f40e581fd03c2043c01992230866072c188830b01220c1418782b3026a0adc0688407015615846038c05154e302c60480a3010d00ce0f680fd1046072c1888305061e0c2c01981c503c205c445580e505660aec3708a690ab2157c06a84c11d12060c0c085bd0e8e1cc426640d583a60b5422a4033839607f40f681cb060a0c3c019824d02c23a1c1a382b3026a0e8c08882bb035607e405d4033860a07b4087882303960c44187830b042a073c26581f301aa0e8c5988043057a0aec5c58b27027e082c0fd84e5000602ec019839d1f8900ce01983ab0762087e66887d319a90856182882303960c3c18582b303a60adc1d180ab1225082e09481cb02ee07e40fec2b901aa0aca0fcce8705aa07320f0c10f03da0c14185851303e6010c2658b31061e0c440e580d505720adc0e7842703f207ec15d82bd038a07f4188830b061e07820fcc7fd0ba64104962850701761c6404f81f90ac23abc1508f2c83f300241d5837918fd0356182830b03e6010c007800d0016080407e8311061e48ec60a81f90ffa174c82082550b0e4b14283814f01aa0fec388932505cd07e6182830b03e6010c91d81cf0396082c3878215039a1af40fc9328842b082c387810f03da0c14185851303e6010c2658b3103f6073c0e58311061e182c2d281f908aa155426f81e08417043c0f683050616144c0f9804309962cc40fd81cf0396071e0e3871a83f70c4418787110e3214744db8167038a182c06989c283f3169463941ed83da0c2c183830483db072c1098304826b0efc09a82a1053a3dc209ac35b2115043e0e58135021d060626082a6826b03f40f682b3026a177409483470222063209ac2b305760ae44d38311060a0c3c19d85dd0c160d0c1098181038a0e9453484c1026907b64d38311060a0c3c18584cb0a260d14262871902ce07ae2ee860a821f072c08781e90e75043e0f48c150606269c0e5882306220c14187830b098a132c1a7810f0566011415e82bb08b2095c38d81c916321a5c09841e98e321dd20efc5dd27410776094834e8397072c0e982b70d621c2c38a8b071aea07664db84290cea0d9a0e5c7170e161c544118311060a0c3c0e58d75136e48540ef802d0956115c91c81d9243e146c0ee8dfc83b31c5c38a89b7247248541888305061e0c2c0ec851b07a2059c0f0c1c9033507666fe81c903b1077e38b92150e2a26dc6ba8b0703961c2c188830f0d9a177407f84291bde31041b3860b114a19d4091812f1cc507760e4853f00b9076e0fc8aa683b31b3491c8032839b163c22a41cb8e2a208c182830f0616186c31384ab134e073c0e8802305fa07244d040498092)) (q (ReplayFast.packedGroup 6 0x6c00e86510e2a003c0538002803b007401982b9057a04a491d80590f92012a00ec059003902362e992c4803b006c00e800f0caa012a02cc033056e0ae41b6803300360adc15c834106e9007601982b70572006c188830f003a01640e2836d067e061202fc61504ed01660a58126805f174c0b985fa805300bc0148ae700d62d82019c059006616a42d38311061e010402f81c523fe026402582c1058a067c41f405f86160c1400d8bfb060d00ce0198041825248ec00d8305182a163c28d8143009500ce02080330035010602c801b039e0c44182830f0226182c0978041038a3d5a02cd2150e32029c046404182e20fca01cc05f1cde035a014c02f139e0602011c5570aaa469a00dc0230ba600a415c801b252e155c02c85fa8037008c3fe802901a20adc15d82b90ba60c4482089a7060a0c3c185850722fe2fac27487170e3248ac09a822b003601042b0803901463a94756829d1d6901063fe85d32082269c0048403008217d40518c228037006c08f8ab3080617d2020c04117d61db404889cf1d5a100c757404184561c5c7a3403999c602cc5d7403199ae13bc66c4029804600c41594023861e0c1418880290072010415987171bfa02e4055871500461c2c06a82bf05f9010601c802906220c1418782bd05720aec15b80410e2a1c5c06580dd038a000c2a28301013e04c422f80e11e7e3d5451d8f5281c30a6c08d40dd857a010415c80d581ee1f24094923a813f0c44187807b16b62b72020c2b705760af40e9803900520c44182830f01e208ac02080e104ae032c04f80ab01aa095c172800301ba09640988219042611e43d18161098a10e467440e1861e0c14188803901c203c2020c305061e0c4401c80f10082095c070c71900b245a40254041860a000c15d822b057a074c0148311061e13a402080d580f6290c56e404181c2037475a829d1d4900e60b8809905760acc182817101320b1415d80030072034c0148311061e1c2c38b826d1bfa1ef406a877d00810356455804a80530c1406a802902e202661fc91b1009500a6182809901aa1c5c3858311061e032c07281c5000615140f882b90d62050401490390dd20cc402540e581321c2c094923b01ca1f2407bc5310095039618282b903920122065c4e30b4a16e407b80ca81ab0aec00180cf058a00e204cc30501320aca067c4030005029e3b280a18b0e1dea02cc717014d012e046800301fa012c0078311060a0c3c185801d0e2e1b5c41e809100b201742fb8269163201ec2b1405986220c3c185805903b605fa00ec0a10066003c34680d50ea2007432c40a1801e186c30a86130ab215ac34683670ee5007600e83ed021e488200ec0d5001e185c30a8305003a0cf405080450699007600e8277056502860b8800f0c360394067403397f6003a002c0910066066c00283ab0762028207ec10101ab003c5fd80d481ef4cb40c640d5811a003c1888305061e03543a881dd01e3071410940d5801e1c543268774817307140f8408d811a485204fc3a70e35023600781e90c3618543098366810f0d9c3ba404b8eaa003a019c0290262119456d402987560ec45668cc709ea334200ac3ab07622812007c033001e0054014804b03ae0c44182830b00060a0c1eb82bd056e0234043871b04621a5c048408783a61c5435881d9160d012e0078305002a075c019800305061024019800f03ae0c1418781d3057207341d182750d62069408080ba805300a400a800f03ae00cc187830b17de0c2c18789a10156027c6078311154e303418280b9162a0734001808704ea012a05cc5c50af204e48c492a71e22230c4628c0500ca2204340881f0b161a5c9478159181204540958c070a1e063c241921f181610b42b391570de5027e188830f06161d3c71786cb07d61c5c214887d02fd00a600a802900b2000a014c00f060a00a438b8de500521c5c00a800f03ae0c1404cc2b90006100c09a408d8e2e070a014c00f002a00cc0148823060a075c001828308120c1400183b10756085c0e982bd039a115c13a821e8053003c0eb8033060a00a414e808d0132027c15c82b70806153204fc1d70a8d026618282830e2a0264201809f057e124c77e409f813e42a410d8f02813f08d410e8ee281330ae415b84030132430c10d8f2a813308d41c0408d860a0a741418311061602442c58697011a1c2c04c81d3056e1ac4214877324d20d9a04cc29b0506075c0118403043a3e3c15f8f7c811b1c6c15e82c7080643d2014c003002b161c00781d700660c1417287170b31003e0198311060a0c3c18580150b0e003c0149223011a073c28987fd0ac2115475582a105123c643588ef8811b0c1404689a705ca14bc02440298ffa00a4911856101223b52014c4cb0a2600a42b08f128053145c759400f801e00540198311060a00a41d880090152269c29c87fd242a095482087170a2e026449d809515ee03c4573820315dd026656b8d0516d22f1c1318d1c8053023405489a706220c140048d29160632a412a90411a6a2f5c1e280a4801f00540198311060a0c3c1858029001d023691f87171c5d00a601480318e2e4852014c0a9134e38bc01880090052303c60387a3092d00c660883b11865003e00a8305061e0c2c00792150e2e1c4438c90930566425484882f705721ef4845400f8b0e02a407e84cb0402) (ReplayFast.packedGroup 6 0xf1c68940ed81da345451a83cc81db007c66e87b9003e000c03a85f681d3007c94285f681cb007c66c80e51a0e02a40048d0a81cb007c66c87d51a12007c5178cd90fa60f3468540e18272104a04fc1b50db6027c092923b01a60d2204fc1b50dae074c4d385bb0f1e1c141d183610e460fc404f40c388b6084433a40c1803e244a05ec01f0a2a07aa04fc01f0a2a071470f404d8966013204cc449009a10a201ac01f006a0c54449809901aa02b40ce4099862a0f742678345086d01469b287cd00971bdc3788366806b007c04c80351126012c5d086471739012e00f8a6100962cdc4498b3901320302025c01f0a72224c04c80510096039406180bd190e027c0708313190502f63ea81370c8631f46168829103e081405e40e58096224c04c80510186039413d89f881cb007c645831918ed030e44980990185038600f8c8b00061e8404f83531901030e00f903901a9012e00f88930132329464480f5003e224c6448099194a0f1c63d89e301aa0c7402540c18faa2cea05ec09f192100d600f8099006a27644f387d51126278a04fc01f2076035201ac01f006a4104132803d0186026406a930706e100d60d78051006a0414081809f063a277c38b836a813f00d40d781030886136c04f403584ca030c01a4099817a02643ed86b501820f5448089e281832e7c3e98ba2817b007c04c89d907aa2e7204cc01f013202f43ed8c88817b4a1404c87db000601d463d4099813202f43e992850d6a31fa05ec01f01324a1463b4099817a026400f8385032202ec0b787d3003e27644df8c8714c24d7c1c68b371906162c09b82ad190102f600f85f10bbe000c95a84ff1dea0eac4ec83ba8133007c64685f1012701d40014051803e024c5f88bef122e01445f9899d0799024e00f809280a3007c0288bf101272fbc00480a917e9014600f87f4809711441e04037a25644bc256841c806b02f42a9400d8ea6003200fc849003d009e3ba877b0ec60d9a00fcab7006e00d400f8051004e0c7c025401f806e007c8cc820c803f105c01a8037083e06ec0018651004e014404c83d10a26007c280815504a20a941f181bb037e024c0d883fd01821fbc4024099806a00dc32880270d9a073c34c844f136e187c06b4037806e02060028640806f00d404c8051006a00140138501003e034c01b85dd0056141420b834907c6049201ac00500a2217c5978417083e00d414082d3059606d438e805109a237b201ac281077a0f8c1ed82d30e3a1c842748051036a13440d8800326ba38bc04083fd0a721a5c01a931901ca1f3c5c380e11801039660183af186500d6072803501260df456240e5836201441fe82ed073e03a440280e181820ebc0b79359032a31bc8c5842508362dca040c005120e006c20b80e10102318438e4081883e06ec0288003054a020434c846906fa217a070c1cf086e08342ef87550e920104343838e810332941d78c7a80771b6c1594001800200ec4d54039909200e202ac78f0ecd00e605480390ba62fac3fe80952082269c08f800915ce2c0c5778a9f026e14e412a893b15ee10bc1038ab30c721d6402a40398ba62fac3fe80952082269c0408437256a10f439a811f007200245738aef153e2b3c61688270d02122424f893a81031ff404a8081023e09548208009153e04dc2e98beb15ce269c5778af70eae24ec217820723322aca040d0410bfe1bfc04080050f4d00ce01f80330486184c0f940d38c9a0d143208d4b00561ac407084ab01ca034c1a1814701da0d1407086410d6219342ee84aa81a703941a286410d62193407084ab0056352c05685dd0d62193406983e3084d03b61cc841681cb0d1432086b10c9a038425589a70056352c0568429025e11541b3874708da03fc2aa85590ee21bec0e4857f0cea4b8c1438bc1059a084416583cb14d20f24213819881c30d1401587a91a9619043d591df0a09003600687748043073c01b401d808a1922006c01d001a00840708720801b008434686990e32277c14081f300860d2c1cb800c81c31c3c63040218042007420b40218042006e00d81b480431a3418184270d3207cc265804303ee00740068077086e023447b400d803a192c34c81f3001a0a0429184f100424cc4265807703ee241c4ea843711ed028e0518edd01c20da476940e1846a062206ec5031346264206bc85d085215fc18d40d5932a0bea069c2771b5a1304124404d809a0a02068c6f70829032e4f783af144902e605c904920660a547b240b981720a8414b40b9a05a0a647ae40ab883a12a4481912c81473b74119810c813f06bc0b881a311b6062a04cc6db004d016687e90ff08ce3c12020c005041d00ce1218df0805f2b640178ad3023e24b429c893b0066010456887cd0e8e1d4491d8705188d010608f892d0746025455f835301da1cd49308aa68067047c3b08115106223cc568402f805e00cc08f892d06460712019c8ab023d00be08f87611c3e16ec778400f89621262002c30b061e0c14188801b0996007438a870b0e2e19441d9800f090600cc02c882309561ac43578041000a4d0426f82c1005d001623080a7000900be00e805900361944182882309561abc016830b089607cc00584cb0e2e1c541d98483001e0f44188830f0aaa11740a19341058a034c01781c480b3007400d830b060a012e1e8813e8067))) (q (q (ReplayFast.packedGroup 6 0x15c01384b30e261c2425181b9018218c40b54027805213a40328115036a0d143ba86770e1a311c0a087f100b9007e0178017030a002c05681290122038c23e847b009a009a00bc185030e0f4405c400b8016007c0c2812f002e00e416882810786190200fc051030a04bc0948133002e00e443382d105024df4001840b003d014600b80391d823d6416882d705ba4b2c812901f012e40d200bc40110ce06140998129025e005c140864107862ad400fc641068a012c0858eb3005e007c0a38060802f061409780390062219c056809b00ce0ad402d8017067e06d40bd81870946109c060404b8502190438986308017002c05680e7005e00e40c280bf0aa5002e073800b005d005e01c805b015a1ba41b6800b005e03ec1e080ba801700e400b800b015a0312018c0c90062036201cc103138200ba018c17702ea0614167844307a207cc02f8280805f00c4942802e806300c435a802e806301ec0188acf023e024c017403180f6252c1ca802f806200e4017809d01520f1c3ea8aca806300e43b081ad02ee31340258030807300e40174031812a05440188051244e2f840954095812a1ff4017809d0faa00e449f83a280a300bc018809d02a21f5401c8761015204ac1e38acb127e000c0bb849d00a231341ac83b11c3e0d848ac80d1019d00be08f80a90efa00ba018c111208200c41a8802e822300e4054809d0222053493d8039813a1f443ea8039160100c6820809d0062046c3ea8ac08063044c018811e822702743ea8e7f0366044c1f48aca822739fc0d98113078e0272088c7d5013b027408888ab1539044603f87610222355c566411181522bfc0a78ac302220644095809506f62a8c08a8184829f00c408880a9029e2ac403f809502560dfc47f825f1cf5053e4a2819c829b0f1c565414b8b0a00a2055d187005100de0558036803f007c0b640d5803e035208fc01f023d00be00f802e828f007c2b04143803e2ed2075c01f01d502ee00f80ba809f007c0274141803e23da06ec01f01b904fe00f872e827b007c50c413b803e285209ac01f142d04c600f89a0825b007c510412b803e0712093c01f12b9049600f8ce28247007c5d7411d803e284208dc01f157d044e00f8ad88223007c56d410f803e33b2086c01f19e5041600f8b508203007c65740fd803e2ec207cc01f16a503de00f8a1c81eb007c67840f1803e33ea076c01f169d03a600f8b5881cb007c63b40cb803e32b205bc01f167d01f600f8cb28093007c5d94045803e2e9201dc01f176d008600f8bb88037007c1fd400d803e33f2000c0010b5216d42d785bb000a0084006864102ee1412006c0210d9a00342658699003500860028001123606d428787e48037297c013400d8002269c0e781d30076000c0bb8014800f053420c4001801a006c003804503a6008400084b8800f007c003872f09710116006801b0d9a193c07689a701ee0c8438a82df085212e491a80e48037007c00684bf0db61b3432784bb01da269c00d807d01d202dc3c9804503a6000c024840d11f501162148327031a011407a80f901e102de3278003002a009c91d804501e9005600f8015019501f638a80e88037003400d8727039e1b3407f401b826648ea006c01b00fa143c006872680fb006c076869914be4984392807d0ea6146c05b872681db132c076800501ef352c0da802b097103b600280ec81eb162c83140f1a3a6470c29940ed899603a604f8640800f1484003872680bb007c02e40e5803e16842f781c5031503661ee8e00814b0d4c014407389d6123428f8573085e27a40394075825a096a018c3f7253100a6018802900e901fe0ea83a2805302a4078807f01d203b44d38d05005232f451e803110ce161c12a81c1071a0394573933d1a2d01fe074807f01d900a60188075005203c401889a7207234144338255036607040728bbf15ce02941e280f5192501fe07880f6805300c403a80fd01b24ccc0a880f10062269c01c80a90b0e09545df8d0501ca134c03f8c9306f200a41e283ee81b303c406c87fd01522d8207ec031208201d207bd041177d03d61f3936b04e503c6018800900e903a601885f100e9036603a8031803e00c466f8a0d07c100c600f80d919c200c43e780ec81b322ac06c9039003e00c42fb928501b3007c65580e9006203645688bad01da28343be8c81108220a440f8539074606741258b4d03523012074c01f00622eb40b780d915a203b45068ce1168a0f3c4df8cdb09b20394171822d18de04dc13c8b4c81b3007c06c803101da04645a240d9803e2eb40188a0d00061d841e681e70a72337c072879d01b2355c65540d9803e336c01880ed02de0ebc19b831319ad00c600f85870062054c5684031803e02a46708587134e335c12a80e5091a1ff45a69041175a28340188539071a336c66f85750b8e1e042a5816f19560364139881b113232046dd81a900fe301206cc01f04aa269c01880a919c20394820815f1759033e1ff865880eb03b400180cf00ea03a40768003019e49ec03ac8ab003e1f4c03a40cf803e03b43e981c9019e1f5400180f101b201d65a280751979036607a8cbb177a28e41d583a302de14e45af8d0f16fa04dc637811509d2114c06c8d0309da039207ac4ff075627cc1e640f1a07203a2076c0ed197203a40769039197103b600f8cdd01da) (ReplayFast.packedGroup 6 0x405485d30a7200bc00889a7001231fc6618ccf002a00b2017c001242a095400981010b0e00440728765001a41040b18044805300a400880010f6e00240548c7e80531a640008011014e0392008c029000600bc022835101760004017800d0ba6269c12a8027005a032c08080b3002100be006800106f6174c00480a920820954013802d1756098c664402d802602aa015c5d91b3d00360068001016e00240548b4a804f009c4334029a0820002007c14b001e17ea013c1c1005d00962e48072804715cc045401f8b8e02ba00ec45f087d006e22f8444803313ac174401784c6101c04240158b0e47e40ff89d48027145c014400f8a1a00a2006c7fd0001002e4d38000800f002400040038152000608c800f0002001c001837100161dd400687510dee23a462380db001a1bdc1b888e90eea07240f2876111e600a4629812f0a66041c0028058801700040058003801e07240f28001000e40e43b088f3000600640e881cf1d0e004c34c92e1002a00140794015933e0eb44d640139d0e073c0e88019001e0004003876111e601d497080a313521f544d6400f8002001c81c876111e600a41c88003001e00640e881cf002a0c0c743812d024e03dc39a8115106a22bc8c1801300ea04c497080a2802719dc34c813100e21bb409a8495023a13dc077400f8002002c000800d0dee311c1b888e9253200141658723009648ea006c7750ea2021c3788456801701541b0400780fe000600787750002003c003800b0ea21d1c42e851100ba007c214875302821cd447980a4801703ac3e989fc800f003c00080050036007438e844911e6006c000800d0b12003c002801d0e3a128c0e680dd00a60304009800b0a221c8c0038539005248ac02780b100e2005c798401d801a00042c4801b001e016a006c01b001e000400282af003e003404340179e1208bc76c400d8036001400082af001e007c0e680dd0852000c29c86fb01861c8c28882ff029203040eb877b0bf2020c4ba802311d200a402780d503ea01c409c837d02b6005c77f8eb11036103c363886306c60032009c01b001e00040028817003a01740098029055e007c04183d2803f188c2598040803b205c002851113d61bd437d829307fe0f4a009c45f000a128429c80b1009e0074250845f001e14e4027800501620504009801b00061e8c3d0801f004a1c8c8a986fb0e8e0fd2012c4a108be000440b8385001e00140018529096a02c417f8149055e01341408099018207bc1e981cd0e12030c06e808f00e2236477f401f8942117c00281e5039214e4058804f21f9006e538812d0fa229d2009c00f0002001427487250e4612cc4f584a30df61c041e98a5500b9003e00080050d1a1a0c05685650c460f4c00080050d2e00a4007805d0cee14e40a080b1009e004c001801b004a13e401780ad0d0615943a384e9018e171c28f80270f4244542448fcf081e22a4252807d1d16007a013c0050d2e00a4007805d0cee14e40a080b1009e004c001801b004a13e401784e9018e298406e84eb0b8e147c66880f11a7a34c45e9840312d2122c22640258052000c07787a1003b03c40f281c921f9006e2b985c709ee314423940138d32030434b802900de01c40178a6101b9003e000800513d60a04002800113d6205c00381b48003003c0e980130d62006c3228713006212ac00082768037006c00780130d62074c043401b8036003c009813f000a1bec0168723096e12f4015809f0475006e007801303a6001400381210ca2014c01e4013801e00140da8013000e1adc37d80270071003e0028281000a0204007926109960f4461b82090281003e00280d3003a1d4c3a380050006073c00d86970d061c9c218800e803700743a980050006009435686cd156a006c007c04f001d006e4db8747108a0d040e78751000a23fc0cb803f00663a7417088ad02fa05e400d4025936e00143a38845039e00743a88003039a12ac07f80d701ba0a440488154803b1d1c3a8800503a6217400986b109560d9c0e68683017a1c8a009c005036a1c740038275004d001e0e7800500062fec02886970d06048401480070e6a0d143a3875304e20504393885f03be072402e835301e20ebc03e400797f601440908005000e07bc021804700ad001e5fd80510d32030434b802902421a0c33b81cf000a07cc137858904e210a40e680dd00e2001c08a833f0e6609ac2d385b702820074264805d0fe213a427c80370e4200bc1be82d3002600d2003cbfb00a21a640e781f30b121a0c002812104e210a400380250aaa037a003cbfb00a21a5c0ae864902821a6406081cf03e616240e680dd0d0600140908271085209bc003834b066a035405d837d201644942959128800f006c1658006804b149413786990d2e04fc0a2834b067200940668a690596018c1328bc080af30dc03b814080a3073c002805300a2015c38e805b8df6021a02bc329032616b2028c62300a1014e93089b70e8e035c028c6b10081009e0e7864b004d00f640b8275039e00e4309861f0df607cc0e680410e46010c05e83168073073c04340318c8a009e34183d2803f050c01d40018bba0004764401782b601c44108847047d002e005801700a6061401e80ad0252154c05f8088802f219c0c2800b007a01e401880ad002e007c08481e30a3204cc094853b020e)) (q (ReplayFast.packedGroup 4 0x174c0918011005a06340b480250b9a0122001c0010ba600b40088013000615ec09b80b5138e045433b800f02de16543ac80a08007002c00087fd002a000c07480130022174c01680ed0c0222843408507001a25c400781150c0e03e43a98e10802b0004054800b002600042e9802d0022005400380b309e61ff45b48601114e20bc407937711ba2cf43db8b20802b02cc279806d0af6005a008c119000202a40058015000209543fe801b020a04dc2e9802d0af6004c0368125003a0044007811502ae207434086070056043a00ec00b0002095400d80f5021a174c0168013024a13e400a87fd020a04dc2bd806d027604f42b7882710521a04904881f02ae14e40878b2b091206dc0348117091e124439b81a08037005400085d3005a1ff412a8013000e000c5b7813700362c44414881f01c2081465087b71851006e0058015000e00043fe825516de04dc2e9802d0af6004c0368d1d0022003c08a8157103a1a04303802b1a5d0056000904104aa03f400380a91795004e0138000801301248638008802305dc004400f811a0022006c00d001e12ec32785390039003e00281b50002003c2198ab4801f00042e7800f0cae011c00d87530cae011c00d8be1000100360098000801300040138001001a0044014806b005e02a40048c028023) (q (ReplayFast.packedGroup 2 0x1c054850702322f5c5e38b0f0b9615ec29c8bd1003e10bc011852d0c0e1cd43d0800d000a045478b40098016000c0009041024600442e9802d002a003c08a80050032002200ac00b0006000482081230022174c0168013015200843c28015022a14e4024842f0046181a00ac00b0002410400181190076) (ReplayFast.packedGroup 0 0xb0002004c82085d30ffa00b400880030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31315 : (runProg 6 (evenMask 217) (s31315,get4 s31315 0) p31315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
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
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h92 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,Z7188,(R u1 Z3 1)⟩,⟨Z960,Z4534,Z960,Z960⟩,⟨Z1627,Z5371,Z1627,Z1627⟩,⟨(R Z2486 u128 128),(R Z6368 u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z179,Z3613,(R Z7445 u92 92),Z179⟩,⟨Z1099,Z4739,Z1099,Z1099⟩,⟨Z1885,Z5663,Z1885,Z1885⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6586 u94 94),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z399,Z3875,(R Z7648 u92 92),Z399⟩,⟨(R u87 Z1229 87),Z4897,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u120 Z2078 120),Z5790,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6812,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u78 Z698 78),Z4220,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5198,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6064 u70 70) u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3108 45),(R (R Z6949 u70 70) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3436,(R (R Z7310 u16 16) u92 92),(R u65 Z30 65)⟩,⟨Z995,Z4570,Z995,Z995⟩,⟨Z1678,Z5395,Z1678,Z1678⟩,⟨(R u113 Z2513 113),Z6418,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3682,Z7479,(R Z244 u70 70)⟩,⟨Z1115,Z4784,Z1115,Z1115⟩,⟨Z1943,Z5692,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6692,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3990,(R (R Z7737 u92 92) u94 94),(R u78 Z486 78)⟩,⟨(R u120 Z1246 120),Z4951,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5826,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z6851 u94 94),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z758,Z4274,Z758,Z758⟩,⟨(R Z1513 u94 94),Z5256,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2313 109),(R Z6108 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3171 64),(R (R Z6973 u70 70) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R (R Z7362 u16 16) u94 94),(R u65 Z65 65)⟩,⟨Z1016,Z4622,Z1016,Z1016⟩,⟨Z1779,Z5459,Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z6466,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z330,Z3758,(R Z7536 u94 94),Z330⟩,⟨(R u87 Z1180 87),Z4844,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1990,Z5730,Z1990,Z1990⟩,⟨Z2754,(R Z6767 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z547 107),Z4031,(R Z7782 u94 94),(R u107 Z547 107)⟩,⟨(R u90 Z1342 90),Z5003,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2212 43),(R Z5956 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z6886 u70 70),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z818 78),Z4336,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1575,Z5286,Z1575,Z1575⟩,⟨(R u45 Z2330 45),Z6188,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3252,(R (R Z7006 u70 70) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R Z7413 u92 92),(R u65 Z130 65)⟩,⟨Z1042,Z4670,Z1042,Z1042⟩,⟨Z1841,Z5486,Z1841,Z1841⟩,⟨(R u49 Z2588 49),(R (R Z6536 u92 92) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3816,(R Z7591 u92 92),Z360⟩,⟨(R u87 Z1197 87),Z4870,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2044,Z5760,Z2044,Z2044⟩,⟨Z2778,Z6790,Z2778,Z2778⟩⟩,⟨⟨Z602,Z4090,Z602,Z602⟩,⟨Z1383,Z5028,Z1383,Z1383⟩,⟨(R u107 Z2235 107),Z6014,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z6926 u16 16) u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z907 u26 26),Z4488,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u87 Z1606 87),Z5319,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6302,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3321,Z7068,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,Z7234,(R u1 Z18 1)⟩,⟨(R u87 Z969 87),Z4550,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1634 64),Z5375,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2494 49),Z6384,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z188,Z3641,(R Z7449 u92 92),Z188⟩,⟨Z1103,Z4744,Z1103,Z1103⟩,⟨Z1889,Z5667,Z1889,Z1889⟩,⟨(R u124 Z2662 124),Z6612,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z403 u70 70),Z3886,(R Z7655 u94 94),(R Z403 u70 70)⟩,⟨(R u87 Z1233 87),Z4928,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u120 Z2083 120),Z5800,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2869 120),Z6822,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4230,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1468,Z5207,Z1468,Z1468⟩,⟨(R u107 Z2275 107),(R Z6072 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3137 109),(R Z6960 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R Z7328 u16 16),(R u1 Z36 1)⟩,⟨Z999,Z4586,Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5402,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3707,Z7496,(R Z272 u14 14)⟩,⟨Z1134,Z4790,Z1134,Z1134⟩,⟨Z1956,Z5707,Z1956,Z1956⟩,⟨(R u49 Z2700 49),(R Z6719 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4008,(R Z7746 u92 92),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1275 u26 26),Z4957,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2155,Z5837,Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z6857,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z775,Z4294,Z775,Z775⟩,⟨(R Z1517 u94 94),Z5266,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2317 109),Z6124,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3189,(R Z6979 u70 70),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R (R Z7366 u16 16) u94 94),Z88⟩,⟨Z1022,Z4632,Z1022,Z1022⟩,⟨Z1784,Z5465,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z335,Z3763,Z7558,Z335⟩,⟨(R u87 Z1184 87),Z4850,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1994 u70 70),Z5737,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2760 u56 56),(R Z6773 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4044,(R Z7788 u94 94),(R u107 Z556 107)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5010,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2219 43),Z5978,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u90 Z2979 90),(R Z6897 u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4344,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1582,Z5296,Z1582,Z1582⟩,⟨(R u45 Z2335 45),(R Z6236 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3261 u128 128),(R Z7016 u70 70),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z3585,Z7417,Z156⟩,⟨Z1067,Z4686,Z1067,Z1067⟩,⟨Z1856,Z5493,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z6552 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z369,Z3823,(R Z7599 u94 94),Z369⟩,⟨Z1201,Z4877,Z1201,Z1201⟩,⟨Z2049,Z5766,Z2049,Z2049⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6797 u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z618,Z4100,Z618,Z618⟩,⟨Z1403,Z5035,Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R (R Z6040 u16 16) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),(R Z6933 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z922,Z4508,Z922,Z922⟩,⟨Z1610,Z5325,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6316 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3325,(R Z7098 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z7293 u16 16),(R u65 Z22 65)⟩,⟨(R u87 Z981 87),Z4558,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u64 Z1643 64),Z5381,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2505 49),Z6396,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,Z3654,(R Z7456 u94 94),Z192⟩,⟨Z1107,Z4750,Z1107,Z1107⟩,⟨(R u45 Z1899 45),Z5678,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2667 120),Z6634,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3895,Z7667,(R u65 Z449 65)⟩,⟨(R u120 (R u87 Z1237 87) 120),Z4937,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2088,Z5806,Z2088,Z2088⟩,⟨(R u120 Z2876 120),Z6833,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨Z1477,Z5215,Z1477,Z1477⟩,⟨(R u45 Z2299 45),(R Z6080 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),(R Z6964 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R Z7337 u16 16),(R u1 Z40 1)⟩,⟨Z1003,Z4596,Z1003,Z1003⟩,⟨Z1748,Z5411,Z1748,Z1748⟩,⟨(R u49 Z2523 49),Z6442,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3716,(R (R Z7522 u92 92) u94 94),Z305⟩,⟨(R (R Z1145 u70 70) u94 94),Z4797,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R Z6724 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4012,(R Z7769 u94 94),(R u78 Z503 78)⟩,⟨(R u90 Z1281 90),Z4964,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2178,Z5845,Z2178,Z2178⟩,⟨(R u113 Z2937 113),Z6864,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z806 78),Z4310,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1534,Z5270,Z1534,Z1534⟩,⟨(R u109 Z2322 109),(R Z6136 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z6994 u70 70) u92 92),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R Z7401 u92 92),(R u1 Z104 1)⟩,⟨Z1031,Z4650,Z1031,Z1031⟩,⟨Z1807,Z5471,Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R Z6494 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3794,Z7571,(R u87 Z345 87)⟩,⟨(R u87 Z1188 87),Z4859,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2006,Z5745,Z2006,Z2006⟩,⟨Z2769,Z6781,Z2769,Z2769⟩⟩,⟨⟨Z565,Z4054,Z7804,Z565⟩,⟨Z1360,Z5014,Z1360,Z1360⟩,⟨(R u107 Z2226 107),(R Z5992 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z6913 u70 70),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4364,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,Z5302,Z1591,Z1591⟩,⟨(R u109 Z2358 109),(R Z6248 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3268 64),(R Z7023 u70 70),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z161,Z3591,(R Z7424 u92 92),Z161⟩,⟨(R u87 Z1072 87),Z4702,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1862,Z5501,Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z6562 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3843,(R Z7603 u94 94),(R Z378 u16 16)⟩,⟨Z1218,Z4883,Z1218,Z1218⟩,⟨Z2054,Z5772,Z2054,Z2054⟩,⟨(R u120 Z2815 120),Z6801,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4118,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1409 u92 92),Z5042,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2243 43),(R Z6048 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3092 124),(R Z6938 u70 70),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u90 Z927 90),Z4516,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1614,Z5358,Z1614,Z1614⟩,⟨Z2435,Z6340,Z2435,Z2435⟩,⟨Z3352,(R Z7130 u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3420,(R Z7301 u16 16),(R u65 Z26 65)⟩,⟨Z991,Z4563,Z991,Z991⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5388,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6410 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3671,Z7463,(R u1 Z206 1)⟩,⟨Z1111,Z4774,Z1111,Z1111⟩,⟨(R u109 Z1925 109),Z5685,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6674,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z474,Z3982,(R (R Z7733 u92 92) u94 94),Z474⟩,⟨Z1241,Z4944,Z1241,Z1241⟩,⟨(R u120 Z2094 120),Z5817,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2885 120),(R Z6844 u92 92),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z749 u16 16),Z4254,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨(R u45 Z2309 45),(R Z6088 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3153,(R Z6968 u70 70),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R (R Z7354 u16 16) u92 92),(R u1 Z44 1)⟩,⟨Z1007,Z4614,Z1007,Z1007⟩,⟨Z1768,Z5449,Z1768,Z1768⟩,⟨(R u49 Z2527 49),(R Z6456 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3724,(R Z7532 u94 94),(R Z321 u23 23)⟩,⟨(R u87 Z1176 87),Z4811,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z6739 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4024,(R Z7776 u94 94),(R u43 Z522 43)⟩,⟨(R u90 Z1290 90),Z4997,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨Z2963,Z6871,Z2963,Z2963⟩⟩,⟨⟨(R u78 Z814 78),Z4330,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5276,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R (R Z7002 u70 70) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z7406,(R u65 Z125 65)⟩,⟨Z1038,Z4665,Z1038,Z1038⟩,⟨(R u107 Z1828 107),Z5479,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2574,Z6516,Z2574,Z2574⟩⟩,⟨⟨Z354,Z3800,Z7575,Z354⟩,⟨(R u87 Z1192 87),Z4863,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,Z5754,Z2020,Z2020⟩,⟨(R u120 Z2773 120),Z6786,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4076,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1366,Z5020,Z1366,Z1366⟩,⟨(R u107 Z2230 107),Z6002,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R (R Z6920 u16 16) u70 70),Z2999,Z2999⟩⟩,⟨⟨Z899,Z4474,Z899,Z899⟩,⟨Z1602,Z5315,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6260 u16 16) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3317,(R Z7056 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,Z3602,Z7430,Z173⟩,⟨Z1095,Z4730,Z1095,Z1095⟩,⟨Z1879,Z5655,Z1879,Z1879⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6574 u94 94),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z386,Z3861,(R Z7634 u94 94),Z386⟩,⟨(R (R Z1225 u23 23) u56 56),Z4889,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2062,Z5778,Z2062,Z2062⟩,⟨(R u120 Z2819 120),(R Z6808 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4212,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1418,Z5050,Z1418,Z1418⟩,⟨(R u43 Z2249 43),(R Z6056 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6943 u70 70),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z945,Z4524,Z945,Z945⟩,⟨(R u87 Z1618 87),Z5364,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2479,Z6358,Z2479,Z2479⟩,⟨Z3373,(R Z7141 u94 94),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,Z7215,(R u1 Z8 1)⟩,⟨(R Z962 u23 23),Z4536,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u64 Z1629 64),Z5372,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2490 49),Z6372,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z182,Z3614,(R Z7446 u92 92),Z182⟩,⟨Z1100,Z4740,Z1100,Z1100⟩,⟨Z1886,Z5664,Z1886,Z1886⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6590 u94 94),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z400 u70 70),Z3880,(R Z7652 u94 94),(R Z400 u70 70)⟩,⟨(R u87 Z1230 87),Z4903,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2079,Z5794,Z2079,Z2079⟩,⟨(R u87 Z2828 87),Z6813,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z710 78),Z4222,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5199,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2272 107),(R (R Z6066 u70 70) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3115 45),(R (R Z6950 u70 70) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,(R (R Z7311 u16 16) u94 94),(R u65 Z32 65)⟩,⟨Z996,Z4572,Z996,Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5396,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6420,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3683,Z7480,Z263⟩,⟨Z1122,Z4787,Z1122,Z1122⟩,⟨Z1944,Z5693,Z1944,Z1944⟩,⟨(R u49 Z2688 49),(R (R Z6715 u16 16) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3992,(R (R Z7738 u92 92) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u120 Z1247 120),Z4954,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5827,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6852 u94 94),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z772,Z4276,Z772,Z772⟩,⟨(R Z1514 u94 94),Z5257,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2314 109),Z6112,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3173 64),(R Z6975 u70 70),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R (R Z7363 u16 16) u94 94),(R u65 Z69 65)⟩,⟨Z1018,Z4624,Z1018,Z1018⟩,⟨Z1780,Z5462,Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z6468,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3759,Z7541,Z331⟩,⟨(R u87 Z1181 87),Z4847,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1991 u70 70),Z5731,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2757 u56 56),(R (R Z6769 u16 16) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4032,(R Z7783 u94 94),(R u107 Z548 107)⟩,⟨(R u90 Z1343 90),Z5005,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2214 43),(R Z5968 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2973 124),(R Z6889 u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u78 Z819 78),Z4338,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1576,Z5287,Z1576,Z1576⟩,⟨(R u45 Z2331 45),(R Z6196 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3255,(R (R Z7007 u70 70) u94 94),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R Z7414 u94 94),Z139⟩,⟨(R Z1063 u23 23),Z4672,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1849,Z5487,Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R Z6540 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z363,Z3817,(R Z7593 u92 92),Z363⟩,⟨(R u87 Z1198 87),Z4871,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2046,Z5761,Z2046,Z2046⟩,⟨Z2779,Z6793,Z2779,Z2779⟩⟩,⟨⟨Z609,Z4092,Z609,Z609⟩,⟨Z1385,Z5030,Z1385,Z1385⟩,⟨(R u107 Z2236 107),Z6022,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z6927 u16 16) u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z908 u26 26),Z4494,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u87 Z1607 87),Z5320,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6304,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3322,(R Z7073 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,(R Z7249 u92 92),(R u65 Z19 65)⟩,⟨Z972,Z4552,Z972,Z972⟩,⟨Z1636,Z5376,Z1636,Z1636⟩,⟨(R u49 Z2495 49),Z6386,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z3649,(R Z7453 u94 94),Z189⟩,⟨Z1104,Z4745,Z1104,Z1104⟩,⟨Z1890,Z5670,Z1890,Z1890⟩,⟨(R u124 Z2663 124),Z6624,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z405 u70 70),Z3887,(R Z7656 u94 94),(R Z405 u70 70)⟩,⟨(R u120 (R u87 Z1234 87) 120),Z4932,(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨(R u120 Z2085 120),Z5801,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2870 120),Z6823,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4232,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1471,Z5212,Z1471,Z1471⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6074 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3139 109),(R (R Z6961 u70 70) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z7333 u16 16) u92 92),(R u1 Z37 1)⟩,⟨Z1000,Z4588,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5403,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),Z6432,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3708,(R Z7502 u92 92),(R Z273 u14 14)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4791,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1959,Z5708,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R (R Z6721 u70 70) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4009,(R Z7748 u92 92),(R u78 Z498 78)⟩,⟨(R Z1276 u26 26),Z4959,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2175,Z5838,Z2175,Z2175⟩,⟨(R u113 Z2924 113),Z6858,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z776,Z4296,Z776,Z776⟩,⟨Z1521,Z5267,Z1521,Z1521⟩,⟨(R u109 Z2319 109),Z6126,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3201,(R Z6980 u70 70),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,(R Z7377 u16 16),(R u1 Z89 1)⟩,⟨Z1025,Z4642,Z1025,Z1025⟩,⟨(R u43 Z1789 43),Z5466,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z6484,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3764,Z7567,(R u87 Z336 87)⟩,⟨(R u87 Z1185 87),Z4854,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1995 u70 70),Z5738,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2762 120),(R Z6775 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4046,(R Z7791 u94 94),(R u107 Z557 107)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5011,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2223 43),Z5984,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2983 124),(R Z6904 u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4350,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,Z5297,Z1584,Z1584⟩,⟨(R u45 Z2337 45),(R Z6240 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3262 u128 128),(R Z7017 u70 70),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3586,Z7418,Z158⟩,⟨(R Z1068 u23 23),Z4688,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1858,Z5494,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z6554 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z3825,(R Z7600 u94 94),Z372⟩,⟨Z1212,Z4878,Z1212,Z1212⟩,⟨Z2050,Z5767,Z2050,Z2050⟩,⟨(R (R Z2810 u23 23) u56 56),Z6798,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u45 Z631 45),Z4102,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1404,Z5037,Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z6042 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),(R Z6934 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u90 Z923 90),Z4510,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1611,Z5326,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6320,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3326,(R Z7109 u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R Z7294 u16 16),(R u65 Z23 65)⟩,⟨Z986,Z4560,Z986,Z986⟩,⟨(R Z1646 u16 16),Z5382,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2506 113),Z6402,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z193,Z3656,(R Z7457 u94 94),Z193⟩,⟨Z1108,Z4769,Z1108,Z1108⟩,⟨Z1913,Z5679,Z1913,Z1913⟩,⟨(R u124 Z2668 124),Z6638,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z455,Z3970,Z7669,Z455⟩,⟨Z1238,Z4941,Z1238,Z1238⟩,⟨(R u120 Z2089 120),Z5809,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2878 120),(R (R Z6839 u92 92) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4246,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1489,Z5216,Z1489,Z1489⟩,⟨(R u45 Z2301 45),(R Z6082 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3147 109),(R Z6965 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7339 u16 16),(R u1 Z41 1)⟩,⟨Z1004,Z4600,Z1004,Z1004⟩,⟨Z1754,Z5417,Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z6450,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3718,(R Z7526 u92 92),Z309⟩,⟨(R (R Z1146 u70 70) u94 94),Z4798,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1967,Z5712,Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z6725 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4018,(R Z7770 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1283 90),Z4965,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2201,Z5846,Z2201,Z2201⟩,⟨Z2942,Z6866,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z807 78),Z4312,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5271,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2323 109),Z6140,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z6995 u70 70) u92 92),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R Z7402 u94 94),(R u65 Z115 65)⟩,⟨Z1034,Z4652,Z1034,Z1034⟩,⟨(R u107 Z1815 107),Z5472,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R Z6496 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3795,Z7572,(R u87 Z346 87)⟩,⟨(R u87 Z1189 87),Z4860,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2008,Z5746,Z2008,Z2008⟩,⟨Z2770,(R Z6783 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z567,Z4056,Z7821,Z567⟩,⟨Z1361,Z5015,Z1361,Z1361⟩,⟨(R u107 Z2227 107),(R Z5994 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R (R Z6917 u16 16) u70 70),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1594 u23 23),Z5305,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6254 u16 16) u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3274 64),(R Z7027 u70 70),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z162,Z3598,(R Z7425 u94 94),Z162⟩,⟨(R u87 Z1082 87),Z4704,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1863,Z5502,Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R Z6564 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3845,Z7607,(R Z379 u16 16)⟩,⟨(R Z1222 u23 23),Z4884,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2056,Z5773,Z2056,Z2056⟩,⟨(R u120 Z2816 120),Z6802,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4120,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1410 u92 92),Z5045,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),(R Z6050 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6940 u70 70),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z932,Z4518,Z932,Z932⟩,⟨(R u87 Z1615 87),Z5361,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u64 Z2449 64),Z6350,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3353,(R Z7138 u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R Z7302 u16 16),(R u65 Z27 65)⟩,⟨Z992,Z4564,Z992,Z992⟩,⟨(R (R Z1675 u94 94) u128 128),Z5389,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6412 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,Z7464,(R u65 Z232 65)⟩,⟨Z1112,Z4779,Z1112,Z1112⟩,⟨(R u109 Z1930 109),Z5686,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2673 120),Z6676,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3984,(R (R Z7734 u92 92) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R u120 Z1242 120),Z4946,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2095 120),Z5821,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6848 u94 94),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z750,Z4256,Z750,Z750⟩,⟨Z1507,Z5247,Z1507,Z1507⟩,⟨(R u45 Z2310 45),(R Z6092 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R Z6969 u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R (R Z7355 u16 16) u92 92),(R u1 Z45 1)⟩,⟨Z1008,Z4616,Z1008,Z1008⟩,⟨Z1769,Z5452,Z1769,Z1769⟩,⟨(R u49 Z2528 49),(R Z6458 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3733,(R Z7533 u94 94),(R Z323 u23 23)⟩,⟨(R u87 Z1177 87),Z4812,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1981,Z5723,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6741,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4026,(R Z7777 u94 94),(R u43 Z525 43)⟩,⟨Z1293,Z5000,Z1293,Z1293⟩,⟨Z2205,Z5862,Z2205,Z2205⟩,⟨(R (R Z2968 u26 26) u60 60),Z6872,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z815 78),Z4331,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5277,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2327 109),Z6160,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3216 64),(R (R Z7003 u70 70) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,Z7407,(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),Z4666,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1830 107),Z5480,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,Z6518,Z2575,Z2575⟩⟩,⟨⟨Z356,Z3810,Z7576,Z356⟩,⟨(R u87 Z1193 87),Z4866,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,Z5755,Z2021,Z2021⟩,⟨(R u120 Z2774 120),Z6787,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z589,Z4080,Z589,Z589⟩,⟨Z1371,Z5023,Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z6006,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3015 43),(R (R (R Z6922 u16 16) u70 70) u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z904 u26 26),Z4476,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u87 Z1603 87),Z5316,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2363 109),(R Z6264 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R (R Z7058 u16 16) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z174,Z3604,Z7432,Z174⟩,⟨Z1096,Z4732,Z1096,Z1096⟩,⟨Z1881,Z5658,Z1881,Z1881⟩,⟨(R Z2651 u56 56),(R Z6576 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z388,Z3866,(R (R Z7643 u92 92) u94 94),Z388⟩,⟨(R (R Z1226 u23 23) u56 56),Z4892,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2064,Z5781,Z2064,Z2064⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z6809 u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4214,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1419,Z5056,Z1419,Z1419⟩,⟨(R u43 Z2251 43),(R Z6058 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z6944 u70 70),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z957 u23 23),Z4526,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1621,Z5365,Z1621,Z1621⟩,⟨(R Z2482 u128 128),(R Z6362 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3375,(R Z7142 u94 94),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R Z7218 u94 94),(R u1 Z9 1)⟩,⟨(R u87 Z967 87),Z4546,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1630,Z5373,Z1630,Z1630⟩,⟨(R u49 Z2491 49),Z6374,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3620,(R Z7447 u92 92),Z185⟩,⟨Z1101,Z4741,Z1101,Z1101⟩,⟨Z1887,Z5665,Z1887,Z1887⟩,⟨(R u120 Z2660 120),(R Z6592 u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z401 u70 70),Z3881,(R Z7653 u94 94),(R Z401 u70 70)⟩,⟨(R u120 (R u87 Z1231 87) 120),Z4921,(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u120 Z2081 120),Z5795,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u87 Z2833 87),(R Z6819 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4224,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1466,Z5203,Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R (R Z6068 u70 70) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3121 45),(R Z6955 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z7320 u16 16),(R u65 Z34 65)⟩,⟨Z997,Z4582,Z997,Z997⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5398,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),Z6422,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3684,Z7489,(R Z268 u14 14)⟩,⟨Z1125,Z4788,Z1125,Z1125⟩,⟨Z1947,Z5700,Z1947,Z1947⟩,⟨(R u49 Z2693 49),(R Z6716 u70 70),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u78 Z492 78),Z4004,(R Z7741 u92 92),(R u78 Z492 78)⟩,⟨Z1254,Z4955,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5830,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6853 u94 94),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z773,Z4284,Z773,Z773⟩,⟨(R Z1515 u94 94),Z5258,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2315 109),Z6116,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,(R Z6977 u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R (R Z7364 u16 16) u94 94),(R u65 Z70 65)⟩,⟨Z1019,Z4626,Z1019,Z1019⟩,⟨Z1781,Z5463,Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z6476,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3760,Z7542,(R u87 Z332 87)⟩,⟨(R u87 Z1182 87),Z4848,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1992 u70 70),Z5733,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2758 u56 56),(R (R Z6770 u16 16) u94 94),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4042,(R Z7784 u94 94),(R u107 Z551 107)⟩,⟨(R u90 Z1353 90),Z5006,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2216 43),Z5972,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2975 124),(R (R Z6892 u70 70) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z828,Z4340,Z828,Z828⟩,⟨Z1578,Z5290,Z1578,Z1578⟩,⟨(R u45 Z2332 45),Z6204,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3258 u128 128),(R Z7010 u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3581,Z7415,Z141⟩,⟨(R Z1064 u23 23),Z4674,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1850,Z5489,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z6542 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3818,(R Z7597 u94 94),Z365⟩,⟨(R u87 Z1199 87),Z4874,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2047,Z5762,Z2047,Z2047⟩,⟨Z2785,Z6794,Z2785,Z2785⟩⟩,⟨⟨(R Z614 u92 92),Z4094,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1386,Z5031,Z1386,Z1386⟩,⟨(R u107 Z2237 107),(R Z6032 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z6928 u16 16) u70 70),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u90 Z920 90),Z4496,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1608,Z5321,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6312 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3323,Z7078,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R Z7258 u94 94),(R u65 Z20 65)⟩,⟨(R u87 Z979 87),Z4554,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1638 64),Z5377,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2496 49),Z6388,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z190,Z3652,(R Z7454 u94 94),Z190⟩,⟨Z1105,Z4746,Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z5671,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6630,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3888,(R Z7657 u94 94),(R u1 Z414 1)⟩,⟨(R u87 Z1235 87),Z4935,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2086,Z5802,Z2086,Z2086⟩,⟨(R u120 Z2872 120),Z6824,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4233,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1472,Z5213,Z1472,Z1472⟩,⟨(R u107 Z2277 107),(R Z6076 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3141 109),(R (R Z6962 u70 70) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R (R Z7334 u16 16) u94 94),(R u1 Z38 1)⟩,⟨Z1001,Z4592,Z1001,Z1001⟩,⟨Z1731,Z5407,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6438,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3710,(R Z7503 u94 94),Z300⟩,⟨(R Z1143 u94 94),Z4793,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1962,Z5709,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R (R Z6722 u70 70) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z501 90),Z4010,(R Z7750 u92 92),(R u90 Z501 90)⟩,⟨(R Z1278 u26 26),Z4960,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2176,Z5841,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z6859,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z804 78),Z4306,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1523,Z5268,Z1523,Z1523⟩,⟨(R u109 Z2320 109),(R Z6132 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),(R (R Z6983 u70 70) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z7398,(R u1 Z91 1)⟩,⟨Z1027,Z4644,Z1027,Z1027⟩,⟨(R u43 Z1792 43),Z5467,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),Z6486,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3773,(R Z7568 u92 92),(R u87 Z340 87)⟩,⟨(R u87 Z1186 87),Z4857,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1996,Z5741,Z1996,Z1996⟩,⟨(R u120 Z2763 120),Z6779,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4047,(R Z7792 u94 94),(R u107 Z558 107)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5012,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2224 43),Z5986,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2984 124),(R Z6905 u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4352,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1585,Z5298,Z1585,Z1585⟩,⟨(R u109 Z2356 109),(R Z6242 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,(R Z7018 u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z159,Z3587,Z7419,Z159⟩,⟨(R u87 Z1070 87),Z4690,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1859,Z5497,Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R Z6558 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3830,(R Z7601 u94 94),(R Z375 u16 16)⟩,⟨Z1213,Z4881,Z1213,Z1213⟩,⟨Z2051,Z5768,Z2051,Z2051⟩,⟨(R (R Z2811 u23 23) u56 56),Z6799,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u45 Z633 45),Z4104,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1407 u92 92),Z5040,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),(R Z6044 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3044 107),(R (R Z6936 u70 70) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u90 Z924 90),Z4512,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u87 Z1612 87),Z5352,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6324,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3328,(R (R Z7128 u92 92) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R Z7295 u16 16),(R u65 Z24 65)⟩,⟨Z989,Z4561,Z989,Z989⟩,⟨Z1659,Z5384,Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z6404,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3660,(R Z7458 u94 94),(R u1 Z195 1)⟩,⟨Z1109,Z4772,Z1109,Z1109⟩,⟨(R u109 Z1918 109),Z5681,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2669 124),Z6646,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z459,Z3974,Z7671,Z459⟩,⟨Z1239,Z4942,Z1239,Z1239⟩,⟨(R u120 Z2091 120),Z5810,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2879 120),(R Z6842 u92 92),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4248,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1492,Z5217,Z1492,Z1492⟩,⟨(R u45 Z2306 45),(R Z6084 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3150 109),(R Z6966 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R Z7340 u16 16),(R u1 Z42 1)⟩,⟨Z1005,Z4602,Z1005,Z1005⟩,⟨Z1755,Z5444,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6452,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z315,Z3719,(R Z7527 u92 92),Z315⟩,⟨(R (R Z1147 u70 70) u94 94),Z4803,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z6727 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z4020,(R Z7771 u94 94),Z512⟩,⟨(R u90 Z1284 90),Z4991,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2202,Z5852,Z2202,Z2202⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩,⟨⟨Z809,Z4328,Z809,Z809⟩,⟨(R Z1541 u26 26),Z5272,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2324 109),Z6148,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3209 u94 94),(R (R Z6997 u70 70) u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,Z7403,(R u65 Z117 65)⟩,⟨(R Z1036 u92 92),Z4654,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1818 107),Z5473,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z6504,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z348,Z3797,Z7573,Z348⟩,⟨(R u87 Z1190 87),Z4861,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,Z5752,Z2017,Z2017⟩,⟨(R u120 Z2771 120),(R Z6784 u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,⟨Z1362,Z5016,Z1362,Z1362⟩,⟨(R u107 Z2228 107),(R Z5996 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2990 90),(R (R Z6918 u16 16) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4368,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1600 87),Z5306,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2360 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3280 64),(R Z7032 u70 70),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z164,Z3599,Z7428,Z164⟩,⟨(R u87 Z1083 87),Z4706,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1875,Z5508,Z1875,Z1875⟩,⟨Z2626,(R Z6570 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z384,Z3847,Z7608,Z384⟩,⟨(R (R Z1223 u23 23) u56 56),Z4887,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2058,Z5774,Z2058,Z2058⟩,⟨(R u120 (R u87 Z2817 87) 120),Z6803,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4194,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1411 u92 92),Z5046,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2246 43),(R Z6052 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z6941 u70 70),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z936,Z4520,Z936,Z936⟩,⟨(R u87 Z1616 87),Z5362,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2457 u16 16),Z6354,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R Z7139 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R Z7303 u16 16),(R u65 Z28 65)⟩,⟨Z993,Z4566,Z993,Z993⟩,⟨(R (R Z1676 u92 92) u128 128),Z5391,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6414 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3675,Z7474,(R u65 Z237 65)⟩,⟨Z1113,Z4782,Z1113,Z1113⟩,⟨(R u109 Z1931 109),Z5688,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2674 124),Z6680,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3986,(R (R Z7735 u92 92) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R u120 Z1243 120),Z4947,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2097,Z5822,Z2097,Z2097⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6849 u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z752,Z4266,Z752,Z752⟩,⟨Z1509,Z5248,Z1509,Z1509⟩,⟨(R u45 Z2311 45),(R Z6094 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3162 64),(R Z6971 u70 70),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R (R Z7356 u16 16) u92 92),(R u65 Z63 65)⟩,⟨Z1009,Z4618,Z1009,Z1009⟩,⟨Z1775,Z5453,Z1775,Z1775⟩,⟨(R u49 Z2529 49),(R Z6460 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3735,(R Z7534 u94 94),Z328⟩,⟨(R u87 Z1178 87),Z4838,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1983,Z5724,Z1983,Z1983⟩,⟨Z2731,Z6742,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z531 43),Z4028,(R Z7778 u94 94),(R u43 Z531 43)⟩,⟨Z1306,Z5001,Z1306,Z1306⟩,⟨Z2206,Z5868,Z2206,Z2206⟩,⟨(R (R Z2970 u26 26) u60 60),Z6875,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z816 78),Z4332,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1572,Z5283,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6180,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3220 64),(R (R Z7004 u70 70) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,Z7408,(R u65 Z127 65)⟩,⟨(R Z1040 u92 92),Z4667,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1833,Z5482,Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6522,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z3811,(R Z7579 u94 94),Z357⟩,⟨(R u87 Z1194 87),Z4867,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2032,Z5756,Z2032,Z2032⟩,⟨(R u120 Z2775 120),Z6788,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4082,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1381,Z5024,Z1381,Z1381⟩,⟨(R u107 Z2233 107),Z6008,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z905 u26 26),Z4480,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1604,Z5317,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6296,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3319,(R (R Z7059 u16 16) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z177,Z3608,(R Z7435 u94 94),Z177⟩,⟨Z1097,Z4734,Z1097,Z1097⟩,⟨Z1882,Z5661,Z1882,Z1882⟩,⟨(R Z2652 u60 60),(R Z6582 u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z396,Z3868,(R Z7645 u92 92),Z396⟩,⟨(R Z1227 u56 56),Z4893,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2067,Z5782,Z2067,Z2067⟩,⟨(R u120 Z2821 120),Z6810,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4216,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1421,Z5193,Z1421,Z1421⟩,⟨(R u107 Z2269 107),(R Z6060 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z6946 u70 70),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z958 u23 23),Z4528,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1625,Z5366,Z1625,Z1625⟩,⟨(R Z2484 u128 128),(R Z6364 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3376,Z7152,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R Z7229 u94 94),(R u1 Z12 1)⟩,⟨(R u87 Z968 87),Z4548,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u64 Z1632 64),Z5374,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2492 49),Z6376,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z186,Z3635,(R Z7448 u92 92),Z186⟩,⟨Z1102,Z4743,Z1102,Z1102⟩,⟨Z1888,Z5666,Z1888,Z1888⟩,⟨(R u120 Z2661 120),Z6604,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z402 u70 70),Z3885,(R Z7654 u94 94),(R Z402 u70 70)⟩,⟨(R u87 Z1232 87),Z4922,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2082,Z5797,Z2082,Z2082⟩,⟨(R u120 Z2867 120),(R Z6820 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4228,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1467,Z5206,Z1467,Z1467⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6070 u70 70),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3134 109),(R Z6959 u70 70),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R (R Z7323 u16 16) u94 94),Z35⟩,⟨Z998,Z4584,Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5401,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6426,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3688,(R Z7492 u94 94),(R Z269 u14 14)⟩,⟨Z1128,Z4789,Z1128,Z1128⟩,⟨Z1955,Z5701,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z6718 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z496 78),Z4006,(R Z7744 u92 92),(R u78 Z496 78)⟩,⟨Z1267,Z4956,Z1267,Z1267⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5831,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z6856,Z2893,Z2893⟩⟩,⟨⟨Z774,Z4288,Z774,Z774⟩,⟨(R Z1516 u94 94),Z5263,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2316 109),Z6118,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z6978 u70 70),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R (R Z7365 u16 16) u94 94),(R u65 Z71 65)⟩,⟨Z1021,Z4628,Z1021,Z1021⟩,⟨Z1782,Z5464,Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3761,Z7552,(R u87 Z334 87)⟩,⟨(R u87 Z1183 87),Z4849,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1993 u70 70),Z5736,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2759,(R Z6771 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z554 107),Z4043,(R Z7787 u94 94),(R u107 Z554 107)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5007,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2218 43),Z5974,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z6895 u70 70),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4342,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,Z5291,Z1579,Z1579⟩,⟨(R u45 Z2334 45),Z6216,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3260 u128 128),(R Z7012 u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z150,Z3582,Z7416,Z150⟩,⟨(R Z1065 u23 23),Z4676,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1853,Z5492,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z6544 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3821,(R Z7598 u94 94),Z366⟩,⟨(R u87 Z1200 87),Z4875,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2048,Z5763,Z2048,Z2048⟩,⟨Z2787,(R Z6796 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z615 u92 92),Z4096,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1397,Z5034,Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z6036 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),(R Z6932 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z921,Z4506,Z921,Z921⟩,⟨(R u87 Z1609 87),Z5322,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6314 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3324,(R Z7086 u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R Z7261 u94 94),(R u65 Z21 65)⟩,⟨(R u87 Z980 87),Z4556,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u64 Z1640 64),Z5380,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2499 49),Z6394,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,Z3653,(R Z7455 u94 94),Z191⟩,⟨Z1106,Z4749,Z1106,Z1106⟩,⟨(R u45 Z1898 45),Z5675,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2666 120),Z6632,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3892,(R Z7658 u94 94),(R u65 Z440 65)⟩,⟨(R u120 (R u87 Z1236 87) 120),Z4936,(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨(R u120 Z2087 120),Z5805,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2873 120),Z6825,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4235,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1473,Z5214,Z1473,Z1473⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6078 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3143 109),(R Z6963 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R Z7335 u16 16),(R u1 Z39 1)⟩,⟨Z1002,Z4594,Z1002,Z1002⟩,⟨Z1742,Z5410,Z1742,Z1742⟩,⟨Z2522,Z6440,Z2522,Z2522⟩⟩,⟨⟨Z302,Z3712,Z7507,Z302⟩,⟨(R Z1144 u70 70),Z4794,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1964,Z5710,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z6723 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4011,(R Z7755 u92 92),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1279 u26 26),Z4961,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2177,Z5842,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z6863,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z805 78),Z4308,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1528,Z5269,Z1528,Z1528⟩,⟨(R u109 Z2321 109),(R Z6134 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z6992 u70 70) u92 92) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,Z7399,(R u1 Z100 1)⟩,⟨Z1028,Z4648,Z1028,Z1028⟩,⟨(R u43 Z1793 43),Z5468,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2554 113),Z6488,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3793,(R Z7569 u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1187 87),Z4858,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1997,Z5742,Z1997,Z1997⟩,⟨(R u120 Z2764 120),Z6780,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z559,Z4048,Z7803,Z559⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5013,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R Z5990 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R (R Z6908 u70 70) u94 94),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,Z5301,Z1588,Z1588⟩,⟨(R u109 Z2357 109),(R Z6244 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3267 64),(R Z7020 u70 70),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨Z160,Z3589,Z7420,Z160⟩,⟨(R u87 Z1071 87),Z4692,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1861,Z5498,Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z6560 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3842,(R Z7602 u94 94),(R Z377 u16 16)⟩,⟨Z1215,Z4882,Z1215,Z1215⟩,⟨Z2053,Z5769,Z2053,Z2053⟩,⟨(R (R Z2812 u23 23) u56 56),Z6800,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4116,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1408 u92 92),Z5041,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,(R Z6046 u70 70),Z2242,Z2242⟩,⟨(R u124 Z3080 124),(R (R Z6937 u70 70) u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u90 Z926 90),Z4514,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1613 87),Z5353,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3339,(R Z7129 u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R (R Z7298 u16 16) u94 94),(R u65 Z25 65)⟩,⟨Z990,Z4562,Z990,Z990⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5385,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2508 113),Z6406,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,(R Z7459 u94 94),(R u1 Z200 1)⟩,⟨Z1110,Z4773,Z1110,Z1110⟩,⟨(R u109 Z1924 109),Z5682,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6658,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z463,Z3976,Z7683,Z463⟩,⟨(R u120 Z1240 120),Z4943,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 Z2092 120),Z5816,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2882 120),(R Z6843 u92 92),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4252,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,Z5220,Z1503,Z1503⟩,⟨(R u45 Z2308 45),(R Z6086 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3151 109),(R Z6967 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R (R (R Z7353 u16 16) u92 92) u94 94),(R u1 Z43 1)⟩,⟨Z1006,Z4604,Z1006,Z1006⟩,⟨Z1756,Z5446,Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R Z6454 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z3721,(R Z7531 u94 94),Z318⟩,⟨(R u87 Z1175 87),Z4808,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1972,Z5716,Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z6732 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4022,(R Z7772 u94 94),(R u43 Z519 43)⟩,⟨(R u90 Z1287 90),Z4992,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2203,Z5855,Z2203,Z2203⟩,⟨Z2952,Z6870,Z2952,Z2952⟩⟩,⟨⟨Z811,Z4329,Z811,Z811⟩,⟨(R (R Z1542 u14 14) u26 26),Z5275,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),Z6152,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7001 u70 70) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,Z7405,(R u65 Z118 65)⟩,⟨(R Z1037 u92 92),Z4656,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1827 107),Z5476,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z6506,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3799,Z7574,Z353⟩,⟨(R u87 Z1191 87),Z4862,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,Z5753,Z2018,Z2018⟩,⟨(R u120 Z2772 120),Z6785,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4064,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1365,Z5019,Z1365,Z1365⟩,⟨(R u107 Z2229 107),Z6000,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2991 90),(R (R Z6919 u16 16) u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z883,Z4472,Z883,Z883⟩,⟨Z1601,Z5312,Z1601,Z1601⟩,⟨(R u109 Z2361 109),(R (R Z6258 u16 16) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z7053 u16 16),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨Z172,Z3601,Z7429,Z172⟩,⟨Z1093,Z4708,Z1093,Z1093⟩,⟨Z1876,Z5653,Z1876,Z1876⟩,⟨Z2628,(R Z6572 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z385,Z3854,Z7623,Z385⟩,⟨(R (R Z1224 u23 23) u56 56),Z4888,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2060,Z5777,Z2060,Z2060⟩,⟨(R u120 Z2818 120),Z6806,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4196,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1412,Z5049,Z1412,Z1412⟩,⟨(R u43 Z2247 43),(R Z6054 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z6942 u70 70),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨Z944,Z4522,Z944,Z944⟩,⟨Z1617,Z5363,Z1617,Z1617⟩,⟨Z2476,Z6356,Z2476,Z2476⟩,⟨Z3372,(R Z7140 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R Z7308 u16 16),(R u65 Z29 65)⟩,⟨Z994,Z4568,Z994,Z994⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5392,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6416 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,Z7475,(R u65 Z239 65)⟩,⟨Z1114,Z4783,Z1114,Z1114⟩,⟨Z1939,Z5691,Z1939,Z1939⟩,⟨Z2681,Z6682,Z2681,Z2681⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3988,(R (R Z7736 u92 92) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u120 Z1245 120),Z4950,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5823,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 Z2889 120),(R Z6850 u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z755,Z4270,Z755,Z755⟩,⟨Z1510,Z5253,Z1510,Z1510⟩,⟨(R u45 Z2312 45),(R Z6096 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3169 64),(R (R Z6972 u70 70) u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R (R Z7357 u16 16) u92 92),(R u65 Z64 65)⟩,⟨Z1010,Z4620,Z1010,Z1010⟩,⟨Z1778,Z5454,Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z6464,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3756,(R Z7535 u94 94),(R u87 Z329 87)⟩,⟨(R u87 Z1179 87),Z4839,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1986,Z5727,Z1986,Z1986⟩,⟨Z2734,Z6758,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z545 107),Z4030,(R Z7779 u94 94),(R u107 Z545 107)⟩,⟨(R u90 Z1341 90),Z5002,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2210 43),(R Z5954 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2971 u26 26),(R (R Z6885 u16 16) u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z817 78),Z4334,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1573,Z5284,Z1573,Z1573⟩,⟨Z2329,Z6182,Z2329,Z2329⟩,⟨Z3237,(R (R Z7005 u70 70) u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,Z7411,(R u65 Z128 65)⟩,⟨(R Z1041 u92 92),Z4668,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1837,Z5483,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z6534 u92 92) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3814,(R (R Z7588 u92 92) u94 94),Z359⟩,⟨(R u87 Z1196 87),Z4868,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2043,Z5759,Z2043,Z2043⟩,⟨(R u120 Z2776 120),Z6789,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,⟨Z1382,Z5027,Z1382,Z1382⟩,⟨(R u107 Z2234 107),Z6012,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z6924 u16 16) u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z906,Z4484,Z906,Z906⟩,⟨Z1605,Z5318,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6298,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3320,(R Z7062 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z178,Z3609,(R (R Z7444 u92 92) u94 94),Z178⟩,⟨Z1098,Z4736,Z1098,Z1098⟩,⟨Z1884,Z5662,Z1884,Z1884⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6584 u94 94),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z397,Z3874,(R Z7647 u92 92),Z397⟩,⟨(R u87 Z1228 87),Z4896,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2076,Z5788,Z2076,Z2076⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6811,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4218,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1430,Z5197,Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R (R Z6062 u70 70) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,(R Z6947 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z959 u23 23),Z4532,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1626,Z5368,Z1626,Z1626⟩,⟨(R Z2485 u128 128),(R Z6366 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3378,(R Z7182 u16 16),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31315 ok31315)
