import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31262 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17347443321) (lf 3589) (lf 3589)) (node (lf 5263725831013024772) (lf 17068647837740) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17331157561) (lf 27421874206) (lf 17331157561) (lf 17331157561)) (node (lf 15491736383696) (lf 12662653087752) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 22720877191) (lf 218393) (lf 22720877191) (lf 22720877191)) (node (lf 8245948021818506) (lf 5569595485728784) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8177095005538440) (lf 8741140557774892) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16267907625) (lf 26324531212) (lf 16267907625) (lf 16267907625))) (node (node (lf 4464137) (lf 212309) (lf 4464137) (lf 4464137)) (node (lf 48588453) (lf 33860679696) (lf 48588453) (lf 48588453)) (node (lf 28105874121) (lf 30115151936) (lf 28105874121) (lf 28105874121)) (node (lf 66969295) (lf 11704606938150) (lf 66969295) (lf 66969295))) (node (node (lf 14955029) (lf 215423) (lf 14955029) (lf 14955029)) (node (lf 8471737907) (lf 27420301336) (lf 8471737907) (lf 8471737907)) (node (lf 31765065) (lf 29973569572) (lf 31765065) (lf 31765065)) (node (lf 33484559065) (lf 8176268065409080) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 75403) (lf 34560406241) (lf 75403) (lf 75403)) (node (lf 48057991) (lf 17480968371258) (lf 48057991) (lf 48057991)) (node (lf 102083) (lf 34132786206) (lf 102083) (lf 102083)) (node (lf 117411) (lf 8599298724896776) (lf 117411) (lf 117411))) (node (node (lf 7048438653193348) (lf 202023) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14645748269) (lf 8877338803584016) (lf 14645748269) (lf 14645748269)) (node (lf 14651005515) (lf 25817546806) (lf 14651005515) (lf 14651005515)) (node (lf 8741766846058664) (lf 11289068849166) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 38083720) (lf 211297) (lf 38083720) (lf 38083720)) (node (lf 8470687271) (lf 6555858496933912) (lf 8470687271) (lf 8470687271)) (node (lf 58963) (lf 27702369356) (lf 58963) (lf 58963)) (node (lf 13097123769010260) (lf 22832767018) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 15482395) (lf 17068640497680) (lf 15482395) (lf 15482395)) (node (lf 16794286651) (lf 33862776856) (lf 16794286651) (lf 16794286651)) (node (lf 63069) (lf 31193878588) (lf 63069) (lf 63069)) (node (lf 66976507) (lf 16383181627452) (lf 66976507) (lf 66976507)))) (node (node (node (lf 39129733) (lf 206083) (lf 39129733) (lf 39129733)) (node (lf 6587435529) (lf 14595960645708) (lf 6587435529) (lf 6587435529)) (node (lf 52792967) (lf 7472303592996904) (lf 52792967) (lf 52792967)) (node (lf 28625477) (lf 22027454476) (lf 28625477) (lf 28625477))) (node (node (lf 4830535838627795972) (lf 199987) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 62750379) (lf 6767925729979408) (lf 62750379) (lf 62750379)) (node (lf 15146256012484) (lf 8881879389356086) (lf 15146256012484) (lf 15146256012484)) (node (lf 65918635) (lf 11427313110036) (lf 65918635) (lf 65918635))) (node (node (lf 9716662359303172) (lf 203117) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8739122729) (lf 8948670694709272) (lf 8739122729) (lf 8739122729)) (node (lf 8600134121530564) (lf 8741145926484052) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33353331) (lf 13081412923440) (lf 33353331) (lf 33353331))) (node (node (lf 81439) (lf 42807320) (lf 81439) (lf 81439)) (node (lf 17062194719) (lf 8737565265909790) (lf 17062194719) (lf 17062194719)) (node (lf 128715) (lf 13074970449928) (lf 128715) (lf 128715)) (node (lf 6849983639570143292) (lf 9023993147353156) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 39657095) (lf 204045) (lf 39657095) (lf 39657095)) (node (lf 31317117577) (lf 58769475) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877871624) (lf 33866971176) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29151847) (lf 17615036634124) (lf 29151847) (lf 29151847))) (node (node (lf 41755279) (lf 198981) (lf 41755279) (lf 41755279)) (node (lf 20899323729960) (lf 8879675265810448) (lf 20899323729960) (lf 20899323729960)) (node (lf 8389164252632262) (lf 30113579066) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34019318445) (lf 22027460644) (lf 34019318445) (lf 34019318445))) (node (node (lf 14430743) (lf 213369) (lf 14430743) (lf 14430743)) (node (lf 25952611993) (lf 7050088977301528) (lf 25952611993) (lf 25952611993)) (node (lf 126675) (lf 29966235656) (lf 126675) (lf 126675)) (node (lf 16271069753) (lf 17623358165040) (lf 16271069753) (lf 16271069753))) (node (node (lf 17052177) (lf 51199006) (lf 17052177) (lf 17052177)) (node (lf 66944699) (lf 8738527338591262) (lf 66944699) (lf 66944699)) (node (lf 113365) (lf 11425699351560) (lf 113365) (lf 113365)) (lf 17347436095)))) (node (node (node (node (lf 9735) (lf 17347441217) (lf 9735) (lf 9735)) (node (lf 60117669) (lf 14044993460278) (lf 60117669) (lf 60117669)) (node (lf 17068593) (lf 27690310686) (lf 17068593) (lf 17068593)) (node (lf 52837) (lf 14311925774344) (lf 52837) (lf 52837))) (node (node (lf 27022135943) (lf 215327) (lf 27022135943) (lf 27022135943)) (node (lf 6588487181) (lf 6765864145661968) (lf 6588487181) (lf 6588487181)) (node (lf 104011) (lf 33868019756) (lf 104011) (lf 104011)) (node (lf 6489412817325690920) (lf 31972685836) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10884489743) (lf 221525) (lf 10884489743) (lf 10884489743)) (node (lf 64317093) (lf 6062590089247768) (lf 64317093) (lf 64317093)) (node (lf 28105872017) (lf 33336389696) (lf 28105872017) (lf 28105872017)) (node (lf 31254067) (lf 15965226033190) (lf 31254067) (lf 31254067))) (node (node (lf 20574972553) (lf 13421542128656) (lf 20574972553) (lf 20574972553)) (node (lf 16524801579) (lf 27688737816) (lf 16524801579) (lf 16524801579)) (node (lf 56994505) (lf 29975142442) (lf 56994505) (lf 56994505)) (node (lf 34559349433) (lf 9023991536740408) (lf 34559349433) (lf 34559349433)))) (node (node (node (lf 6836920372497540) (lf 17695063011552) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 86569) (lf 15419385626688) (lf 86569) (lf 86569)) (node (lf 5840188786643076100) (lf 8737566608087080) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124651) (lf 9023985094289416) (lf 124651) (lf 124651))) (node (node (lf 71179) (lf 197931) (lf 71179) (lf 71179)) (node (lf 14641547789) (lf 7189176125509648) (lf 14641547789) (lf 14641547789)) (node (lf 14651005509) (lf 26891292726) (lf 14651005509) (lf 14651005509)) (node (lf 29153899) (lf 19074670606) (lf 29153899) (lf 29153899))) (node (node (lf 54600328) (lf 218465) (lf 54600328) (lf 54600328)) (node (lf 24878343847) (lf 7470652178059288) (lf 24878343847) (lf 24878343847)) (node (lf 108179) (lf 8952251086848076) (lf 108179) (lf 108179)) (node (lf 66448115) (lf 16240641859626) (lf 66448115) (lf 66448115))) (node (node (lf 95899) (lf 11841667356696) (lf 95899) (lf 95899)) (node (lf 11126791401141292) (lf 6415121812836382) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 63051) (lf 31733897276) (lf 63051) (lf 63051)) (node (lf 66975475) (lf 17623358165052) (lf 66975475) (lf 66975475)))) (node (node (node (lf 51718789) (lf 218023) (lf 51718789) (lf 51718789)) (node (lf 7663276553) (lf 17344739735628) (lf 7663276553) (lf 7663276553)) (node (lf 102985) (lf 8950047231737896) (lf 102985) (lf 102985)) (node (lf 26511909) (lf 17614231324684) (lf 26511909) (lf 26511909))) (node (node (lf 73231) (lf 198969) (lf 73231) (lf 73231)) (node (lf 62738063) (lf 7894100523119632) (lf 62738063) (lf 62738063)) (node (lf 16247379040964) (lf 34139077686) (lf 16247379040964) (lf 16247379040964)) (node (lf 16805844557) (lf 16237689075732) (lf 16805844557) (lf 16805844557))) (node (node (lf 76435) (lf 197999) (lf 76435) (lf 76435)) (node (lf 16255315497) (lf 7471614250740760) (lf 16255315497) (lf 16255315497)) (node (lf 8600133718083732) (lf 33878505556) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65400551) (lf 17616915689520) (lf 65400551) (lf 65400551))) (node (node (lf 5155429569463331854) (lf 17343520503832) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25954186911) (lf 7471615056047134) (lf 25954186911) (lf 25954186911)) (node (lf 25475669) (lf 9776431897608) (lf 25475669) (lf 25475669)) (lf 34560407285))) (node (node (node (lf 52252295) (lf 200975) (lf 52252295) (lf 52252295)) (node (lf 15965644998792) (lf 17484863044704) (lf 15965644998792) (lf 15965644998792)) (node (lf 31325523593) (lf 8738254339730476) (lf 31325523593) (lf 31325523593)) (node (lf 27037223) (lf 26324525068) (lf 27037223) (lf 27037223))) (node (node (lf 27824823947) (lf 209221) (lf 27824823947) (lf 27824823947)) (node (lf 91699) (lf 8880225021628432) (lf 91699) (lf 91699)) (node (lf 8389164117101710) (lf 26893914176) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17349179185324) (lf 16789594464292) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 41759383) (lf 219513) (lf 41759383) (lf 41759383)) (node (lf 50688681) (lf 7894513913724952) (lf 50688681) (lf 50688681)) (node (lf 126663) (lf 15352396292104) (lf 126663) (lf 126663)) (node (lf 6777925770117435448) (lf 17624968783920) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 18979) (lf 17480961031198) (lf 18979) (lf 18979)) (node (lf 34275683999) (lf 7261196016713758) (lf 34275683999) (lf 34275683999)) (node (lf 49759) (lf 11700577260552) (lf 49759) (lf 49759)) (lf 6886012573489609790)))) (node (node (node (node (lf 71301) (lf 17346904641) (lf 71301) (lf 71301)) (node (lf 85543) (lf 47793718) (lf 85543) (lf 85543)) (node (lf 34544647865) (lf 8881051534403614) (lf 34544647865) (lf 34544647865)) (node (lf 54887) (lf 16785836374024) (lf 54887) (lf 54887))) (node (node (lf 22722974341) (lf 198949) (lf 22722974341) (lf 22722974341)) (node (lf 14641550885) (lf 8736188997316624) (lf 14641550885) (lf 14641550885)) (node (lf 54368971) (lf 8954170937243692) (lf 54368971) (lf 54368971)) (node (lf 33481412265) (lf 16244131530764) (lf 33481412265) (lf 33481412265))) (node (node (lf 12853773) (lf 217431) (lf 12853773) (lf 12853773)) (node (lf 64320149) (lf 7188490004479000) (lf 64320149) (lf 64320149)) (node (lf 30253882001) (lf 27701320776) (lf 30253882001) (lf 30253882001)) (node (lf 8813030826419378) (lf 8175441015762982) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 29173822101) (lf 13213483681296) (lf 29173822101) (lf 29173822101)) (node (lf 25684698795) (lf 28494047256) (lf 25684698795) (lf 25684698795)) (node (lf 65389273) (lf 58488880) (lf 65389273) (lf 65389273)) (node (lf 9024343486091448) (lf 14319978842172) (lf 9024343486091448) (lf 9024343486091448)))) (node (node (node (lf 9703941) (lf 17694793515200) (lf 9703941) (lf 9703941)) (node (lf 14103629349) (lf 51216448) (lf 14103629349) (lf 14103629349)) (node (lf 8036082504795268) (lf 24471694376) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 100003) (lf 16236883745804) (lf 100003) (lf 100003))) (node (node (lf 40705675) (lf 208171) (lf 40705675) (lf 40705675)) (node (lf 45438116) (lf 6556132301101072) (lf 45438116) (lf 45438116)) (node (lf 5984586550283113540) (lf 8950873744513078) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 28087851) (lf 17611278540814) (lf 28087851) (lf 28087851))) (node (node (lf 47000211) (lf 207203) (lf 47000211) (lf 47000211)) (node (lf 25683650215) (lf 6415395885439000) (lf 25683650215) (lf 25683650215)) (node (lf 12504566293) (lf 8953900354302028) (lf 12504566293) (lf 12504566293)) (node (lf 65399525) (lf 14316489177130) (lf 65399525) (lf 65399525))) (node (node (lf 49100435) (lf 13426107645976) (lf 49100435) (lf 49100435)) (node (lf 8740697631) (lf 7892865451577374) (lf 8740697631) (lf 8740697631)) (node (lf 113355) (lf 34415116348) (lf 113355) (lf 113355)) (node (lf 8954181570909370) (lf 16799526607932) (lf 8954181570909370) (lf 8954181570909370)))) (node (node (node (lf 10228231) (lf 198921) (lf 10228231) (lf 10228231)) (node (lf 24874667685) (lf 17345008171086) (lf 24874667685) (lf 24874667685)) (node (lf 14112034313) (lf 27424495656) (lf 14112034313) (lf 14112034313)) (node (lf 61196965) (lf 17614499761164) (lf 61196965) (lf 61196965))) (node (node (lf 9505144613903882) (lf 198973) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 31988468878) (lf 8949631693648912) (lf 31988468878) (lf 31988468878)) (node (lf 10622897679) (lf 8738943413551162) (lf 10622897679) (lf 10622897679)) (node (lf 12814616116631596) (lf 11429460593700) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 55915157) (lf 218023) (lf 55915157) (lf 55915157)) (node (lf 16257413657) (lf 8878989144779800) (lf 16257413657) (lf 16257413657)) (node (lf 61011) (lf 33344778336) (lf 61011) (lf 61011)) (node (lf 66973415) (lf 31165806640) (lf 66973415) (lf 66973415))) (node (node (lf 15281266961550) (lf 13425303909406) (lf 15281266961550) (lf 15281266961550)) (node (lf 34276212407) (lf 8878989950086174) (lf 34276212407) (lf 34276212407)) (node (lf 32815701) (lf 9016975707610120) (lf 32815701) (lf 32815701)) (lf 34021432029))) (node (node (node (lf 9808650761) (lf 202005) (lf 9808650761) (lf 9808650761)) (node (lf 10488934528992266) (lf 66143868) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 29178038921) (lf 26888671276) (lf 29178038921) (lf 29178038921)) (node (lf 61197991) (lf 32779558924) (lf 61197991) (lf 61197991))) (node (node (lf 54337159) (lf 216393) (lf 54337159) (lf 54337159)) (node (lf 10774259677545490) (lf 27686640656) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 10892384785) (lf 8739768852584512) (lf 10892384785) (lf 10892384785)) (node (lf 25168269071462) (lf 13491047004196) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 48049811) (lf 211325) (lf 48049811) (lf 48049811)) (node (lf 65368745) (lf 8950045084254232) (lf 65368745) (lf 65368745)) (node (lf 111193) (lf 58482700) (lf 111193) (lf 111193)) (node (lf 6777925769845846072) (lf 13081412925496) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 84643) (lf 13426112888876) (lf 84643) (lf 84643)) (node (lf 8740698673) (lf 8738939655454750) (lf 8740698673) (lf 8740698673)) (node (lf 115423) (lf 18269364232) (lf 115423) (lf 115423)) (lf 34560925375)))) (node (node (node (node (lf 71303) (lf 34560932545) (lf 71303) (lf 71303)) (node (lf 48059047) (lf 14594750326842) (lf 48059047) (lf 48059047)) (node (lf 67207870) (lf 8881876168130590) (lf 67207870) (lf 67207870)) (node (lf 118501) (lf 8176261622958088) (lf 118501) (lf 118501))) (node (node (lf 27022140041) (lf 207141) (lf 27022140041) (lf 27022140041)) (node (lf 8200149541) (lf 6766276462525456) (lf 8200149541) (lf 8200149541)) (node (lf 54367883) (lf 8738530559816758) (lf 54367883) (lf 54367883)) (node (lf 33481396905) (lf 17623358165004) (lf 33481396905) (lf 33481396905))) (node (node (lf 21242377) (lf 215387) (lf 21242377) (lf 21242377)) (node (lf 32797444244) (lf 8736602387921944) (lf 32797444244) (lf 32797444244)) (node (lf 15421268400272) (lf 33338486856) (lf 15421268400272) (lf 15421268400272)) (node (lf 16271067733) (lf 16240104994854) (lf 16271067733) (lf 16271067733))) (node (node (lf 7612489329617032) (lf 14044983498768) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 17205419664554) (lf 8741137873420312) (lf 17205419664554) (lf 17205419664554)) (node (lf 65385113) (lf 16242520925752) (lf 65385113) (lf 65385113)) (node (lf 9024343214502072) (lf 16793889441852) (lf 9024343214502072) (lf 9024343214502072)))) (node (node (node (lf 18094597) (lf 201987) (lf 18094597) (lf 18094597)) (node (lf 7661178377) (lf 14595423774792) (lf 7661178377) (lf 7661178377)) (node (lf 27038279) (lf 8949634914874408) (lf 27038279) (lf 27038279)) (node (lf 30724709) (lf 19879962636) (lf 30724709) (lf 30724709))) (node (node (lf 13904191757451) (lf 203057) (lf 13904191757451) (lf 13904191757451)) (node (lf 50157223) (lf 7893138450438160) (lf 50157223) (lf 50157223)) (node (lf 31863445189) (lf 28501911606) (lf 31863445189) (lf 31863445189)) (node (lf 62248619) (lf 16236883769358) (lf 62248619) (lf 62248619))) (node (node (lf 76309) (lf 207209) (lf 76309) (lf 76309)) (node (lf 8668024526163094) (lf 7259820821862424) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 6128138514200037396) (lf 33340059726) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8883537143515348) (lf 17615036643370) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 57750676) (lf 14594741413912) (lf 57750676) (lf 57750676)) (node (lf 17062723103) (lf 6556134180149278) (lf 17062723103) (lf 17062723103)) (node (lf 114331) (lf 11700575672328) (lf 114331) (lf 114331)) (node (lf 17346914877) (lf 8598481338927166) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 37556871) (lf 208137) (lf 37556871) (lf 37556871)) (node (lf 31321313959) (lf 55674452) (lf 31321313959) (lf 31321313959)) (node (lf 14114132489) (lf 28498241576) (lf 14114132489) (lf 14114132489)) (node (lf 64342725) (lf 13491852301324) (lf 64342725) (lf 64342725))) (node (node (lf 27821153931) (lf 208189) (lf 27821153931) (lf 27821153931)) (node (lf 6588486161) (lf 7472300371771408) (lf 6588486161) (lf 6588486161)) (node (lf 6020121941324106766) (lf 8950874281383994) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 31871310509) (lf 11704338502692) (lf 31871310509) (lf 31871310509))) (node (node (lf 55913093) (lf 205173) (lf 55913093) (lf 55913093)) (node (lf 48590505) (lf 7894101596861464) (lf 48590505) (lf 48590505)) (node (lf 111315) (lf 33887942776) (lf 111315) (lf 111315)) (node (lf 127609) (lf 34393323568) (lf 127609) (lf 127609))) (node (node (lf 25443865) (lf 14044987168798) (lf 25443865) (lf 25443865)) (node (lf 50165431) (lf 7190414955148318) (lf 50165431) (lf 50165431)) (node (lf 66437853) (lf 11288260397064) (lf 66437853) (lf 66437853)) (lf 17626208786652))) (node (node (node (lf 4758337233296296964) (lf 211225) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 45438603) (lf 66684542) (lf 45438603) (lf 45438603)) (node (lf 31327621769) (lf 27693980716) (lf 31327621769) (lf 31327621769)) (node (lf 60657319) (lf 15967641956364) (lf 60657319) (lf 60657319))) (node (node (lf 2285640201) (lf 210255) (lf 2285640201) (lf 2285640201)) (node (lf 49112723) (lf 30102568976) (lf 49112723) (lf 49112723)) (node (lf 13040392777) (lf 28504533056) (lf 13040392777) (lf 13040392777)) (node (lf 66969323) (lf 16789594470436) (lf 66969323) (lf 66969323))) (node (node (lf 6414433838244998) (lf 219517) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33470902937) (lf 8739488605966360) (lf 33470902937) (lf 33470902937)) (node (lf 23374361) (lf 31730751500) (lf 23374361) (lf 23374361)) (node (lf 34559356649) (lf 16242520913976) (lf 34559356649) (lf 34559356649))) (node (node (lf 84517) (lf 45172268) (lf 84517) (lf 84517)) (node (lf 17071665) (lf 8739489411272734) (lf 17071665) (lf 17071665)) (node (lf 115297) (lf 16236078456840) (lf 115297) (lf 115297)) (lf 9024756338244798))))) (node (node (node (node (node (lf 5637) (lf 17347443297) (lf 5637) (lf 5637)) (node (lf 10280714512909316) (lf 17477875334188) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17070641) (lf 8739764289181726) (lf 17070641) (lf 17070641)) (node (lf 17622443342040) (lf 6908799584595976) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 27015844487) (lf 220441) (lf 27015844487) (lf 27015844487)) (node (lf 88621) (lf 6062176698642448) (lf 88621) (lf 88621)) (node (lf 8177644761352328) (lf 8881878047178796) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12674634408839240) (lf 27938289676) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 6581132809) (lf 214357) (lf 6581132809) (lf 6581132809)) (node (lf 48588437) (lf 34129116176) (lf 48588437) (lf 48588437)) (node (lf 30253883085) (lf 8741143242129472) (lf 30253883085) (lf 30253883085)) (node (lf 17486886587598) (lf 12666678566950) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 7656974857) (lf 217471) (lf 7656974857) (lf 7656974857)) (node (lf 8471737899) (lf 8739763483875352) (lf 8471737899) (lf 8471737899)) (node (lf 23368217) (lf 28362962980) (lf 23368217) (lf 23368217)) (node (lf 33484559033) (lf 8598480533620792) (lf 33484559033) (lf 33484559033)))) (node (node (node (lf 83595) (lf 34560406209) (lf 83595) (lf 83595)) (node (lf 60649127) (lf 14044996081728) (lf 60649127) (lf 60649127)) (node (lf 104131) (lf 8953894180286494) (lf 104131) (lf 104131)) (node (lf 120551) (lf 9021511193108488) (lf 120551) (lf 120551))) (node (node (lf 7048439726935172) (lf 204071) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14642600461) (lf 8947707548285968) (lf 14642600461) (lf 14642600461)) (node (lf 14649955909) (lf 8738942876680246) (lf 14649955909) (lf 14649955909)) (node (lf 17073763356840) (lf 9018488341415950) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 27955371144) (lf 213345) (lf 27955371144) (lf 27955371144)) (node (lf 8470160935) (lf 6766964731039768) (lf 8470160935) (lf 8470160935)) (node (lf 109267) (lf 7895895282591820) (lf 109267) (lf 109267)) (node (lf 34022484723) (lf 13491852304426) (lf 34022484723) (lf 34022484723))) (node (node (lf 81563) (lf 17343518406672) (lf 81563) (lf 81563)) (node (lf 16793237037) (lf 34131213336) (lf 16793237037) (lf 16793237037)) (node (lf 47643) (lf 31703737916) (lf 47643) (lf 47643)) (node (lf 66451187) (lf 17620136927292) (lf 66451187) (lf 66451187)))) (node (node (node (lf 43324037) (lf 207763) (lf 43324037) (lf 43324037)) (node (lf 14105727525) (lf 15420594372684) (lf 14105727525) (lf 14105727525)) (node (lf 54365831) (lf 7894516061208616) (lf 54365831) (lf 54365831)) (node (lf 28625445) (lf 15964957591564) (lf 28625445) (lf 28625445))) (node (node (lf 9434640309819914) (lf 202035) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 62740111) (lf 7893825645210640) (lf 62740111) (lf 62740111)) (node (lf 16245767640260) (lf 8952248134058038) (lf 16245767640260) (lf 16245767640260)) (node (lf 61707947) (lf 11702187873300) (lf 61707947) (lf 61707947))) (node (node (lf 18977855382532) (lf 204141) (lf 18977855382532) (lf 18977855382532)) (node (lf 8739122713) (lf 6556820569615384) (lf 8739122713) (lf 8739122713)) (node (lf 7755433910044820) (lf 8881883415887956) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33353271) (lf 15967641956400) (lf 33353271) (lf 33353271))) (node (node (lf 8138255) (lf 39880216) (lf 8138255) (lf 8138255)) (node (lf 11193036841708574) (lf 8948671500015646) (lf 11193036841708574) (lf 11193036841708574)) (node (lf 104091) (lf 14311925749768) (lf 104091) (lf 104091)) (node (lf 6849983639570135100) (lf 9023997979191400) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 43851399) (lf 206093) (lf 43851399) (lf 43851399)) (node (lf 31321313929) (lf 58820192) (lf 31321313929) (lf 31321313929)) (node (lf 31325523653) (lf 34135407656) (lf 31325523653) (lf 31325523653)) (node (lf 27577895) (lf 24710766604) (lf 27577895) (lf 27577895))) (node (node (lf 27824824975) (lf 202053) (lf 27824824975) (lf 27824824975)) (node (lf 20897309151248) (lf 8950044010512400) (lf 20897309151248) (lf 20897309151248)) (node (lf 7825252091006094) (lf 33334816826) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17349179197644) (lf 13078728564772) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 14433815) (lf 214393) (lf 14433815) (lf 14433815)) (node (lf 33470902967) (lf 7190826466705432) (lf 33470902967) (lf 33470902967)) (node (lf 108183) (lf 14311926571016) (lf 108183) (lf 108183)) (node (lf 17345860153) (lf 16386939738160) (lf 17345860153) (lf 17345860153))) (node (node (lf 25440785) (lf 17068644167710) (lf 25440785) (lf 25440785)) (node (lf 34275686047) (lf 8949633572697118) (lf 34275686047) (lf 34275686047)) (node (lf 66435789) (lf 11425702497288) (lf 66435789) (lf 66435789)) (lf 6886012574028586078)))) (node (node (node (node (lf 9739) (lf 17347428929) (lf 9739) (lf 9739)) (node (lf 45435525) (lf 14594749278262) (lf 45435525) (lf 45435525)) (node (lf 17331155505) (lf 7895889108576286) (lf 17331155505) (lf 17331155505)) (node (lf 54885) (lf 15961199507464) (lf 54885) (lf 54885))) (node (node (lf 20573393541) (lf 217375) (lf 20573393541) (lf 20573393541)) (node (lf 14642600491) (lf 7188076613873680) (lf 14642600491) (lf 14642600491)) (node (lf 20748875) (lf 34136456236) (lf 20748875) (lf 20748875)) (node (lf 12674634408824872) (lf 32779565068) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 4463113) (lf 210263) (lf 4463113) (lf 4463113)) (node (lf 64317077) (lf 6555171302161432) (lf 64317077) (lf 64317077)) (node (lf 30253883025) (lf 33873262656) (lf 30253883025) (lf 30253883025)) (node (lf 64875251) (lf 16240104988710) (lf 64875251) (lf 64875251))) (node (node (lf 24870465173) (lf 13422884311056) (lf 24870465173) (lf 24870465173)) (node (lf 8471209515) (lf 8739900922829848) (lf 8471209515) (lf 8471209515)) (node (lf 65385173) (lf 29975148586) (lf 65385173) (lf 65385173)) (node (lf 34559341241) (lf 16243326221372) (lf 34559341241) (lf 34559341241)))) (node (node (node (lf 68101) (lf 17695063011520) (lf 68101) (lf 68101)) (node (lf 6587436581) (lf 50364451) (lf 6587436581) (lf 6587436581)) (node (lf 5840189336398889988) (lf 6767928951204904) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120515) (lf 19071507468) (lf 120515) (lf 120515))) (node (node (lf 3938827) (lf 199979) (lf 3938827) (lf 3938827)) (node (lf 14645746189) (lf 7259544870211600) (lf 14645746189) (lf 14645746189)) (node (lf 10891856397) (lf 7895342573983798) (lf 10891856397) (lf 10891856397)) (node (lf 28628523) (lf 14312731074574) (lf 28628523) (lf 28628523))) (node (node (lf 13380115) (lf 220075) (lf 13380115) (lf 13380115)) (node (lf 25684176551) (lf 7892864646271000) (lf 25684176551) (lf 25684176551)) (node (lf 109141) (lf 33339535436) (lf 109141) (lf 109141)) (node (lf 34022484709) (lf 17615036637226) (lf 34022484709) (lf 34022484709))) (node (node (lf 41760403) (lf 13423423281176) (lf 41760403) (lf 41760403)) (node (lf 21732014455340) (lf 6555859302240286) (lf 21732014455340) (lf 21732014455340)) (node (lf 6237280849675981850) (lf 32804497468) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66975467) (lf 16386939738172) (lf 66975467) (lf 66975467)))) (node (node (node (lf 51726981) (lf 220075) (lf 51726981) (lf 51726981)) (node (lf 14107828777) (lf 17482170301516) (lf 14107828777) (lf 14107828777)) (node (lf 14112034373) (lf 26887622696) (lf 14112034373) (lf 14112034373)) (node (lf 62247653) (lf 22292745228) (lf 62247653) (lf 62247653))) (node (node (lf 10611335695) (lf 201017) (lf 10611335695) (lf 10611335695)) (node (lf 62750351) (lf 25002275856) (lf 62750351) (lf 62750351)) (node (lf 106063) (lf 8954172279420982) (lf 106063) (lf 106063)) (node (lf 16805841485) (lf 17612083853332) (lf 16805841485) (lf 16805841485))) (node (node (lf 55913107) (lf 201071) (lf 55913107) (lf 55913107)) (node (lf 16255315481) (lf 7893826718952472) (lf 16255315481) (lf 16255315481)) (node (lf 48729) (lf 34146942036) (lf 48729) (lf 48729)) (node (lf 65400503) (lf 25517652016) (lf 65400503) (lf 65400503))) (node (node (lf 15277104901262) (lf 17480959458328) (lf 15277104901262) (lf 15277104901262)) (node (lf 34276212411) (lf 7893827524258846) (lf 34276212411) (lf 34276212411)) (node (lf 25475661) (lf 9776435043336) (lf 25475661) (lf 25475661)) (lf 34560407277))) (node (node (node (lf 70153) (lf 203023) (lf 70153) (lf 70153)) (node (lf 15967659052168) (lf 65095288) (lf 15967659052168) (lf 15967659052168)) (node (lf 31327621829) (lf 8949360573836332) (lf 31327621829) (lf 31327621829)) (node (lf 62771943) (lf 27938283532) (lf 62771943) (lf 62771943))) (node (node (lf 54337163) (lf 211273) (lf 54337163) (lf 54337163)) (node (lf 10770410849977362) (lf 7895337473710096) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 107089) (lf 8739493974675520) (lf 107089) (lf 107089)) (node (lf 8882779749193900) (lf 17614231330852) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 40185479) (lf 221561) (lf 40185479) (lf 40185479)) (node (lf 50688665) (lf 25809682456) (lf 50688665) (lf 50688665)) (node (lf 102039) (lf 29973563404) (lf 102039) (lf 102039)) (node (lf 6777925770117427256) (lf 16241715607602) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 20003) (lf 15419379335208) (lf 20003) (lf 20003)) (node (lf 66944671) (lf 7472302250819614) (lf 66944671) (lf 66944671)) (node (lf 48719) (lf 11700580406280) (lf 48719) (lf 48719)) (lf 6885977045520137278)))) (node (node (node (node (lf 75397) (lf 17345856065) (lf 75397) (lf 75397)) (node (lf 10347921624810502) (lf 51211318) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 50691256) (lf 8951420279105566) (lf 50691256) (lf 50691256)) (node (lf 58983) (lf 17610473240584) (lf 58983) (lf 58983))) (node (node (lf 27022135941) (lf 199973) (lf 27022135941) (lf 27022135941)) (node (lf 8199099917) (lf 8876926486720528) (lf 8199099917) (lf 8199099917)) (node (lf 61709003) (lf 6768205708162102) (lf 61709003) (lf 61709003)) (node (lf 31333388969) (lf 17618526308364) (lf 31333388969) (lf 31333388969))) (node (node (lf 21242381) (lf 218455) (lf 21242381) (lf 21242381)) (node (lf 64309909) (lf 7469964983286808) (lf 64309909) (lf 64309909)) (node (lf 30253879953) (lf 7895894745720904) (lf 30253879953) (lf 30253879953)) (node (lf 125557) (lf 13491315439654) (lf 125557) (lf 125557))) (node (node (lf 29173822089) (lf 13213484482576) (lf 29173822089) (lf 29173822089)) (node (lf 25684694683) (lf 8740313239693336) (lf 25684694683) (lf 25684694683)) (node (lf 59093657) (lf 31730751536) (lf 59093657) (lf 59093657)) (node (lf 9024343486083256) (lf 15969252575292) (lf 9024343486083256) (lf 9024343486083256)))) (node (node (node (lf 18092549) (lf 199555) (lf 18092549) (lf 18092549)) (node (lf 7663276583) (lf 17068653080640) (lf 7663276583) (lf 7663276583)) (node (lf 8036632260609156) (lf 8738253802859560) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8530729332999330) (lf 17611278523404) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 44899979) (lf 211245) (lf 44899979) (lf 44899979)) (node (lf 61954730) (lf 7048713514014736) (lf 61954730) (lf 61954730)) (node (lf 5984586550283113484) (lf 27696602166) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62773995) (lf 8597650262749198) (lf 62773995) (lf 62773995))) (node (node (lf 40709779) (lf 199017) (lf 40709779) (lf 40709779)) (node (lf 6697699689188502) (lf 6556133374842904) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 15727897109) (lf 8954175232211020) (lf 15727897109) (lf 15727897109)) (node (lf 65399509) (lf 15965762910250) (lf 65399509) (lf 65399509))) (node (node (lf 49100427) (lf 13770107686936) (lf 49100427) (lf 49100427)) (node (lf 17062723131) (lf 22590017566) (lf 17062723131) (lf 17062723131)) (node (lf 128733) (lf 34393341500) (lf 128733) (lf 128733)) (node (lf 129661) (lf 17624163474492) (lf 129661) (lf 129661)))) (node (node (node (lf 10231303) (lf 200969) (lf 10231303) (lf 10231303)) (node (lf 22726658697) (lf 15421659725908) (lf 22726658697) (lf 22726658697)) (node (lf 14114132549) (lf 7895478133890088) (lf 14114132549) (lf 14114132549)) (node (lf 64346853) (lf 22829618188) (lf 64346853) (lf 64346853))) (node (node (lf 9505144613639174) (lf 199997) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 31993713806) (lf 7050087903559696) (lf 31993713806) (lf 31993713806)) (node (lf 14918915599) (lf 8950049647657018) (lf 14918915599) (lf 14918915599)) (node (lf 12815647311435820) (lf 8174203796737060) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 40184453) (lf 199029) (lf 40184453) (lf 40184453)) (node (lf 16255308313) (lf 6768201681630232) (lf 16255308313) (lf 16255308313)) (node (lf 36375) (lf 33881651296) (lf 36375) (lf 36375)) (node (lf 66973367) (lf 31703726128) (lf 66973367) (lf 66973367))) (node (node (lf 7824008685366414) (lf 13216058474526) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50691743) (lf 8949358694788126) (lf 50691743) (lf 50691743)) (node (lf 32815693) (lf 10188751906824) (lf 32815693) (lf 32815693)) (lf 9024618900871388))) (node (node (node (lf 9808654857) (lf 205077) (lf 9808654857) (lf 9808654857)) (node (lf 10492234943190562) (lf 66123843) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 31325522569) (lf 7473128763594796) (lf 31325522569) (lf 31325522569)) (node (lf 64872167) (lf 34393317388) (lf 64872167) (lf 64872167))) (node (node (lf 54345359) (lf 211277) (lf 54345359) (lf 54345359)) (node (lf 49114803) (lf 8739899849088016) (lf 49114803) (lf 49114803)) (node (lf 13040393801) (lf 8880506341988416) (lf 13040393801) (lf 13040393801)) (node (lf 25166254492750) (lf 14315683870756) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 41758343) (lf 212349) (lf 41758343) (lf 41758343)) (node (lf 65368729) (lf 7472851201331224) (lf 65368729) (lf 65368729)) (node (lf 25473621) (lf 28368203788) (lf 25473621) (lf 25473621)) (node (lf 34559356661) (lf 13493731358776) (lf 34559356661) (lf 34559356661))) (node (node (lf 85667) (lf 13770112929836) (lf 85667) (lf 85667)) (node (lf 17071677) (lf 8950045889560606) (lf 17071677) (lf 17071677)) (node (lf 114383) (lf 13074970468360) (lf 114383) (lf 114383)) (lf 34291441343)))) (node (node (node (node (lf 75399) (lf 34560930529) (lf 75399) (lf 75399)) (node (lf 44387975) (lf 15419384053818) (lf 44387975) (lf 44387975)) (node (lf 67207864) (lf 8952244912832542) (lf 67207864) (lf 67207864)) (node (lf 120549) (lf 8177086256685064) (lf 120549) (lf 120549))) (node (node (lf 27022144137) (lf 208165) (lf 27022144137) (lf 27022144137)) (node (lf 6588484109) (lf 7892176377756688) (lf 6588484109) (lf 6588484109)) (node (lf 8247326714725514) (lf 8949636793922614) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17073763371208) (lf 16799258171404) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 10884489737) (lf 218459) (lf 10884489737) (lf 10884489737)) (node (lf 93751) (lf 8877339877325848) (lf 93751) (lf 93751)) (node (lf 15421268398224) (lf 33875359816) (lf 15421268398224) (lf 15421268398224)) (node (lf 13097123769017444) (lf 16789862905894) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 14868143221896) (lf 15419373043728) (lf 14868143221896) (lf 14868143221896)) (node (lf 17205419664538) (lf 8881875362824216) (lf 17205419664538) (lf 17205419664538)) (node (lf 8741146621743256) (lf 25523158076) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 33356411) (lf 17618526308412) (lf 33356411) (lf 33356411)))) (node (node (node (lf 9710085) (lf 203659) (lf 9710085) (lf 9710085)) (node (lf 14107824679) (lf 15420057501768) (lf 14107824679) (lf 14107824679)) (node (lf 19172871) (lf 7050091124785192) (lf 19172871) (lf 19172871)) (node (lf 27576901) (lf 16237689055244) (lf 27576901) (lf 27576901))) (node (node (lf 10346570253) (lf 207153) (lf 10346570253) (lf 10346570253)) (node (lf 44912271) (lf 23123220496) (lf 44912271) (lf 44912271)) (node (lf 31864494789) (lf 8740317266225206) (lf 31864494789) (lf 31864494789)) (node (lf 65920747) (lf 17611278546958) (lf 65920747) (lf 65920747))) (node (node (lf 11415071251) (lf 209257) (lf 11415071251) (lf 11415071251)) (node (lf 8668436978551958) (lf 7893139524179992) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6128983214411523092) (lf 33876932686) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126583) (lf 23906509872) (lf 126583) (lf 126583))) (node (node (lf 112794) (lf 15415080173592) (lf 112794) (lf 112794)) (node (lf 8471211551) (lf 7048715393062942) (lf 8471211551) (lf 8471211551)) (node (lf 108235) (lf 18266200072) (lf 108235) (lf 108235)) (node (lf 16807942717) (lf 8177093504442430) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 39654023) (lf 198925) (lf 39654023) (lf 39654023)) (node (lf 31317118601) (lf 17345813477460) (lf 31317118601) (lf 31317118601)) (node (lf 5912387943877872708) (lf 8881052876580904) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64342693) (lf 14316489167884) (lf 64342693) (lf 64342693))) (node (node (lf 21378702983) (lf 197951) (lf 21378702983) (lf 21378702983)) (node (lf 8737020433) (lf 7894512839983120) (lf 8737020433) (lf 8737020433)) (node (lf 6020685853485730830) (lf 27697650746) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34019330765) (lf 8315216164049956) (lf 34019330765) (lf 34019330765))) (node (node (lf 109205) (lf 207221) (lf 109205) (lf 109205)) (node (lf 48590489) (lf 25004373016) (lf 48590489) (lf 48590489)) (node (lf 111303) (lf 34156379256) (lf 111303) (lf 111303)) (node (lf 17345867381) (lf 16244131530800) (lf 17345867381) (lf 17345867381))) (node (node (lf 17055249) (lf 14594742986782) (lf 17055249) (lf 17055249)) (node (lf 25684700831) (lf 7471889933956126) (lf 25684700831) (lf 25684700831)) (node (lf 115421) (lf 11288263542792) (lf 115421) (lf 115421)) (lf 17419646130396))) (node (node (node (lf 4758337233298133510) (lf 213273) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 61692587) (lf 17350645315704) (lf 61692587) (lf 61692587)) (node (lf 31329718921) (lf 8739903607184428) (lf 31329718921) (lf 31329718921)) (node (lf 8671741968485542) (lf 16242520911884) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4464141) (lf 213327) (lf 4464141) (lf 4464141)) (node (lf 63796915) (lf 8741136799678480) (lf 63796915) (lf 63796915)) (node (lf 10891858449) (lf 8740318608402496) (lf 10891858449) (lf 10891858449)) (node (lf 62772943) (lf 17614231336996) (lf 62772943) (lf 62772943))) (node (node (lf 78361) (lf 210303) (lf 78361) (lf 78361)) (node (lf 33468797593) (lf 8950594840072216) (lf 33468797593) (lf 33468797593)) (node (lf 25473609) (lf 34415116300) (lf 25473609) (lf 25473609)) (node (lf 33485083321) (lf 16379960391736) (lf 33485083321) (lf 33485083321))) (node (node (lf 13566757381) (lf 45123116) (lf 13566757381) (lf 13566757381)) (node (lf 17331158577) (lf 8880226900676638) (lf 17331158577) (lf 17331158577)) (node (lf 6345578553394901072) (lf 17610473234440) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 9024755801373886))))) (node (node (node (node (node (lf 9733) (lf 17347443265) (lf 9733) (lf 9733)) (node (lf 45437605) (lf 17480964701228) (lf 45437605) (lf 45437605)) (node (lf 17331157553) (lf 8950870523287582) (lf 17331157553) (lf 17331157553)) (node (lf 17622443342032) (lf 7331012052807688) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 22722974343) (lf 210207) (lf 22722974343) (lf 22722974343)) (node (lf 6588487205) (lf 6414020422152208) (lf 6588487205) (lf 6588487205)) (node (lf 8177645701663880) (lf 8952246791880748) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12674634408839208) (lf 31165806604) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10876100105) (lf 217429) (lf 10876100105) (lf 10876100105)) (node (lf 64320179) (lf 8953892301238288) (lf 64320179) (lf 64320179)) (node (lf 28105874065) (lf 8881880731533376) (lf 28105874065) (lf 28105874065)) (node (lf 124531) (lf 22295896102) (lf 124531) (lf 124531))) (node (node (lf 14955017) (lf 219519) (lf 14955017) (lf 14955017)) (node (lf 8202774059) (lf 8950869717981208) (lf 8202774059) (lf 8202774059)) (node (lf 31765017) (lf 29973575716) (lf 31765017) (lf 31765017)) (node (lf 33484550841) (lf 9020693001832504) (lf 33484550841) (lf 33484550841)))) (node (node (node (lf 99979) (lf 34560393921) (lf 99979) (lf 99979)) (node (lf 60640903) (lf 14594341644352) (lf 60640903) (lf 60640903)) (node (lf 100933) (lf 7470929203451944) (lf 100933) (lf 100933)) (node (lf 124647) (lf 8600947992350728) (lf 124647) (lf 124647))) (node (node (lf 7048439728771718) (lf 207143) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8199096845) (lf 6415119933788176) (lf 8199096845) (lf 8199096845)) (node (lf 10354461197) (lf 8879680366084150) (lf 10354461197) (lf 10354461197)) (node (lf 17073762832552) (lf 11426507803662) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 27955371144) (lf 215393) (lf 27955371144) (lf 27955371144)) (node (lf 5588619561984091158) (lf 7048439709847576) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108227) (lf 28507678796) (lf 108227) (lf 108227)) (node (lf 33484564181) (lf 14316489170986) (lf 33484564181) (lf 33484564181))) (node (node (lf 79507) (lf 13421544225816) (lf 79507) (lf 79507)) (node (lf 16794286637) (lf 8953893374980120) (lf 16794286637) (lf 16794286637)) (node (lf 42571) (lf 31730751548) (lf 42571) (lf 42571)) (node (lf 66451179) (lf 16248963387452) (lf 66451179) (lf 66451179)))) (node (node (node (lf 51712645) (lf 209815) (lf 51712645) (lf 51712645)) (node (lf 14107824677) (lf 53560908) (lf 14107824677) (lf 14107824677)) (node (lf 60657287) (lf 25813876776) (lf 60657287) (lf 60657287)) (node (lf 30722629) (lf 16239836547084) (lf 30722629) (lf 30722629))) (node (node (lf 9434640309031940) (lf 213303) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 50155151) (lf 24465402896) (lf 50155151) (lf 50155151)) (node (lf 16247379040970) (lf 33333768246) (lf 16247379040970) (lf 16247379040970)) (node (lf 8812479994762410) (lf 19879976980) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 18977856170500) (lf 207213) (lf 18977856170500) (lf 18977856170500)) (node (lf 16257413687) (lf 6767926803721240) (lf 16257413687) (lf 16257413687)) (node (lf 8600134121530516) (lf 8952252160589908) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65400563) (lf 16242520911920) (lf 65400563) (lf 65400563))) (node (node (lf 16530967) (lf 51195928) (lf 16530967) (lf 16530967)) (node (lf 25954186935) (lf 6556821374921758) (lf 25954186935) (lf 25954186935)) (node (lf 128667) (lf 16236078438408) (lf 128667) (lf 128667)) (node (lf 6849983639568037948) (lf 9023998516062316) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 52240007) (lf 208141) (lf 52240007) (lf 52240007)) (node (lf 12667110115464) (lf 17072546181216) (lf 12667110115464) (lf 12667110115464)) (node (lf 31327621831) (lf 7190141956287532) (lf 31327621831) (lf 31327621831)) (node (lf 29150791) (lf 15753228) (lf 29150791) (lf 29150791))) (node (node (lf 54338191) (lf 204101) (lf 54338191) (lf 54338191)) (node (lf 20899323729936) (lf 26881331216) (lf 20899323729936) (lf 20899323729936)) (node (lf 8389164252632206) (lf 33871689786) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17349179197612) (lf 15964957597732) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 5009904806540354566) (lf 215971) (lf 5009904806540354566) (lf 5009904806540354566)) (node (lf 24878338713) (lf 7261195211407384) (lf 24878338713) (lf 24878338713)) (node (lf 126687) (lf 14527762571272) (lf 126687) (lf 126687)) (node (lf 16267915833) (lf 16799258171440) (lf 16267915833) (lf 16267915833))) (node (node (lf 25461273) (lf 17339227109406) (lf 25461273) (lf 25461273)) (node (lf 50163359) (lf 7050089782607902) (lf 50163359) (lf 50163359)) (node (lf 113357) (lf 7329775102217224) (lf 113357) (lf 113357)) (lf 6886012574028577854)))) (node (node (node (node (lf 4650039322884967428) (lf 17346916961) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 60119717) (lf 15417633194038) (lf 60119717) (lf 60119717)) (node (lf 33849913) (lf 28495620126) (lf 33849913) (lf 33849913)) (node (lf 58981) (lf 16236078462984) (lf 58981) (lf 58981))) (node (node (lf 22720877189) (lf 218399) (lf 22720877189) (lf 22720877189)) (node (lf 8199099941) (lf 7891764060893200) (lf 8199099941) (lf 8199099941)) (node (lf 28088907) (lf 8883527314632748) (lf 28088907) (lf 28088907)) (node (lf 12674634408300584) (lf 34393323532) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 6581131785) (lf 213335) (lf 6581131785) (lf 6581131785)) (node (lf 48581269) (lf 6766277536267288) (lf 48581269) (lf 48581269)) (node (lf 30253882057) (lf 34141699136) (lf 30253882057) (lf 30253882057)) (node (lf 64874163) (lf 12254362756134) (lf 64874163) (lf 64874163))) (node (node (lf 24870465161) (lf 11839094937616) (lf 24870465161) (lf 24870465161)) (node (lf 8471205403) (lf 8951007156935704) (lf 8471205403) (lf 8471205403)) (node (lf 56994457) (lf 28368203824) (lf 56994457) (lf 56994457)) (node (lf 33481405113) (lf 16793084132412) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 3412485) (lf 17695062999232) (lf 3412485) (lf 3412485)) (node (lf 7661178405) (lf 50415168) (lf 7661178405) (lf 7661178405)) (node (lf 8036632798268098) (lf 7471616398224424) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124611) (lf 19074653196) (lf 124611) (lf 124611))) (node (node (lf 11278859) (lf 203051) (lf 11278859) (lf 11278859)) (node (lf 5408123594249619468) (lf 22586347536) (lf 5408123594249619468) (lf 5408123594249619468)) (node (lf 14651005453) (lf 27428165686) (lf 14651005453) (lf 14651005453)) (node (lf 29152811) (lf 16236883763214) (lf 29152811) (lf 29152811))) (node (node (lf 39660179) (lf 197987) (lf 39660179) (lf 39660179)) (node (lf 33201943223) (lf 22588444696) (lf 33201943223) (lf 33201943223)) (node (lf 15726848533) (lf 33876408396) (lf 15726848533) (lf 15726848533)) (node (lf 34022484693) (lf 12667216490538) (lf 34022484693) (lf 34022484693))) (node (node (lf 41760395) (lf 12803740038168) (lf 41760395) (lf 41760395)) (node (lf 97855) (lf 6766965536346142) (lf 97855) (lf 97855)) (node (lf 114397) (lf 32807643196) (lf 114397) (lf 114397)) (node (lf 66975419) (lf 16799258171452) (lf 66975419) (lf 66975419)))) (node (node (node (lf 69127) (lf 222127) (lf 69127) (lf 69127)) (node (lf 14105727497) (lf 15420862808142) (lf 14105727497) (lf 14105727497)) (node (lf 9816541705) (lf 8739490753450024) (lf 9816541705) (lf 9816541705)) (node (lf 64344805) (lf 22295890956) (lf 64344805) (lf 64344805))) (node (node (lf 9501844199707654) (lf 210235) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 25546017934) (lf 8738525459543056) (lf 25546017934) (lf 25546017934)) (node (lf 10892381711) (lf 7894518477127738) (lf 10892381711) (lf 10892381711)) (node (lf 16805829165) (lf 11429457447972) (lf 16805829165) (lf 16805829165))) (node (node (lf 40184453) (lf 205711) (lf 40184453) (lf 40184453)) (node (lf 8739115545) (lf 24467500056) (lf 8739115545) (lf 8739115545)) (node (lf 61017) (lf 8953901428043860) (lf 61017) (lf 61017)) (node (lf 66973427) (lf 26324531248) (lf 66973427) (lf 66973427))) (node (node (lf 15281266963606) (lf 11841668929566) (lf 15281266963606) (lf 15281266963606)) (node (lf 50691767) (lf 24469072926) (lf 50691767) (lf 50691767)) (node (lf 32817757) (lf 7328125834763272) (lf 32817757) (lf 32817757)) (lf 34023009005))) (node (node (node (lf 5509489161) (lf 206095) (lf 5509489161) (lf 5509489161)) (node (lf 15967659051144) (lf 65111672) (lf 15967659051144) (lf 15967659051144)) (node (lf 28104297097) (lf 25009615916) (lf 28104297097) (lf 28104297097)) (node (lf 64869095) (lf 31165800460) (lf 64869095) (lf 64869095))) (node (node (lf 41754247) (lf 213321) (lf 41754247) (lf 41754247)) (node (lf 10774259678340642) (lf 27418204176) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 10892384841) (lf 7895343916161088) (lf 10892384841) (lf 10892384841)) (node (lf 17349177612460) (lf 8175440747327524) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 48050839) (lf 199555) (lf 48050839) (lf 48050839)) (node (lf 65372857) (lf 8738938850148376) (lf 65372857) (lf 65372857)) (node (lf 126615) (lf 29975139340) (lf 126615) (lf 126615)) (node (lf 6777679273082794040) (lf 17616110385202) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 22051) (lf 51204136) (lf 22051) (lf 22051)) (node (lf 8950050334534814) (lf 7894514719031326) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 65119) (lf 7330049980126216) (lf 65119) (lf 65119)) (lf 34560929519)))) (node (node (node (node (lf 83589) (lf 34560932601) (lf 83589) (lf 83589)) (node (lf 10351222039006754) (lf 13426116558906) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 34410429624) (lf 30106239006) (lf 34410429624) (lf 34410429624)) (node (lf 58987) (lf 7331424369671176) (lf 58987) (lf 58987))) (node (node (lf 22722978441) (lf 202021) (lf 22722978441) (lf 22722978441)) (node (lf 14645746219) (lf 6062589015505936) (lf 14645746219) (lf 14645746219)) (node (lf 53843595) (lf 7894105623393334) (lf 53843595) (lf 53843595)) (node (lf 33481411273) (lf 16248963387404) (lf 33481411273) (lf 33481411273))) (node (node (lf 10884489741) (lf 210267) (lf 10884489741) (lf 10884489741)) (node (lf 32797451428) (lf 7892177451498520) (lf 32797451428) (lf 32797451428)) (node (lf 15421268400328) (lf 28506630216) (lf 15421268400328) (lf 15421268400328)) (node (lf 16271074901) (lf 14315952306214) (lf 16271074901) (lf 16271074901))) (node (node (lf 12664958429320) (lf 13426105548816) (lf 12664958429320) (lf 12664958429320)) (node (lf 33738815147) (lf 8951419473799192) (lf 33738815147) (lf 33738815147)) (node (lf 65385161) (lf 34415116336) (lf 65385161) (lf 65385161)) (node (lf 8777846451450040) (lf 16244131530812) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 5511685) (lf 199939) (lf 5511685) (lf 5511685)) (node (lf 6587436553) (lf 17343530989632) (lf 6587436553) (lf 6587436553)) (node (lf 8036632797480068) (lf 6768203829113896) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117349) (lf 11702186289164) (lf 117349) (lf 117349))) (node (node (lf 44906123) (lf 198961) (lf 44906123) (lf 44906123)) (node (lf 31720821924) (lf 7189451003418640) (lf 31720821924) (lf 31720821924)) (node (lf 5984586550283110412) (lf 8739904949361718) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65919723) (lf 14312731080718) (lf 65919723) (lf 65919723))) (node (node (lf 47003283) (lf 201065) (lf 47003283) (lf 47003283)) (node (lf 8668436978558118) (lf 7048714587756568) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 15725791765) (lf 28508203086) (lf 15725791765) (lf 15725791765)) (node (lf 66448101) (lf 16240641865770) (lf 66448101) (lf 66448101))) (node (node (lf 78996) (lf 14044985595928) (lf 78996) (lf 78996)) (node (lf 8740695583) (lf 8948396622106654) (lf 8740695583) (lf 8740695583)) (node (lf 113307) (lf 34418262076) (lf 113307) (lf 113307)) (node (lf 16809519677) (lf 17624968783932) (lf 16809519677) (lf 16809519677)))) (node (node (node (lf 10235399) (lf 201993) (lf 10235399) (lf 10235399)) (node (lf 31317118629) (lf 15421668114516) (lf 31317118629) (lf 31317118629)) (node (lf 10890807817) (lf 27692932136) (lf 10890807817) (lf 10890807817)) (node (lf 62245573) (lf 12667215434764) (lf 62245573) (lf 62245573))) (node (node (lf 21378702987) (lf 203069) (lf 21378702987) (lf 21378702987)) (node (lf 31993711758) (lf 7190825392963600) (lf 31993711758) (lf 31993711758)) (node (lf 14918913551) (lf 26892341306) (lf 14918913551) (lf 14918913551)) (node (lf 34019333837) (lf 9018628733160484) (lf 34019333837) (lf 34019333837))) (node (node (lf 55915157) (lf 200053) (lf 55915157) (lf 55915157)) (node (lf 10981929802813464) (lf 7190414149841944) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 60951) (lf 34150087776) (lf 60951) (lf 60951)) (node (lf 64868023) (lf 31972685872) (lf 64868023) (lf 64868023))) (node (node (lf 8139281) (lf 13426109218846) (lf 8139281) (lf 8139281)) (node (lf 66945727) (lf 6768202486936606) (lf 66945727) (lf 66945727)) (node (lf 59095765) (lf 7328538151626760) (lf 59095765) (lf 59095765)) (lf 17626208790764))) (node (node (node (lf 4757210232804084740) (lf 206101) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 10492233063875594) (lf 66160252) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 31329723081) (lf 27425544236) (lf 31329723081) (lf 31329723081)) (node (lf 62770855) (lf 17616110380044) (lf 62770855) (lf 62770855))) (node (node (lf 7258857692533894) (lf 216397) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 48064147) (lf 28491950096) (lf 48064147) (lf 48064147)) (node (lf 10892382737) (lf 27699223616) (lf 10892382737) (lf 10892382737)) (node (lf 25168269071438) (lf 15964957603876) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 48053911) (lf 213919) (lf 48053911) (lf 48053911)) (node (lf 25952604825) (lf 7895063669542936) (lf 25952604825) (lf 25952604825)) (node (lf 23374409) (lf 55343116) (lf 23374409) (lf 23374409)) (node (lf 33485089513) (lf 14318368225336) (lf 33485089513) (lf 33485089513))) (node (node (lf 87715) (lf 14044990838828) (lf 87715) (lf 87715)) (node (lf 8740696625) (lf 7895064474849310) (lf 8740696625) (lf 8740696625)) (node (lf 130783) (lf 14311925768200) (lf 130783) (lf 130783)) (lf 9024756340350174)))) (node (node (node (node (lf 83591) (lf 34560930497) (lf 83591) (lf 83591)) (node (lf 60641959) (lf 51213370) (lf 60641959) (lf 60641959)) (node (lf 35395) (lf 33327476766) (lf 35395) (lf 35395)) (node (lf 124645) (lf 8317823746088968) (lf 124645) (lf 124645))) (node (node (lf 5921439234722948) (lf 197927) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14642600485) (lf 21244165136) (lf 14642600485) (lf 14642600485)) (node (lf 105037) (lf 7472305472045110) (lf 105037) (lf 105037)) (node (lf 17073763371176) (lf 17623895037964) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 21258769) (lf 221531) (lf 21258769) (lf 21258769)) (node (lf 8470687283) (lf 8947708622027800) (lf 8470687283) (lf 8470687283)) (node (lf 15421267873936) (lf 34143796296) (lf 15421267873936) (lf 15421267873936)) (node (lf 13096848487663700) (lf 17614499772454) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 14868143220872) (lf 37783056) (lf 14868143220872) (lf 14868143220872)) (node (lf 17205419660442) (lf 8952244107526168) (lf 17205419660442) (lf 17205419660442)) (node (lf 48733) (lf 28371355708) (lf 48733) (lf 48733)) (node (lf 32831035) (lf 15970863194172) (lf 32831035) (lf 32831035)))) (node (node (node (lf 18098693) (lf 204035) (lf 18098693) (lf 18098693)) (node (lf 14103629321) (lf 52528712) (lf 14103629321) (lf 14103629321)) (node (lf 54366919) (lf 7190828614189096) (lf 54366919) (lf 54366919)) (node (lf 27576869) (lf 11704333781004) (lf 27576869) (lf 27576869))) (node (node (lf 9432437527680004) (lf 208177) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 62740135) (lf 8737563386861584) (lf 62740135) (lf 62740135)) (node (lf 31867642573) (lf 30112530486) (lf 31867642573) (lf 31867642573)) (node (lf 62772939) (lf 8600948797657102) (lf 62772939) (lf 62772939))) (node (node (lf 11415071237) (lf 199021) (lf 11415071237) (lf 11415071237)) (node (lf 8668436843023510) (lf 23125317656) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6128982939130169364) (lf 34145369166) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33354359) (lf 17616110380080) (lf 33354359) (lf 33354359))) (node (node (lf 57750676) (lf 15419375140888) (lf 57750676) (lf 57750676)) (node (lf 17062196791) (lf 7189452882466846) (lf 17062196791) (lf 17062196791)) (node (lf 128723) (lf 12662652016648) (lf 128723) (lf 128723)) (node (lf 16807934525) (lf 8600956045414468) (lf 16807934525) (lf 16807934525)))) (node (node (node (lf 43848327) (lf 199949) (lf 43848327) (lf 43848327)) (node (lf 24874666633) (lf 58769443) (lf 24874666633) (lf 24874666633)) (node (lf 5911824443228325896) (lf 30108860456) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 60132005) (lf 15965762901004) (lf 60132005) (lf 60132005))) (node (node (lf 38084231) (lf 209815) (lf 38084231) (lf 38084231)) (node (lf 8737018385) (lf 25807585296) (lf 8737018385) (lf 8737018385)) (node (lf 28105873039) (lf 7895892866672698) (lf 28105873039) (lf 28105873039)) (node (lf 34019330733) (lf 9018903611069476) (lf 34019330733) (lf 34019330733))) (node (node (lf 77335) (lf 203659) (lf 77335) (lf 77335)) (node (lf 65368759) (lf 8738526533284888) (lf 65368759) (lf 65368759)) (node (lf 126681) (lf 34157427836) (lf 126681) (lf 126681)) (node (lf 17345866345) (lf 16248963387440) (lf 17345866345) (lf 17345866345))) (node (node (lf 25443857) (lf 15419376713758) (lf 25443857) (lf 25443857)) (node (lf 34275686071) (lf 7894102402167838) (lf 34275686071) (lf 34275686071)) (node (lf 58043085) (lf 7329637663262728) (lf 58043085) (lf 58043085)) (lf 17626207213788))) (node (node (node (lf 4758337233298133508) (lf 214297) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 25144153739) (lf 17488084270200) (lf 25144153739) (lf 25144153739)) (node (lf 8177645701663940) (lf 28499290156) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 119401) (lf 16792278822924) (lf 119401) (lf 119401))) (node (node (lf 6581132813) (lf 216399) (lf 6581132813) (lf 6581132813)) (node (lf 63792787) (lf 8881874289082384) (lf 63792787) (lf 63792787)) (node (lf 13040392721) (lf 8881056097806400) (lf 13040392721) (lf 13040392721)) (node (lf 66969319) (lf 9020690317477924) (lf 66969319) (lf 66969319))) (node (node (lf 7656975893) (lf 211867) (lf 7656975893) (lf 7656975893)) (node (lf 8738943295639704) (lf 7473126079240216) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 31769177) (lf 28358768660) (lf 31769177) (lf 31769177)) (node (lf 34559355625) (lf 16792278825016) (lf 34559355625) (lf 34559355625))) (node (node (lf 10276865685341188) (lf 51206188) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8740172337) (lf 8950595645378590) (lf 8740172337) (lf 8740172337)) (node (lf 34553049809) (lf 12250336224264) (lf 34553049809) (lf 34553049809)) (lf 8989227831901374))))) (node (node (node (node (node (lf 5639) (lf 17347441249) (lf 5639) (lf 5639)) (node (lf 44386949) (lf 13425310200886) (lf 44386949) (lf 44386949)) (node (lf 33849917) (lf 7895476791712798) (lf 33849917) (lf 33849917)) (node (lf 17622443339984) (lf 13487288907784) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 27017941639) (lf 213279) (lf 27017941639) (lf 27017941639)) (node (lf 8200149547) (lf 6554757911556112) (lf 8200149547) (lf 8200149547)) (node (lf 8177645701662856) (lf 33331146796) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12673603213496360) (lf 31703726092) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 12853775) (lf 218453) (lf 12853775) (lf 12853775)) (node (lf 47008405) (lf 5921852599843864) (lf 47008405) (lf 47008405)) (node (lf 30253883081) (lf 8952249476235328) (lf 30253883081) (lf 30253883081)) (node (lf 30729779) (lf 13078997000230) (lf 30729779) (lf 30729779))) (node (node (lf 5047131659050690568) (lf 13420736819216) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8202769947) (lf 7895475986406424) (lf 8202769947) (lf 8202769947)) (node (lf 59093717) (lf 17620549042212) (lf 59093717) (lf 59093717)) (node (lf 34559349465) (lf 9023441780922424) (lf 34559349465) (lf 34559349465)))) (node (node (node (lf 99987) (lf 34559345345) (lf 99987) (lf 99987)) (node (lf 8104935117636742) (lf 14594751899712) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 11428729413) (lf 23129511976) (lf 11428729413) (lf 11428729413)) (node (lf 118467) (lf 9023160460562440) (lf 118467) (lf 118467))) (node (node (lf 7048439728771716) (lf 208167) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14645746213) (lf 6766963657297936) (lf 14645746213) (lf 14645746213)) (node (lf 14649955853) (lf 8950049110786102) (lf 14649955853) (lf 14649955853)) (node (lf 120427) (lf 9018625780370446) (lf 120427) (lf 120427))) (node (node (lf 54600334) (lf 217441) (lf 54600334) (lf 54600334)) (node (lf 5588619561984085014) (lf 7189177199251480) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 124627) (lf 30118297676) (lf 124627) (lf 124627)) (node (lf 65399539) (lf 15965762904106) (lf 65399539) (lf 65399539))) (node (node (lf 79499) (lf 13422886408216) (lf 79499) (lf 79499)) (node (lf 21723960603692) (lf 8954168252889112) (lf 21723960603692) (lf 21723960603692)) (node (lf 63059) (lf 31703744060) (lf 63059) (lf 63059)) (node (lf 66451131) (lf 16798721298492) (lf 66451131) (lf 66451131)))) (node (node (node (lf 43330181) (lf 213919) (lf 43330181) (lf 43330181)) (node (lf 14103628297) (lf 53577292) (lf 14103628297) (lf 14103628297)) (node (lf 8106588688450694) (lf 8738940997632040) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 30722597) (lf 16789594458124) (lf 30722597) (lf 30722597))) (node (node (lf 9434640309819908) (lf 214327) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 62750375) (lf 6768200607888400) (lf 62750375) (lf 62750375)) (node (lf 16247378252996) (lf 33870641206) (lf 16247378252996) (lf 16247378252996)) (node (lf 121453) (lf 16237689069588) (lf 121453) (lf 121453))) (node (node (lf 40184467) (lf 209261) (lf 40184467) (lf 40184467)) (node (lf 7664849433) (lf 7190139271932952) (lf 7664849433) (lf 7664849433)) (node (lf 8599858840176788) (lf 33341632596) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66974455) (lf 16792278822960) (lf 66974455) (lf 66974455))) (node (node (lf 16530959) (lf 17068642594840) (lf 16530959) (lf 16530959)) (node (lf 50691771) (lf 6767927609027614) (lf 50691771) (lf 50691771)) (node (lf 8811378329097370) (lf 17610473216008) (lf 8811378329097370) (lf 8811378329097370)) (lf 6849983638762731580))) (node (node (node (lf 43855495) (lf 197903) (lf 43855495) (lf 43855495)) (node (lf 15967659052196) (lf 17347424090208) (lf 15967659052196) (lf 15967659052196)) (node (lf 28104298121) (lf 24472742956) (lf 28104298121) (lf 28104298121)) (node (lf 29150759) (lf 25517645836) (lf 29150759) (lf 29150759))) (node (node (lf 41754251) (lf 206149) (lf 41754251) (lf 41754251)) (node (lf 20899323727888) (lf 8739487532224528) (lf 20899323727888) (lf 20899323727888)) (node (lf 8389164252630158) (lf 34140126266) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16317982808236) (lf 16239836553252) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 40185491) (lf 217465) (lf 40185491) (lf 40185491)) (node (lf 33468804761) (lf 7472301445513240) (lf 33468804761) (lf 33468804761)) (node (lf 114327) (lf 14311929716744) (lf 114327) (lf 114327)) (node (lf 6777925770117435480) (lf 17623895038000) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 25461265) (lf 17343522076702) (lf 25461265) (lf 25461265)) (node (lf 66944695) (lf 7190827272011806) (lf 66944695) (lf 66944695)) (node (lf 129757) (lf 8174200038640648) (lf 129757) (lf 129757)) (lf 6886012574026480702)))) (node (node (node (node (lf 69253) (lf 17346916929) (lf 69253) (lf 69253)) (node (lf 8033879178167428) (lf 15419383005238) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 33849905) (lf 8740314044999710) (lf 33849905) (lf 33849905)) (node (lf 51747) (lf 16373517940744) (lf 51747) (lf 51747))) (node (node (lf 27015844485) (lf 220447) (lf 27015844485) (lf 27015844485)) (node (lf 6051088909) (lf 20438855696) (lf 6051088909) (lf 6051088909)) (node (lf 20223499) (lf 8953896059334700) (lf 20223499) (lf 20223499)) (node (lf 33481412297) (lf 14319978842124) (lf 33481412297) (lf 33481412297))) (node (node (lf 10876099081) (lf 214359) (lf 10876099081) (lf 10876099081)) (node (lf 64320165) (lf 7047752515075096) (lf 64320165) (lf 64320165)) (node (lf 28105347729) (lf 27432884296) (lf 28105347729) (lf 28105347729)) (node (lf 65922739) (lf 12666679619622) (lf 65922739) (lf 65922739))) (node (node (lf 24870464137) (lf 13425300239376) (lf 24870464137) (lf 24870464137)) (node (lf 5660817894048289818) (lf 7895888303269912) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59093705) (lf 55343152) (lf 59093705) (lf 59093705)) (node (lf 9024343486091480) (lf 17617720998972) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 5509637) (lf 17695061950656) (lf 5509637) (lf 5509637)) (node (lf 5513169417) (lf 50366016) (lf 5513169417) (lf 5513169417)) (node (lf 7473132551373956) (lf 7893828866436136) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124579) (lf 14312731057164) (lf 124579) (lf 124579))) (node (node (lf 11279883) (lf 207147) (lf 11279883) (lf 11279883)) (node (lf 31855040165) (lf 6415394811697168) (lf 31855040165) (lf 31855040165)) (node (lf 14649952781) (lf 8739767510407222) (lf 14649952781) (lf 14649952781)) (node (lf 32298539) (lf 16786641674254) (lf 32298539) (lf 32298539))) (node (node (lf 40708755) (lf 202083) (lf 40708755) (lf 40708755)) (node (lf 24878337687) (lf 8737289582694424) (lf 24878337687) (lf 24878337687)) (node (lf 15727897157) (lf 34144844876) (lf 15727897157) (lf 15727897157)) (node (lf 66450165) (lf 13491852310570) (lf 66450165) (lf 66450165))) (node (node (lf 49102491) (lf 13425302336536) (lf 49102491) (lf 49102491)) (node (lf 8740697655) (lf 7048440515153950) (lf 8740697655) (lf 8740697655)) (node (lf 113363) (lf 34393335356) (lf 113363) (lf 113363)) (node (lf 65918651) (lf 17623895038012) (lf 65918651) (lf 65918651)))) (node (node (node (lf 3936775) (lf 211867) (lf 3936775) (lf 3936775)) (node (lf 14107824649) (lf 54101582) (lf 14107824649) (lf 14107824649)) (node (lf 14114132551) (lf 7895340694935592) (lf 14114132551) (lf 14114132551)) (node (lf 61196997) (lf 16240104983564) (lf 61196997) (lf 61196997))) (node (node (lf 9505142734590982) (lf 212283) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 31993713830) (lf 8879262948946960) (lf 31993713830) (lf 31993713830)) (node (lf 14919441935) (lf 25818595386) (lf 14919441935) (lf 14919441935)) (node (lf 12815647313020972) (lf 6485353923890212) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 78485) (lf 209263) (lf 78485) (lf 78485)) (node (lf 16257413673) (lf 8738251655375896) (lf 16257413673) (lf 16257413673)) (node (lf 42567) (lf 8954176305952852) (lf 42567) (lf 42567)) (node (lf 64874167) (lf 27938289712) (lf 64874167) (lf 64874167))) (node (node (lf 15281266963598) (lf 13423424854046) (lf 15281266963598) (lf 15281266963598)) (node (lf 25954184863) (lf 8738252460682270) (lf 25954184863) (lf 25954184863)) (node (lf 24422989) (lf 8594763239398408) (lf 24422989) (lf 24422989)) (lf 34560404205))) (node (node (node (lf 9804456457) (lf 198933) (lf 9804456457) (lf 9804456457)) (node (lf 87595) (lf 66123811) (lf 87595) (lf 87595)) (node (lf 31329718981) (lf 25814925356) (lf 31329718981) (lf 31329718981)) (node (lf 61198023) (lf 31703719948) (lf 61198023) (lf 61198023))) (node (node (lf 27824823943) (lf 214345) (lf 27824823943) (lf 27824823943)) (node (lf 10774259140674578) (lf 8880499899537424) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 13040393805) (lf 27430787136) (lf 13040393805) (lf 13040393805)) (node (lf 122479) (lf 9019865683750948) (lf 122479) (lf 122479))) (node (node (lf 41758355) (lf 201607) (lf 41758355) (lf 41758355)) (node (lf 48583321) (lf 8879676339552280) (lf 48583321) (lf 48583321)) (node (lf 8670640303869078) (lf 55336972) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6777925770114281528) (lf 8177091893829682) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 26147) (lf 12530072972332) (lf 26147) (lf 26147)) (node (lf 98881) (lf 25811255326) (lf 98881) (lf 98881)) (node (lf 48671) (lf 12662652035080) (lf 48671) (lf 48671)) (lf 34560929471)))) (node (node (node (node (lf 99973) (lf 34560932577) (lf 99973) (lf 99973)) (node (lf 10351220159693830) (lf 13770116599866) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 34410429624) (lf 8741138678726686) (lf 34410429624) (lf 34410429624)) (node (lf 6381115388755739682) (lf 7331836686534664) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27017945737) (lf 204069) (lf 27017945737) (lf 27017945737)) (node (lf 14641550861) (lf 6555170228419600) (lf 14641550861) (lf 14641550861)) (node (lf 61710027) (lf 25012237366) (lf 61710027) (lf 61710027)) (node (lf 33481411241) (lf 16798721298444) (lf 33481411241) (lf 33481411241))) (node (node (lf 12853769) (lf 212315) (lf 12853769) (lf 12853769)) (node (lf 32797451412) (lf 21246262296) (lf 32797451412) (lf 32797451412)) (node (lf 14390073069712) (lf 30117249096) (lf 14390073069712) (lf 14390073069712)) (node (lf 16808995413) (lf 15965226039334) (lf 16808995413) (lf 16808995413))) (node (node (lf 14868143221908) (lf 13770105589776) (lf 14868143221908) (lf 14868143221908)) (node (lf 13081846043802) (lf 30104666136) (lf 13081846043802) (lf 13081846043802)) (node (lf 56988313) (lf 24717850680) (lf 56988313) (lf 56988313)) (node (lf 9024343482937528) (lf 16381571008572) (lf 9024343482937528) (lf 9024343482937528)))) (node (node (node (lf 9705989) (lf 201607) (lf 9705989) (lf 9705989)) (node (lf 14105727527) (lf 17480969944128) (lf 14105727527) (lf 14105727527)) (node (lf 20746823) (lf 25008567336) (lf 20746823) (lf 20746823)) (node (lf 28627557) (lf 19876816908) (lf 28627557) (lf 28627557))) (node (node (lf 53302923) (lf 201009) (lf 53302923) (lf 53302923)) (node (lf 61954724) (lf 7259819748120592) (lf 61954724) (lf 61954724)) (node (lf 31864494795) (lf 7895892329801782) (lf 31864494795) (lf 31864494795)) (node (lf 62248651) (lf 15962004813838) (lf 62248651) (lf 62248651))) (node (node (lf 7400970914441363) (lf 202089) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8668436978558102) (lf 7189452077160472) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6128983214411523140) (lf 30118821966) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66448085) (lf 16378081343530) (lf 66448085) (lf 66448085))) (node (node (lf 57750676) (lf 14590446446616) (lf 57750676) (lf 57750676)) (node (lf 17062723127) (lf 6415396690745374) (lf 17062723127) (lf 17062723127)) (node (lf 128735) (lf 9776422983688) (lf 128735) (lf 128735)) (node (lf 17346914925) (lf 8176268870715454) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 18632199) (lf 206089) (lf 18632199) (lf 18632199)) (node (lf 24874667657) (lf 55658068) (lf 24874667657) (lf 24874667657)) (node (lf 14112033289) (lf 7895890450753576) (lf 14112033289) (lf 14112033289)) (node (lf 62245541) (lf 22832763916) (lf 62245541) (lf 62245541))) (node (node (lf 38084235) (lf 205117) (lf 38084235) (lf 38084235)) (node (lf 8737020457) (lf 7261194137665552) (lf 8737020457) (lf 8737020457)) (node (lf 6020685853485732934) (lf 27429214266) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34019333805) (lf 11704335356964) (lf 34019333805) (lf 34019333805))) (node (node (lf 76421) (lf 202101) (lf 76421) (lf 76421)) (node (lf 50688695) (lf 7471889128649752) (lf 50688695) (lf 50688695)) (node (lf 6165082517612825622) (lf 8953903038656608) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 8953906156129462) (lf 32779565104) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 17055257) (lf 13770109259806) (lf 17055257) (lf 17055257)) (node (lf 34276212383) (lf 7049677465744414) (lf 34276212383) (lf 34276212383)) (node (lf 59095757) (lf 5851894024521736) (lf 59095757) (lf 59095757)) (lf 17626208790748))) (node (node (node (lf 4758337232222555140) (lf 205079) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 49109675) (lf 66668158) (lf 49109675) (lf 49109675)) (node (lf 29180138121) (lf 8739766168229932) (lf 29180138121) (lf 29180138121)) (node (lf 64868007) (lf 24711819276) (lf 64868007) (lf 64868007))) (node (node (lf 74257) (lf 218445) (lf 74257) (lf 74257)) (node (lf 63794867) (lf 8881049655355408) (lf 63794867) (lf 63794867)) (node (lf 13040393745) (lf 7895893671979072) (lf 13040393745) (lf 13040393745)) (node (lf 25168269069390) (lf 16239836559396) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 48049799) (lf 215421) (lf 48049799) (lf 48049799)) (node (lf 33470902953) (lf 26883428376) (lf 33470902953) (lf 33470902953)) (node (lf 31765077) (lf 58488844) (lf 31765077) (lf 31765077)) (node (lf 33485089465) (lf 15967641958456) (lf 33485089465) (lf 33485089465))) (node (node (lf 91811) (lf 15419380383788) (lf 91811) (lf 91811)) (node (lf 17071673) (lf 26885001246) (lf 17071673) (lf 17071673)) (node (lf 114335) (lf 15961199501320) (lf 114335) (lf 114335)) (lf 9024756340341950)))) (node (node (node (node (lf 99975) (lf 34560918209) (lf 99975) (lf 99975)) (node (lf 24606232199) (lf 17343529416762) (lf 24606232199) (lf 24606232199)) (node (lf 101059) (lf 33864349726) (lf 101059) (lf 101059)) (node (lf 117443) (lf 8388192490790920) (lf 117443) (lf 117443))) (node (node (lf 7047339141565572) (lf 200999) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8200149517) (lf 8736601314180112) (lf 8200149517) (lf 8200149517)) (node (lf 10891859525) (lf 7894517940256822) (lf 10891859525) (lf 10891859525)) (node (lf 16042568028328) (lf 17624968783884) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 28089589385) (lf 207763) (lf 28089589385) (lf 28089589385)) (node (lf 7664854567) (lf 6415121007530008) (lf 7664854567) (lf 7664854567)) (node (lf 43603) (lf 8953899817431112) (lf 43603) (lf 43603)) (node (lf 13097123365570644) (lf 12667215437866) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 79387) (lf 51191824) (lf 79387) (lf 79387)) (node (lf 8740173357) (lf 33325903896) (lf 8740173357) (lf 8740173357)) (node (lf 47691) (lf 29981968444) (lf 47691) (lf 47691)) (node (lf 33355323) (lf 16245742149692) (lf 33355323) (lf 33355323)))) (node (node (node (lf 18106885) (lf 205711) (lf 18106885) (lf 18106885)) (node (lf 7663276581) (lf 17344202864712) (lf 7663276581) (lf 7663276581)) (node (lf 60658375) (lf 7261197358891048) (lf 60658375) (lf 60658375)) (node (lf 30726757) (lf 22024308748) (lf 30726757) (lf 30726757))) (node (node (lf 9434636550935556) (lf 197939) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 50157199) (lf 8948669620967440) (lf 50157199) (lf 50157199)) (node (lf 8318658068976836) (lf 8741141899952182) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62772907) (lf 9023985899595790) (lf 62772907) (lf 62772907))) (node (node (lf 18969802318852) (lf 200045) (lf 18969802318852) (lf 18969802318852)) (node (lf 94777) (lf 8737564460603416) (lf 94777) (lf 94777)) (node (lf 32939281045) (lf 30120394836) (lf 32939281045) (lf 32939281045)) (node (lf 31780407) (lf 24711819312) (lf 31780407) (lf 31780407))) (node (node (lf 112788) (lf 39863832) (lf 112788) (lf 112788)) (node (lf 17062196767) (lf 23126890526) (lf 17062196767) (lf 17062196767)) (node (lf 108187) (lf 18269345800) (lf 108187) (lf 108187)) (node (lf 6849983639570143324) (lf 9023168513626180) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 52236935) (lf 203021) (lf 52236935) (lf 52236935)) (node (lf 31321313957) (lf 58803808) (lf 31321313957) (lf 31321313957)) (node (lf 5912387943877872648) (lf 33330098216) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 118375) (lf 16240641856524) (lf 118375) (lf 118375))) (node (node (lf 27821153927) (lf 222127) (lf 27821153927) (lf 27821153927)) (node (lf 10700453749739536) (lf 8738937776406544) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 32132931215) (lf 28502960186) (lf 32132931215) (lf 32132931215)) (node (lf 31869737645) (lf 12666410131492) (lf 31869737645) (lf 31869737645))) (node (node (lf 8139287) (lf 211321) (lf 8139287) (lf 8139287)) (node (lf 25952612009) (lf 8949632767390744) (lf 25952612009) (lf 25952612009)) (node (lf 111255) (lf 28355622920) (lf 111255) (lf 111255)) (node (lf 17345866297) (lf 16798721298480) (lf 17345866297) (lf 17345866297))) (node (node (lf 25461279) (lf 42810398) (lf 25461279) (lf 25461279)) (node (lf 50165407) (lf 25005945886) (lf 50165407) (lf 50165407)) (node (lf 66435797) (lf 8174062599686152) (lf 66435797) (lf 66435797)) (lf 130687))) (node (node (node (lf 20573393543) (lf 217369) (lf 20573393543) (lf 20573393543)) (node (lf 61699755) (lf 17488621141116) (lf 61699755) (lf 61699755)) (node (lf 7614145052117128) (lf 30109909036) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267923017) (lf 17616915689484) (lf 16267923017) (lf 16267923017))) (node (node (lf 10876100109) (lf 211285) (lf 10876100109) (lf 10876100109)) (node (lf 8527424342803602) (lf 33323806736) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040390673) (lf 8951424842508352) (lf 13040390673) (lf 13040390673)) (node (lf 62770895) (lf 9023164218658852) (lf 62770895) (lf 62770895))) (node (node (lf 6564361) (lf 213375) (lf 6564361) (lf 6564361)) (node (lf 95803) (lf 7895338547451928) (lf 95803) (lf 95803)) (node (lf 25473561) (lf 29969381396) (lf 25473561) (lf 25473561)) (node (lf 34559355577) (lf 17616915691576) (lf 34559355577) (lf 34559355577))) (node (node (lf 10280714513697314) (lf 17065558470700) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 17070649) (lf 7895339352758302) (lf 17070649) (lf 17070649)) (node (lf 9022690991124688) (lf 7330599735944200) (lf 9022690991124688) (lf 9022690991124688)) (lf 131713))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3829baa0a09c0a704954a7109c3a31f8f763909c36539991253794ea180841a6ff8e0e0958d9e70f8e3a45f906649e92a63698e3e24e8f7938ec5e21c28e39367cd523308d9d390d54a7109c1270e8f7631f82827028ca23c48d3a1808cbe3359bfe70f83de3838d525398d9f3678c2e49e92da4964e3b1c09bda1609c29382c2821869c09307c58e70a4a5b3ea8b663ee4283704954a71083e26b29ad26e1928632b82823058c1a3078c723229c3670ba0121579bda05684ea454915a419907642d91861989baa1839bfe639870a3dc85da711863618f909e6f246636e1815a6fa806a3f342836b29bea5529c42296808e6ea809670b8a6a4309c36704883a015802e3908f727118f664a18cae1fe83e26b491ae1199bca4278ce234f8d3a2248eb221591c6472828241d907e6ff91aa4ac86621d38e3a70a8e0a1c18c6635c9bd946bc08e02584166128dd22ee8a91430c08e02584963b084164704a5b70492866fa87fa614855e6f683da296860e6ff870a81e915241991a21d3509f338844e34e80ce034908f3c38ef22b74a5b6e19286614855e6f6815a0f69c126fa87fa6ea806a81787061c38a5a13a915241990b63f3c22205e4f7b2958a6a21a9c2d3dac0ca2b74a5b70a9b866ea806a704815a5529c423908f727118f7a3da8f664a18cae6fa87fa19f9ace6b18d4e3568d6270f8b563f8922a48b8dc6427908e24e92424bf818a3f390be41d90e28149c466b38a5a38b8bf66869aaa4139ab5390d28632b9b866fa9c121fe954a71098e63909852157860e6f69baa0f6815a01a875646891aa46b906641d907e45492ae43084ea0628c2a24e8e3e2958a6a70ba03b20f8869390dbea70487fa5529c4201580960239c2e6ea883a29a875646a907647192ae215a03a39058e719f954a6ff98e6614808e18b58e70f792866fa9c121fe855e8169bd94a1e0a2025883e6fa9c121fe954a7109c3a3dd98e61068c7e4a1893a21aa0562958b1282a860e6ff8e0e8118e3d82adaca80752876fa9c121fe954a7109c3a3dd8c7e1d5928646b60a75529c427049c3a3dd8c7e36960a3704954a7109c3a3dd8c7e6e19c2e257a0a24a1d07e4a18da5828dc3a5529c426fa9c121fe8f7682858e7704954a710a0126149c2e0239baa29a98e5816c70a81ea05a1d460a346b8755811d2ae41d91aa1d55fff36785c2826927d614dbea0f8841e3289c36125984d470d84a81198510a0c25638383de47091ca419907e45f90e64ac85de38e86960a0554b7049b865529bea189861e1849baa7029bfe01a87fa0f782561d391a246991aa419906e41d917e45b90e281885c21a3827d552dffe6e19bea18786127029bfe1fe870270a857e15c9b9a0929bca07e846618f954a1e6954d827d0ba826d2de45b5ff76e19c2e6fa83e21bf87021409c2a35c857e70e89867fd5fff6fa9bda0f6861e1849c0a6ff9c126e187fa1c2a05d4a3dffe13a508b422928d825d2da44e5ff72579ff5824c222060608f41d9141822cd561396087371a08335a8d6e2e3607b81e9be981fd13a4b6916981edb8681dc15a14484e181cd13e81bd2de455606b1c29c11819c706704606309585d5817c15a149874e138a05b80f91a1815c83e0258cba21860537e68289813cfe2417604b20f809632e8865811cb162a3604344e90664998d0943ac3d610a508742190e9639db8670b9aca70e898625785566398bc22a4603f4b6915180eceb23b088923519c3580dd13e80cd2de460602f0f7801202685de18d844d264c01217749872648b62261602b7f58379809d28a431d23e43160232c4a01f2f08a897ffdffe454601b42fa0174ae91c57ffd0667ff60130f8809632e841d803c15a6e1600b4a0a0074ae9129800cd8605b85017ffd0b6062525f41d925e30b5ffb36891524b692797fddb866e6824a07e9569376cbaa2c38c01374cdd230d8dd97fcc3da029842d442d2fa4425fef7fc9fee57689da5785ff35729a1e2789a2158fc69e1a286a258f568b1a486a65a25fef27d89ea69051e33ae91e17fac0a2331842d4b3d8c262f8e2e62c51e33db9ab1425c4d61328ca234d50931b48835352cd4a5fb4aa74b392d24249096478910222f8aa60c35fe74a891e17f8cbe22c78a263005fdf06d9fc1352d7663409839351cd4a30c8d456efc46e1159bbd7f6cbe228189222715fc30d18395237cbe67f048c723788c62b74d7735d8e05243c35a01449032438ab62404d7b20f8a7e32c886935dcd7a35d8b8d7f5c34a0d380517f4cb2e0cd5fcf4918d1b4ba9201345cd1a3048d157f2c35a05c5fc72f9887a2488a022715fc321e89cd7efc87a2f88a0e2715fbb3d68ff17edcbe22868bae2ff5fb33d38fb51cccbce0df433b44692564c2432b0ce8abe0ca472f1cc8b8a1cb5faf3268d357eacdaa36d8c657e9cdae36e8c657e8c35e0e64b3b2c286963b54a9728f8a962ce8a757e7c3460e65f9b6ea83027025f972e58bd227e8afe2fd5f930f687061395f8f0f48401) (ReplayFast.packedGroup 6 0x2a8f663dc9c46299906f70f8fcf3338d5a4304a672088fe241585963c49b9a70d8cc67fc40ab0a09bba0f480760fe912e4a692b23239ace6b1a00e13a8c2230a8d6210a842e38d8e3e02a8e7e299864a2d5918a4ba922d3eec2826ee83d26fa9c1214c80760fe912a4ae90be44992de45b9b863ee9c2a1f885c13eec2826ee9bea704853201d8fce3ddc15607e81793ccc5366e14753454913a13984e2308800e10b47231bf82826ee83d28229bda1c89c2a70487e23dd8751390c2826ee850614285026f64e1f44a8d9f4ae91aa1d34d4f0f4850a13847fb0f48c7a101470b034844d17ec09235e42830a0840a704828217e84a270284161149bea1fe85c23679bda6fa828217e84a270287fa3879c2a1c1870a3559c3a32b8d4e105916e41b91a63908751387c5fa3679bda1c28d5a1639c3d1c2c28217e84aa70d870a3309c3e7048e1e3ee9c293c8cf222ae8f311c2dc120a085fa12a9c361289c0a10584526fa87fa1c286127108c723b085c2342906745c8fe74ae926d3eec58e17e4e1f3679bda8198e1d1c2cd9e6f69bfe1c28e1f0a09bea17e84a270287fa3679bda0f6841611484e64379151198cd6637243670d9836201445fb17e86026ff82821148662454906645a84166fa85c60889b85198dbca0a085fa12f9c363318d9e6f68416114a06a0f684e61388c2a003801610ba03617845fb3679bca6f683da10582821149c0a17e86626ff863e10a913e41b91564609c121c28fba30a84e5198c5fa7028d9e6f29bda0f68282114866270a864210a913e41b9156819a079198dc0a6fa910617e8d9e6f29bda10582821149c121849c421989c3a3558f7649690c1198dad20f882821358ca21988cd635990863728fe63738bc638790763eb4fe72e08f463f98c66381884216589c541dc4d63358fe24118e061659fc64254e1f421828213586623288d663738dca2f184163678cd617e9bca6f684520f893e2319859617d85ee3879b9a3eb815e0299ff23f891421f68e0641d838226590d6069466370f8d9e0a084161149bda6f285fa3568662430c3da44e915210b90bb00384e9264d2de42e45fb0a0840a7049bca3339c3e3088d9e6f683da10585fa13984ea819815e4309c291aac3aa1aa45fb6fa9c0a1fe85fa0a09bca3679bda0f684524549156419906e464913e1aa842600389926ff860e7e645fb0f882821358ca26f28cce70f8cbe3088c1270284161149bea18f9bfe1849c1271087fa470804e17e8c6635991ae70e525b41991a21d551c33679c0a3089bca3339c3e1909c2a6f683da10591c2419915213a815e43051cb2f18fad470dc0a0a084d63289bca18f9bfe704861271086364689bea1fe84160f8874e1d586fe3dd85fe70e8c5239051b370f90c31659b99198d06642d860e1989ba9264cd9e6f29bda0f684160a084523088c2633184ea70d915645684be41b9076702913e461863e2648425367dbea3679c0a43091071fe9c11430d0c270a910615c9bc946bcf767ff51070f590c270a8d9e70284160a084526fa857e6e68da644e90df419916a17050c33679c0a0a08452430906644e90de3de9bc9437c5766e190861059bea6e6824a07e9575430d16a105828211485c26fa508710282813eec3d618f85d9369cf7a0299c2a3ee842d367cd9e35f8da5367c2821289bca0f584be70d841670f840a18786027049c426ff8c723838da635c9c3a3dd93f63674da77048da61809bfe1c09c2a1869baa095828210286fe12f9c361289bca33183d610584526fa83e2140907e15f815244f9b9a0929b8641b80a607e931a01a906b41a8019369d086369509b32b8dc9421d086426509f2f38fb5426c2821289bca0f5861e1869c426ea8e0e09585e1421c28211484a26f284be70d8cc6460906e44f907f0f5842a10b86460299c2a3f3c57e6e644171059be93eeccce3ee4f7b0f5864210a842633380a670f85866e64e433d98dc938ed2ba4a04e0b81f85cd202c20e6e642836fa8282105db8614f9c110a0d54a71082827028f7a202808e6ea954a710809670b8a6a7048056008828270284161809bfe0f782560a190de419917e178870a7fd9bd921ad09a441480b0a09c0a704954a7109bea3829baa38e9c3a31f8f7621a9c46296880a1809bfe38382563f39b8601a87563ea91b24228e413f3c41a644486b5529c420a09c0a21a8f7b3838da521ac282702886a369c6026ff486b38e8da65529c427049c3a3dd8c7e3829baa0f782563de906645f85e21c287026f69c2a21a8ca232e9c3670b883a3678fbb1609c3d21adc123829baa095954a7108e3a70e8f7631f9b8601a8faa2958a6a70b883e21a8bc63ed8b822624fab38f828642192b5390ce3a3829baa5529c422958a6a70b883e3904f7b5529c427048e3a70e8f7631f8e0a6ea927a4a98e3e2958a6a70b883e32e8e4321a893a8294e3b3829baa0a09c0a704954a71083e232b841e15786026f69bfe0f6870a3838256178a07a46192ba4564da7)) (q (ReplayFast.packedGroup 6 0xa783713f0c2a20dc4f7b2f68e861e08fc93dcc29a0a3805118ecbe218e4f332ed8c05387c87a2424ddb4ba92e5367d2063e192ca4bb4d7b2ed904e3014d4f2308cf348092ea47647232cc86f21c84c274b292051edc7b60ba9fa1175cbda3cd900a1758fca202d2e61f8d2ea4bf478748092ea43d47533d68e8e2fa903a1e58fed18ecb2218e47230b4832d1c4ccd63fa470b0b6832d1aace463958c65191d256446463b2ec904230145e349492564b445d740284e73cd8f8510ac2d27e844172f88dd9100ce8e3998b163c9407f01f8401101c0ee44e92da42843f733c8cee2b740ab3d680773a98fed005cc723ae8d09004c3e633c8709002c2826ee9bea3cc842a6fa80aa6ff82826ee83d210580126f2800a70d84861d491224b6915245f80761788016353863901ddbea0a09bba0029c36121875244892da45480126f2841610a83d230a84e618e400b0a09bba0f486460028c6a327840601f9c2d002c6461759c0a10a80766ea83f602a9bfe0a09bba0f48712178800a1018c8e1aa471302a9bfe38386ab1889c410fddbea0fd9c2a70487e210a8d9e461407719180126f285d670284b233882826ee83d201d8721191c3f670a9bea70487e210a8e1d18edbda15d8809175c3f670a9bea70487e2105842a02a9bfe0a09bba18e847e17545db4959101175c75244891264b692de46d91961aa8785105dbea0fd9c2a1fc8415004dbea0a09bba11580aa6ff83f670a864610a83d21d491224b6913a45f842600485d5105c42a6fa83f670a80aa6ff82826ee83d21c49b9a1059bca164857670f9bda35684e645592de45b85c9105c64611585be45c92ba17684151c4dbea0fd9c2a02a9bfe0a09bba0f487126f2864611580a616fa07e109471335e9c0a3099c463dc92ba1c44f736fa91721724da73258d391c4c42a6fa80aa6ff82826ee83d244a91861d4848670d8ce23698f121d484521c44d7b6fa82826ee847e16f912e1d44c2710a9bea0fd9c2a02a9bfe0a09bba3099c3e15e9bda0578d4e45592de45b8d79369dc423238e0e101800a1784c270f48fc2172917245a92ba4b6912a4619292369840600285e230a8c263784da73048c163784d7b1729be91c4cc9a34e442b0fd9c2a02a842a6ff45db30683d246185d910ac70270443ff0f48716148a0890fdc2826ee83fe6f690860fd43ff0ff82826ee85726fa84566f243f70ff82826ee83d20fd92ba4569bea1159bca163858a3dc43f70fd912a0a09bba0f487110fdd18602a9bfe0a09bba0f48c1a0fd9baa095a06a17843f70a09bba3239c423249c2e0ff83f630583d20248d7a24e9b86056928d0ffc2826ee83d20ff9bca15c858e1629bea6f69c3e6e6850a299915a4ae912a1d444170f4912a450840200084250ffc42a1059bda0a09bba1d483fe4489b9a4b6859641b442b1059bda0a090866ee441702a9bfe0a09bba1609bea70f8cce41f913a4b691223cc875102ac2826ee83d202a9c0a6fa847e105910644892da44e90766f2842a70a8f7a6f6857e3699b993dec42a70a90766f2841644191224b680aa70282826ee9bea11f8fce0ff91b110ad0766f2841644191224b6915244e80aa70282826ee9bea11f83d21908f7a10a84266f68c2242e507741d9c2a105910644892da45482826ee83d215c858e1628f726f6507702a9c0a6fa87ea41d9bda15d9b9a6e180aa70282826ee9bea11f918141dc0aa7029bea1fa82826ee847e142910644891264b692de454916e16f9076164880941ddbea0a09bba14283d270f8d5a41d518b45b85c1460c53607e910616f912f8269125441c0aa70282826ee9bea11f8751437cec234250d705a8b8d430cb2a2b750871479b851c4c712101507780384e93dcdc3e6e68a673568f711d4c2826ee83d21d443ff02983d241d842e3048c220ff8a663dc50770f4913a44f92da4b7912245583fe3058f711d4c7520fe4fbb0308add3dcc15e13a4e432ea8a89307cbce3eb4a6780f9121220d23e473472334e8f067108c8e101470f0f484051c1cb620dd460b220805102ac3ee0a09bba0f49aca6b49bea02a845211584866f29c361948ce2113803200d80d2033870617f86061828c3a3148e1a6ea9c423908ade01d8c8e1018f1a44c8d4248f889223191ce70b883a29a88551c1dbea0a09bba02a84566f2845219483ee1219c36338844e0319b9a00f83d21bf85f6181860a6ea9c127108076323870614c9bda10184fe448912a31992da4ae8c9645491aa1c89c391c1c3d2142815e138915a4ae912a10140ab6fa80aa2999bda70482826ee850a1c391224b691521c1815e6e685921629c3e70a8d5a7e44a676fa80aa0a09bba15c9c2a70485321c387e2449a09a17047070a09bba14c83d213a8d4e35687063079c3d02adbea02a92da4489c121c3c2826ee85321c3860a71047530a09bba1c4c06e6e1470f0f48c8e0ff40ab6f29bea19f85d20a09bba0f4913a45486061829baa7049c4214c8fba6f687521c487061c39c2a) (ReplayFast.packedGroup 6 0x36389894bec43219952eb25b8b8d4b7c412103a0394b6d132431818d4b2c0be2b752c72ea8bfd4aec2e201452ab25889ae47c91e54a8cd663734aa72c18aa54a7c3e680b529b40c984901fcc9201f52931a7968949fc46a6ef52770f7a061498c47a7fa52570f6a075109c3d610945df0f785dd10bc3d610b44eb0f684e9138c3da138485320e8851215c83a2154a7b28f8a7926ccbd626c4a7728f8a7529bca3e29b4bf72f48bf53f2cbda3f243932f783913f1cbda3f14fd72f68fd526dcbd626d49af2f589ad0fec3d20fe5227495922543bd25643b50734ae9071438d2ba43850ab4ae90a941ad2de41a523f4b792a9449d2de449523b4b7927d47ad2a247a521b4b2921948dd2ca4b1521f4ba921d488d2fa488519b4be919946ed1ba4a7523346e9275474d1ba47450db48f90d942bd23e42b42cb4a682c9439d29a439522f4b69291433d2da4334c2f4988c2d2d5d23a2d5522b48c8b55489d2362d5522348a8b55487d22e2d54aaf4888aad486d21e2ab50ef4898aad41ed21a2ab42cb43b82c9006d07a006507341c801982bc3460b483993f4cbda3f44b3b39f8b391c4cbea1c452832f892811c2cb3282b46cf1b387094f8cbea4f8554b2f89549299c3da29950bb2fb90b97f0cbee7f05fbb2fa9fb9216c83e216486720f8865388ca4e388426f294826d107c3e2107444f0f9844d302cbe23024c032f88c012ffcbe22ff4a932918a912a1ca462a14a8f2918a8d24dc84624d485f20f885d218c83e21849c72f989c5303cbe2303488f210888d140c3ea14049cb2f989c9270cbe627049cf2f989cd274cbe62744ffb2fa8ff93facbea3fa4ff32fa8ff117fc3ee17f43a32fb83a10e5cbee0e5439b2fb83993fbcbea3fb4ff72fa8ff5471cb1e4715e0f3d09e0d6b2c7a26b251b73a691b5800c3ea8005fb72c79fb5849cbb6301cbe22c78c05848cffe3cc611f2f88b22301611b44e8f210e9cbee0e95f9f2fb9f9d2a2cb162a261172f38b2a3978f263c88fae3a48d2a8324a8b2f08a460ad8a89844cb660dc610f2f2836d842c87a28489092a2ce662a261070d1836d840d0a201460ff070835e1ef839f2fb839d83ecbea0ba87d27e747133a8871183dcbc20dd5ff32f08a460ad9ff1838cbe621e8add0cbc32e0ca8ada0358f2a33e88c1428cbee42848d32348add471cbe28384e3b3688e3a47151ef49591ed83cd20e4bc60ef3288d3d83accf222d60e77e48ed906dc1aa06d8051838cbae2868c01837cb5647592fa48a60db19a8f85835cbae281897d834d2c23b3600f1ada00d833ce5e3c960cb3d28f4631960c72daa0c32e28fb5477d2ca47760bf31986aa3a28f1d559c0e655960bb3b792be4bdd2fa2f692f63f2531b2f89319461d2ba46160b73a58e5e1ae8f2582ccf3e2f6877a3a18fc982bce961b38f2d82ace5e1b98f2146bcbee21e8a1246b60a71a4a0a339f8edd01dcbee1f4807529cca3e29c609b2f88c05822cd02638607b2139f7d81ac86e22f60670f88629817ce8e3c95083006923e42040ab2fa80a943fdfe643f520f495920d816cbe22c98c0547cd2fa47c60533d38e5e3eb60473408b02038886e27a88bd783cbea40a8e8e3fb442b1f18bea10a5dc76f99e0e1179dc57e8cbee7e852e73b5866b19a92e580ddf923b560230a482ae014601f2488b8d19ad2ea4b046671998ada19a5acb3a99ac9803c2a20b68b1a0cb5acb2fa90326b25fff2d98b6a1cd5ff728f8e2e29d5ff339b8a891edcbee1ed40ab1ee80a97f7cb264a3c2da1ad928d7e6c12e7f45f9334692c1711c11603f8051710ca46808519f4ba919d70fca3e2138a6d70ecbb60dd5c373cd8f793f0cbc23f04df337c9bc970bc6220dc5c2b2f3829e0df5c0b0d49acd6ffcbce4405beb41f92bd6f6c86e485d2fa4858aad6f2ce9a3a88c656eecfae3ec8d663298dcd6eacbb64405b9b291a01d6e1c2720dc5ad30a79acf2f3837147ed2a247e5acb3d08fed6b1ce6e2ef8fad639c0de6f758531b58329612c79620c554b41293194fdcbee1f19fa14f8d02e4c6cbb230152b71e288251e7c3461e752b33388d3d4abc08203f9fd60dd52a707380514a3c29e0cb4f332f88b223cc52872fb92852b2caca2b692871e49fa146fc1ca7f14e432918e41447d1be44752832eb8a22300518f4b2918d49bd24a43ed2ca43e525b3a48e8a31952532f39201481cbb2480cf4e3eb51db2fa87ae3fb8b8a0e651cf2fa87ae7e751c33d58f5231951b72938f5238851b32fa8f5a1f18ff946bc1c62714bbb2918bba2a251a72918a89465cbca282892226051933258dc92a0ca462a051834959251053cbce3e9414b052801e053517f2ec8fad455ccd6454cc9634f514337c8dfa319513b3938e62319512f3ce87423e1512b2f38fb1446c5e61cd51072cc832d1e7cbee1e782ea0e6470b2cc8709440c3460dd50bb0b99fdd428c35a06a8395421cbb60dc47e31f8920135ecbe22c88d7941fd2fa4bd5077179866d41bcbda3a1876e3f24fcf))) (q (q (ReplayFast.packedGroup 6 0x2ea8b0e82663f354789fa5c063ef02480518fadd163ae9d093fccff23fd8ea2470613339ea1318f9cb962fd63e31eb81b5445cbc22a04b4b44591fa4448bde065886e4868b4a26c63df21b92198f6c3520dd614343c907e3f152a78e3a1427e783460e782b20b992a58f5cb662da87398f4cad60b989c68f3c932014489f22792158f2cc4634d437f2f082b20df41b78e381b58f1cc96134490f7f5a0f506dc1b60e8e38e0e8839e0b9890d8f0dbca3fd41af06b81ba01463bf0d3834a8eec11a04080510dac36a2da837d8edcf3a3e163b30d183698ebca1e09463ab4708df33fb8df23fc63a7071824d8e8d23244d639f3cf92f58afcbce8af8fad8e6c35e0e763972af8ad6241639322181be271561758583ba54362fb39ea2f98e3c3560b7839984ec35684e638b3b5866a3e363872f3a1058e0cd0e03ba37f42b92712b2cf5a2b28fed8dec9be28c637713b872d8dccb823fc48972258a6d8b3c2c28b361630b9a1618dbc79220c636b070839d8d3cbae8d363672858c095b9caee2c096e58d7d03e8d763631e981c20e8635f873a09a476caba2af91d988ee23a3b7635b8d69605873cb6a2d987ae873a3558d6d00258063571eb8fed6f6cbd66f663532c78a2630348bf2f5886e22f60e72bba0e629d634f2888c098d2c1e60e763473cd8cf18d0cc52373633f0d289362e349b726d83918cec3520dc496b2e7884e25a56a30ec96a18cdc3c6550522748992f18ccce7e8b0632f14085863d58ff98cae00642f63273668f8976bddae8caa326790854a729632b142853614c9cad8c9c51a1479cc976be3267709c7e1499dad8c9e32671e853e76c6327144850e720631b09682f18a2d6ba0ec97c14b5cafa8c6489b28f889a47f9212346921621a92c20c388a23b64a974428242064839129ec09280e45eb21b85e9226ca3e2a58a7a226830e43c886a48592d68a2489b22688ae48592be3b663230b182c258c631f0e489ab26a8fd58c6caee2c2971d232c8ea2328add8c5ccde3368add8c4cb9229d5a835c98afe6a0630f5cba2f260a630b0ec98398c1d7468c0c3b261062ff5e083b259f61b3326a1b18bed00e8b562f728089815eec51a14c9e554bdd2f62fd55935ee96b20ea95918bcc3aa57c62d72e4a1e18b4e2d68b462ef28f886e88d62eb39ea2c175fded20839d7d8b9c84e29c62e383c84e58b7c7e270d62db3b585e31788bf58b5e2d658c83ba5cc62d70f183aa60b62d3548953e0ec95f58b3c2be5e744e305784e18b2c4ee1ce62c72f283758b0caee38b8ba287862bf2e28371844cb8a84462bb2ce9bea82c606f81b916d8adc66618384c98a5e29623e62b34228da14bdd2f6490556703695658abce2e3b562ab008813d8a9c79a20a617b2baa1798a8c166014629f3978f2186ccc96296509b35c909926de1b226d629b2d88bfd8a5c08a80e62932118b8d8a3c6d2135628b2258ed98a1ca6e8a0c84a260627f348a0c989ec84e7c862771ea8e023fd627333591c189bd1c23fa50772af8aba1e29075446c78a0d48f4e446626b40c8f4230762673598c65898c7aa3fb625b0d4a259897c02285f625b1798f5a1cd62578068851894cd323cb624f2f28b8d892cb26890624732a8861223c88e2b762432eda099865d2e23df6173065a19525aca6e85c89697e4df923b3623f3ce922188ed0ee4b462370b19c3688cce86486930188bc6de0ca622b3d68ff9889c87a27062232459221887cb86262621b32c8865885c86e7fa616f2e48ae627c884e85b62132f2919624881db2198caa26241cf07381da01460c32f3a0c26b360a7340a0a5883c12a0ca620b0b490a242e8f71881d02a3d0a2033a38fe987fcbca841615b3a1a15934bcd2e31961fb32ea03987dc2d27f061f321e8a3187bcad227461eb1f48399879cb0e7fc4d4f2138b9e3538a71878e03629d61df2f38375876c2b60db61d70ad8a85874e0f23df61cf2b68399872ce2629b61c72e0898d870c08a04f61ab0d48f4e86a61bf02c813d86ec7c686dcf5a3fb61b347e911586be0ca2e361ab3ec8fae2e38ca635b8dcd869c9062b48f2d868ce9e17b8e2122fcaae7f988bd4b1cb0e4b14cf33de9bea2ce43a70d783a5312c08204f48c33269fae3128e710b8c8c233c8a6d09bc2e209b60a31a5a0a1867c87a271619b8328fad865c86e26c6193022885d863cca6372618b2ed9fe14aec2ee4ae61872c890422ff61833cd8f7d7f3dfce29b617f2f2a02985ec84e29ca177258a17347a920985bca7234692462fd60eb2e7884e83a8a7185ad2264c261672eda029858c2de014615f39ea15b3cd8fc917ad21a4c08fd509bc5ea09b615732c88612a9caa63b761537e48a6d853cbb6300614b0ada141851cb924068e2e2fd9fce29d61430d1a13f2f0836d84ec2de09b61372a4a05618c50833d08ff130bd08230b61333cf8fc981dd02e81d612f35f850184ad01a38b8b3981dcea6818cf423fb602f3d08fe97fac91626b5bbf1798665612c092218568b) (ReplayFast.packedGroup 6 0x50984321e685a96e7d33e24e8a2e757822e6e788f204d9d7a4f684961b59d6551dcd7a0c4a59e20f8c5a30f8bde51d8ffe40f947e6eba2ee52794da523947a53a94f221b8e7a2e98b025288e7252c8a3e38b884e88d8a6e50991fe1e692160e29f712eacb0e2ea8a818bbc8462108a1607289c56ebc83e2118bae288897d528c83e526cb0e2eaa1d551fc83e2108c4e30f8b1e28988fa23f813234e54778fda34e8d48c3e3138d363168e7220f94da523947a53a94b22138e2e7de9f823408ec64f686d27c154733d88b8d0c4cc3e315a59e371883e2118bca0da89820c48a22961829e4e2431396683112aace2e874431320fa59e3158c3e3718bca211898227583762e2836a0c48aaa465a4964e494724e3937a09ca1460ad937151ccc4e3a3903a6eb4aab2aa83690c4e59e0da83122aac29e912431320f8c5630f8dc62f2884626089d60da9196287a5560dd8b720daa5720c48ffe20d86f24e243130dd835251f8b720cf836a292884251c9242442907e3de947639d8aaa526877e0e48192090938a2cc83122b7549b4d7a54e503547f3cf8f3650f54773f28f7a1d6877e20986c6503547320f8bde968934e9539472533949a51d94aa5078aea8bb547351c94a251f94b62e48af551ccb9a909a54251c65a34e4937a909936595ccc5a313905220da5724e2659f962904a70aa40d966c3b2531659720f8846263659339ea39d963ca1e26065730c8a571962cbce9568bce3eb87321888835961c3aa4cf658339f8696226644b91293360ea9379912c3b20ee930d6fbcb8a3ec5bcf9568fb16ebe44a3fa527f6eb9bee49f9da61209bcd3c2c83e2108b2e2414eef29288423c28eee2b7640f90394c595fd046958657b2e28c1d95dc3f2147854e14647271c98b8d95cca4a21086c20c58eae2b7656f3d38fb195ac6ee20d65672f3884629294fb0d48f4e2e3534f2c6934d493cf422fa88462928bce0d18b8d47ad1ea493546f51b902640594f951bd466403946d89ec9da89e5bef6eb9bee772845e7846563397a55f2f38fae956cb8a0dd65570a79395954c3b24e4654f2cc8a4a2108e960b68add952c3ba4ca49331e3883106cc1b224c89c5951e4423718d6a3fa65432b98bf5874cba28748a752a1cbaa2a1506f10c87b219d4a7f29f88653e3d00a41b4d2f3488d2d3e0cf822d08f8d851cafa8515b5b3ff8835544c3ba5445b3f25da0556bfdafe6d68a6a6cf55931d1959194fc8e626058875d698860ec964594edaa26ac90066ad607f029a07d498c3d6498653702e81396c2c3ea1408c560145b030f296116b5db026b89aee14c9ad56c0e5366c0853e6c2653714d854a6c859236419016648653332884c294bc08610764fb12da4f994ad22e499652742b9131948cc46373651f1878fad91dc51291d651b6ae90166a9651702ea51333a844d943c75a209650b1e68825941cc8e8cac06e055a32a1c36503338844d93fc0ba02c85a15f5d7d621397c9551d5461d895a1935e4d65f959271df992593ecce202e844d93dc61e20d64f33548da1916c6da91664ef80183f993ac7721db87665e2632b8ca8179939d0c605e58931df9891938c7665da64df1e0877a5ea64db028a4b1935c77666964d319090e9933c15e13a64cb35684e9931ccc234364c3029a4b192fc6d213364bb1b488255d4c77a1df975161cc77261c64b73358be62fa8d6638164b3333842d81bc15e81b64af0298cc610b64ab4039aa5929d0aa45c64a348c914d927c0b207a649b5d583b259064970a78369924c6260dc43fb01b83f9923cb722d68375922cb323cb64872ca8b3205164830c4a31991fc072214a01a05f647b0189f8d802cc8691ca00a3686477056a06d91cc06e7e3646f236a05581bcd5a171a06e13a646b029a469060c5c6827818191accc681fc5c681f842d919cc123088da1918c15a13a645f1e9a369916d04683364572c99281914c86e27989b1913cada3fa858e3fb644b315a26238164479119a1e2799a41911c9de27c9a21910cd66371643f27089d290ec23e28e643702d8312148615f400a15d86bcbc686b64332398c9e022886525acaea25a642f3258ca63c74af72bd89e62fd642b097816201464272bd8b9a2fd63fb7329dc21549ea58c1c08a32788e62185bc335c8cae1578dcd4f5e3066aa534f0a88a854c5d3164f583c64d35bb332a8cb22965baf6ec848611b849a6eb5bb36ec848e1189bc16ece3fa6ec6423775854a739608b774854a7385db77219dea74285367a85c8776d9cda14c9c8576dc54a14f9dc976ccbc636d8fb118cd84e822990d148c082051426318c826217f451f1479db272b85227205db314b9db1147dd0e77b851e79a451b14685261529db5146dcbe1469c89907ccae296641b118846e77064173d09129904d4c64f0a40f0ec9389902c3b25d9403b00e803e6f2640746aa0061c364031b48829585d03220c559356496160f183b254b63ff86c8d3976cc55276c45e31788edd8fec47a76663f7)) (q (ReplayFast.packedGroup 6 0x572427b09e893f1aba509246c9d609448737f5a1dd09ec87209e864a606962e94397be5e6893e1a582c239f8b0a82c877a4bf9302346923643e918e2cea0a21938e2a38f887709c873121cc27a21c88765cb969a94396b6246893f24293d5247c67e20d491b1dd83420b18e7e2be8b962f7a0b23cf92fe4c292f6191864a27589de0e497225c481920e1887a24489c521dc87209e82be81883b265ea50e67088766aa890b1ea961521dc7760d08bde82c8f3e21d48732f7827a6b2911a21c82be81883b24f599c239e83421df8f3e3f288774bf930a191839206488760e1864a69f487724489168679a6d21cd11a6b28bde09e972e5d196b62e58afa39e83421df8f3e3f292f64bf8d1a19297220e1893e21ae5fa29c464b2c49ff1174c106242427b09e962e60a97ee2c28b9627c8bf6490924a41f9236174979a2ce8e2689a984282ca50e5ef45d309e962e2c2982a2e597ee27c8bf64929236490907e3ac9aca6108e7a44697be3cf8fca1d6882619f86be3528edd09ec27a21c8b0a21a83b268b99c265e85d26aa903289a8f426b18e2669f8b3a2e7884e85445d31a58e7e1dd9a2e0af8b0a24ea0b23cf92fe4c08cf234692364638e26828864a34085d262e86d284d862e69f8272972486b09e88720af8b0a2f3929a4f583b28cea1da39e9a2e65e827269f86961e08b9e2138a7247f92123468b4e21a92c20c388a282848735cb96ee2e58afa27c8bf64918d1a21ca62e40ca26a3d09ac63899c3e5c848735cb8bce8cea1da09ca16e5c8427b2f7893a1ab9aca446a62e2c282be4f583b239e9a2e53094ba67083421df8f3e3f292fe4c08d1a84d9a7e28f8b9e213827729c827a09d83864868a6e246891e21d887238c8e2a30b61372f382b639ba13598bd74639e972e5bb96b62e58afa27ca4eb1dfa39d818e30e0ec83ba5474a9b19a8a9964de62621757c71da876264d4ee393a8ee25f14e1f2c78a0e3875bbf2ed902e3d08fb23078dae36e8e526f291423fa47b31ec9bbd5f2d02e81856c319a8f7d569d5a65b083aa5f2662b1f08f5a98a66070a7a60598ac3528b266270ab83695f4c34e0dd56cb4ca83aa4ea55af56b96ca0ea97d1988c8422928add8cfc042294a33d987d6d65f783aa56e57ab5a997aa0ea958d5f9d7e65b883aa57152df4b784d9984caee984661b3698c9694866034d38b1a855a601985dce229a9c6d7dfc84e3409f7d96fc3ee0f986717a5cbce9565d8b7a69eae29a9d897a0de821ff88127ac5e837a488067bf47ef7a087fe1fb88127a55e8396f9e822019ee196fc7f21f99e7d3c2c12e8358f093b8c76296f4ed324288fe327a0390e1ca3e2e7921d03ece7a47c83862d340f703d800203e4a9b3b48a9a3b866138548ee188fc34288f412b0b6812a1b283352aacaee2aa660f1b7a20d4f2d3ca4f38051982c3523f3616704580fe859660704da22d980c2a26e645d71d987421755fa31ef9fa197fe14697ec2720da61db2f0835287665f7072a19f284a19d97ccbde245886e22d91d647c92160e1c38626c45d739e8b9e38b85d597bdb868b065eb2c78a0e30065e7366977d978cba6213a035977ce26469cbb646965db2e98e2e213912e83c8a6d975ca169758ab630065d70728e0227351a72c382b646947cb0ba87ca7e765d354183b65844e3f38f847a0c34b4f2f6907e4858b4e96d65cf2858c022ad8abe2718b860e54e3f31c8cc60c3926244f914e48f923238f8d0e972cb9e8b9425b0b9825a01465bf1d787665e9551b96f83b60ef951996fd62a0f3950106ec1ba0408241802c552802646b11ba4698becafa8be632f059a32d353caea35360eb2baa0e9937c76e9376543144a4612b2c7c62b25a834b59a81828cb0a8286483404a5bd8d9cbb68d94cb32e4a54129fccb229f4f8f3cd8f8d896ccd636961eb02da4815b9cb0a5b950771ab90751eec7ba89643d30baa1e901fc3d201f65c70b492852a1cb0e2a165c32c99549861cbb286165bf3cf876696d65bb17d91b596dce7a3f263cf27389ca221a3cd80dce2e80d8a6d4b9ce7a4b984e54aac9164aa65b30d78395875c83e2f0a1d551ad46a408901a519546b51a902653d65af7bc9cee2579ee58dac3468da65ab0d1a45d904cbce9699102925a411969d04a20d65a3412a3f5967c24e966c242961c13228a539f0ec939d95cd046955ce5e296650f2f3a3d9835cc4e30f8d397decc5630f9f733729bad75ecae62e88e2e4068d9e29d5d672c59115757d48e36693f96ebcbca96546cf0a786cd6e7d2fe3768f7d4d3cbc24d354a320f8846835547751d8d7a967883e3168c4e30f933e53694ea52883aa2ed8e7252c938a2e88aee38ba05a2c9903e30094f26e78a0e2818d3651e948e2139f7a29b8d0247f93da41f86d2943a15d6e7d4762ed933e0ea938a816903e53c8b263008ffe96794ea35e94da52894b238b8aee28f8c3e3168e72315804a313803e2f7838207a949e38181966e7948e4718d3651e9d7a21b8d0288d93da) (ReplayFast.packedGroup 6 0x99f98ce38b92ce1ab972265c8e7e43c903e3028c062758aa668a50f339f82be6a59c361e0930243c923646391a9633c74e0ad87de06f867e09c86ae8d192b740f90f71ea88312a9cd020398aa51d3c7de06fa69a1f781be2eda3da1d348a30ea97211d3c2b61f781be99f82722e9874e38b99be6a597220d0877e0af83aa43ca15e57a93024c2a18a477864668a8392064824e09089d628580d669a830e3b0a0691d3c74e0ada65209c8ba663382ae22890f61a98692942969943dcba61f781be6338d8e99b8bb62f7856e0dd8826102833e1d698c687898b1228c7de06f88a243d83aa5c8a2ea5d150f757aa2ea58148a324ea6a273e895e7c1474f0ada6521f781be09c8f6624e8dd21d3903e20b87a21e590f62288e2e63e972236686967c348a324e8f663749f127e2869636696791d3c2721f781be0ada67e24e8f663748ba62f7a1821bfa6460afa68238b92b663e9a9665ca63a1d38d9a1e09c366cc90f24c0930a0ea90ee0c3923657a8ede86288a268a668309c82b699187de86086fe4ad874e8d166475d18f3699161832e9a68238b98fa66fa1826a566a736698f99a8e18a9a7c8628158caa15b66531f781be188a6529a6d03e9a5c7aa20b50f743d8f3a64b669359486925a466533ac8f660ad8626389827224ea65215ba6911d3c69665c874e664634798ea2c25c89a968d199719a4c7de06f8bb68f6a6832e98bde99b98ce366991663683429a058cf99b8aaa6a599be1df9b9d43dd97243d98cd991d72259e90f73668aa943cd0f243d907e346a15e7fd9a9596fcabe2ae867296fa6459a3c19626c668b02c81396e7cf366e766831dfa6819a1c3aa57a6683645a1e263e4c5330d8c5239c667f2bb8b0a5c8663b39fa63999ec30276466770ea955999cce7a9786653997a65199bcf3a3cd99cd99ac3aa5964e332f0861e38c66673a98ff5865cf3a88fa1956e7db9e857666361796961a49655997cc3a3148dc5617c6961a9985d996d6761d196b188fcbde88f66572bb8b026895c43277a3e546ae0a20c3847a19351a34b59ff65c74ccb5b08ed5179c78a0d485e67ff83751d3cf3639e8ba60af8b0a2f78a3e38b9ff68b08aaa47f8d1a30986a63658d9a364907e48592c24bb8fc63328ece139874e46a91a23f9922e343886e3794e337108e31994cca639c5dbb79c9e5614c9db9221c886274664f3d08fb1992c3aa57e61831dfa18125acd8e25a664710f8051990c16616a663f078805197bcbc22a45fbb1e59fb98ecd2e241f9c358e1c30275e61e338f92fe857612b3cea12909bc34a09b61838578f36202a12984fc77e84c612b1d1a32552bce2e366a1813e0cd9a05d896506fe49606f83463e09a025b594ae6508e7e1a5a3b206f8f825b59a0287899d252b99422be8b9627c8bf649292360d19ace685a12a84f61e306f8f8268096d60d1a1e26508e7e1a5a3868ecc2720ada1de67ca2c268563870d19ace685a38684fe13e67c63871a58e7e2be834684a83c64b495ba460a3e627799ea97b8b6246b61e306f8f8268096d652bc2ea2e583c61ed9f9e7f095ba66781c652b9f9727799e952bcafa1d687d29649a193e0c79e7e594ae5cb997a68b8b0a1a5a1e21e7997a39f8f81878c79e65e8e7e0d1a3866a9a5e284f9a7d52be1e28ec94ae0d182b68779a9152be3b28788afa2e582b60ab972252b94b268a83c627c95ea2fd81b6490875a1eb907e8579a9598ece7a66461e31e783468ec827285b96ee654869639fa2c28779a357e5df965cb879e65e8e7e1a5836a3e0cf826ff9aa57e5df960da82b65c883c696a95e97e5df9638b836a0ab82928789bfe39f8afa2e583465d094ea53883c658090ba06d80521d687ae1e481aa6ae99ca0dd8f3e2d892f686789de69d61e31e79bfe6635f971e7a1e27e5910198dc1c67f05f972be8b622f0972265c8b3a4b491828f99f9627795ea46b9a69878dbfe2be8b961e7834698d9742663869639f8b3a87892d209c91828f99f960dc89de5808b6246b9a7598dcafa2e5836a09c9ff68518d1a27589fa27792c23ac82ae0a4a63639f8b3a3b593824e2951e24781b61eb905198dc79e50894265629966071a3d27f066330f1958987cc90687c890198bc87685b62b73cd92f506fe49606f9a025f783b25b561b72aea1b506fe49606f528f2cb928d614c29e6144a7b32a8a797fcc87a06c4c2f39e8c2d7f3c0ba0504e3f3768d1a2e98aee38b8a6e38f838509ec9f22139fce2fd41bf06f9ff25e6827a3d98eb284dc6ae84da153414883584dc6ae818c7a22095ff358b827a1a58e7e4f59acb60694c30ad83694f5e5fa8b041bf06f893e4f554bb27289d221e8a394f5d72e09e997a39f86960da8f8309c82b68b09a7d091cd9a3e041bf09e83b281893824e2836a09c82ae0a482b65c8a14685b89d627796ee5c4887a06c805204181be091529b10ca2b538fc9463df427b09e983e38f9213925974138fc3b26a94e338158a9109edc2a09e4c2f27c92f52d3c9f2)))) (q (q (q (ReplayFast.packedGroup 6 0x4c8da1e34098a147dc2c688e4d8b2818c01249ca2610544ff24984fe36251ef0d4a2c5469cafa8b6519b3a99f110a8c2a20da50871e0992539adfea39a4ed32138e6b2bb8b9e29b4e3f7399bf607c9d61365c5ba62e485b32a8859361ce7e8e24cff2139f3126bc87a2848ed11d3cba61d2a32503ee4961d3a6c226b80f9299ce6a3948c6526bc3b638f4277244921d03ec74e9b08cfe09d8d8603e951d053e08e42f40fb29982762eda18a03e8f4240b93e28fd8c0a2ae8ae22758fea37796ee5c49722245886e2e7884e26b92aa47d8d8e346a1ca05340fb09d80fa2994d9321ba0e903ee18a5bb97125d18b0224589da21b877203ea18a5bb89da2458b0247991fe87997222e7884e8b9896229b82723638e268304d8709d951e09d8a66361a50e5ad4d8786296ee9b597222e7a36640b97465b9a4824bf8d1a9aa4cff1d38e3e9b04a9f2c78a0e2ff4a6729082765d04a4338f83b629049373618935290ca4209da18a5474a4338f83b638f827654796ee469972210589d6285971229090865ad4a4397789164e1937e47b8d9a3648d963ce87421d8834221b89162c08ba62f7912e4b892ee46691f288f8a9e48d871e26c8aa22908a663b3915a33f925d47bcf3a1d08ba63e292f247b89622129499469cb0297687565ad50870d48e1d38fc2765b5460b2108609091c74a09142771d582751ecc6b210c87b1387c2b642147570d49c3909dc3ae09d443f283887a2c7a2963874277667843e1d5827638f8bb640b8f423eb8fb21a586a619f8be224ea3668908aba3fa8d668cf836a98997d2185988a650946296f475710f893a09d875638fc382987475740b8f423078e6a2ed8fb28798f66862a2426728aba3fa8d6637385060da86261889cfe7779efe7c280727c3875509dc43e2eda1e638f82760d08bde0e083aa5f9a5ea56c8f3e1df986e56b42770e083aa5f995a64c9932209d95b138fe1e686294565179a1a67c8276674494f26490a510fc3ae10f49473a987ce3fe443f10f9a1509dc84e2e78a3e0d082be2c28bde39e8275250cea63fa443f0e091a638fa61e0c086961a98bb624ea18a51298de0daa6265f499360a4843e6678ba67c191fe28f8f3a88f8aaa2458946253894267a8a16747544b0c08d9a67c8aaa3ce999d10fd44e512988264e843e0144e3f0e091a638fa61e0af8bb62f7a18a5ea99d22ed83760da827298999a68556197285a391855cba62c2946251699f27f5884e960a6126508d0210f98895eacb0a637999e1d197aa669ce2e67c57ab366a5d68654e3f0e083aa46999a685597aa5f98e3e56c61570e091a62c2a18a68699f299c99d1469e61e24e949a469a18a0dfa1559b5ca1610561972e9a38a2a899ea245a1966674e3f38f877e4bfa5b5142c50a77d59a73cd8f3a6694ed739f868a3b566d33258d3510fc6b2102843d468c2720ad971e4688e2e36766c39b0972d9b3c9160e1612b2e9a129498c7721da9985101d26202884059b0c3ae9b066cb38b8f859b1ce6a39491419b0c74e68066a728488dd99dc34e2e35feb47e92092a7c91647c92222a79fe9994c25226f8241988c10209461fb0eb972d85ac3ae6825f7f9a99a910fdc3f61134aa730c8aa53abcc4e3168eae98854733168c5621194717dbcc3e3138d35713e31634d54df0728a291d3e4961d34e3f2f783423ce8e3d1d3c74e53094de9af5bb31b4a5a54b7c8da23592dd66fc09687e58b31868369217c2728ce44db217885a815808a32784d9539c3aa57254df24e8eb25379742552904a9698b1e1b499ca5c894e65bb586f28f8b9e66f54e75968d467df54df53786d253998b2552904a2c7814a1b48eb2351a6760ea986e57259bf245a16a96d58b3539a64561bcd020399c4d539d4de1b4867e0af8b0a2f7893a3aca18a35194e6412a50e8d999ca89a9bb239e86ae61b99be7df99aa6549a220d08f3e82c89160e192fd61bcbde61b98b262a98960d08f3e28f8b9e245886e48ad21a48a59bf66f9a2a340a6b96ecceb235198c668e9f7e6a559cb6ec8859539ceb21b4a18a351893a6a498c268d884e34086ae64d998e7df903e2089aba1e09f6d537d4de969a651537e5a60af8b0a2ed8bde86294de6a494e668d8a3e2e7a69a2139aba39ea3da672834209dcf3e1dfa5b64bf930234682759afc7de06f66bb39e8f3e1dfa0b98ffc7128ff66b7188a55d9acc34e877626b89aa6af18883699aac8768b966a323c8d459a4c6263ed426309886299a0cc961364eab3aa8e9e7e94e430ad8e4199bc34e1404e432c38e428558a85994d742991c3aa580663b2c282be0c3634330ea341901cd72140443f040843e13263470f883ea15862eb2ae8abe19c61b740f879686da099616e6921a9869661661e320d88261e59051860c40a15b5f1311086797c3cc929015f072bb9ff51d3c74e0da5b333ce8aa9633cc962a98da54b3c52209051ab35c8dc543ccc9634d8aa73118dc51d3c2722e98f661f78eb206f8bb60ad874e19f86d2) (ReplayFast.packedGroup 6 0x2eecb162ee585f0ab8379616ccae1028dcd5f2ca127fc43332cba3960cc57c7292a2915bec52679556cf2e68f895abdfd62e3506f1b2906d272c92227256ab2f9a01d075c1d698f4a738a08a7119dd2ba19d426f0a4826d5a9cbca36f856e32e898d5a3c922280a2251afc79a1af88295a2c1ae09054a752992fd595df9229d41231b781210cec33a0e456438c58d39577c84a09c8a71332e49633254a7467871d512c9e667a535b32aa039332c0d21748bce43fa6264d68bf233293e386294494d6c0d274796d53e9c57e1584d9f1c4a6d27eb8fa5034c0d236783be03e85d22f383ae4d6889243fa6264f8544b288a2c62e181d929fc09229f53e35c0a2c62e181da288972d4ddd1ba45352971d8987148ec0fa627469f39ea0b9034e4960eb965a0eb935a17480d2943869e3408b025d1a6ba5ad51f748e9295034c5d2034902e8d38bf20eb888b03e9701034d3e24d68b0222485d22f783ae0ef80fa595937a4dd8bce43fa6265128d021a792d29ac971e506a2c628f836a5c38b7e21b80d247d9695034cf422fa8ea64ae8ade034888a52986161888671529e1a27ea8fb5506ca0a88453e31748eb24d6889243f8b354f5ce762b7537f090825206489d626c536f1dc97c54d6e4960eb95de1748bb27f896ed4bbd3e22ae97c9466c46a93642ef0bb91994b4e62621c52830fb83ea1cb50ff0ad8731174d9a61749a15367c29e98345d343f85d236799a65b545d391585d1468c86e27688b943fd9a667785d22fc80f93eec0c61134a8332a8ca62a04d9f6698d9e6854ecf0c390fe81a4d9f3b38fba1748a224718bae66991ee2c28d9d3eec5d23b392822c399a667c4ecf66983b23324d9f38b8ba26678f3a57b836a63782721d18d9e7fd4ccb03e99dd2a5cb0a1a58e7e88e47e33118dc91eed30248d8ecd174e496174478b85787e2513460b2e18375176c10609045d36698eb2174867e176860a47b9a2687896c5182c5da17499a63ac96d618296b23ce836a09c82b6468971e9968aaa84d8d8e860a661182c5d21769a2618294c20da82720ab87ba3ce8a962f2a2c62e1878a4dca2c64db985a06e9fd5309c0ca3ee4a973ce968e5be869275e8aaa5938746363a18259b47bb4d696ae4d796865aaa1461a4a2c627596429889fd5182d9a617485da18296d51e2e1462aa89d65a245db1748eb21a5878a47b9f061ee85da0ec99551eed1ee6699bf51e2c5d20af869619f9f0677794c20ec860a655992a617836a65b941a507a2c60d082720ab944e7f5882647f81021d68a95182c67e94245d36698eb2174860a47ba1da68996c65be85da1ee460b17499a63ac9a2618294c21e2971e0da82728b08e7e84d96951e2c5d268994c24b58b9a1e29fea2f2a2c60da8b8609c972238ba1468b5944e2758e7e309898a5a192ee3638f3a3df47bb4f5968d1e2d9a61749a2624f860b5a996d25b18f3a2be8bca53096ce7cc860a1d1836a637827257b89d6851460b97e9d79174d9a63ac85d247ba1da7c19bf60ec9f0e176c7ba1e286ae414882d174ccca7c19f120ec94c20da82720a482ae66ea2c60d385d28b08e7e65e45d366683420af996e1dd85d24af92d244285da0e4a63a06480d609045d352a94a6014996e8288cfa06e98ae4df8a1e18285d17c4d9a60ec893e6805a473ce87463e14ccb66994c23329a467c491ee6899feb5a393d65be5f132b881be7c4971e4f596957c4cb9a5c88a3e38b836a09ca2d6851944e39f89d647f8c265a1968e88f92ee3ce8bca244968a3df5a4733294c269191ee7c183b27c3e5fa66e5a473328eb25308b367c183b20da82726668f3a7c399bb655a332691599b64aa33266e53d739f93d5332d4c22b899a66669f121ee91ee41d96e25b496c65b38e7a3cd8b9a38ba03646989523325f136668eb25308b362b899a66899fea5c796fe7c496b17facae23ac8b367cc86ae0da82725ad8f3a7fa8bca287a2c62e1898a3638aaa5c85feb5be8e2e8bea0625c25f335a996c65b39f133ce8bca2878e2e0da82728748d8e887a2c5666d9a666691ee41d9f066fd599b3ac94c22cd8ae26699f0624f99997c3cbca287a2c62e1898a3638aaa69f599b0da82720ec99da66699ee2f28a1e3ce8a3e2e88e2e513a1d247f8d8e88f89122625f070ec80f9777d9a6747c3b26805bf70ec99d9689c1be669e49629083ae5d0593b2bba2ad649e49657755af2c0a5e1290e496290537f995996e8299a25290d5de0eb83b61f78a4254795de56b91ee0eb8bb64df586f38b8ed5468c2b64688ba25c7537f28892821058ae24df55ef0daa6260dd82b62e1898a2608dbe21955df0efa1f9574c4ee15842a757b95d221395dd076c1da260412304882a60ca57e728884155eace2e44b55b32488a0a26255af0eb9701569cbb6982537f5ad972238b937d526cbb68ce545f09ca2c139ac84e39a9457276a215513cba27c1544b0ef93870eb96fd4dfcba228f912e4b892f288f920e244a28547dce7e47d53272e8912d)) (q (ReplayFast.packedGroup 6 0x2be8e7a2d48b3e4bd58632eda105515d1fe47c94555a6e372747558b3998bb9513cbae2818981509d04a302504f413a11d508e31634f520f1519c1940ace5e2968c1e8d2a27e3c84eb73978f4240a8c1d0b8c2e26508eb60d1979a0eb920d3adceb66639ad25a682e2650942250983ae5e6854e0f095894bcc2b66e64eb73ad997a4bc958a513969a0b8994250894260ef979a88283693adceb664b944e5699699513c2e26508eb664b83ca1d599794bcc2e26508eb664b83c20f3969a56999793adceb666292f20b899425089426513979a0ef83ae65e969a0a786e68598329513c2e265083468f4969a0f29c3a65e52f33ad998a0b8994256283c20ed969a8f497993adceb6483e4965a64eb70b89942290979a0d18eb6618997238b93264bc920e51382720f2997a2ed83c25629fe284399523b49959618c2e26508a4285297993adc2e26509022402901e65e999267e99890b8e4965a6a6325e682e20ec9979225c67e20b42e3990958a98c979a925969a2fc8d7a2ed9fe266299522c28896663904a8d3a3f68d98c0a65699726ec99662758b9e03e884e28f986234080e697c8eb60b84897990958a2ed9fe26548d7a662a6325e68896664a1b6818903e64b99728d3a36628f8ba238b995a6598ed2245a23e47f4897925969a35e998a2c2a6425628bb67f899522fca6325e682be2f78e7a98f80fa65691ee5f9992e65ca13e28f8ba238b92fe4c087ba3468896486664398c979a92583aa5a6663f401900265e8d7a6626633925969a6ea997a98c87a6508942698981b598ed02633266232f2860a2635ff32f39ff1590cca259046670fb83e6199661f40398b97c4cc767c4473b0d78f5a1f18739984c21605e62933338d5a8a46043810842d983cc963715933684901a68550d78008d7243585011dac76a1d89931982cb4a0e465eb53a93c229094d9978d90e290977d977c5b64cf65db57f953a2909601974c5b256e622f0a7a22d806e01a06265cf08081f66dd53a70d193aa4e99fd5972d9f621399d596fc2d64b265b34c89a55960c1620d181e91f8cc321f8656f6e4821671565271318d45231ccda8c588c62198b1635150c334f8d3a3a590c12efcb162ef9fd11eece7a1eea13d7d3e5263b18ebe7d365277da8ec27d463ff3d0a3fd934c84e0b849b721b89ea06589b5894cb321bda251362c2d296c454f42e92d10e6cbae362425b0d7839a15382ae0968376059a3d5933caba82661cf8739101929cbca440642b1e988258fec0762e283d1133c6e21028d2e13363e72c9a14d8f4c2d20a791071b991058e4c2ea7e75fd33eb8f223c98cda832410f0b5810e7f4606b0c2a0696f3cbce6f3638b6f2a02d8d2ce623258f217fac9de8f99fea490633f1709172823a4c18c9c78e14063133a38ff564ad92a68062fb355a4cd8b9c506373465f2af865e03361ef40898fd874e1d287b40cf004844e0338add8b6d46a8b5d452533901e53262af2398c9d778ccce115a07d290d01e2905c7b157a531439c0320088139147c31e0da451b147851a155852a71e43277a69de21159e250a1c32623d8149006c01a439828523acf1a23a8d45868c06686880ed8a9c02213c841d8a5d14e458a29310b800e13a4c9f3278d418a1ca262c78bfd047c25209383760da811e041a4298a0c7a68d2623b28893e28b1836a2e18092260623747f9e554f8d7e64f84f733dca10588ac7ae58543570d583957ccc3466b4561b2859f3154ae5d20f083ae54a427f095827d546e1fa87c8a39544d51a58695125b4621770988ae7cd621321f890587ecb2a2c88a3924bc92e27461ef6849aa24059ab5874e1d2686900e68061d340490266aa61cb62e98be40698c186ae4a603d61a3949807d178cafa178618340690026aa615f7b08ec27b461570d082c61dd8391669c09e01681f203b454b15299a55abe6421404d83119a4d12b3cd82140429b0ca83360a68ac62b382d65ab60c30ee93c182ecbee0d197c5829c29a0da60a31ab882d818d03e8fd5def2c88c0d776cb323c95dcf121a47176fc0a610b5c8b02e84a60515c7f76f9dda11b9d9d153c3460e7454b153854a14c8536743454b1539cde152a3f9153c54e154853a73259a772299a671f85568fe59a715099a5722ddce722853e77b601f3d08bb240b8fad193ce861935ff72f3a56d7fce1123ec5feb2f58b968885faf3a190164bd5f933a98ff97ccc1c69738b622da89c62b583957c4c8ae2145beb2c890368265a9f40f882d67fdbea3e359fb2c890368905873078987134acd2a34791c14dbd36e40590226a7536f67e900667f4ee34db8ee17c3cae68c45f072bea655795caea972489b2c18899777cbce86a4b4b27a8b49243c37e24342df0b7a3d1755cbda88d42e32ba82e1747e1ee3fd5c5f1b1a2a56fdd5ba4059605689cdfe27459bb1f0a229669c546720599b13b856565bcf363e25957717821a755592b686900668558af40196dd627d746401974161cc922221544b51299d1) (ReplayFast.packedGroup 6 0x84b94c588cc3b64cd620b4cfa45652361ef18e9391869cb222fb8a4a2ed8346890863a40d947184be0a2848c3be4f060bb0f395e9828cf628f493894f3ca8a52a4f633d883ae4f04f6384b8c5a1bf8c564f38f663d8a0ba2eda1214f3e12e1bf8c5631683ae86993ce3d8a0ba2eda0a1869c63a84861670b0a23282c497f20f88462f2897d84bd9fa848c3ca53160a30f294cd81dcf5a5f1cbe22ed83525f160431a88e7a64e5ebf0d487d94c9cdda4c94b1b2fb835e5f142ab2c682a96fbc83e4d34def2da9bed37acdea3088ded1d8c7626735e877a18ebe7af5cfb73e8ec674b5e8f3b19e8d7e8c95e7465f9b355a541259cbd6245922225947872ba87867955f331878f1d788dbe24dfc20e6e54aaf2f5886e28f884e4858aae47591fa4df48b73ae88b5781c61e907841d664dbb611a9da118dc6da20d435b1e986362fb81c283fa45e8d899922df835a2af8ada0338c4633a85021695993070a0fe917859a16a835a84b591b64698dd1f4d9122d287d154ac6861a2967d2d2cbb244047d364487d218e977e643863a2fc8076332904a8d39e051f4d9121f4a5c263795760ed977d1f4d912788952a6379576412a2422b88bb2302863a55a999259f961259886de39f87d2281a50e59c96660658b49367cf423675e236449fde59e9e220eb98de4129f131e6a0a1781c0767815e231f2977d116c45a7a15e0764380fa63a5d272139d250aac2aa2a35d1f2eda1b570bc07635e990e63a80fa70adbaa5df4967479896555ae49655a598f0b49fa155ad56a638557b1f5a369361caee38b8d8555ad56a637967a86283c255d556b6389baa5df91c61f4957a86283aa55a557b47187d22fc807635ea18a03ea2251f4cbf201d966e35e80fa59f407701d957a2ec87d23ff8c06638557b55e9916663900264447d355e9916663901263790021f480763ffa24a2ed967a55d9102664c3aa5df47d33ff80762ed8c0a8fda24a224998e3aca34e63e99126ec86321f4537f46880d64df598f663990d3e0c1963e05907245922288d557b663999255e99066374b4b2d2a1556eecbae8165993664890a63759933d080762ec8ffe664a2422aea34e6eea02d664dbfe01d8ffe81d598f8488075647e1b234f567723c8a3901de49601d4c9b2e8967501dcc9a01d98fe6449006645407763f80766378c9a4059d1d472cf46472a341476c156984407701d8ffe4768e5e95c8c1e8d28b8a3d2a2c637351db326a1a50b3c12e7e6810e0ca82ce8fb4c9b32691da637a22a63f977e6429c2a32651db32698fe01d8ffe409990e3a391da776991b0f29679476d026397990d326cc9a6444d4f0199f11326cd4e01d8ffe3a398fe40898de646991e5dfa3561eba31233593f24fe91c232691da817591f6378e8e01d8ffe3cb91da5df591b63fa496642c3b259e59031e8882d63dde221219e0559dcaea29d557b01d9b59557ca1e2624ecf3a3a31289c8fed01dc0763b399fa55755672e29c2d557d55e01d86da87b98dd557c0763ad8ecd4e6d3520ec93993b3cffe3b38f3201d4ecf3b398de642955e55990165a09f320ef9785559d55e01d86e659d555f63f8ece0f298dd4a9c7a64a94ecf1b6807701da04201da20a01da1a688a86d659e80768594d4f643901a63f46df59882c658440773ffa3f601d86de613867e8928bb68908c063028ae227586320b898e263e8a3e557a34e2818d4e59f957a63d82c25598ece09c83aa87f9781557cffe8fd98fa2ed8c066388632302a24a1f4d84e59e98ea03987d14ffc3aa5574d4f39f967a63c82c203988bd1f4c9d697e8d4d1adc84e70c40771ab807663790261ad98fe664967a64687d20eb977d01de27a3ff86ae63793fe59fa24a64799023d0807666353ff89e86ae63794024ff83c20eb957a153978189ed9061ab98dd889c3aa55e47871e1830d81de24a54a5993641a07664659230eb98dd641d99264446df1b7a12264146df1b7990e1b498de40799111b7c6d263786de646d90e40499151b7d9061b792ed641d8fe88986de6419e0e6469922637622764698de1b8991d646d9061b786ee585a1a5641c6e26469902641901e889591b1b8a27a646a22589ed022889c6d263761ef87b9911882d90e63f901a64461a764398fe4039915859d8fe0ec977d843dbfe64461072ed8c09810d8de63f9923409990d646d9064099919642d922408900a64246df1b886dd747c3ca5a0598f0ef9781647d98e6479026642598f404901664046df1b486de64398de404998d1b7c6d21b798de6e6c3ae59e5993407990d663d77e1f59915662c892216a27935dc09e22b80ee8df8d1503ccb8e3d08d75017c30601780f10c6c0b60c6813965ee24a28e5973331a041659c08a891595b29a807a3eac2563838fa93f0c3463f05953070a1f541bc2da41b59432c78a0e8a6a22564bcb2a86954575159e554dfc86e245937d3e0c2c63a187829824b532458f812d0d00e2be89e62d4a45247c91fa49093062fd8b4296d4b53))) (q (q (ReplayFast.packedGroup 6 0x39f869687594aa0da82728b08ffe4008aca53442472c483d24f08bee95994ce3d8a4964de8b0a3ac94528b586a22d0941e39f8d422a494aa38b993a4af92c241f8dda3e394d22c09486091a62a4fb4a932fba566533883e2f08a922c68e263d68ed667f94d1350d37a5078e7e51486a23aca2d653382728b082b652a4b431ed93c12c4d3c20d79c392bdd01e40494fd0f4d3c20f4a49604a943a1e48b121ed8af63d8802e00f813e3ac8c4e30f88261b4844e3508b4249f86028dd841d2d0cbf24c54b130d7a45d2bdcf622d08af61e4a39a4a18abe23e8eb23138c3e92e8d3923ec83e21088fa08f89052bdcf0a389883e2c48b422bd8f0a3d88bee0f195ea38b91cd2bdcf0a2d08f622fb8af64dc8e2e95993913c2e2722d08bee3d8949e9598f0a4e4937247b936a277a5fd3c2cb422fba5661e7946e3d8949e3c2941652d8e7e1a58b9a46989de4fd4f0b2d08f621e7946e5278b922bea5fa29d8d1a4b092462ce9c4247b94112d0c12a4d783c696a931d2bdce2620f8b110f4d3c204a8f0a50a9ede04a93c23c2942a51b8f622be949e20f82d20d1934e82b9fc250c875a0648b92479942e2bd8b42492944248d924e0f4943e61b940d479d3c22cb8f623ac87ca4c94f0b3c291e54fdd1ee52051e71efa36a82b91e53c2c7be8daa0ae3c251b34fd91b151bcf623ac812a3ff90267dd942a51ba1ba4fdcada4fd5f773d8900e406812a7dd943e88a94417ddcffe8db538f923a565413c3ca4ea4f633d893c28288bb64e39462536904e828538f04a943a82895a60eb93893d8d38e04aa0c250d8f6266393793d8d38e7dda0c24cd83c23d860c33d89f76536a1a64cf998e0f093893d8d4da3d8a0a34e394c57ddd38e536812a83fa1a650d5edf0f2935d4e3d3964e3a0fe4f083b28285bef1e3882551fc3b24dc538f4e3a0c24cf539704a94394e3c12a50e933e663a235473e5664d14b033d68bea2118a4a0d4a24d26ac3be51945ff29a9d9104ac9aa536a49617fa40e17f947604a497f51e8d024f647af52c8e2e53a47030f193b917fc5fe2ed91024f045ff4f0812a9258b021eba4ba04a8b021eb883226a8c3e3138d3a04a8b02493938e1eb91ce1bf804e316879e17f87de20f802e00f8ffe4e5813a8e58a3625f9fee51f9f767b787027ce547f06f93214e5e5aa04a538f3158c3e9298dc52c0dbfe2c0511798798c52c0c12a26a905220c87a604a42ab1e99f9d04ac9aa51882aa04a91162c083c24e393ba4de87ca2cb93254e3d46226a82aa04a91164f089aa0aa8b1e5188b020f087ca4c993892c0c9aa0aa812a2c051170ed8b034cf947e531412b0aa946226a812a2c08f0a2cb93268a64f0b0f2938d2c0cb022be946240982aa26a949e33293ce3c29116710948d445d11689ca341445d24241fa4824918dda4098b925ea83ca4454f0b04ba22e3c2412b51882aa26a83ca4e5812a4e253971f2a2994e3c3ce4c353272fb82d282b87d63ab42bb0ae97a9445d34a4e4924e4e54b132c491152eace2e834412b2cb812a3c242bb19a99390aad46226a82ba2ea82aa5329bee4e342ab2ea883e4d394620ae82aa531949e26a912e2be932671083ca0ef936a92993494c9d24241fa4820f293960ef924e4d2512f53690265314bab52c947a0ae94620aa8b027c1949e2ea90262e489e62fd924241fa48244b924e53c512f518a1222eac2ba5314b0326a94d90aac2ba26a946252782aa51e94da53194ea52c89e64098cb238b932649142ab26a949e20f947a53694c653a89e64098b9a9099246376912e38982aa2a5c3ca4e249b30b08a950aed4628dca41e0d189aa5278bd620f947a53694f221b8b02404a48239e93024c1930a48d91fa8b1948e24589da26c81921f29fc20b882ba3b590ee3898a3e2ea94b1907e3722fc946226a93c253694f240480fa52383ae4e2a4560ed933d8dcc9aa5189baa8dc92ee97a6373518a3722ed8c3e9078f4240b931a8d38aba80b85823ec92a295787321898561907d46226a9baa97a63ef16582418dce4964e283c24cf63574c383b64d2538f0f2938d8d0c3ca4dc627b89e95e98a6c3be0f3931189fde727ac85167d7627b0ada5ed479d1e64ca62732c4a1d52a1ca861898ba9834cf86376a0d188fc3c651451e70f1936126ad1e692589aa88dc3c64e2620b1e7a63109ecae609e51e747994c529bce2675949ab29b89aa53c903a43d61ef8809baf2e2a2c529bca6e51853cf20f88462f2a58d26aca6e26a9461443c1c27f049ab26a933e96a93c126ae0a2479949e84ba1ee0ec831252193ce2458e860af877e0d08f3e2f58a3e2bc838644392fe41e89aa85543130c49bad87bd1e60ec941d84bc6c694260a39259389146e57614651e729b8f6335e946129bca6e84b8f62925a1ed29bcf624e2a12e29b8be295382e129be12e82893c25278a6e0eda20929bcf3a0d08bd62458a6e0e192fe3e3a24a40d94f129bc83e4d394b1258cba628f884e2baa23e47991fe2588f6e29b612f) (ReplayFast.packedGroup 6 0x40599810cdd99640899850b5d74e408973903fc2d603f83350d5d7ae21397b1046c2427f2811a8eea1620d5410f043805141bce9641b435f0d787be8b24d8b0798d897ebe2e229d5f7794690224029aa95fcc84e5fc5db32f18f4276c8fb23eb8daa9b1a389394ce5296e5edf21b89da83a44d37c787ea7bf412704984d17a4db227ac5e6f80b8dae6f253374cd83ca4c35143380812a4505e6b470a201794cb2a3c75e473a38e6239391423fe85aa784c43a4705e03134a51e1354e9f1159de519bce9e19b4b2f2cb812e26b5dd33a3a275002c9f60025dcf90ba54552ed4ba28c5dcb2e08b861cd5dbb27499032d88b823eb433b0d08f3e1df83391b1c6c640e9901769cb662e089815a7c9d204a564b13d8565509c12e5a74e432ec94250cac32a592492798989265f98e41767e3be0dd5d9b03e976562bcb2a04f56e37099df61239f514f7c35a4f756d35b898ae5b45c8f4db99ed14cdc8e766853214d9d15766e08a7ab5c8f77c9dd214f9c8d1bac6ea8835cf711b8e0a92b5cd30288cc68e05cbf31c8eba5285ca72ad8aba33d5c6f71b9b760c19cc5722e15e7a44d770198d7505ccb622da817171fde9a7348526791506741985cd70fdbd679b919a7805b9f6df9d124669c996c5c4aa6c55b236c89e7214f9cc16c8c5121439d196c5cce23ee57bb4369175142ddba5ee850a7ac57bb5ee850e77549c321088462708129603d80e6c59cc61509cf56c5c55614f9e89603de7e73b85467bc57eb603886e5fa5b132b38fb16bbc6da8a7536b2e793696b8ce0a43a5adb6b6a42214c853e7245adb7469df614d9eb114bcbd69b3452b14a9b226b885266c4452b14a9b1614f9ad914ac5121439aed145c52a1459b9e144852d6e7c51679a853e72f451715085461459cad6a0c1ce0e859ff4968f252f0c9162f0595b08d8206655488f00d826622358f73288d395d7cdfa3a899b90f4c3d24c64f53037975d385cf523858ff9508cc9650858d303e98bd5f6c2c21e156532418a2d593ce8e3fb561762f9116585a1c90cad64e2139651045c1160ca57c33008c0a2c890555e7c8622a3569f2cba1090cec9c22718dde064833a3f5565f1db9fad58fca062eb8c0954acba23cd900a1a88e7a38ba0da64e476b1da979e1d797c1544d512597952a0f183aa5f6552b54483c259746834fb963e1a0546f51b952a63446831a686825a7588f29998678328c1d441c2d244158572cc86e6833565f544965e0f283ae54d565f56d83b254c5647320807221453ef4fb964658f965d4fbd3ee615869662353ef1a1963e61950a74fb90a561bcc3294857c73918e21101c05a1015657189836957bcbc626054ff04aa3aa38152d76a092d62b98af25cc4f573d48f56450a3c11c5df1e7b6871679c40270098141534c49a70954cf31b8d5234294af94a8de152ac56276b8075528c0a665c549f32ba3c511edbe211e9ea1521dfde0b854836869a164009a1151fc1fa171534f404934d51de09e17154731519b4951bc6a254a966151ad0c6088818d368cd522578da1514c46e92b544311b814e92b50df3308c7212590dd43accce43a543f119863e43a5163356a4ca330916246e8de150de4ca939915d50ccd5a13a915e431a091474d1d2432818d4d6c08a4d6542f03b942b0038179507ccd62938a4a325a265505cb7e2d7836d504c09e08180ed503cb7e4fdcb5e0dd53ef264817d4f8ccce930937637953972679393930937345290da067452f1439d0d14ad37214b9ca614a9cc914bc55614b9e414dcdcde79485267a9536b2ba9c3d4d7dab64d3d00a6ac53472f281d91cacd5a936a07213a47271ca87254c9c05a08780ed3b4e6167344e3338b8ed1197cada1974d434008e31174cba2350423308c85d12c0cba62c0531f32299594c5c5ae97452df14d9dcd4b0cbae4f8427b2e58279011c04a011529b145a2f9426c55e426528735991910a1c4c60a151e70219c890bbc7ce0bb51cf8bb812924dc16e24d508752881293d8caee5954f0b1ac92993b5cbca57b4e332e994ad350caee80d44db4b784d9304ca4a51c4bef4009b9d2f0cb9e85e4047011a25d2d4c7724214b430ad8e312cece92338a489122cbca2f0a039118cc867e3445b118845a71f846611d9dc9118c46263d847e1229e11118dd9e7668496769445b11584621164b1b00885012c4cc8691e4b032788b512b2d11662f45d308b82167354313115820e16f9172801a08e7e38c1276f42471e481c68e6412b174812a0c493968768f6204a824692593962b2949e2c0a55238b947d2c0e5522be901a2c094824dc9c4249292362ce85e65054b0397ea14627783b24da424709194c52bdc0fa52145d35188b022b2812a3d885d229094cd174caca4e5812a3d897c63d68af617483b629093452c0cf623ac8aca51a812a33283be9524acb94393952a4e54a51443d32aea02d091d47604ad3c204a83d20919baa50d424792583d24f08bee3d88b124dea56653382461e792865078abe)) (q (ReplayFast.packedGroup 6 0x2788996141813675d85961629f6678e8d5a333a29646e8de504ddeb236581360d595b61bd9e8104dc2120818135365d5f23659a01498d262683878264f41377d19c2604d8a391c1db626da9dde4e1439f18183690c4e46a78e411b0c4834670e81190b4c26e014411b0c4834604689e242e812a52f836a0dda1de4e1a6260a4805206a817313c8171046c3120d194d242ea636071839e2b582d21c1a19e27494be531858204692ce0da54d353495f268081e687d83c25cb54d318d94d1278ca327d19a4e57c89e269b552369381be6a854d3693a6be6a84f533d4961e038960d3d4c0da3d4531b69480fa6ab52ef67680fa681523b2d9a559367deb20889d192c3d23a62f435757d832b03e95d50c4c312925832a534863a0c4a4960ca94d236783562c383ae5484b0f58983aa2c399d656f4b0f03e8cca56a43574bb9a8a2ec931a8fd8c065888ae26729f362c383565b186a254a9efd5b1d8065fc981d0d5c3565ed552b1d98f3e1a786b235252ef2eca3f630199ca6344d9f0c4a4960ca94d236792ee0eb8312925832a5348d9e54a989a33299e14bbd4d24bb8d9d589d6c603e96d94bbd2ee548c3b65488cca5bc552354880fa54552ef54a96c5367d6222ec8f423eca01e32983d28fd92ee30192a26728d9e7cd9f525f58d4a0f0953a8d9a1de04aa3468efa3ed588cbb28fd8c066729621534d82a5cb83ae68050f38d191410cac31243c863a0c490f292583292c3d80a609884e5fe432b849a2422c3993639096265b8832a0eaa5a61b488ea0529f5288595c90cae1268908b0e64d9f36390a5a62c386d223a9eb2052832a5349f515b8e5a68339eb1589ce42969a24284986d223aa0e943cc31295f982a6a880fa6934313925831258996e243c98295b8d6260c490f269380fa18d9aa14e1cdd27ec9f5d43ce1268908d7a2aea0d24e19f5e43ca546608909232b96e1608d0f2424a0d95ebca3a7d1568b3a3a1fa77356270c497ae67d968a60a56237cd9622589884e587568b8d4a3f664d9f36600968a7e89f5d5fdd7f621398215a2e36604aa2422ae8bb66faa35243ca5467d48c420dd8d4a0d2a3be98996892a6ce2e2a659f767d97ae33283ae5bc972d67dd7ae67d9a015ebc312544989a5eb8bb66faa5da0f0962d5ebc3ae0ed97ae67e9521626d5128fd989a8499936634589b175952b8fd8bb684999366fa9f3603ea5c9175d6c60ea95a90c4c31262685d68fd99f683ca2422c89842606983a60f952a58b60f333283ae5bce3528fda24264d8b227cd96f25c1884e5c959f78d4a3f664d99d67cd8cca5f559d78d4a3f689099362c89f3667599e221399f554bc76654b58d35f59f35605cba665b476363498161d89a1983acd4a7d458d35f798421d997bd605c7721df999d175d89a0c4a3f62eda09a2c8981663497de610983e60e97be1759819634c0fa68483ae5cf56e37d4814a35296e263460db96c9f51626c312626a0d37ac8836833c6d28d48bb68908d7a30288ea7d48d4a96c80fa62f849a121846e7099df64799e39626c3124e19f5e7aca3f6424a12635e993643c814a7d49c26352a5b2885849a03e9899605d70260083aa57653878fd90928498d7a64d8d467cd9f527e8a5b10c4d3866058dd220d88321f7836a1869d1a7ac850677d856201b857e15c9d760c49e39605d3867d798167ec60c303e9aa17ecdfb26a9581720d98b215b538754493865308dd214181ee7469eb26058a7a7cd807250d856277d8d729839f5212192de44c9126431916e3dd85be75d87f267bc57e7c758177468dd2765806a50d856235c8dc63298caa7da9f3629a99ee60583ae5c7543737485066f08cae79ca44205694367d953877d7a0c27ec94c24e157ff0eb98294e1df5e746856e66f9f3625799da4e197fd7ecdfb263f60c35cda16a60c60a33669a5d2eace7a3cd8ba95f5d7d65f35fb33669a4d38cd7423669701350cd4283c8e315d7da1636699dd394d9d221399dd13fce525d78bc67ea9fb29b184fe299609f356a0930288cce10b9376378608b4079aa5821c86e57860433519ea125ace2625a5f7732ba441774ce7e0aecba20ae4de73338de53d7c9c28f344ff3d784fd5eacc6e93c46831f786812b1cba25ea465f2b1865d64adf7664a598b15fa32d5f1d03a77443d340b83d1591c95e5914e8b3a297c54b7cc7a4b7404700c80454a0c93a66248c730c88c52efce5a2ef425b4a082590aed01e0ae4d872e88d850b3c83e0b3502b1b890295ead01e5ea5ba3400a041472d1ca29640d31f780d15ebd52629095015e7c1fa6e84aa32a897ad3d5c842211969d37ccf5637c4aa32a88fc92eecbba5e75c4771196893a4cf263c88e9234f5a8b1f68ee27c75a8796e99bb45099b94dbda8a4db900a6a1607340896012a0ce961ae8f29291ca462a0a0856a2d36e6a2603b6939022696603727181297b8cdc295559970f983ea16659878208dc9660c12a06b57af2f5a2215d3c8167b840f7345a37e03d43370cd900a) (ReplayFast.packedGroup 6 0x45c916a3f9a03e13a8c163088d0d0d7c4960d7415f77d9ada0039f36015a3067d49d1a0a588da7d19eb208a84864b7912645b85c5015c00e7cd808a32a829601599be7ac83fa6c89d1a0a5808a0039f3632a805602599be0fe9e720569c267ac83da086848a0f8805a20f88920579f462359f5205e90be42a8a7a03b8c720269f6a17ea0290fecd72157864a375415f70980560039f3666f9eb205783db124835f2d09efd057dc267469eb20868296224815e45d85c5015dd1a709805a0a5889277d9eb26b6821a120805677d83fa746415f01690c642b885a05e40f301691da2539411022c00e7cd883e0a59d1a7d780f2236808a0d79f4605783e232e99be1229eb208a95da04184e1057df5e7469df6154856e63a40f37d7800e7cd883e0a588927469c2601680f20f8809632e99be1229eb208685460579d760f69f462359f521268c6e73487190f6dc2674682960039f367d780f27ac854608699be01683d91c6de3a03184e30ada029057c00e7cd99be746805a05791d90f6c95a063815f42f90e22958b420ad9efe0579d9503cdc26016889277d85527ac821a1208b12015d13243190ae50b400f0a59d1a0038cd27ac86ca7d780f20a5800e2248cd27469eb21b29f5e2d388f27d48c76275807220e80562fc9bc279c83da0568aae2e584e275d823e8de9f663568cc293291624568fe6805925e9318d062158e821258e2a46944e331d815a2ab894a2e580726d79b663dd90be42da08e805a03e514885613aa4ca1389e3a32c8d5e7d9924216392221c69f1d2d3deb27469f4603c8883255822a01c8b4e0638c1631d90b67d4a03e71ea46279c46cb224835e320964615189e22208b4e2ab81fa4a29f460569d761b29e71362df66358c1a679c4cd30039d1a01c829622480562fc9df63249eb26b68b4e7d188f27d492de121913244d90c648c8f769319d767d9823e8de4b4f01c822a255a2560634aaf01ca01a21446cb23c85867d497aa7d9400f0a588927469c267ac821a1b289e27d7800e03cdbc27a4400f74682962249eb2709821a01c80f27d4849a31d8a7a42f8f7605e9d76003815a03b9e7242c858648ca4c67d94a7b1268fe642aa4c603b94127d98a470289d761649e3903cdd1a0a59eb22249c261b28a46275821a2789f5e32b83e201c80566d89b5e6d99b6a6f0943679c8bce056817a42f90b6805a03e918a4ca3058d5e3589f6621488563358b962b98cb249092464888d1a0cf837a09c8a763898fae2e0a0ca03c8a124cf4a472249c2608689e27d780727d1895606390be42da01680f8852305a4626f09e71278c072151895e47496451b2dd1a7ac821a01c9df66b6848201fa1a244c800e93943a702383690a5dd1a7ac82961b29f36815a192022a30677d9ada9809f5201b92de44c90c63dd83a675d9f4608fa1bd246c15651480a64dc48e308f81411c1de72056a4c91bdddf632480721c346cb1c19d1a01c82967ac80562fc88e26f09e726c886f67d18a3a07b94361b283691bdc15a01c822a0e986f642d9f5280f837e9329f65238dd1a01c9eb20158bf277d9ada23891324318f7675d83a690e9f450e9c22a0e9818d238c07e4b784521159f5278e8c964ac47071c19f467469f5e2578c827ac854601c82960158bf228e81ee08f818e75d90be42d90ca801a03e422929a3689e727d988e20df9f5291a857a78e437f335837d238dd1a7ac9f5e151870e77d47077469f5e2578c827ac854601c829608a86fe0639f6642fa01659188a67d48cd663a856e0dfc4c283b42972389f360df9c267ac88e27cda05677d84826b6883e1c19d1a016821a7d78b1244c90c63dd817a75d815a79c836a64d83ea024829606b48e37469eb270988e22469f5e7d18706016821a0158bf228a89962789bc279c9b22056817a42da03e433a4ca7d989be75d809e06749e37469c260169eb277d9ada1208c927e391324318f760729d75246df46016821a0158bf21518c82257818e42d90ca433908a3689f6628a899626f9d76027815606748e32468705216c00e4c9470770980562fc87065eb47fb126821a91d9e7201688ae31da4c6734927278e90ae669857675d47077ac9d1a0868b4e576460b2d886091bdc8a61bd46ff063a02693c46f72558c7691f46cb189a55d0dfc85a0dfa2450e9c95a2559f5e6599f350d7c95a2579f460b9c8da7cd428b3bd80cd069c58675d415f0c18289046cce283b40570468756015811a1ed811a015a0fe1c189e226585060e083521bf835e1ef8d8a07984ee2d983a675d9e720b984e2057985e456915e80190da069800202780a67099e3a93e813a7d4840a1fe9df502bccd202b842d0d5caea2ab413775d81fa746405704683521bf9b6a1c1850604d81ee7469eb213b999a5749e7232b815a495915e431817a015806a01680727659c267cd984a17e8a7a238848a4948a4504dc11a1c1a62a7ac89325448d9660a81367c7926241b86ca13492ed04ddeb23658452046870613b9e72))))) (q (q (ReplayFast.packedGroup 6 0x25d9f36746807202b808632b81521419b2294c841e7d484a678e818a7d9858675d815607e817e514418b01780ae0188cae0218152141841e1299e3a114800e74689767cd80727ac893a0629d7605581fa930817f053817d062c05e02b806232b8086054850610784ba7bf84a678e9eb26c8823e0598836901857e1ec9f1e13486423679581054c06202b8cae01780860039d1a25d9f3601c9eb224e81527d98d660fe9f5231d83da79c815a0628aae42f889282383fe78e945275d823e26fa1be6ee8a350ffc0860f880ba1298cea050858e28294fd0f6c05e02b81527d983fa7d4806232b80860039d1a25d9f3601c9eb215785861079d761298f765109e39054c06202b8cae01780860039d1a25d9f3601c897a25b9eb224e9b626da80ea79c8d72157841e11484ba0f68726140857e0549d7607e818103ac15a50c40af018800e6b69d1a25d9f3601c9eb224e86f651a9131018deb2003893a7d783fe7d48c6e0189f46746854608a84267d980ae78e846e331a46a03a8d61109cc6e5ea86fe4a280060b9d0c606140af7d79eb21649d7615e9e7289f80ad018df5e0ff9f5231b9eb2018805e003893a74685460b984267d9842e78e846e33180ea79c858675d81fa91a442f02e84a694491e61c2863215e8565109df5e003805e01883fe74682e67ac85467d4893a3548cc25ea927a4a2908a825a03e48b90c645e842678e846e514a29243a8de21709d7679c876e67b4427021800e24e80ba12984060509d7607b815606142e70179eb21b282e50ffc0620f8805e0038ca294c84c215983fe33583fa35f898620fa4328ab8c66392958a2c5925a1868f250ffc06201784c232880860039b626da9f660ff898690c88e634f8d46231a43656243ff7d79eb2746805e018a53214184c23288086003893a23c83fe78e8cce1019d7605581fa81f818611990ca7bf908a187a4f231f9f69101c0b223843ff23c92b10fec8f20df41a77d480f3746822a01b92da4b740eb355a2b28a540af3559ffa4a640637d79eb277d800e24e9d1a15b806278e80ae7d484868028d523559f6615e9e71018c06e7ac853a321800e24e8456118912244c913680f90c64229f9a01840af0179df601b9eb214e8c86003893a93e84b6613847e7bf86561949f1e7b6870e448913244da03e431908a0ff80633dda4f2362405f7ac800e24e9c26018805e03c81a67d182367469b2202b9f5212688b203a9d7615d840678e40eb016815642999a502bdc260039eb2018805e03c85060699f46746805a6c8823624e9b5e6d98cfa0fe9e3a028846a10b9f664a1858675d824a055817e42f90b682390aa43380ae109932603a819e26c89e657fa18657c442f11a80a20039d1a016823624e919a44f914a825899242b916a05f9326173815622a9d767cd857e80484be13443fb35c8cae0f88ce212a850a8a9a012270a40615c8c6617d9dca7ff8981069c50632b83e2003893a25d9f367469b22019821a35c81a67d9858675d809e055817e42f90b680590ce3539f52335819e265858253f41a735c800e746821a25d9f36019897a24e87fa7d491920699e3a028846a466913e452899242b817e03b80ea05488929018f4e3eb862676583067bf84be3c18d45069cd724648cae33884aa369a2a6814a40503cc05e0189c267ac800e24e81a67d18236746805a06390be42da08e42aa03e0fe842e7d4849a22c932603c8a4510bc00e018805e7ac9c260699d1a016893a7d1823606390be82390b680f83fa1229e729188c221429e3a028846a10b450b3358d6632b83e216484aa45584eb7f184e316394fd122c05e00380627ac9c260699d1a016893a7d1823606390be82390b680f83fa433855e161909a75d824a15e8f66027815678e87d211a957203c89e606743fb7469c267ac9f664669e3a1c19f667ac9c267d18236157857675d824a272899e55b41a7003893a25d9f367468066086818e42f90b6431a08e80590aa80f91763539f520699e3a028846a4669f661229e729188c2210b41a774689767cd83e224e8ce212a91523698892280885204a8c16322a4627da9e7235c9139017c0627099eb2003893a7d79d1a0168546086818e42f90b643290c6461a08e42aa03e42291767e69e720fe898632e805e7468546016800e24e821a06390ca42290b642fa08e80f9f9a79ca46615e9e3a11a9dbe069405f7d79eb27d9a4f246697aa3068c7e78e9f527da8ce212a861e189861234f9efe7659eda22484924a7805d0fec93a15183fa7d9848b433821a016858675d809e055857a78e846a03a85be0eb81990fee4f246697aa3208c7e78e9f527cd9f6a33884aa02588d63278e6688643db7ac84d220a98dd018dc267ac800e24e9df601884827469ada086818e93b90bd0d7dac666f4297235a055057deb279c850a81b408b0198c76504a37e93140574669376379400f7468296224800e7cd808a32a80564d688da8c19f467d4815e0fe9e720569eb208a835e7a485c6) (ReplayFast.packedGroup 4 0x431a03e45d9256171845211b849678e9efe02ea51216386521c5415332b808615785861079d76129831103cc06e03a80ae7d180620179eb294c84c21419156746889223988827cd406f6b69df67ac806e7d480ae7d1800e24e80f101bddf66b69eb2003805e01880ea0549e3a11580ae7d1893a01b41533358c9635983e612d915616484e903ac0ae7d180620179eb27d989c203a85066b69e9232b808610784a678ea5327d483e24269d1a08a815275d899e246415302c8166014a4060d885f23d3857e1cd40eb02b9f467ac9f66003893a05480ae7d980ea057806232b805e02183e2270800e6d89b6a157909a1078bc640a84ba6439efe7d38f9a1899c0a435415f02b9f46018805e7ac800e24e9c7a054de723569d1a918822a05682e645740eb02b9f467ac800e24e9df60699df602b9f467ac9f6603a9d7608481527789e39054c0ae7d19eb277d80ea75d82127d9805e93e815205785a611f86567bf41537d99eb275d80ae7d1899e084800e24e85727c79d1a055818642d90c6433922e45d81a237a877217240eb02b9f467ac800e24e80ea78e845601bdd1a01b822a51d818d03adf667ac800e24e857679c9d1a01b80e902bc0620179eb2003893a)) (q (ReplayFast.packedGroup 2 0x832912902bc206171406f05aa2c5018c09e082819d017cbca5aa400f7ac805e01880ae7d180ea01b808632b80f27d4800e141841e11484a612e9e3a7469b2208a858675d9452825916a1738582134400f7ac80ae7d180f27d4806e03a8062017800e24e9d1a08a815279c815a06190b6) (ReplayFast.packedGroup 0 0x54c54a15b807503ccd5201540eb))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,7327705597223432),(3,67174460),(4,26757124263),(5,12675254495530024),(6,775953399111605554180),(9,7048439057683078),(14,17556679805063),(17,53815435),(21,3912760048242185),(23,17208109275802),(24,9505357214520329),(27,53827211),(29,45154860),(31,20075359784997),(34,1025688345957397175817),(42,34426681015),(43,10699422285438473),(51,2273100658525699920039),(52,9981535748639),(58,4620603913292317858),(60,3912966206672393),(61,2165427133384499209),(62,8812358572575),(63,14868143219335),(67,1857399057796242674820),(69,12664957903493),(70,16038525750949),(71,7754882539406481),(72,44380805),(73,8176609665828997),(74,105667),(77,9016974616060433),(82,13766483845257),(83,151309),(84,61950081),(92,29707541643),(96,701860531191229453316),(107,6836920374337156),(108,14321486209675),(109,6838846670840452),(110,44376711),(111,15410374416960),(115,6836922119429764),(117,7296518382493316),(118,3970641080187719812),(140,54534665),(145,14250884808337),(150,13357128957589),(152,8601641915870372),(155,93843),(157,7519155002404807706),(158,4511584128113225),(159,18973426985476),(160,14315832778760),(161,16040811896969),(162,603147494940973182381281447),(165,16039743163045),(166,1182624660796196881248904),(168,109209),(169,2328115997146575047184),(170,50675350),(174,2256065243031828024),(178,7189647026187674630),(179,3627838087874552458),(180,6838365628992644),(181,2347284017547558027800),(183,1922197201079376878724),(184,93238),(187,34273584263),(198,6520674013221508),(201,6907566392113193),(202,2069715348913343446544),(203,406647532196763038366969139780),(204,4186426006743361672),(205,4584539100799074870),(206,984165112332262958710294),(213,2616245391560315414),(214,6802426153476663),(215,9024618890365605),(217,6838640511356036),(218,148),(223,16455280183945),(225,7516303142908367898),(228,10066995192540174),(229,21381065870),(230,30255718093),(231,94899),(232,6838846670838916),(233,84613),(244,34291965153),(253,2051487103507484191878),(254,16455282543241),(256,17626476948152),(257,7367300248048260),(261,59091664),(263,15691170269828),(266,34274623129),(271,4187377981426866377),(275,15829951401606),(278,15967658264617),(286,8172128239112743),(307,2300987368114045144226),(310,7473476685623465),(312,2365496931657792966306),(313,6849983777411741756),(319,8989428475852450),(320,16105367230090),(325,61953069),(326,31720032301),(327,48575113),(328,7048439730082438),(330,58545197),(331,14680278366460442),(332,32792176685),(338,61949997),(339,17412108402321),(372,2310249386641492024),(373,3681703160083152927),(374,27015847047),(375,21043474884114),(376,1182775521852833964088),(377,50689719),(378,157513921144741622433232223254),(382,32936921749),(383,4256613390003505724),(386,203),(396,8739491302920748),(397,67236545),(398,66450145),(401,219935),(403,5588936221332884502),(407,8107686178672279),(408,17349448419500),(409,25549696675),(410,195449),(411,8562883862291606),(413,1163494918183321801921668),(416,8738253811253817),(423,1182883750150548782136),(426,4566420599288202402),(429,2143357926891024847368),(431,34410426025),(433,34290893495),(435,65367705),(439,3284683118814965783),(442,13285581990033),(448,7894720860140049),(450,17625667169945),(452,17626477220583),(456,17137095488148),(458,2001149307240846345),(459,25550480554),(460,129684),(462,34274628767),(467,6849983639559897645),(468,34290893499),(469,115387),(472,17480565734463),(474,4474127651742712383),(481,785376304128700459016),(482,4477021452532756),(487,50687647),(491,17345813475957),(493,49114783),(494,1182883714622579308063),(498,93855),(500,30244141100),(504,33885114028),(507,49901633),(514,196477),(535,57767445),(536,15695473642116),(537,15696547383940),(538,23376993233476),(540,17412108389508),(541,129557),(545,16383071558791),(546,3680294132850376216),(547,1163827537165161588668051),(549,34410429497),(550,293118359199224309131521044),(551,1951427610150745149837846),(552,14588952198673),(557,1550128205238847148428356),(559,558200063828146558086152),(560,8883537141147848),(562,4439755275993715350),(564,2273154701721233337481),(567,16383207117454),(570,16040818209448),(574,8177644760539791),(576,15970888681608),(578,66976449),(579,28639315078),(583,67207737),(585,59091601),(587,16386830994574),(588,67207867),(589,27702433451),(591,98999),(592,17626477223095),(593,34291178679),(600,610339731838715503605279),(601,577126495305366597022732),(602,4421872182921302540),(607,13770111906409),(612,201485),(618,8739150377304607),(619,1996074709655453241476),(621,1015996634260212034577),(624,62496963),(625,14321487285390),(627,16383207115918),(628,16383071587470),(632,3840053633884173),(656,16808968735),(662,34426185964),(665,8918513877615778),(667,33476151413),(668,1607637500245367379241492),(669,11970670340647444),(671,32935873173),(672,17143959761079),(673,30254925989),(674,127701),(675,16796599290004),(676,7894725453447199),(677,26212352577),(678,6867998037942250040),(679,17622442811081),(680,1000377853881888057104563226),(681,33885114060),(682,2310249455769659924),(689,13378667591008827),(690,8953903049671208),(691,17273598334602),(701,4042416295539687455),(704,11689812091492881),(707,2291438679580091633695),(710,16105367230085),(715,3826349694823768708),(718,9024341457063577),(722,66437791),(724,6768205724679711),(725,7786519121491432474),(746,605636534120277048601148),(750,2301023187322036889732),(751,2365749660863051690146),(752,1948551218833166868),(763,2292234987869616190),(765,12393708111573072),(767,17622442815696),(768,30256771280),(769,34418833609),(770,34418833616),(771,34418831568),(772,4584538968477758618),(775,34426189044),(777,8670640303840903),(779,310085877799219447712748094),(786,7047339814490758),(788,17350658479828),(806,11971292036370964),(812,24206461151824),(818,13213634720287),(828,1182883750152150728217),(831,4402417356131045948),(837,24755145314344),(838,213845),(842,4602520039787431074),(843,4494115958587740834),(848,2292234983700730413),(849,33347178664),(850,8739490763428382),(861,2165426927223971337),(862,65389249),(864,10351223251427879),(865,1182847685273247051831),(868,1876493624795238932),(872,6561154026616150029),(873,17074301029544),(884,33885100204),(886,213885),(889,25166254480423),(890,49156775502),(891,34426181787),(892,9024753373904034),(898,20280848437264),(901,17556413734078),(903,59091610),(904,17212950832818),(908,8880500969331224),(910,11442425605167148),(911,9016975707627537),(912,34016174273),(916,7191381593590336),(922,2183831177381321289),(930,17419647444658),(932,2365677427347557544104),(935,3752770632618889767),(938,4566349675407170210),(939,4584398230452530326),(941,66976505),(947,2365785690005681306786),(948,8598475693645836),(949,27971129517),(952,8949636802314815),(955,8777774769468054),(962,13081306802824),(968,17625670340792),(972,67236577),(980,3608801554493612553),(981,62490254),(983,4294759441364491396),(984,1182775522678407211540),(986,4439367835568381575),(988,3970004594207298694),(989,9432784883685892),(990,13449243308617247),(992,1172956300338697876497),(995,26267918565943),(1001,25681021071),(1002,2237908869945502212),(1006,15829951401615),(1008,55918233),(1009,13449243308649582),(1010,13449243308649534),(1011,57750681),(1012,13449243307596862),(1013,13449173917031486),(1018,17626477227246),(1019,17626477227198),(1020,4620674419198098594),(1021,17626476174526),(1022,17557085609150),(1034,9024618753512098),(1043,6874167928699929),(1049,24816333901840),(1050,7081983121665035268),(1052,7154040715702963204),(1053,29175936695),(1054,7498148007314492438),(1055,211839),(1056,17626478009534),(1057,31734471363),(1058,208749),(1059,4638477367076555926),(1060,67207849),(1061,4475677004567760008),(1062,33885083301),(1063,34022746348),(1064,21380014731),(1067,207625),(1070,41755271),(1072,1102436881185352412123286),(1077,2310120247737564354731),(1078,207631),(1079,12674429056479793),(1080,203541),(1081,11565311006345),(1083,7732335187937758230),(1084,17556010027181),(1085,67239617),(1086,215833),(1087,129749),(1088,112799),(1089,33461973652),(1090,211743),(1091,41757841),(1093,8952246255809064),(1094,34007774903),(1095,221983),(1097,201509),(1099,17072546185793),(1102,8777776389260450),(1104,17556010027170),(1108,16317849112744),(1109,16455825723560),(1119,17626208790753),(1120,220001),(1122,26946637682728),(1123,215863),(1124,17349179200172),(1125,27836909713),(1126,20218437193225),(1127,213819),(1128,5911824375046506504),(1130,17349177612459),(1131,14252096437905),(1132,34288006815),(1133,34289608370),(1134,208751),(1135,27836912273),(1136,8989294401258658),(1137,59087561),(1138,17626207217324),(1139,59082385),(1143,215881),(1144,8883521541429865),(1145,13766353039497),(1146,181069),(1147,105147),(1148,211791),(1149,188269),(1150,217935),(1152,17626207205563),(1153,17626207208123),(1155,4256187252598905352),(1156,66123800),(1157,7444104811786046486),(1158,7588219999861902358),(1159,7516303143849202714),(1160,7444245549811274778),(1161,6867784797507851290),(1162,295536007888346133676176406),(1163,199535),(1164,208745),(1165,215929),(1166,251),(1167,201589),(1171,34291943071),(1172,34426185915),(1174,8777913827689634),(1179,181017),(1181,21035958691349),(1183,15965241806889),(1184,2189765549419765469756),(1185,17349448422060),(1187,52784793),(1188,6767926818665001),(1189,4582213068229726239),(1192,16455824414892),(1193,14663337460895),(1194,1016519721563463126084),(1195,3970004593400947337),(1197,66962113),(1198,6838365632402564),(1200,30252802692),(1201,34418830032),(1202,4439367835568378503),(1204,34008024198),(1205,17072550654041),(1209,605636534121101682309176),(1210,2310120247737570400922),(1212,64073941),(1213,605636479971047367548990),(1214,13081444705449),(1221,13213479754281),(1222,2347211963526798688287),(1223,8536936703509),(1224,7191378381820492),(1229,7894720084738576),(1233,7473408101683332),(1235,17350628015681),(1239,8954181138575425),(1242,23380213668425),(1243,2347284021679183145025),(1247,5005534751367688),(1251,66422459),(1252,1025200829231714276358),(1253,1025254872427242722310),(1254,6062934520283692),(1255,6872793539172377),(1257,6766068979761182),(1266,2327141174671534258206),(1267,27567425169),(1269,7825802248399991),(1271,1783395486920488067628),(1272,3912760045882895),(1275,4474338759325807144),(1277,108186),(1279,3284682143588957721),(1283,211),(1285,108180),(1286,7473339381654148),(1287,16455825729186),(1288,2190144353389540102294),(1289,15970754441873),(1290,9432437527678468),(1295,10351222444548647),(1298,7261750340919872),(1299,15489719178436),(1300,20217631886863),(1301,3876132708717076),(1303,2688657583746099768),(1307,4473986226239861292),(1308,8318019688487437),(1311,10699422285438477),(1312,8954181155095104),(1313,59060790),(1318,59078292),(1319,16317296233608),(1320,4229353627995663),(1321,6903811391202546714),(1322,44648577),(1323,24824671687782),(1326,4295322534408691854),(1328,213),(1331,2274043979364617256),(1335,7895689151455887),(1337,13763241590297),(1342,8916931445363899),(1343,2365496931657792978082),(1348,15418974089360),(1350,2300806873320189403272),(1352,8741144854839360),(1355,1718398549105181473808),(1361,2346092744527199895056),(1362,34016178369),(1367,8318657665536657),(1369,33752987833),(1370,30244114476),(1374,66928273),(1380,2069391583973744081453),(1385,59078297),(1387,1182847685960446284344),(1388,16247378778769),(1399,11976244269723733),(1403,17413998744772),(1413,4475465418103915048),(1414,30253334161),(1423,34418826957),(1424,2291601445794934246038),(1425,22279759104525),(1426,61986477),(1427,17626477228734),(1428,1097585044657032853004424),(1429,125605),(1431,1173569424516829970999),(1437,8213379964543113),(1442,2365785796659521099920),(1443,31998188233),(1446,9024754719489166),(1447,16382399448718),(1448,4546042442138545183),(1449,30789702829),(1451,4295673070035752614),(1456,6795940444041697372),(1458,6874167941038105),(1459,6849983639568040508),(1460,2347284020299424890904),(1465,14595412521561),(1470,4617676165975398925),(1491,3429218514818857009),(1492,3284542377976165928),(1495,8880506338050093),(1511,2363746079900447283720),(1514,12814753959548972),(1518,156431),(1520,8954178075467968),(1521,34290900673),(1522,27835835019),(1524,112779),(1526,785376304132727777288),(1529,30254930577),(1530,4042487011901214238),(1533,2328115853520171993630),(1535,15414394389017),(1539,31723647021),(1541,6849983777409636924),(1556,50672264),(1557,17626208529561),(1558,16317976498853),(1560,59063956),(1561,4620604463048131746),(1563,31870261420),(1564,31998188167),(1569,4041992231683391528),(1571,4620603775853364386),(1572,2346201177255962234911),(1575,8954168253661720),(1579,4493230702328089732),(1580,94885),(1587,8883536067401896),(1593,3319439424399356433),(1597,17073763340453),(1600,34426185931),(1601,295422652519701086927598612),(1602,11840176543775),(1606,13217264878124),(1607,9024616615481512),(1608,13217236532761),(1609,58753567),(1610,17488628777089),(1611,4620462897025347720),(1612,8883530000286272),(1613,28507738309),(1614,6777926045398510136),(1616,17624188952265),(1620,41759377),(1621,7328118302055433),(1622,14312722932233),(1627,6849983777409644604),(1628,4229353627995654),(1630,9021589058302608),(1632,7259132839403140),(1633,2328567203056293861530),(1634,8988944883603087),(1635,49102489),(1636,2996169743511343652),(1637,49890958),(1646,8988952414484130),(1647,28507736741),(1650,9024613790093509),(1662,66974433),(1663,1211226843013882478948514),(1673,15902035250318),(1681,6849983638758520365),(1696,6838846670840964),(1697,8988952682919586),(1703,17553716247736),(1713,34426189013),(1714,41461790),(1715,66401428),(1716,66401433),(1717,58542125),(1718,34402795565),(1720,2001853751805103632),(1723,17626208522433),(1727,8600337578502716),(1728,3104046132817582110),(1730,3356741605425482884),(1732,2365749202912829068938),(1733,16036109568655),(1736,17615036637741),(1740,2310249385299310100),(1743,16314620021413),(1750,50688129),(1761,57750549),(1766,11840168155167),(1767,5304618468047348236),(1768,6777890861017760281),(1770,115359),(1771,128717),(1772,34016166569),(1775,8989431160199842),(1776,31863166629),(1778,8989020060222626),(1779,67238636),(1782,7444104398663094806),(1786,34290909916),(1787,50689720),(1789,8950044011315728),(1791,129695),(1794,66418324),(1802,30244100126),(1803,7930528442400812),(1805,13449243309403679),(1806,115354),(1807,2715964798449518404138),(1808,12393708110519885),(1809,3500503712831706244),(1811,2291601657314299973782),(1815,34425111223),(1819,6484113213108748),(1823,13491852304429),(1825,15964957604397),(1826,4620286972865344048),(1827,2347284021679183145024),(1833,16386434642598),(1839,4546838281604623),(1853,3698763702738959),(1854,4403688672367798284),(1863,34284602043),(1865,4618590962878550540),(1877,1182883853432964804127),(1879,14044990863981),(1881,33484286660),(1886,2256100635178203156),(1887,9023985899595793),(1890,8598475693652016),(1894,3031986892741581352),(1895,7753916163367561),(1897,33743280836),(1899,44648493),(1900,9024756732232866),(1901,31181557805),(1902,4620604464116370574),(1903,20217226874383),(1905,3428587610832396329),(1908,2256062972603166775),(1910,9024343486066841),(1911,4620602948528993964),(1915,34425127632),(1920,2365749696323234647176),(1921,4620600400798632580),(1923,34291970750),(1924,4602518591435525794),(1928,9776435044872),(1937,2356454088155114849422),(1940,9024343486091465),(1941,23376050819604),(1946,2365785690349556040866),(1947,1211282345517047767194274),(1953,4403688672367792176),(1955,4401996041861255728),(1956,17615036643373),(1957,129787),(1967,8950050333473947),(1975,3665026476184084),(1976,17626208508589),(1985,15421669438041),(1987,23380216818196),(1988,67207863),(1996,4620463863264015013),(2003,9023997977327673),(2011,33347178691),(2012,8882572779423404),(2013,17349448407205),(2014,33876706988),(2015,8881053409519693),(2020,17557083487415),(2021,7261187830225472),(2023,49888918),(2025,4566173758381447842),(2026,4566173758384342178),(2027,605636533943530016765972),(2028,8881882354735712),(2029,34418825929),(2030,17626474054331),(2031,15489718391438),(2032,41757838),(2033,27836912270),(2034,13904193068171),(2035,7048441742037636),(2036,620167079386043755004522658),(2037,13353362459780),(2038,15489719176334),(2039,59076249),(2040,30256763537),(2041,217929),(2042,1182792796278001277466),(2043,14183645126737),(2044,34426181780),(2045,34426181819),(2047,29712021170),(2048,27295045803),(2051,55930521),(2052,26486067365),(2055,34291968225),(2056,13353360888966),(2058,7753915220167812),(2059,17626478013678),(2060,201523),(2061,14320815146638),(2062,8881882343446593),(2063,199467),(2064,8739490749249584),(2065,11548799724179985),(2066,28506688165),(2067,9059458193916095),(2068,17626208516283),(2069,27432946341),(2070,34418833561),(2071,9024756205596856),(2072,34284612289),(2073,32797451427),(2074,3027142627266276913689),(2076,8876374710583824),(2077,34284603067),(2078,2365369486836025825865),(2080,8354875116201114),(2081,14175558733328),(2082,8881872275030081),(2083,203559),(2084,4440872982695433),(2085,199463),(2086,34418833624),(2087,4440864526978569),(2088,8950866228075053),(2089,78469),(2090,17626208522393),(2091,49888921),(2092,26268053304887),(2093,17626208514231),(2094,14587881891905),(2095,620167079206041196209210530),(2096,8741134645893663),(2097,34021169307),(2098,8918925657080994),(2101,33347176104),(2103,5931036075014788122),(2104,8670227180917398),(2105,1118157804029904973844),(2109,109210),(2110,66940575),(2111,49102481),(2112,1792258112351080090756),(2113,67224272),(2115,23127193644),(2116,128660),(2117,4620604802744283298),(2118,2365677075780592038050),(2119,34425127644),(2121,67224265),(2122,13378874284209709),(2123,65372855),(2124,13449243308358715),(2125,17350652953271),(2126,23932512403),(2127,13449243308357151),(2128,9895621727677550),(2129,4406374609231892),(2130,109215),(2131,59093200),(2132,8954181163516600),(2133,19661703626254),(2134,13449243309407287),(2136,6836922120737924),(2137,605635974511324186832409),(2139,4510276845343252),(2140,6019629290724015633),(2141,6146716136868451396),(2143,7226149638835332),(2144,17484845742713),(2146,59085457),(2147,17350253728940),(2148,14595962014345),(2149,15489718362759),(2150,2365749485080650286242),(2151,14252096430734),(2154,10736186664427529),(2155,612804715951486085588665498),(2156,34426180325),(2157,17553723327163),(2159,7047339143139972),(2160,7050432593597062),(2161,17280321821380),(2162,8883534305493544),(2163,34426684063),(2164,17488091906177),(2166,109243),(2167,129690),(2168,8883534312076984),(2169,66437845),(2170,12528190827145),(2171,17626476960973),(2172,2143865151686605611144),(2173,41759374),(2174,17140329846928),(2175,53821076),(2176,17626477228782),(2177,34291970798),(2178,50675254),(2180,8178677567555720),(2183,16247379040923),(2185,4473632454073138713),(2186,34291942047),(2187,44380808),(2188,7894718998413855),(2190,30256765585),(2191,7894725432455697),(2192,67224280),(2194,67224217),(2196,9024343474786969),(2198,17074570515112),(2200,17626477227201),(2202,34291942073),(2203,2365785584796439774370),(2206,16793896790032),(2208,27833745050),(2209,17622442807953),(2210,4474126001669980730),(2211,15968867011720),(2212,5378642594998538279),(2214,13421542163009),(2215,17626208522424),(2216,3500820990655270020),(2218,7047339142091398),(2221,605636534014242895994942),(2222,2310319755110411801),(2223,34426185876),(2224,2310249386641485844),(2225,105114),(2227,8738252460667415),(2228,8741138687139960),(2230,8883534312603777),(2231,12006684053761567),(2233,16317982808109),(2234,14936870577318),(2236,15412515323417),(2237,7754814358917828),(2239,4473633420460737068),(2240,17475986571801),(2241,31326309001),(2242,17063668138521),(2243,15414409109600),(2244,17626476960958),(2245,8213862748890262),(2246,6414433838246534),(2247,473585201443758029317548553238),(2248,8736602387934743),(2249,8246431608559242),(2250,3521465836117517),(2252,2310249382204698132),(2253,4545197467452587033),(2254,57767572),(2255,2001853407536631311),(2257,88739),(2258,17625668504248),(2259,34418825873),(2260,34418823825),(2261,6871830673523224),(2262,8954167179932176),(2263,34284602015),(2264,25945779345),(2265,34418826897),(2266,49888913),(2270,8424486197076111),(2273,1155123525211240034841),(2275,49888915),(2276,49901215),(2277,15969947823752),(2278,25550470798),(2279,605636407174237379394619),(2280,185125),(2281,27971632785),(2283,27567399560),(2284,13414058937314847),(2285,6849983638758520891),(2287,6837403560780425),(2290,17074032593096),(2292,65355417),(2293,29712021162),(2294,112827),(2295,3885168639929296392726),(2296,4600510672747176580),(2297,59089049),(2298,8600947054114828),(2300,7188076619407896),(2301,67224277),(2302,34426678943),(2303,9024756743525032),(2304,34410429609),(2305,16311525660298),(2306,11566103941145),(2308,34008302264),(2309,34426714860),(2310,11284102795815),(2314,50688159),(2315,9024343484254936),(2316,31328406153),(2317,13766483585673),(2319,2199205067248520760457),(2320,17349448419532),(2321,14183645102673),(2322,15419375165471),(2323,17626477186711),(2326,17419512426689),(2331,14389802781321),(2332,10280714513697293),(2333,3908838338076685),(2336,26267917517371),(2337,8775843361131652),(2338,9024343482921113),(2339,223),(2340,32941099674),(2341,153),(2342,3356599975378449448),(2343,7258857692533897),(2344,185127),(2345,105119),(2346,8881872276617337),(2348,20218434833926),(2349,32140284639),(2350,50691241),(2351,15968867011748),(2352,20218434833935),(2353,12674015933009960),(2355,34424603356),(2356,1071787896534285455880),(2357,2346201817042747686455),(2358,20218434833929),(2359,6768202503454263),(2360,2345768479916733255710),(2362,605636407174237379393055),(2365,34424062629),(2366,31320526473),(2367,31988454023),(2368,16036109831814),(2369,4119600161627661),(2370,50688183),(2371,129723),(2372,16448426692230),(2373,16448426692233),(2377,17073755484809),(2379,15691170269833),(2380,31317904009),(2381,5922471102452356),(2382,8954181163483768),(2383,4205109735787696777),(2385,4620675383697983692),(2389,34426188524),(2391,67238644),(2392,67238649),(2394,34425111209),(2395,9776431899150),(2396,34022480065),(2398,34426185883),(2399,66450113),(2400,14177053777542),(2401,4042592983527531145),(2402,67238593),(2404,605636461217432907840571),(2405,31733160643),(2406,4042592983527531150),(2407,7895482984899214),(2408,34016176833),(2409,34016166584),(2410,50675345),(2411,8317005546682424),(2415,4439367835569164935),(2416,34016166553),(2417,25953123993),(2419,18266202639),(2421,17553723334289),(2422,8883525440799248),(2423,13419642380845),(2424,8737565267231276),(2425,6062586482432542),(2429,27836125841),(2430,21),(2433,52777625),(2435,17349179200204),(2438,8742042120313000),(2440,61971140),(2441,133),(2443,8910455272938057),(2445,27824827537),(2446,6765380030988831),(2449,17336668012057),(2450,4547519636010188313),(2451,17626478008540),(2452,32132375176),(2455,33886689996),(2457,17626474052791),(2458,11565283687953),(2459,16105367230107),(2461,8811378329097355),(2462,8313696806793753),(2463,28494066265),(2464,8354457685674120),(2465,14587878456857),(2466,5921439236297348),(2467,6019629290723229201),(2468,8918857740798613),(2469,34426684088),(2470,34284602040),(2471,14045668530820),(2472,17073757835401),(2473,16383071298190),(2475,125625),(2476,129675),(2477,34426155669),(2481,8989433856361634),(2482,3507191623460580272700),(2484,17074301029576)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31262,get4 s31262 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31262 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd81768fa472712e88361c6c4ba6f385fb17e86e71b9840117ec5be220881680ea46e96b40eb019800e0d880ea0f685f90ffd8c20ff98b917ec5ca17ea24a3cc871917ec5ca17e8402186842e3c898c262e8626401a11288098c51c6c5ba192842e1be861a84489411b2c6ca905a1d11bde2021b9a11103bc05a03b40eb03a80660d8a28e128883503ac00e03a9bce3cc847d1b9c6263c840eb6f3800e03a88c216e86e68908aba090857e3fd46e700385fb20785bd17dc7ce99940f32ad8aba33da26d03ac0ea01983620f8800e03c8b2a17d8a5a3958e5a3918bce3ec99be2db8f4a64ba2128e58eee31945f78498b2a100992a87c8e8e17e8f1d03cc0ea019800e0d880f26f388c23cc899664a894a15ca31103ac362104800e23080ea0d883e2849848116ed4824d3935e4079ab9120e1d2905848a8b6842615f8df103ac00e019836203c899681585ca102807603a85f503ce0567fb8a2e7ce9f227419f3e0a088ae21640eb12880f256e95fe4079601019c36201983da03a42a70c6883503ac00e03a82a695584c2328836a189861a12088f6862a05e64a44833a48b2211fd92a110d23a88042a7130800e9a88ca234e8d46862a1d28ff87122208143186a11103ae48e130808600383e203aa55605088f21bd414392384c20218ca234f81420528cda02d86e62cc9dda8c5862650540eb9a88d4627988f630340670d883da03a806607b8362003836a18682b666f88c611f82a50f6d8b220d42a773b980e7009ef67bca5ae7b9805a0638c82432908a36840eb0d884be20d83da3498d320d884be12a806607b8ca200383e21c9a18a28488d604a82a603a881616f43db0d884be20d800e01981ee0d884aa12fa0560a9881632883e20f68d225189e6a03a8f3264a44037fc894d0f6c00e01981ee0d884aa12fa0560a988163288cfa34d99de6748cda1c989d60da82720f6a3668fd99ea36499f10f6e1d280b85bd0a9dc0273b980e7bda5ae787814f016919a053818d019c36262c806503cc0f26df9c1a70788567039bc63548c8237991f6368406720d87b20d8800e2308066110812a0a988922ca84023c1861a29683da4bc99bd0f6c5ba2a3848257a955a56e846a0f685722614483109821a15d9d1672687f611a98c1100c89232883e212099be29e8401120c5ba1c6821a73b847f205849262242a701987b20d8800e81587fa3c18f1a1868a5a2a3848257a82a66bf847e261846a556498778d9e2629a9d81120e0561868f1a3c18a8e29684811fec36281587b200388c21c6a056272800d110c0661ec836200388c2265844265087fa3c1861a296894f64aa11288047fb32883e2253883e66f84031008bbe64a44432f98996230a0562538f063c6861a2968a8e26182a611f87fa556960211a8f6e78c42a770384420a9447f3c18f1a2a395ea11f86ba0a24987265a056253861a120494f253871b1c69b7e7069c02703881625795a91c6c9b2205871a15c8985253c42615d80f225340671ec8362328800e3518d3a33889e629e8a461878a5a019864929ed9be23592c5291c8c608b88e1279c6ca278e3fe87445bb6df9c1a70788567039646354895e3208e39120c22e6df9c1a7038482110895e16e99e5272c42615d822e25349b355395aa124a5ad261de1e96b846a554494f6df9c1a6f19c027038466205895e61e494b8158a3a25295da57295f227c9d067cf895e7c8494b03c891b6df822a0a048e357695ba205a5ad231db7e7069c02703881625799dd03cc21a7449d0e03c9c991ecc36212f88361ec48c3159851601d472717284be00388822ed8bfe4b18b1e230840a01d980e1c988163af9a11220c5be205a03a73b9ef22569ee91ecc362172800e0d884be1028076603885620595ba5d787b1216c21a27848574839b7d214cab627447fb7d69f623549c227d8805678d47f71108f6e1ecc21a74347370f88626314a02a8ce8032140472774585467d6471b1fd974d1c5e24a1c3e12605247071aa925a3cb8ab633d46f727086f677b992a8808e8e2de8d2a1bfc1420528b3296f46f735188f630386cb872848a16e85bd192d8c2622901e62f45f720d881e5d79a127d28ec67bc45cb37b8a5a1899acd16fd9326804553126846a78b453b03081e9019c0666f19c0e1199c02187861a18084427089ba64c79bf9019c46a1249e327899e1e0198c82187861a1809e367609e1a29a8f6e3ea450b1878a5913ad5f257f900e58144d394ea18292a9ab9122d60257c901a57f44836e984427089c0e29a98b511fdb566ce8a6a6be44636f59c1e6f185c245c916a823a03e8a444437068f6e70842d311082d10f6c5ba1fd83da580442f10b9c161249eed10bc49a1259c01109c22e4df43ff40198c50f6df1a3db9f150a2cce23c682890d8c152003431315c88310b9c2e66ed849a77a42e71218482705423b66484821159bc5069c23a7cf41a312b8835067c816462418b65e813d05fc8425a7408b22b8089057c2360819d69) (ReplayFast.packedGroup 6 0x5685b2114872a936850645290ae02888929b48c46336a02e46445b383585b1118d4aa063c3da874405706394aa0618055063c18e3ef94aa01584be1148d263208d2a0869bd6700851220584611cde02e3a68ad22ae8f420f889c223f9faa0d7418f52a805612f818d015c06652a8cae0f8a0d601585b38ff8ff21ea8295015c4ea0548aca13484ea1cd85b201d8dc228c89960888055154c5526f14d570f694a9354dc727408a6a7454d4f17391728239b9e1449c3d117c45e6f19e1e1249e0934ecd3a78b84967874d3b119846e7bb40577449c9a72b9b7e3568055054c1526f89cca0879e9d34add127269cae8279b7d349cd2678240177829eaa7a88cce52b8015349de427aaa09e6f84d0f1ea859d341c0be2744cd31b484c9327e3124208295322dbf657c4c8739191c9320d5ba57f902657c4c7f33d86a931ee6a294f4c535cf900e5d14c231aa9fd108ede9e3a79e29050c142782a41a7a840ef03b823a78249f736e9e6d231e1d223189ca27d8bce68b8d1e305c6aa8664c0f64aa3120a54bbf62298ba40998bd127d88a62e9016631448f3c1a55d10bc42e7a89e7e1279be10b9c2e67709be21239ea12d9c4b220d44276f89d5279f9e9a7a88ec635d415f05784266f84b4f12a88f20219fcd2d0cca24304b3b92186c92c4ce0a4664ac31ea84d12abc4c620d4a878c98831080c202788473729e9be1109c7367a742031098202754431b02d92c90a1c2860c6a31529ec21673248d3872a3fe2b2447b3ba8f0211e46ff3bd8f1a0c6847b23486fd11cc47a11b846a705445f117846a1199c01117dbe211c9e7d03bc23a1179dc1028c0a203b49e72798fb1291da56693900e69749e72d9a1c5272da5e677901669349b32daa21d256cbca56c47a31e88ea625649872ce8f2e257cb2a052495b48e8fed253da5e6939006696494b7ffa3d9246d51e23dc3ba58b48e35d0972e406973d05fcc5a211914205f48c752f945a40594ed230d4e252f902251648832209f2622c9c0d220c8a622a9c15216dc5a7529d6e2069d41215d36e723481b3318c7a342a3a291c47fb1608df11fdc57a782a41a52847db79f882a11d858e78247b318091b5117c45e6f847370829d511c9ce0204a83ea1608ecd1b9c0320088145054c362246406700380661728151063c8368744143050845611b9de9050dda21219e2d019c6e6063806600381522308e0204a83e23a385823fb8df23288cb60508f211c6c3e284683e20df88f644ea05d1c3c3b254746f757ca07256e46e70638066003815223086e62eda2420dd8aba2e285823fb46e70f68295063c06600381520638f320f69929063c8c206385b91b2df323cb464b8589fc1120c20e75b846e752447f16588310d8c2360869d05063c58220c415f0579c120849b9503adda27509dea72f9df1019c18e03a8bae0038362019a11e1729fb67a98482424847d120c64a810447f7a99eaa16e8fbe114847e7a891e27ab86ca33094cd11fc4523ef9ea67aa8d5213084aa6f8a09278240eb063800e0d8847e18da5562f2992a8808e8e2e080ea1bd861e3c78b2a2c5a04a263447f00383620f68481063c00e0638f32955847d19cd46253c901653145bf021a53511fc47e1b6883611f450b62298ba40898c1063c0667a9800e0d8818e7a885be1b9a24a192850a79fa5a63b1870e62f464b89291e27aba4f619286721c3cec6684869a5cf46e77a984821b9850a20d46e7478a4f67ab45bf7a89ea616f8a5a18790927a89e7e3b1881a68445bf4789eae16f86cb3b186731879e7d16fda566ac8d9a1028075120e1d2905829716f84826a890226ac418f0a5818e8498d45063c29689280667a9836212f909279f9cca0639a565c086a267742970199ea6003836273285ca0639a56693901a696418f257895a7a682967a7418712f8835019c36262c8065001c186001818d07ac1ea14e8f69019c83601945fb581814f580900657c4067019800e0538f326eb9fb617e85ba2f2a4ce3fa45fb2f28a5a7fc8fb229fa1c5053c066003836224e814e1b9a1d23efa41616f88166039eee7bd9ef25ea8d52330927a48b8de1120d026822414f019800e0d8814e03a85ca64a40eb3288bca96583e28808d2a03a414f0d88ca200380662308bca24ea1d290585be205980e7bd814e34e86ca35187122e0955d053c00e874a41616f881673b8ca20f884c212a84827009e1e07b814d104cac22de8fe9100d5ba581900a58040f3977946103acbca2e0a112263808e0ad8865019c00e0d8806603c80e9062c7aa8c440f302180f2062a24a2ed8402890a18a2ae8abe05191e60daa3da0dd80b242e860e2e2861a19c8fea20d87da16a4403062a24a03c870d062c0f20f685ca17e818a64a85f692586f9062c61a10040f30f884ba03c88361c6a3662ed812a76740f302187260628f326f380f1062c03e04a89c2283818903cc72642485ba2ed84ba129808623083e2104840a03c80762ff980e91b88162388a866779a12)) (q (ReplayFast.packedGroup 6 0x64a8e5e1c18f21110e0ca3889fa503bc12a28a925a794402b00a818601980163598c96335915638191be284a19e4a88dc60c98b628d18c1500ac18603b802a063802a03b818600583ff1b68481063daee0ff402b03b818601980163598c9692d8cd64558e0621e9fc6371802a11780660058d6606180ee92d8cd6381915621e9fc63258dc600a8202556402b32596760c989c62d88b762e08c163eb802a0a9847903bc1860198016359992a1278c8a03b814202883e232b8086110841e7b88e5e82aa1fa3c7813a00f925903bcc8a00580ee08083fa01f40ef01980163598cd638191567f18c8a12780ee59d807d061c066005a25a2b2818e050407f01f872a061448334e87da7a8444301f848206140eb76d9dae050844214c80ea3ae8c721fd9d51123c512741446379985127424443050881a76d43db0d19ebd0c9c842211a03501fc8c67164017019801635c807e0c99fba0f6855e06287aa9a58ff63a886d25858da605043db1ea96ad0c9c07e1048bea00580660c9855e3279bc24268bc63d087c2435432701f8016327857e01f806600583da0c984420a543271148f5635c83ea80b89f66f2807686c83250f6c07e019801635c83da1428296050a1ee98343db01fa20627881422ef432776d8ca61238eba14c419f0fa857e3fc418775481fe7a7407f019801601f8cae1cd909a6f08bc60c986d220d873501fc736061807e92f418701f8736067806600581420ff83ea35c93da2b281861bc965a0f6846215f8831118c14244598ba14187de216846218d955a8d8a409067c73601fa4be1cd80660058d7223e807e05088d22b2873601980160fa8d724f683fe06186f2321911601d848e4968c6633d824221f819d234c07e2b2873601980160fa8d724f683fe06186f255688d223ec1662a148d335c8202439a32616a473701f80660058d720faa1d264a867206186e21cd448f76d8c6a329853212380ea78294a275440eb14d80e918dc1fa18d48c77328212741487301d8dce2728ca605d881b12385311cdd92a019849e05080a2157808678143db2b683d9061e34a0614707187861a8af46cb00ca2a918dc1427829dc22069ea1123dc9a72f9c5911cc6da8d2419f1b9819d0f6cabe2b58c7e3c7423f26e893508ecbce53e41871c18f2101fc016019807e325823a4268bc608f81860c9c55e35c841e008a326901882a187920108fd09a1578c9635ca1d21548d22107a0522c6423b00580666f0807f11c807e2ab8736019807e08e8dc218d84d108ec736019801611c807e3258d72371832608e86ca23c8a2a08f915220d8cde3c19db908ee3069a882390c9c4728c18066325801635c8dc601f83ea59d83da08ecaca291848e08e89560c9473711c807e2ab8066325801635c8dce3728bc611c807e01d87126b583ea1cd819e00c802205b816a2e3a1ae3e688729218d1e3a486f21b9487331e8d451cdcc4e04a968e34f472b08a81fa75a46cb20c8fa609344637329d12726848e8cf9c59067cd722a1407f11c8066325801635c83ea874992a1b28dc201f819e1318d32348872a28a823e118472b348992a0198c9627086ef1aa9865067c07e11c992a01986ca370a306325849e0c9848e06788f228a823e34f8cde2748b86877419f08e8956272407f11c992a01986ca370a30600585063258d7259d89c232286ee08e9de67a79f22127807e13191260679ee91bbc9ca64a89fa23146cb019801664a8d72132e1de943a66d123dcca7268456720447311c86ca12386ee132448f1b280ee11c83fe12388351c4db066c785366ba46cb19c80160198c9611c80ee1278d221328f0664a83ea619455364a8d720fa8dce32186727ea447387480ee3348ac90d8c4721549e9e0d89c11154c21e08a9be111cdcca0d89b7d0f6d676270925a9169856257401752a83da00544633d5a0ca1aa925a3eb8f262d88851117c6da117440b3a3840a015c0862ce401701994aa0158cae005992a8808b8a3a3a2c695141470218cae0f8841e9218dae82a86ca9a2814623e925903cc15232240a311c85527824057958801752a83da03c84623ef80a252a8056021806632b83e2168829616c823e3d0a02e10789c22508ad23a68ea26f2845212e81326b19faa35b801690f881e67a99de674928267c40f31188d0e1188fbe02894aa01580860198cae0f8829693f8f4225085b201d841e11484ba00580f221c40177829e427aa9e7e35680160b89eae18f861279d45b30a583e227d815b44b9461028c05652a80661308da6351a6a223984628ff871276998cd015c0a234380560288fbe05685520a58bbe3d08bce780415b7829e427aa9be211ca09d028c056874815a028855311c8551056e1d27828472028e28e2b2405752a8056118815a028818623440a352a8056118815a02881ee0f880660a58bbe3d084be1c490961cd8a1204a881e27d8d4e01d415b01984523698d468ffa3ae2a940a3118805607b806652a8cae0f89e0a7909eaa6f89cca) (ReplayFast.packedGroup 6 0x540ef2fa80162428f4291380ee10485f6881a02e2ef89e22ae82e602e83f503bcf4224280160198d6616384ce7838fee86c8bbe3a9a5160b940eb0c494a9022c3e63388d3e2ca847d004c366049808a00580660048c9e17d857252a80ea03b85b20a59e0680b801e33b844d03bccae17d84122fa8f560f99e6a881828a311844a372840a09040eb019801604983660048c9e15c94aa32b85f63d5808a07b83e603a89f616c850a0d78e8e1128ce2015842d004c3660498f5602280160f98066874992a1278486138855235c859a0b9801232180ee1118e961aa8c667eaa42e64081422ca89d228a818503bc0ba1138cee61b8bc6397a0523c7a406008a485004c06635c8f5613883e63708dba0048446194837d004c3e6004824e397990227480ed166dbc21578bc63979e063eba0520088acd154c066005808a0498f560d9a1d264a848613894aa169865609080ba1138cee01544e30f98ce23258d3e3bd8f068328fae2d68b5e19788ca09344870d9808a64aa1d204981ee0058066118a29d061c18627383fd118e34a3d583e63388d3e2ca847e36b8d7282d80e90d9c0160c48d55061de9e77984867ce40eb52a8076107a0120078086940842e03a4127005808a15e8cea0198d660f994aa32b818604984ce874992a19c8bc6305412715e94aa32b8cea35983e691092a213381268748672180837d049ccae33a8d660f9858e13381268748366455842719c80290d9ca128678b2a0c98b623084187005858e20c40eb109846203a81863b188164198c763458d0a22b8cc270740eb03a9d01061def673ba47679640eb7cba476797408b005818602283663d580ea00583e601988360a5a2028d29e110d7e34a79a408b03a8366005908215c847a019801603a836680b8cee0f98f563a69faa27d8ad22ae8f42250908207b85721f084e2373892e52a845200584aa129835e24184260ff8a2a7049f2275a9f3a0229f41138ccae3298261133ccea0f98e02138447b12894a90d9c36603a444339499f10d9c01633a8066380857a16383650dfd25a1aa8441050cab62b4a42d03ac01610e83e601980ea52a8d7215e85723d5a402874992a050802a061c4ae090414312d824103ac016028c4a6090402b1aa8f21005c0a2005806603a91560df818605086f600a847a120c07e23c8201050c482028c02a061837e0a58e8e03a850a23080660058d6605080a232b8056372803e37e90f21c6913a1ec4483005806603a9156359837e9838a1e061928600a82963358c963598e0211e872643c812a09294aa1c68f061ec437f03a818600a80660058d660df89e22ef81420f88cae3808dfa04a988d03ac02a005806603a847b3808dfa16585860d9c12652a40eb0d9807e06180ea1bd824e0d9c18603a829600a80660058d6611e84ce154a18e0d98481154c47a019802a03a81860a5968a36f847a00a80ea06182963a38016380845e1668a361f5a25254444cf00a80ea06182960058d32120ce0228d447b06180ea0a580660058d6611e8dca1b8a34911ec18603a88c2019824211e8dbe25e8a0a25b812a00a8bea0058dfa45091c2293a3be2e3447b06180ea0a588c201980163598dc69978c3e133445f380812a0fa87f90ffe44668b9a4e2769a6d054cbce0d28b8d03ac18600a80160198e0237e837e03a8c820ff8a32054807e16581250ffcdfa3808d6636d83fe04994fe0fa94a90ffce0204a858252a83e276c40eb005802a380812a37e8f420198d660ff845e3fb81263a694aa0fa858653f9fa686c8ca603a8075117c59609343ff005802a37e8e020198d660ff94aa0fa858253f8db6961949d0ffc01600a8e0204a8dfa01983e232b812616583fe76c92a10ffcdc2966437f005802a380812a37e80663599e0e16094aa0f88cae1bb43673a39e51061d0f600a415352a858601f412735983e232b94fd00ac02a06186e2054992a0498479054c18695a8029049c18600aa56a64a80660058d66335802a0618c9604984c252a83ea0ff8c5a1bb412701980160498d66335a6523814127061802a95a818600a80660058d6664a8c8a049858652a83e232b815202c84ba02184c23c88fa21178ce63cba48a62b4153359815226fa37a3818a3625d8cd62caa211049cc8a64a81860198016359820201f812636e8dc28d1967687e8a3237f867282f4127322807e080992a061802a019801635980760df84c612e94aa1c49ad60fa84822f18db625b845e3138dfe3398a3604981122ca8f1e3e68b8e0d990d5120c02a32282020198016061837e12e80761319db61148d6621c437f64aa34a8a78cd634c837e15494a911fc6aa67f447b8a78185117d92a19c8c150ffc67234b418700a9092874402b005802a11f8185063df3a70488ae7c8418700a8186005806664a849e06383fe02880b205143ff0198cae0f8992a3598cd638181ca07889be3228362021813a6158672496418f16194a900ac18600a83fe063849d0ffc02a061801605083fe))) (q (q (ReplayFast.packedGroup 6 0x58d488b68f9a9a85b9a61220c1be5c0487f39e8f364008e2e5b0993921cd20e6f8485b34096ed210c12a072817d20acd0266a481b206856d205c816610402700d8025206c41a5928c65205d00e60e417f30f817d0fbc3ee819435f1e9835d1fed59a568878a56747f70fb8c420f88c5e39c86291c2c70a5c047db401994d19bc7c60df45ef17b866d1ecdcfe3b09d3d1c9df4e7bf437f46c837e1ce44b312c973d0a9cb9e93441270a981250c9cb721c942df0c982dd142c9da142444f1a6844d00ad00200a40ef40080ed054ca5205447874119aed16fc4a616f47373d18e891cad9967914727294888d1c7c46e52841cf079812a073471b76ba406152470b27797111c1c6da13446f720988321b69051004c0127ac46ef3ff801117acaea17a46ab1de877e5e546731df8f362e885eb0b18e8628f8bda17a86370b18a3e0d08aea21b921a48a9112269a15517ec5fa0f2863517ec5fa5b7466b3cd90068e18029197dd8e7ad8a6a7b246573a399ba3939a85194c30e49b8bf518dc3c657045fb0f3952517dd7360f095f9175ca3e2e8921d16cce7e1a5a2c1169d1ea2c0459b351807655a863281e45931f58e020799699142c84e2e78509162cd9a25945535e79b8d142c86e4aa44e724589da25844e34009a59136c3aa60e44cf60e983e400984112dce2e2e8993a19aa3b50c4cee20c444b35d090025d144af69d900269e449f8708981122c0be7f640f32e880f1121c2b657a418f06395d9068c1a25d0418b062973d120cd9a600447f3cf871d11ecbda85944635b586960b8444f0bd92921a39945015ca9a015444b8589f9d111c446973a56d111c22e08382226db443b30da3c910bc0e61e14217085822208b9b81109d75a6249869085dcce0859be50f9c3e6088822e6de44133cf94a5102c5d65f343130c4a4d665343f7571812704995310c4cb520c443e76f78216731437f161a3990d9ccca5f7435f8e39a810c4e4de5e342e75d2877e5ae42a71dc952d0a2d67e2909611057c15e5cf421f0eb9841068d62e290973d063d5fe03e9539061c18e061962d063c3ae0ed951d062c3ae60e41870eb83c254e415f222962d051d83e03e9a59050d2e213941271df958d03ccba669240ef2bb8e2e2e89fad03ac21208a9b6d033c21e71540674a493ed015cba29b2402b2e88e2e2bb92e5005caee2ea400f0038013005801215d94aa0058012015858a1648c0e00a806603a8086005801201580c60338146921a0b66c540eb005801215d836616494aa03a844617d992a019836600aa1d212786ba32b842e34f8b2a82d40eb005801200a80c6940806615d94aa32b83e61628fba3138df262c836600a842e127408b220818d00ac012005857603a8016004858a164836603b86e2005801215d94aa00584aa3c88012164858a8c48366022843a0f9806664a86723968e467ea802a03c408b005801215d847a02240ef327a1d1022c016004857603a81ca04a858a0f980660228df232ba681022c0160048056022a1d103ac4a652a408b005801216285928c4805603a808a64a40eb005801215d8479022c016004a29e10c85766c594a9015c58a20c402b1369519004c02a0228296004802a0228c820808056033c016019a1d203b8cae94b8dae13385b1022c02a02290f6134408b005805600a890a00484ea080808a03a807e02e806632b831202185a67f382a6107879a23ba48e37081860fd408b02e857a163a51252a882a1b085bd015c02a015829600581a2015802a004820212240570058056129802a022a1d252a857a15c9081022c016068805700a80120a2802a004890a08084e900ac02a005801202280ce04980560509929015c15e02ea3123a3857201594a9061cb7652e402b0198016004808a0338126061815e3d580ba52a8d7200a851e04e80820da402b0f9a34a00a925a261418782a85bd057c0ba15ea5121c285be52a4143005812602e80ce0229c5e1138cee01580e9049c15e00481860508125061c202057818a02280ce004806655695f217e82e610b86f2166951e16987a60ec9539057c01615e8066359808a004820252a8cae1338c8a6bb85f9033c08a00580ce12b8066129843a0f9815e0618f560d7992a00a8d7252a41878d283e635984ce1099929057c01606880cf95a801204980ce050e206057412700482021bd40cf005858e95a8012783815d022c06604980163388da63258d3e00483e6033808a3d59e6a1208c89022cce23698c9634f8b2a0f98d66507a4b6133858e53f8672496992a838865e02240cf00583e60198c9633881263699c5e940803e0339e6a93e8012050820217e41433388da671780ce93e8ce236982021b68461033e50200f8ce23698c9634f8b2a0f98d66507a4b649680cd049c12600584b60048142061828b0808c81061cf5600584b60198c9633880120f99e6a057c2023224143049801612d84b20198c9633880120f98d661338672874992a322847e305815e2f1a1f9049cb66) (ReplayFast.packedGroup 6 0x1b0d3ce26f46ab20f919604a4197036875687840930658091178de863ae9e8d136cffe4f0988d063cbb23908c0628b4093024818e0368665024c092036818e17884da9699bfe60b44db06385e202480da96987de60aa4a613645e302485e260e818e02485e226187de2fc832919ddbfe54e4093036818e02486674118835043e0c6877409306380da969810e6a8818e036a5a6024410f0ee8665024c6660638bce5f4838203687de0ee84da52f94c6370a2c67a587323eda6220978a7e024810e8c346670638666086d04a08646671aa95f1063c0da942818d0b4c6660b486751add03a20b44db06f9a4d121d7461e297210c8e4960b9e30e24683b2259418f0b886b62ed91020b9818e257818e58042e7484818f06381973ff8219063c6b6063819635e84da06381961a5836a09ca3320ea82b660641971ad8d7a0c882e61ad819635e8bf2925815d065c6b635e832206582e73ffa24a12c41971ad818e0c8a2c62e1833e0da91ee4718d7a925974612196320b9a32270d930a191a6260ad83924d181962819715121c0da0da974609c88261d6878a0ad972111ece2e3d8418f1ad8d7a2fc847a0c88316063447b1b080da1ad8d7a8b1836a2e185521c3831612188261d6827247182b698995ea4d18a3e1fe8af21e28a0611e95e621b95cd121c2725828e7e1a5a2c2121470f0c886b51b0c7561adc5e21ad982a1ada2f219386b71ad85e225986c11b5c27229c46c3925962d1adc3ba1aac3b2154464f925972d154e496547421b0368835081ce3e15482060869c65178c0da90a45db0a980da854442338b8bed0c8c0da9a643178d695fd0a9c0da1ea8825036c6da1b480da0daa6b6036903241288223ff82a6272a1de0d28b720da82728d18bce5f49bfe1cb861a0c5832267086ae17688fa232867e0b890fe0b092d61aaa0b24c090fa463830e19380d6108846a77145db4c698350c8c2a60da80da2f397d28d1a1de2dc834a40c8b7e1cb83162728b866ff86ae40c904a2088ffe19f87de43fa6260c885e22cda5f604a92d206b85d9178c5e200fa31a3ab45e343f92d609c92d206b824209380d687a810602e80be27585aa2b78dde39d86b6178a49a1b097523cf83b2352869d1b0c3b25da46b78a2a2ce2228f3e850830d178d2d68c085e23cf8fc64c092363b783b235245e320a83b21788b965ec432343f938a06b8322090824e23b8b350c8d0fe4b592d206b8242093a1ea02f89d62b78e7622096328a2974a5c18b9693a43171b0a0a60c883163ab9c450a9c0da6ff82a5194cb962e49a490a9c6da1b486d603689ca0a98652968954a390904a2c788ea1c599ca352953a3d49c325fb98022139819194c2a660a89b627282a61b588161f7a2d20cac1be60042a727286d603682a60caa5a25528e424128b1e23a871699a80da672885a0ea97025c896ee0388d021ad432b1b589b60a989ca0ee86520ea89410a9c6d6036832a2fca5a25528e4241289ca57a8b1e23a89d61c599ca57f955a54795da0a995ca03e8eba03986b50cac9b61b589ca1c3832a57d49cb0368987370a2c6261873126de26a036432b13a832a54d4987831862615b463718d89b5194c3aa23e40db1b680d9134cb9a2bf8651036c0da98984d253594da0d744d30369baa036a5aa26180da92987de2728ffe87384d1272c1be57683c66934987036a4a61b587de2388881036c6ae03648d30ea97bd230c1be66b488f22388c2234488f549888e5cd49670f19539036d4c21b5867e1b4898603689660daa6265cf89ce8b389ca65f49cf5cfa3226a889cb09ca18a4b098be271da8e68c842e69549bf2f28a1e04749632589839259c0da60e80da1b5896357f885b0ea973d036c2e221680da1b5836a09ca6261b4867e2598ffe20c896286292c21ea84b213382c66309a92696842e68d496721680da989898625892c2051496321689866a9485b0b8836a09c867e21689663ff90f6133485b036a6261cb885a3ff900220c8ac286292c28d987aa12b9a9669799ce1399a39216c67e26180da989836a09ca33203e9a4a4b09a7d036c2e225889861b5885a60f8ffe1b4953a606982a5d9962e0368e2e2eda09a302a1261c588ea352a6ae712485b25886d62618e7e216a646258836a09c86d62618e7e2168ffe19fa6860b18bde39f8e2e8bc889a84994e50a9d5da5728d0203982a5216c6d219f836a09c97423ff972238b8ba25cb965a839a12621649630b886d6258836a09c983e39f867e8b09819258c67e258836a09c83aa57aa332580496319f836a09c8961261c6d6261983a26ec3b25cf49872fc86d61cb867e0da8272186856e261901a23188e1261cd8e26189ba26f97a26cc979126fd6a23ce83b22aa969126ed6860ec9789261c9620ec983e259e33260649635d0a3325c8495f0ea983d255c0929a74943314972d24bce7a400a2c123ed73258a80fa5bf48d39929831232cb0e5d8472f1e384ee8f5872e181a339231c3b260f48c30eca335223c3ba)) (q (ReplayFast.packedGroup 6 0x77c0aa0158b9228f8bd201d89d663898da63ca0b221e92fe077a3a65df41df3cf8e8607741d363682e23a180562b98b9201d877a8e781d227b957509dc6460b183420e4899a43b41d30749575077c2c60d082760ce41d301583c6074a49659c41d30158b922b98e8601d877a8e789fa0f183ba02a828a2f2832e7f193f24fe977e59e81de0748f710cbe49659a428b925966d045c36a577919503fc79a1bd40ab02a827203f977e01d805685ba4a663a40ff015828a02ac0aa64380562b98b9201d80fe63a89f2213827a2fd8e2649291de045977e0e2967a2cc86f20cb438b0ec8055045c0562e480762b980aa64380fe63a89f22fd924228f834688287223a1967a0b09bda8a098f103fc0fe87f977d03fd3fa4fc80560ec83ba59e95762cc86f204580fe85f40ab0da805602a977e0a2c29e64240ab8438eb23ef80562fc8f6641480aa5df828a09c878a24b875a225428b0158bf21f7807606fa1fe63a40ab38b80562fc87de01d81be63a8bca3ac88922b980aa09ca33a63683b20ee87ba59e95761ba863102ace2e39e8ae62e48a3e2f49f0e1e28f62851838a22791fd015d8fe1f4828a63780aa0a9836a09c80561e2892e1d6867e20940ab0da98fe0a298de35e80aa0a7967d02ad8fe0a298de35e80aa5e083aa17698fe0a29c2e63745db63f81ae55d428b0a2859b9259b990a2dc2a63f40ab6ea98fd015d91663f859a637805640d9baa97887d1015d8fe2ed91020a2859a63798fe1f4807617686365e082a61a880565db8e7e8cc82ba09c949a5dc40571f482a601d80aa5dc87423ce80567bf86b26138d0255a463767e98fd176c28a16699210a2c59a63798fe176a4962ed87d26fa8289176e4962ed87d219ba3fa59996628fd9bea63e967e51b9dd1166d8fe1f485da3cea06263e8ba240fa10655aa35e35ea49601d87a216696121b7967e5988bde03e83421dd8e7e59ba34e281950618d9671166d8fe40f891e63f903e849a06263e956a8d78d7a01d86665e0868e63b99362139f0a1b485991a3e34e889466763f903e1e8a35e01d86665db80fa632a34e4ff466763f87d281898fa40fa2422ae8bb601da33209c83722e2a261176d8fe2eda1b6636426f98990ba0ba826e84045d738ba2b914bc6b663744d36b49911104c77e104a13111ecb9a8ad430f42e890d0a9d4c263e421b3639f7e2569a4906bcbb688e419727a99d1036c5567b34093065a57e065821a02480da1f788363ff898654840930369b5a02480da94240930c3847a2fc819602480da0a9a48e925a41220d8bce0da9bfe5f4837643fa6260a49046209a3468a2a0222df92d606b875a261824e0908652275a1ea04180be8e78b364f542a70c3819603684d20a988366ff904661144d30c3819692582a60ec80da19997490c3c0da94280da6d682a6925a48e2be8eb22fc819602480da1f7a4122f3836a6ff8826261830e5f4837643fa3461d6865237785968088b7e093824202f89d687a81062fd8b364908ade41f8e763f498420ec88810a6c8825cf4197036a42a0658d7a0a684d20c3c092182a3460daa6260a481ca093824205c8f560c3a0223418a29134c29a036882616085667dd85610c3ca12041812a808417305c97d10a6c47a925829a02480da209875a0da82728d1819620d903a3ff8d7a2f286c28b186aa3b597d20cf8b7e2dc8b86097a6262a28a0a80896a6219a62236c925a94281ca06e8242035a1ea02f8ade2b89aa61349aaa2f682e23a19a7e0b0a15a28f830e4c097ea486430f28f82be3cd8bda70d9d564bf93024c285d643e86460c383921a389a262944d35ac962a5ce971e5a596ea19c970d0a6c29a92588c65d0429b02480da209875a0da82728d1819620d903a3ff8b9a11ea4969898a8a0a4852e94281ca093824227585da2bf83b22fd924241f829a035980a5e998260b0a16e13497fa1a381325da45db09389d62e685da5ad82e25c88e862b9a4ea58b45db5af972a5c2963a3ce834228f8ae685b9fea5bd8a125c6452f024836a0a48a8a989a48e2e680da209875a8d1883640e8ffe2f286c28b186aa3b597d22df8b8601489d65a988669888db2496a50a07281ba090a43602f8ade2b88bf6490907e14b83b20a6984114bc29a5d1447b0369bed072c1ca660429b85682e1065c09203688360da88268d181960a6847a249a18a40f91ce2ed97d20dda4969898292808833e2df8b864b0a19694291ce2f8875a09c8ffe06b81ba090824e87a80be2fe9ab62b78e766718f3e3f292fe176852e8b398be1a389c514bd97665a852e65745db5c9970614b971511ec29a925983a26e9aa10a6c0928d1836a17691ce2ed97d280881ba02485da862892698992c264d8bb60dd8b86036883640f91ce0daa3465f4a0222e2829a0978b7e209a50a8628d464b096e64738be22fc875a09c8ffe06b8242093a1ea02f8bfa2b78e7611e80fa5e698425d98d4a1a4869e7c08f365fd447b4c89a4a05180f211e429b2ed8b264ab8299) (ReplayFast.packedGroup 6 0x39c883e52c81e633f404b05f8bf2056838a00b804e012803e53d949203e9baa4f2428b0ce81e60a2847a523817e056812a3158c3e2eb90862818dca02497c111ec17e0b7847a0a2817e316838a30f815a39c8c565118dc6024903e7579f8911ec28a3ff948e145817d0a2c93a316838a30f815a39c8c56371946202480567579f5a74d853e7b2424730f815a3158dc605f812a2118a0e7ef89c2161832d05fc17e518833a11e94c60a2838a056817e8b68c5a30f8e7204a883e3158dc641894da52c81e65238afa2909f827e289522fd93c24928592091923653c9ba24e2447b0e2802e2118bca14681da27581e6536838a056817e8b694c60a28afa2fd92463468dda51894ea52c947a2b18c9a21794390a2c15a2e48b9a52d417f024815a0ce817e7de9d5d05fc17e0248c5630f815a372828a0e28c621368842414417f0248c5630f815a372833a0a2838a05f905211e9d5e136447b3158c3e0569f71079c15a0e287ae536417f04a8c6205f81e611e44db024805674e9f5e14f9ecd0cec15a53a42a705d9d250a2c15a53194ea0e2901a536415b0a9828a2fc84da0ce815a0e2812a14b94664ca80fa0ea94464d88a068f9452f0a9828a0ce815a0ed8bf20e2812a4d080fa4cc8a060eba3e64c342a76ff93c10a2c4da0ce9bfe0a984da0ce8a920ce9bfe0a244db0ce9bfe00f804e4e3804a00b80926c284da0b7847b9258479136c0923158c3e373832d0cec02e3158c3e1aa84da024a41237386d20ce44db1aa938e2f39bfe136815a04a802e1668b2e176a05a14b856a1949bfe136815a0e293c64ea93a24f493b24eb9f063cf876630b45db0e291ce417459b1aa9bfe05691ce4e2852e15a904d159c3c24d944db136890a056812a00b924e15986aa14b856a4ea93b64ec83ca4d28b2e98b93ad15ac38a33289a9159cf4204a8be629288462f38b8e49384da242802e00f828a2a493a50d6c35a7a4452f0e294ca2bd93b9136c12a38083d1056cffe0e2812a20f8c563188c4e30f815a536948e465933e14594c640394f249383ba136451758f8129056c93a0568ffe04a94c652c8bb22a7947a2138c3e313838a34d94da3ff812a20f802e00fa366892933e04f938a0379c323b1897e70186d20f09461056cffe0e28c5630f8bf205694da024900e373a41653c438b9258389134c4d220188127bc44d37a987fe7a2438b0e284d25188a96531433b1078339134d1ce14b851692584d24d8930e6ea83ce4de452f145a496134a3564d845171458bb66fa85162ed812a2f9852e0d1863a8f68c1114bc4d25b283c20eb9311146c12a20f88462f2a2f5145c4d292585164cd9329145c4d20f0a23d134cd7a925938a53183c64cf447b91293121c093490e2e57e35e809204a8c56012838a0cba3265f186f50e2e57e0248c5630f8dc90d6db225be9ce50a9d3120a993a90cec54a015432f145856601542df04a883e211944d0a2c28a4c482a70f393b90a2e29a88c427b20386ed091c02e0138c62073a1f502acb862da8a1a260407715a851a015c05601d8246925967901dc2de925805602a807663783ca0ef93564d4967e584866e83ea14a153966651b966263e9dd2644407702a890a530991202aa6260b7a496015807663e828a09e86aa8b191ee8f8836a0d6827285189d626c8d8e2aa8f3a636428b0b7a4961fd832e1b486ae4f7427b63ea626925805601d828a0a9833a09e8e2e500a3e20d6433b4faa3e20ce42a7015966a4f983b28f897750a2e4960a982890d6e2fe015433b015966e0ec97790a9c056211812a4d591ae4e7428b0a2a6268f8977d02ac1ee0b7a49602a80562fc940a50196820ec83ca5e182a6637854e635835a1b4a1510b7e49602a991601582de646432f4e680550b7c6da1f787aa14b41cb07282410b1cbca287860a1b583690a9c0aa502940655f826e5e141df0d1a28204a92a502ac0aa0a941d32bea59102ac36a0ab81de07487b6925835202a98de0158ae601d83ca0f393564d49662541876e3a190ba843a0228b1847a42881aa59b89d627782de59c41d392581d202a98de6c08055077c1d202a98de01583ca0f381de5dc96666549561077cf3e925805602a98de0f383ca0748ae62e493564d496125418346989826e8b19662443966e5978ad685889de27581b259c41d302a859a63740ab02a81de07480560ec832d074c2c64a381d10b1c1de0a2d90a01541df074879e5df41d301d82e2077924241f828a0749c3696a977d074c1d294399110a2c1de490907e0b881d20d4805601d828a0ec83ba70d84d2541428b5df81d2971967a01582470f19575077c1d247b805607783c655d805607783b20748ae601580765df98ea09182c5077c1d202a81de59e80562b98a5601d98e255d91ee0a298ea0b1dc4263c428b8298b2d077c0560ee977e9719679074c1d20b880562b98b9228f8bd201d8e8607798da82c877a4c2a39e277827663aa4a65df41df0158ae62e480760778bf6490907e82c98d9)))) (q (q (q (ReplayFast.packedGroup 6 0x1bb80d209e8092015854a6b68d72373a1b23299c8614c8eba11c9aa1172dbc2172464f2f3910260a830e877a57a0348092015965676b430f09e9a4e0348ffe411a0c109ee4962f1910247b99c25cb80d252f982a2f782be09e8ffe41190326a89aaa2c28e7a84f836a8c393020ab82b61b09a7e68b941a28fa3de69b427b47b80d2024805609e86d2043a6b21c6427b20d80d105cca8a69f40d3925972e034805668094be0eb83c260a95f20da90ba16481aa05c40d3680827a680864e60a830e0349aa10c3c30e19a86ce5cb466b68097fe193c7ca0c3da02193982a0c3868e670430f193982a0d182e21419a0252f873e1bb866a55e9aaa8b1830e82c9a4e69f92fe8778b9e3769aa67ec996d19ada0292586691a3c7be82ba36a19ac66a5cb464f68083ae19340d30ed80d257c466b0f095f1199c85e5ef465f0eb97ed192cce263d43070c1863718d853e1439b710c1c30614f8526192430771b850e72a830671a46539019b11192de3e0c19d85191dcda1499e4d18ddb761499bd116cc5b218d853e1509d2274d8a6a71d463719785563b446337ed8dcd043c0920da82ae189841e32b810d176c29a17681be8c29aa1176d8020ec9a4d16cdd8a35485467649f2a29a9f59104c6ee7d7426f0d0841100bc02e09b430f00b830d0b4c02e0b4459b00b8819075c02e075435f00b835d067c02e067459300ba02115ac02e19244ff00b84fd159c02e711454f00b89f514bc02e1ca451b00b988d145c02e49644e300b9029136c02e29944af00b854d096c02e096411f00b811d120c02e9b1447b00b92d111dc02e3aa442f00b9bbd108c02e4ae43a300b83a10e2c02e85f438700ba0c90d5c02e845432b00b9139086c02e7f541b700b9fa5050c02e319405300b805104fdb5e2089b2d039c0e603cceb28b1834e0da91ee0058092015871a186a151039c02e005a4960248056039970a5259a66694901a03c980a1e7996239f8696989a14a06d9a4a1e499b21d184b503cc016694a4960ec9709039da5a0059a4e039801603c813e00b900202480561f7a6268529a4a19a874652288c21e481b504fd0021f7832903cc3b2039e4965c040176eaa18a35e81ae2498be22fca49602480162f580e65fb9a2a68e96ee68c9a1e03e82be28f8af239e8b9e2458ffe400a24268d8ab277799aa1df8f3e0d08b560e1922a44792fe8c740e70058bd66ea892686281ae64d8bb635e8be2925809203c9ab65cf9a5660e9a8e2c18b9e245884e28f813e552904a6ec8ab262f9dde03999c64688f3e0d0a0dd04fda562769a8e02480563749ab20868d9a04f9b862f040f30059baa86281ae2498bf2925809201596e60e2842228f835603c8e2e10b89d6276a14e8419a5e5c098023ff8e7a0af84766f681410d5c0920158bf224981ae6ea838a10880169259aba696983e5d08e7a0af835510bc0920158bf224981ae6ea838a108801692580f238b842e697970260084e23cd8cf224f82e110bc9164da884e366a175108da926929a9640084210e2cbb606b8be20248056552904a9ac8ab2777836a0dda57a1898719005c0160e29baa604438b06b8d7a0e28016690892669a9a7292597122fc80fa0af84ae6ec98aa1a9a5fa10b401706b8d7a0e280162ed89262fca4960248056285961a8d9a14e3908ffe05784766ac9ab604f9a5660e9a8e1d18372671827241d9e568b782e111dc09201581461d184226929a5e60099ae38b8f3641d8cf20b8442303e981a35098410e2e18a2fc9a2268c9a1e586a3665fb8ffe03e4017249a18a06b993635ea496005838a2859a6a69e98aa5c49a4269c884e6ec86d27b9843e69d438b005892686281ae64d8d7a9258092015a14e390a1062af8dd23ff821a0e2a636618a20a69a971269d827216c438b024805624981ae35ea18a64d8e42374821a8418ffe2fca496057814610886d2209875a0e29a4a697844b00a843f0c080ed0e2c0fa366981a0e29841108dd9a6284017249a18a06b993635e8bf292584523518422285961a8d980163ff815d108da6a6909a722138d027c940178628d7a1148d4624981ae64d8bf20248056390a1063748ffe108961a0868d0205180168289f49086dab26959a8e2138d9a7ca40173748d020519f4a03c8016086442369a9a7a6909a7269d8b9e36686a621f438b2e884210cec0c613542df82c880a84a42477a282467ae428b7ae9ea21559cd9091c47678541e700b8449063c48260f417f627972d056e242214818d04fdab21d18352671412b7939cba14f9e65013c3ea0f8a34676b8055012c02e0faa2a100fc02e296a34a2ec8b227f4402f530838a0a2802e0ce901e536402f079812a05f804a8d9a24a00b803e2ed8a9e04f8c3e313838a34d828a316815a39c883e7e19c527e088ae159932d012c04a05f8c3e0568c560b78dc5012c17e0e2908601282467db404b05f908630f812a10f947a05f90860a287de056838a415948e3ffa076012828a50e8742316838a30f815a) (ReplayFast.packedGroup 6 0x2f68b228538a1618ea18a06b8bb63cd9baa70ea3da0da97ee60498020cf97be1d882722e989161d0815a255817247f92e27958f8629b981905cd07e2a8415b2e98056374a5e61d39b46489414756e813f92580f36ea818503bc02a03480ee03ca49656e951e0eb8b4a54e40f303b80d200a80f103ec59a01540f32ec9fe206b80f26849ab668c9a562f680fa60e9c3a943836a0cf99c609c8f3e0eb973e8f982a22859a8e69c8a3e2e7990503ed4d612b40f36ff8cca03ca1e660640f306b98022ec9fe25fb93be11e860a86598120da81ba09c8d4a7b740ef00a80d241580ee5809ab28d39baa05140ef41580f203e80ee3329baa61040fb684a4966ea818903bc0fa33280ed03ece7a8d4a34e33280fa6ea97ee5f798021a895ad03ee3f66ea981903cd05656e960657fa49639e951e1a895fe976a3f6618945e57a402b034801635e80f200a96060c5855258080d235e95fe2ed80fa1058c0257a80fe39e8e2e3cd80920158cf20b89076565874610f84b503ec0d258080fa47195ca35e95fe39e8bb6024805628195e221b9baa54e813e05695960d4a33a09c8e1e57aa4ba8b086a6556415b2c287461df9b3605c413f2c28092015879a1e382e25659d561a5874604f40fb0348d7a57f95da03e80ff6ea953900ac0f20348d7a00a8ffe89284b26ea83aa133402b03c80d203f802a03be4966ea962d00acd7a05d809200a8dd22ed80566ea983e06398426008f3603ba3da5ef874699e83020ad8aaa60640ef2e9887e6b2402b35e91c600a9a325fb9a3688298621a582728cc94c268a402b2ed8092015815a28181926ea983e610981239e802a530981a28f8ba238b825a03b87468f697bd096cb06024805609c82fa8ce9bda5ef92e2691402b39e8bb60248056530981a8b0802a09c87468ce97bd064cd7a05d415b35e815a05ddbaa60e415b2ed8c022af815a105809201582aa610981a05d82e241d97be1d1844905dc69617586668cc415b0aa983d03fc3aa03480fe8f980f235e973e5d1815a5d040ff03c83aa48480d203c80fe0ea815a9259745056c36a09c94c20a784861e0877e0b885e65ad40ff35e9ab26ad80fe67195a621640ff3cd8d7a275809201583420ea973e0a89a8e28f8ba203f9a322868a0e6959a7205d858903fcd7a0a89a8e02480565218ba22c9877e3cd8f7a17a92fe69c8dda0e6a12a69540f30348d7a005a5c26ff896203480169439bfe97080f256588d25ad40f30348d7a412a5a2390954a03f9bfe2758ae2970815a09680f205797465c8962e281a13e5c492fe4c1886e34691fa9a38b3e064425b03480fe05680169688e425529bfe2b8a5c2581951e57a953a28f817339e8bda03480fa0afa13e5769302281a08648640f303480fe05683aa412a1269688bb6024805603c910264d98020a99819056d04a849a5c22ed801657296ee0ea91025fb40ff034904a849a5c203f815a05c83aa5bb4173034815a03fa5a297088a2034815a03fa5c235e885a05680fe0ea80fe056825a0d5954a2b8904a97081924829fe605c82c294383425ad417339089d6412809205c80550d5d1f239089d69708b3e2e783aa5c08a0685c9711096c15a03f91d60968b462e783aa0b0c15a03f954a2b88e42412a5c25d1970228197128118f8259686be0b8425b47f954a2b8904a064c192389a55d064e5fa29d415b03f8e425528ae22ac904a849a5a29708d7a00580922f8960654795fe57a95ca39e82be28f825a77795da5658b9e3cf83421df815a47f8876795415b2f7904a442907e48883923f589120648dde056425b28f82be39e8bde2758a0694395e2565886e6f68f3e0d0877e486907a4af91d644493020e48fd6269921e09682c23b1889a0bf8a6222e42c381a8ed9096ca5e22d40ff005867639089d6412a1269688bb6024805603f9102600981a5fb817305da1de37b896a95e40ff5528abe97080f20aa962d03cd54a2af8d7a03c82aa60e40f36ff954a4128e4228189d62b8a1269688d7a610981a5fb981239e8a3e0379f120b882c222f9bb235240d303480f20b881721b1827a03f4173034827a03ca1360b840f3034817260a834603c95f209e9aa602480560daa2c66938dd27ec8176743874667087920964173925972e8bc80f3034827a6a9809201580f21d199c205c8ffe24c41730348092015827a6a980f21d199c247b9a4e1f781be6a886da6fb40f30d5982a034a4965cb827a6a980921bb80f23639fb225691ee2f29a6e670860a988955e2129a2e2c184726a8800e40e9aaa19c817111cc27a6a9a4965cb8e7e1a585d217240f31bb835660a80d209e9aa611c9a4e47b99c20da8f3a1dd827203c9aaa14c9aa22aa85cb5309a7d14cd03a1ea9f1d03cc0d209e9aa63ef9c3603c92fe6a88dda2a2996e2e89a7d11cc6ee09e9aa603480921f7893a06f8dd26a8841240e9aaa8ec98150d5e5aa034430f02484e295c87861b6835661b991d09ecbce034827a0248056440982a0c3864e1729ada)) (q (ReplayFast.packedGroup 6 0x6880cd03ac0ea65682810b7cc6e52840eb65680e90b3c49e02c848908dc52290d92c9084d94a1f6993d082c21207f9b75068c20a06840cf655823603342c705f80d10a6c97a4ba428f09094b909dd4de28e41f30349f9667741df03481db0ec80e5074c12e2cc8a1221e94265f288fe3c482cd06cc28e15941a3656995607c9cd505fc3ca039417332b8531057daf614f9b2903cc6ee6d840e705780565b581722ed80d205f80e65d180f255e962d05cc0f2440962d057c0f258b9baa03c962e05c938212b80e65d180f258b817288a815e5b54173039974603c962e1f581725b5811603c962e039974683e837e92982e25ad82b238c875e7c5417304580f258b80e65d187de8d786ee92981d9045c0f258b80e65d1811605c97421d1874a5ad96d61e4837d05cc11603c962e039974688a96d61cf866e5ad415f54783ce034411703c962e0459bfe5d0411701596d603c962e03997464e087425ad873a1f1817298981e503cc1165b5992604596d603c838203997462ed9bea068411706c951e0e081160748bf235e81ae05741db0ac8e320a6903a10441d303c9742039974603481d25ad8f3a0158746530836a5c8827275e973e40e800d045c1d25ad811603997463ffa695074c7de03c80e65d1875247b9d1e2388299045c93e0b8805603c974203997461d1877604582b238c87aa7c5411703c81b254781ae04586da238411724f82e203c9742015874619f81161b6973d045c0f25d08e7e12d811506cc3ba03481d206c82e2039974640f87a106cc1b25cf80e65d183ba03481d240f805603c97422eda062890972286d8aba38b96b61d187761ea9a9e3fb95667c641b307483ba35e80d103cc0e65d180f23ad973e5b581b237781da54781de98e80d1077c0e65d18eb65cf8bce40ba01e879a2868d9a34e38997225bb971239a9701076c0f2074c3b65b541b3039974603c96d60ef83d203440f3039890a5d140e703996d606c962e3ef81d22fc80f1074c0e65b581b2649962d06cc1be06c96b683f80e605f96d506ce62603996d606f901692983464e081d20e5856a2b582ea0b8a0b24c2918283d97220f38cb254789d606c8709074c1be03996d6070817d06fdbaa034417f0f3951d039cfbe05f974206fa4a658b80e6045d4c25c840e73ef802a05f974207681be95f973e03982e20ee951e31496b682c92fe346930a1de8afa39e8bda28f8b920748276045971106fd38206f90460c341db05fa50e5d041bf00a8bf21f78c520a6417f05f91ee05f8fbe00a90062e68f3601596b61d180e60b8a0b21de92fe4678dda3e28d8e929962e0d0847e137832d039c79e58ba12e039417f3ef802a4018bf21f7829a05fa12e0b8417f5c08fbe00a900601581be05f82de5ad41bf3ef802a4018bf21f7829a3d9805638c97022e68f364e081be1c289f25bb8b2a5f2a5aa58b9c364bf8dda2a286da989a12a3df89ae5ad8e26041859201485f218b41bf3ef802a4018bf21f7829a06fa5aa58b41bf3a190062e68f361e092f62b98a8a5c8417f3ef802a54788f63ef802a8fc970254790060d480564e081de8a097225c485a632c40f30ed8145039c3825cf80e63ff80f21f78cca06140f30398ffe5cf8e7a03c8a5699f8fbe5b5802a2fc8b92414829a2f3911a5ad83ba1dfa39e84f951e27592fe346a62618282c607640e75cf8fbe05f96d600a8bf231481be0ee951e96280e505fd73e1f790120ed8cca54740f33ef817e034802a7f796d605181ee03c417f158817e925972105fe00e3ef8a8a5cf817e157951d05fcbf205f93825d0802e58b8a4233281be039456392590fe5c8455f23da4961e783ce5b5455367781be68445071418631153c50619445331418661024c5061c640570248055140c5061f844fb141a52d132c50613244f71419fb113cc50666144ef1538055133c50661b44b314190d5121c5064644477141a40511cc5064a8444b141a32510fc5062b3442f11d8055107c506986441b10b8055100c50694c439b14199890e4c5068044357141a00106dc1b6015433f36c80550c5c55e015430313d80550b0c4f201542bf141841d0acc50637442ab1418dd50a9c50614042a315b8055096cdba015421f1068055064c562015418b1418dc905dc4ee015417313e8055056cdc2015414700a80d203b81463ff8f326ea983a5f7901261041473ff8146686a24a0eb9745051c14656e8402404863a57f41473ff8f3206ba18a8fda36616e8bb63ff8c0a2759c3a0da8dee09c8d8e05190126959a326a38bc269c414767799d267a8bc267c40ef00a80d203b8b22051a4962ed81ae862863a8538a160569a1a67799d268599ea6ea8ba63cd9c3a8f6836a0cf876209c817247f9e562a299f1056c14618e81765d19742056877218e974206b97022e98f362c8a14e285971286296ee2ed9c3a8f6836a0cf96b609c81721d091fe4b89e5684a8f865c8805638982b29a79d6505dc1766ea821d05dc14618e83ae0569baa60f415b) (ReplayFast.packedGroup 6 0xe385827c5402f00b80160cb81660688076047836a0e9857e07981b2169411f00b80163ff832e7a981ee2fc80ee67e857e7c587f268481c20d9402f00b81a27a981ee1049f5e8fd8bf22888a2620785e67ca81464ad844100bc02e047841617981a1047c02e0cd8016071905e4188bce3d08fb60478a7e0da41c70cd80167cf81c6034844a51299d225689f267741c70cd80167cf80761b080d211281c500bc3367cf807600ba18a0058ffe034844a9888552071c1f207181d2169444b0f283ff92580e500bdf2a0cd80167cf802e98883fe071835f92585a500bc3360058ffe7cf9ea601d81ee2fc841603b99fa40b835e6749a2a68c9a362048a4236197ee00b82e10d7c8aa2299c1a7d28d4613081a10cde106104407b1869d91006c83a180861a0c39ed6764825601e80190c3c61e18685fe7d642f31fc9f150b5c46a15d9e310b3c4661909ae10a8e34e2ec917e122848d0a5c6260a2c30e064424717e85f6682410f0438295084d6d20b5900a4059735077c33608441bb3298189063cbb2138418b35c818905bca262888861036c5ba036416b14f9d31043d92a3ff923a593410312e84f9005c1020b7810206881ba01581de13e8c3600582a20b3a496439401707781ba0a8810201d80561f7801692581a2100808604384fa30c8c3631a835e0b788220b385721e68032010816e059816a1b984c60bc824e0dd8892503a19e23b88ce2d6818e2b78fde4148e063ac85260a282467859d5a7b18cc6344a4a293042df06898b220941df1b4845206e82a2209844a129857e160847e01581ba10081021f7980e149828a077836a18982de3b09ce21559ead0b7c5f21559c560b79c95077c05606e840204087de149a49600581ee7379d5a7859ec605580a6930914a43681de066447f20982a215f878e1e981ba11284a601584021148102603854214c80561f785260a2847e1588056925854917cde0a75482de7a945637ab9e0a7549ea63b082dd150d656112452714985461509d0a726820e7164527149822214f9e327d29cf675c45277189c9e74a820f0839cf5112c10206841bb04081a262c81b90c2c52201541bb0158102112980e0c281ba149444b61480e506ec30a11281ba14f9b89112c542112452721c9b7d12de49615842a3040832d06edbf20c29e89040e49601384ce015a2c60d183520d3809212d83a60a8810241281ba0b9410311f836a133a2c60d480560d380922df8b722f28b8a12c861a0e9804e0a884b618294c2149810205c85da34c934661c8a35149c4ce8b183520158b7e2dc8bca2e284b20d1a49601385f204a85260d045f333e836a133a2c60d480560d380922df8b722f28b8a12c861a0e9804e0a884b605c85d9149c6c20b943bb7928526735412b04a83b9176c43617645eb05a940e2e34103040824203180ca030908e13545e766f91c681245db93f84d5175e4e25d545d329a95e90dbc21a0db45cb12a864916ec5ba151853e7d745bb74e854274645a703980d207783ca5f7445f1178fe9108c42219e459b820a2e5157e01e051454f2fc81ee05143eb67e814501dc3e20fa8075065c19667a44eb0758886014448f40ba64d10fc55e12343f730d82a5049c12655183f50f3cf4e10f414f0f383ca05344e37fd854d132c4ca1da97e21dd9945132c76a66843bf0eb80e5053c3be92595020d18b9a3cd814e1d0a2c654387b6876950a57a8ae68fc965d053c3be92595020d1a2c692584ca5428f8e4c2918205383be540834683d95ea32c8ae63cd92fe37696ce3468b9a545895221a44cb0efa4961f295010fbcb7e0c68219053cfbe0538c8a2fc8fbe051414f13a86da05384ea0fb810e132a5710fbc4ea0538ffe39783ee138414f13a8d7a05344eb3ef84ea2fc8145162c58a6ba9af21509add162c58a51c9b1d162c53e1559b25132c4ce36a80561328191133c056133856f35c856713282b10dee1122f39c0a0de8b7e12c44cf0649656064836a01380560ac8cae133838630790463ff861a9699bfe92587de176412b04a85261449ea1158c30a039455f71f851214f9e5d123dc7e1439cb10eedcba0ee9d0909ade621239e9d097c26a097862d0ecc1062cd8319063c18e38c83b213d454b564888d14ccbce0da9e969a4401740f8015148c3a60af44f335c84ca121447f2fc847d131c36a8b1808208644b7127836912bcf9613c42a32f282a1127ccae02382bd122cca611c447f40f8029113c44e74b9cf23af9d31113c7b23ae9cf9112c5566dd42ab35c8cae0aa43b70ed853e14986463b19e3d0edc3b6731850e72a43b70ed8ec60eec50e73643b772e8ec6730437f1c99f4e7bb8eba7be4343140a6d10c3cd7213240db00480da739403f410803d0bacb162ee42cf1128055064ddae06442a308683750a1c21a2e3411f013811d0a0c4c60a1420b13186fd068c54a0a8406701986824fb844e5b640eb2488bae0b340e302c8049009c8de0098f5d033c0ce0a080ea0829b91002c0e200240cf))) (q (q (ReplayFast.packedGroup 6 0x418905a4268ee63be86560e6835614b898e262857221988da13540fb00580ae03d840e187a48e32d804e3978f9e3e4905e16284fe0d58b8e263898a21988d623684d610d821902be48e32d862600a80ae0d640f305780f103dc01600a8e6639b90620d6909a03640af036837a06240a3005999d027c016516402b005802a6ff835d015ca2a2e18276274402b9258016043992a1f585a5005c02a027801601591ee1339ff620d80a202b409f00a805647b84ce02740af0058831029c29670240a31c192b61e58055026cce6381405702680a20158cae0c2405706480a2133805601bc06e11d40a302898b206840a36d6809f0158016036409b0059091004c136004407b24aa67501ac4264a585d5018c0e60ea9baa5f7405b3d0902e0a883d1012d87661e9882142987d006e4960ef40030009f56016801900bc01641540276ea953d006df16009801a012802e009801a92e9559012c04a56e405b160832d00bc02e2fc80260fa801a00995fe0168056114802e925801a00980e6018869a7bc86fa2ed8bf20009f56051848e580901e0eb9f5e54e8fe28e440630068026016805656e405b00b8bf2009801a05192b64c59ea500bc41200584120009f5600b804a7c5a04e0009f56104802e0129f161659d721639e3202984d27a98eb23c48efe7d29f5a11b8c7265c404b1fc9ea500bc02600695b9009c09e7a940030189ea60129f3e000805a068801a55684a612884aa10c9c1a7bc80f67d240030169e327a980620009c1a2c482f201e9e32018804a7cf805a75c802e0559d0d000de3201880267a980020688dde10084ba7d29ef201a9f1601e9d7216884de03e407b15f832d01ac7ea0b340637a9804a06940277a9804a7cf802608a9d0d009c05a0069559000c04a7cf9d0e08980020099e31000dd0e0169ea6171917245ba08e264a4b20009429009c02615d832d009dd0e0129f3e01681a2377801a75c815626781fe0289e320099c1a7a980ae5ee8061009c3e202184a6009404b0129c1a01a84b67bc406b0129c1a068a49603982fe01e404b7a981a2006804a1f780561009f4a01a9d7202685be0839e31026c016892841101ac1a201280860f880b20869c3a0058411012c32e7a9805a068804a743811a78c8cce026811e75c9dbe07e815644f899201a411f02184ba1879f5a00684069a288ee236831e7ca9d922a38222174411b0689d0e0219ea6016801a1299fce2d388922369f4a7ca8c76931923245e947e15d9d71026c04a7439ea6026913e264811a75c81fa0558069046c04a026a09645a9ea67bc805a15f9f161fa85c1026dea63339ef20168d829309f1615f9d71012c4de0689ea61009f4a330809a12e84a67bc9e3203e9d720129f5a43792668258d8215f9f15012c1a202184de1009f4a12e9ef21299e3203e9d7205980b20128cc2006862676486127b5a13a50f863e927913e453857e265a03246e9f164be8dea49d87ea1df978d03eccc201681a20fc9b466d39452029913e451914e825a03248c91ba45a90de7d6862676486127b5863e09592761778c1a30a8e121c7a4c64f88de23b18eca21b826e03e921643b91664c2855a92081fa17340fb0be82c9026c1a202182be32d83927a9809a027c222743409b7ca805a068801a55384d20c3a27901ac1a205e800601c893a91b9f29016dea606883e2006832e0169c1a01a9ef212584667d29e3210085be93e8ce215c82da17b80f901ac1a20169c1a021811a75c9ea674381fa114801a027861a1809d927b582560f7806a07e933a0558f7642f90e241c827e02682f604e409f1878452006861a0e485b289e405b0469d727a99d0e07e832e11481a2006809e124849a11a805a7bc9f4a78c8ca23388572186811e0af85ae007a5021ab95b9047dd920469d72743815606883e2377805605d830205086027c5801a4ce9ed60f7825641a90d206683820498e1646d411b0469c1a7a982d60cb411b068801a11480866d29b527a9832e15d9e3211b84667d29ef20a0820a63d402b2fc92b600a40270099555028c0a64e4402f0299395006c1a200b9d727a980a278c83d6029811a114846a119846e7069ef27d28086187861a3289d0e055801a7ca88e690c82ea351411b00b9d720479f567a9a4c207ba09645a85ce62c84d1028c02e75c9ea607b9d0e05581b204b80a2625811a7d28132706a496479413301688ae7caa0560e4893a06040a300b80a104bc1b20cb857204b84aa04c412f00b811e9a9832e75c9f5662a899e7cf8a1e289812e24d828d06cc4527a981b20469f4a12684967069ef214791e506cc32e15c9ea606c8a26104812e706849a1249f4a7bc8f12172412f289807600b808604b83a20b785a506cc02e09340f70b888b203d41332249f4a7a981ee04c84a210c9c1a7bc82e203dc0f61a2869686a85cd03dc0f63458686419411f0479e3215e832d047c1a200b8242047802e0fe824d047c32e7d29ea600b9d72514914a43680a607b9d0e055819a) (ReplayFast.packedGroup 6 0x182834615a83968b19fca43986e62af8ada09388f201980da0b040673ca8e62189810d015c00a00a40070da802e02080d600e800a09c804e19f851e0ad8292186860606480e2015803215a800606e80928b182e62528066041806a1f0811a6b681362534007002802a0da861a064802e0208292038804e015803215a86220ada48e147800a00182e601ac05600b836a020a48e147803a002804e04181960698e8e3c582360fb93f5001c0ba068806a02680067469c9201c9ca1026dd4e7519d7601cc4562018225001c0b602e81fa00981060269daa02a8f76001807224ea19277e40ab6c390be823945277fa5263c69421026e32a31a8c8e32488667e0406b7589ce67759ed207da505019e3da2d7836a181894a02082921868192038804e00c856a0ada48e14786ba19683b20b9405700b836a1868192068803a01384c616482b20b0404b0a7821100bc00a0da82920a782ae005804e073802d00ec36a0a79bfe00282e60da803a189829e6ff81ee04f403b002a1de06e834a0d39bfe013860a0da81a2064813235c825a98985920a7803a02e80b202f82e609381060158a2a45585826898e0206d851a06087360e787ee116822500ec04e00bc1ca0b940170908049002c01670e8066068800a2eda496013836a020821a02c806a02680ba0648d72043a65e2a9a60e329803a02a8c062838b1e00b8e0604b81fe16a403b70e83520d3a49667e803a0bb87ce3a9839e03f40ab002a4961538149026e49625d80aa06b8149005cbb6925800a70e804e0da808208680b201a81ba01981a2056841a005406b0938c022c78149005c63a70e81ba019836a0ad800a013808208680be02c80ba06481a235c8d8e2df83522ed8b8a925860a9a8806a3e784da1888616849a09a689845a8ba9ca607f8dde1fb801501acbe23eb8bfa0c6842e05d862a3868261002dc3a0d3804e0da800a164404b1118025002dc3a0d48b8a0198192068834a9259baa013801e07280261118576161857e085800a30e8ca6325927e01a99fa7e4803b05d8261002c04e70e81ba0d2801e072802601981922df83522ed8b8a111857e08585866ea85760d3a4960da800a826819e2ae820e03f8606108400b00981922f8844615f821607885860688d72013803a07a8ffa2c88b1e2fe804a01a811a0d8800a1f9822900ec03a145804a083842e371406770e81ba0d28b7e9258be2013836a0e98626183821a087861a02681ca03180260f9844615d80ca03081c60198ade01381d1026c36a70e81ba189821e01383a60868b8a9258bf202c809a2ae8b1e05281ee06b824e2fea57a077845e05141df0cba44293f409b70e81ba0da8626087804e0e9821a2df8bb62f8860a826831a07780268658099077cbb63009c3a2df8be201383a6086831a826836a06e8626087a49607b814a283809b074a4fe0cb8d663f68099074c316831830200e851600b40c70cb836a0e99c3a06e821e0ad85e6186804e086860e0d28b7e9258bb62f8860a07280260f9844603280c203181c60198c022b781d200e8516078804a5909651074cb7e2b7834a0d38c460cf8d6613a859e28b8fde2418b4207f40672c88065071e4962ed8f3282680678ba806506ec3520d3836a02483a612782be0fd832d05fc1a60608f42427405b07b82122fc805a051414f22b9e9904fc2122fc855d01dc34e0d482a630d852204f84be0e9a22e0d2834601d836a60381ca00982e6111857e0858f0a1fb820e67e820a088413f0d383a60d482a630d852201d821a10d98b2135408b240808a046402700983fd047c04e2f3811d009c0266ff82f604f82e504cc15a068402700981de06e410f06891aa06440ff98982d1009c1ba03f80d205f814e071813210a8fc20a79106009810e565414f071813206f83ca05380e68f48fc2009810e66395a103fc38203f41c707181ba112a0fa05141c7074a49609b80e504cc3fe07182f60eb81326ea954109bc3ca6ea9585095c44a03442472c78119077c01a54e413f04f81b9009c246009a49603983ae077424757d844a077404b056802d005c016012422b0058409018c01601842270059885088c016132421300585a5019c016019420f005831101ac01601a420b005846107fc0160f641f3005975d079c01633241df00595bd074c01656041c700595c106ec01656e41b300599e9069c016418419b0059a15065c0164164183005905d05ec0165f7417700586f905cc016684415700599f1050c63622b843d04ec44e0df853e7224137005821221597da0774133005824504bc32a2a040db00590620d680da4269ad9049c01667741230cb819232b8dc5047cfce88b81220428219046c11e92580e61978119047dbaa92582c6046c016674403f39786e200f410f39f868a0aea0b903ec01607b80ea06540af00a80fa32d80ae14840fb6b681920688f9e06e40af005804e189861e10380ae03e832e3e781724188efa176838903ecbca00580ae03d840e1878cb601380fa)) (q (ReplayFast.packedGroup 6 0x60e801e4078e7e004802686281ae046980256b9ac9008cbf201a40170048026005a18a01a4017046801600480260038bb606b98020da923a09ca5d625198125308dde5159819004c3fe0f08179003c06a2fca4960088145000c00200a800e92581da051400f2f38012027806a40b800e807402b925802307b8059003c4820034013006800305e82564ef80120008419005c25605e401361080123ff802a3cc8065004e496039817a0f083ca03b400f00084ee993400b0798025000c0a600080560098bce3d9804e005a50e0028d720a980320088166003802a00d80f20049ada0228cae0af8102020802e92384523e6838675f8cbe31c837a183829e3128892344926a48f8e363839cea14f9e7900dc00a9438d720a983562f38f9692385e9003c00a9438bce2f8800e3e5940e12c400f2f38056000a50e0028d720a9800e826402f002a50e0058bce00d815e00b813900dc00a94380162f38ec600d853e6c6802e1784037002a50e0058bce1139ae600bcf9a020400f2c78b261b2400b005800201580262f3819204a808600e802e002835a00a8bfe4b18b1e2c9811a86fa04a229843e01f400b0648002021804e2f3800a00d8042003400b3e5803a00b819232b800202182be503852a943804e01580262f3803e02c811293f807e002847100fc05201e821a166403b0648cae000810202182be503852a0138bce00e9e9600f8f9e012825e0118051012e0820a69859011c002015810a6ff805900fde960648bce5958fad00ec19232b80020158bce00c803a2e28f4a3e5835a00a83729258506312403b503852a2f3807a0648cae00080860af84a6503852a2f38472616a08205885a100bc26a0ee853e1439cb5007c2e203986861a58171005c0021008289002c11a000805600989ea27f827a92580ea03e873e66d400301b8bce00f8002248800a262898e2808015002c03e00089222f9803a3e581520f88056009800a03395ee02581d5002c00200e8f9600f940e01783460158a060c8400301580261118bce14c8376015a582007834e0d1853a2e18b722df804600f803a0008bce32b8daa026800a0af863610f802e28da6060b9402f4108a1a2fe9c4e00b8119011c03e00e800201580262f3a1de2df8b722e189b2002823218d403f14c9bc214a940e2f38cae8b9a0820158346925805900ec03e2f3803a6f0807500ec03e0119fb600f803a011c0560098bce00a80ae0818fae05983cd00ec03e01580260118206059818e00e8475011e48e046803e2f38046189804a0de89e5011c03e00080560098a5a48184769258062011811616d880218698e500fc0aa0d6802a00f8096023832e32b80022f3a2e63d28fae18e861e01c8306103841e0ed83325cf403f0d6802a0cb8cae0f88bce0af803e02a8c0601cc09201c40ab0d6802a000863601580267ed811a037a49604540a714c81a1026ccaa25da2e5024c002046a0566f08141022dec205a9f5101dcdee9248a5901cccae6f0a2e610e812901bc28a068406b9258211019d83a4048179016c02603981860ea8179015c0069258059012ce6e8124007182a4a6070a36a4438ad600189d26ff858237d8121001c1c20d19c3a929a59e001403b029925100bc8ae04a4017530a049003c5920db400b32b909a01c8b7a2db8b8a12b4003005800a00081a2988800e14c81f1003e49600380160688002002a62214c84f60f28e31003c016068832e2ed80760dd400b00581a2002809632e803a022816e287800e66f80f600b403b00581a2002a05681297e600581a2815a04a00380ae00bca8a05f4017012819202280166cf8016046804a015812a00e806a22b806d005c016012808a002819228782b2015804e0da802e11e861a0ce4057022804a14a8192002804e01980562878d6a35b82b205483a60724067022804a0648cae503852a013809a005809218e800e3e58ef23c38c2602aa2e635b806502ac96e019c3a60194093022800a005809a012819232b940e14a804e10ea6d2351a2e63368a220038f960a680aa713826602440ab530811e2cd409b022804a064940e14a800a01382b212185020d0897a2888a0a820800e3bc8f0e0c98016024c16230983a6014408b094800901bdb7e1449bd501add021449e5d019cbce0a1404b0028d7213c8066022824a32a81668b9818a11d89725038049019c4f2002806615b897a25d896e287811a01a909a3e5806e012808392384b101bdabe6ce88ae6d0406b002806601a856e1c49ad6020819601b8f5a0d48299020dad625b897a3e5807308e84b101acd722888565019cd7200281ee0038bf2288a2e60ac8ca615740573258a1e8b9400b009800a08b8a7a009404b9238239002c2020d89be26af9ac26df800a14d85120009bb66f58d7205982a601282aa08f8239012c96e08e909900edbe20539ea1002dbe21519b7d001c02e0da829e020800602c804e9a2859206a800a08440070da800a012836a0a78056001802e020803a002804e) (ReplayFast.packedGroup 2 0x28006000400b000a49603983c606f40039258212005800e67e80020048172066802a002801a2eda3da028401b3ff8bb68268c0a8fd8246006801e05581b21398125007ca22009401b2858025001c00600940170068013003800205e983e00582e200880d267ea496))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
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
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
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
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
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
  have Z2171:=zu 41 0 [43,57,9] (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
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
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3165:=zu 61 0 [60,57,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  intro h16 h56 h70 h78 h87 h88 h90 h94 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31262 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [62,61,59] (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z906,(zp true [21,59] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1638,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1638,Z1638⟩,⟨(R Z2483 u80 80),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z173,(zb 11 4 (by decide)),Z173,Z173⟩,⟨Z1093,(zp true [7,11,14] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1886,(zp true [21,47,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2648,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z358 16),(zb 41 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u90 Z1335 90),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2076,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u16 Z577 16),(zb 62 2 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1467,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1467,Z1467⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3092,(zp false [27,33,51] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zu 63 1 [61,59,47] (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u87 Z979 87),(zp true [28,62] [32] 0 1 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z190,(zb 18 2 (by decide)),Z190,Z190⟩,⟨Z1110,(zp true [7,14,61] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1946,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1946,Z1946⟩,⟨Z2678,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zb 47 0 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1365,(zp true [11,19,28] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2972 u26 26),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,59] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1523,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1523,Z1523⟩,⟨bk45.2.1.1.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 0 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1001,(zp true [37,41] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,31,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z270,(zb 24 1 (by decide)),Z270,Z270⟩,⟨(R u87 Z1189 87),(zp true [7,26,31] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1991 u70 70),(zp true [26,47,61] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z483 u26 26),(zb 53 2 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1418,(zp true [11,21,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2202,(zp true [41,47,59] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk43.2.2.2.1.1,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z724,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z724,Z724⟩,⟨Z1591,(zp true [14,21,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3180,(zp false [33,57,63] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 5 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1031,(R (R (zp true [47,55] [32] 0 0 (by decide)) u56 56) u120 120),Z1031,Z1031⟩,⟨Z1863,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1863,Z1863⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z334 87),(zb 33 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(zp true [7,31,61] [] 0 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2043,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2043,Z2043⟩,⟨Z2780,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2780,Z2780⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 59 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1445,(zp true [11,31,35] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3067,(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),Z3067,Z3067⟩⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u87 Z1613 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 62 0 [63,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 63 0 [62,59,31] (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u90 Z924 90),(zp true [26,37] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u16 Z1642 16),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z177,(zb 14 2 (by decide)),Z177,Z177⟩,⟨Z1098,(zp true [7,11,31] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1890,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1890,Z1890⟩,⟨Z2652,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2652,Z2652⟩⟩,⟨⟨Z363,(zb 41 5 (by decide)),Z363,Z363⟩,⟨(R u90 Z1342 90),(zp true [11,14,21] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2082,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2082,Z2082⟩,⟨bk49.2.2.2.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨Z593,(zp true [7,14] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1475,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1475,Z1475⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3096,(zp false [27,57,63] [] 0 0 (by decide)),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zl 63 1 [62,61,59,55,47] (by decide)) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,(zp true [31,47] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1754,(zp true [19,21,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.1.1,(zp false [3,57,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z194,(zb 20 0 (by decide)),Z194,Z194⟩,⟨Z1114,(zp true [7,19,37] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1955,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1955,Z1955⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zb 47 4 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1388,(zp true [11,19,41] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [37,47,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u90 Z2979 90),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [11,21] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1541 u26 26),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 9 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1006,(zp true [37,61] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1837,(zp true [19,31,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z300,(zb 27 0 (by decide)),Z300,Z300⟩,⟨(R u87 Z1193 87),(zp true [7,28,47] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z1995 u70 70),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2742,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 54 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1422,(zp true [11,26,41] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2206,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2206,Z2206⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [23,27,63] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(zp true [11,61] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1601,(zp true [14,26,41] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 6 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1038 u88 88),(zp true [47,62] [32] 0 1 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1873,(zp true [21,26,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z341,(zb 33 5 (by decide)),Z341,Z341⟩,⟨Z1254,(zp true [7,35,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2048,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z2048,Z2048⟩,⟨(R Z2784 u120 120),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 59 4 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1450 90),(zp true [11,31,47] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3074,(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1617,(zp true [14,31,38] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 63 0 [61,47,31] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z936,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z936,Z936⟩,⟨Z1658,(zp true [14,41,61] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z181,(zb 17 0 (by decide)),Z181,Z181⟩,⟨Z1102,(zp true [7,11,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨bk109.1.1.2.1.1,(zp true [21,61,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2663,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z2663,Z2663⟩⟩,⟨⟨(R u16 Z367 16),(zb 42 3 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u90 Z1349 90),(zp true [11,14,37] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2090,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2090,Z2090⟩,⟨Z2942,(zp false [18,27,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z607,(zp true [7,31] [16] 0 0 (by decide)),Z607,Z607⟩,⟨Z1503,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1503,Z1503⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3100,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z993,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z993,Z993⟩,⟨Z1780,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1780,Z1780⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 20 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(zp true [7,21,28] [] 0 0 (by decide)),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1964,(zp true [26,37,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk49.2.1.2.2.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 48 4 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1397,(zp true [11,21,26] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2173,(zp true [37,59,62] [] 0 0 (by decide)),Z2173,Z2173⟩,⟨(R u90 Z2987 90),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,31] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1575,(zp true [14,19,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3153,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 3 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1017,(zp true [38,61] [32] 0 1 (by decide)),Z1017,Z1017⟩,⟨Z1847,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1847,Z1847⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z324 u23 23),(zb 29 0 (by decide)),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),(zp true [7,28,62] [] 0 0 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2009,(zp true [28,31,59] [] 0 0 (by decide)),Z2009,Z2009⟩,⟨(R Z2757 u56 56),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),(m.conC 9 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1432,(zp true [11,26,61] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.1.2.2.1.2.2,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z775 u80 80),(zp true [14,28] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1605,(zp true [14,26,61] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,6,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 61 1 [57,53,45] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 9 2 (by decide)),Z160,Z160⟩,⟨(R Z1063 u23 23),(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1878,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1878,Z1878⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u87 Z345 87),(zb 35 3 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1279 u26 26),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2053,(zp true [31,37,59] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 61 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u90 Z1454 90),(zp true [11,31,62] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2242,(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),Z2242,Z2242⟩,⟨Z3078,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [21,31] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1627,(zp true [14,31,59] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 1 [62,61,31] (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u87 Z967 87),(zp true [28,41] [32] 0 1 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(zp true [14,47,61] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨bk113.1.1.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z186,(zb 17 4 (by decide)),Z186,Z186⟩,⟨Z1106,(zp true [7,14,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,28,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2674,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u16 Z371 16),(zb 44 2 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [11,14,59] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2099 u120 120),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2960,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩,⟨⟨Z615,(zp true [7,37] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R Z1514 u94 94),(zp true [11,47,59] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.2.2.1.1.1,(zp false [27,53] [40] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3104,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 0 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z997,(zp true [35,41] [32] 0 1 (by decide)),Z997,Z997⟩,⟨bk43.1.1.2.2.1.2,(zp true [19,28,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 23 2 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1185 87),(zp true [7,21,47] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1975,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1975,Z1975⟩,⟨bk113.2.2.1.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z459,(zb 51 4 (by decide)),Z459,Z459⟩,⟨Z1410,(zp true [11,21,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2177,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2177,Z2177⟩,⟨Z2993,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z2993,Z2993⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [11,41] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,(zp true [14,21,28] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3171,(zp false [30,33,57] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 3 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1024,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z1024,Z1024⟩,⟨Z1856,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z330,(zb 29 5 (by decide)),Z330,Z330⟩,⟨Z1213,(zp true [7,31,41] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2018,(zp true [28,37,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2770,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z503 78),(zb 57 3 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1441 90),(zp true [11,28,47] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3052,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u88 88) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z784 16),(zp true [14,37] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u87 Z1609 87),(zp true [14,28,37] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk109.2.2.1.1.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z165,(zb 11 0 (by decide)),Z165,Z165⟩,⟨(R u87 Z1071 87),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1882,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1882,Z1882⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z354,(zb 38 0 (by decide)),Z354,Z354⟩,⟨(R u90 Z1286 90),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2060,Z2060⟩,⟨(R u87 Z2828 87),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z559,(zb 61 4 (by decide)),Z559,Z559⟩,⟨Z1458,(zp true [11,35,59] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3083,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3083,Z3083⟩⟩,⟨⟨Z883,(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨(R u16 Z1633 16),(zp true [14,35,59] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2435,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2435,Z2435⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 63 0 [62,61,47] (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z908 u26 26),(zp true [21,62] [16] 1 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1639 16),(zp true [14,37,59] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2484 u80 80),(zp false [3,27,33] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z174,(zb 11 5 (by decide)),Z174,Z174⟩,⟨Z1095,(zp true [7,11,21] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1887,(zp true [21,47,61] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2649 u56 56),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z359,(zb 41 2 (by decide)),Z359,Z359⟩,⟨(R u90 Z1336 90),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2077,(zp true [31,47,59] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2834 u120 120),(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z579,(zb 62 3 (by decide)),Z579,Z579⟩,⟨Z1468,(zp true [11,37,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3093,(zp false [27,33,57] [] 0 0 (by decide)),Z3093,Z3093⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zu 63 1 [61,59,31] (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u87 Z980 87),(zp true [31,37] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,59,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z191,(zb 18 3 (by decide)),Z191,Z191⟩,⟨Z1111,(zp true [7,14,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1949,(zp true [26,31,59] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R Z2679 u120 120),(zp false [6,17,63] [] 0 0 (by decide)),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 47 1 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1371,(zp true [11,19,31] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [37,41,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2973,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,61] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1528,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1528,Z1528⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1002,(zp true [37,47] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨bk107.1.1.2.2.2.1,(zp true [19,31,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 24 2 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 Z1190 87),(zp true [7,26,47] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1992 u70 70),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 53 3 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,(zp true [11,26,28] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨Z2203,(zp true [41,47,61] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z729 16),(R (R (zp true [11,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1593 u23 23),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3181,(zp false [51,57,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 5 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1035,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z1035,Z1035⟩,⟨Z1866,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1866,Z1866⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z335,(zb 33 2 (by decide)),Z335,Z335⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [7,31,62] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2044,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2044,Z2044⟩,⟨(R Z2781 u120 120),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 59 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1446,(zp true [11,31,37] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk107.1.2.2.1.1,(zp false [3,39] [40] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3070,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z795 16),(zp true [14,59] [32] 0 1 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1614,(zp true [14,28,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk109.2.1.2.1.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zu 63 0 [62,47,31] (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u90 Z926 90),(zp true [26,41] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1643,(zp true [14,41,47] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z178,(zb 14 3 (by decide)),Z178,Z178⟩,⟨Z1099,(zp true [7,11,37] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2653 u56 56),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u16 Z364 16),(zb 42 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u90 Z1343 90),(zp true [11,14,28] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2084,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2084,Z2084⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z594,(zp true [7,19] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1477,(zp true [11,38,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3097,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3097,Z3097⟩⟩⟩,⟨⟨⟨Z35,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120),Z35,Z35⟩,⟨Z990,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),Z990,Z990⟩,⟨Z1755,(zp true [19,26,31] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 20 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1115,(zp true [7,19,38] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1956,(zp true [26,37,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 10 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1391,(zp true [11,19,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2155,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2155,Z2155⟩,⟨Z2983,(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),Z2983,Z2983⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,21] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [14,19,28] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2312 45),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 10 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1007,(zp true [37,62] [16] 1 0 (by decide)),Z1007,Z1007⟩,⟨Z1840,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1840,Z1840⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z309,(zb 27 1 (by decide)),Z309,Z309⟩,⟨(R u87 Z1194 87),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1996,(zp true [26,61,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2751,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2751,Z2751⟩⟩,⟨⟨(R u78 Z492 78),(zb 54 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1423,(zp true [11,26,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.1.2.2.2.2.2,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,62] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1602,(zp true [14,26,47] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 61 1 [60,63,53] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 6 2 (by decide)),Z141,Z141⟩,⟨(R Z1040 u88 88),(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1875,(zp true [21,26,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u87 Z342 87),(zb 35 0 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1275 u26 26),(zp true [7,37,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,(zp true [31,35,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2785,(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),Z2785,Z2785⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 59 5 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1451 90),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3075,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u87 Z1618 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 0 [59,47,31] (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z957 u23 23),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u94 94),(zp true [14,41,62] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u94 94),(R (R (R Z1672 u80 80) u88 88) u94 94)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z183,(zb 17 1 (by decide)),Z183,Z183⟩,⟨Z1103,(zp true [7,11,61] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk109.1.1.2.2.1,(zp true [26,28,31] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2664,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u16 Z368 16),(zb 42 4 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u90 Z1353 90),(zp true [11,14,41] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2093,(zp true [35,41,47] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2946,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z611,(zp true [7,31] [32] 0 0 (by decide)),Z611,Z611⟩,⟨Z1506,(zp true [11,41,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3101,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3101,Z3101⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z994,(zp true [31,59] [32] 0 1 (by decide)),Z994,Z994⟩,⟨Z1781,(zp true [19,26,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 21 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(zp true [7,21,35] [] 0 0 (by decide)),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1967,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1967,Z1967⟩,⟨bk113.2.2.1.2.1,(zp false [6,27,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 51 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1407,(zp true [11,21,28] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2174,(zp true [37,61,62] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨(R u90 Z2988 90),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1576,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1576,Z1576⟩,⟨bk109.2.1.1.1.1,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3158,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 3 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1018,(zp true [41,47] [16] 1 0 (by decide)),Z1018,Z1018⟩,⟨Z1849,(zp true [19,38,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z326 u23 23),(zb 29 1 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [7,31,35] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2012,(zp true [28,31,62] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R Z2760 u56 56),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u90 Z499 90),(zb 57 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1433,(zp true [11,28,31] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z776,(zp true [14,31] [16] 1 0 (by decide)),Z776,Z776⟩,⟨(R u87 Z1606 87),(zp true [14,26,62] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 9 3 (by decide)),Z161,Z161⟩,⟨(R Z1064 u23 23),(R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,(zp true [21,37,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u87 Z346 87),(zb 37 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1281 90),(zp true [7,38,59] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2054,(zp true [31,37,61] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R (R Z2810 u23 23) u56 56),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 61 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1455 90),(zp true [11,35,41] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3079,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3079,Z3079⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [21,35] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u16 Z1628 16),(zp true [14,31,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 63 1 [62,59,47] (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u87 Z968 87),(zp true [28,47] [32] 0 1 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u94 94),(zp true [14,47,62] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u88 88) u94 94),(R (R (R Z1677 u80 80) u88 88) u94 94)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z187,(zb 17 5 (by decide)),Z187,Z187⟩,⟨Z1107,(zp true [7,14,47] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1939,(zp true [26,28,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2675 u120 120),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z372,(zb 44 4 (by decide)),Z372,Z372⟩,⟨Z1360,(zp true [11,14,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R Z2100 u120 120),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2968 u26 26),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [7,47] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1515 u94 94),(zp true [11,47,61] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2294,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z2294,Z2294⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z998,(zp true [35,47] [32] 0 1 (by decide)),Z998,Z998⟩,⟨bk43.1.1.2.2.1.1,(zp true [19,31,35] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z263,(zb 23 4 (by decide)),Z263,Z263⟩,⟨(R u87 Z1186 87),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1981,(zp true [26,41,59] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.2.1.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z463,(zb 51 5 (by decide)),Z463,Z463⟩,⟨Z1411,(zp true [11,21,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2178,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2178,Z2178⟩,⟨Z2999,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(zp true [11,47] [16] 1 0 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1584,(zp true [14,21,35] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3176,(zp false [30,39,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 5 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1025,(zp true [41,61] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z1858,(zp true [19,41,61] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z331,(zb 30 0 (by decide)),Z331,Z331⟩,⟨Z1215,(zp true [7,31,47] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2021,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2021,Z2021⟩,⟨Z2777,(zp false [17,20,53] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zb 57 4 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1442 90),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3053,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3053,Z3053⟩⟩,⟨⟨(R u16 Z785 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1610,(zp true [14,28,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z166,(zb 11 1 (by decide)),Z166,Z166⟩,⟨(R u87 Z1072 87),(zp true [59,61] [32] 0 1 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1883,(zp true [21,38,59] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2626,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u16 Z355 16),(zb 38 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u90 Z1287 90),(zp true [7,47,59] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2062,(zp true [31,41,59] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u87 Z2829 87),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z565,(zb 62 0 (by decide)),Z565,Z565⟩,⟨Z1459,(zp true [11,35,62] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3087,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z899,(R (R (zp true [21,55] [32] 0 0 (by decide)) u56 56) u120 120),Z899,Z899⟩,⟨Z1634,(zp true [14,35,61] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨Z2456,(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),Z2456,Z2456⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 63 0 [62,61,31] (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u90 Z920 90),(zp true [21,62] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1640,(zp true [14,37,62] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨(R Z2485 u80 80),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z175,(zb 14 0 (by decide)),Z175,Z175⟩,⟨Z1096,(zp true [7,11,26] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1888,(zp true [21,47,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2650 u56 56),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z360,(zb 41 3 (by decide)),Z360,Z360⟩,⟨(R u90 Z1337 90),(zp true [7,59,62] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2079,(zp true [31,47,61] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2893,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z582 16),(zb 62 4 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1471,(zp true [11,37,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3094,(zp false [27,33,63] [] 0 0 (by decide)),Z3094,Z3094⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zu 63 1 [61,47,31] (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u87 Z981 87),(zp true [31,41] [16] 1 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,(zp true [19,21,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z192,(zb 18 4 (by decide)),Z192,Z192⟩,⟨Z1112,(zp true [7,19,26] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1950,(zp true [26,31,61] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R Z2680 u120 120),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zb 47 2 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1383,(zp true [11,19,35] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2975,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,14] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1534,(zp true [11,59,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.1.2.2.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1004,(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),Z1004,Z1004⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 26 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1191 87),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1993 u70 70),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2731,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 53 4 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,(zp true [11,26,31] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2204,(zp true [41,47,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z730 16),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1599,(zp true [14,26,28] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3182,(zp false [53,57,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 5 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1036 u88 88),(zp true [47,59] [32] 0 1 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1869,(zp true [21,26,37] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.1.1.2.2,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zb 33 3 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2046,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2782 u120 120),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z533,(m.conC 8 (by decide)),Z533,Z533⟩,⟨Z1447,(zp true [11,31,38] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3072,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u16 Z796 16),(zp true [14,61] [16] 1 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u87 Z1615 87),(zp true [14,31,35] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 63 0 [61,59,47] (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z927 90),(zp true [26,47] [16] 1 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u16 Z1644 16),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z179,(zb 14 4 (by decide)),Z179,Z179⟩,⟨Z1100,(zp true [7,11,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk45.1.1.2.2.2.2,(zp true [21,59,61] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R Z2654 u56 56),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u70 70) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z365,(zb 42 1 (by decide)),Z365,Z365⟩,⟨(R u90 Z1347 90),(zp true [11,14,31] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2086,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2086,Z2086⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z599,(zp true [7,21] [32] 0 0 (by decide)),Z599,Z599⟩,⟨Z1480,(zp true [11,38,62] [] 0 0 (by decide)),Z1480,Z1480⟩,⟨bk107.2.1.2.1.1,(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3098,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zl 63 1 [62,61,55,47,31] (by decide)) u120 120),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z991,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z991,Z991⟩,⟨Z1778,(zp true [19,26,41] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 20 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1120,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1120,Z1120⟩,⟨Z1959,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1959,Z1959⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 48 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1393,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1393,Z1393⟩,⟨Z2171,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z2171,Z2171⟩,⟨Z2984,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,28] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1572,(zp true [14,19,31] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z88,(m.conC 11 (by decide)),Z88,Z88⟩,⟨Z1008,(zp true [38,47] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1841,(zp true [19,35,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z321 u23 23),(zb 28 0 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(zp true [7,28,59] [] 0 0 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2003,(zp true [28,31,47] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨Z2754,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z496 78),(m.conC 3 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1430,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1430,Z1430⟩,⟨bk43.2.1.1.1.1,(zp true [41,59,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(zp true [14,21] [16] 1 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1603 87),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 6 4 (by decide)),Z158,Z158⟩,⟨(R Z1041 u88 88),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1876,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1876,Z1876⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z343 87),(zb 35 1 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1276 u26 26),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,(zp true [31,37,47] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2786 u120 120),(zp false [17,27,51] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(m.conC 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1452 90),(zp true [11,31,59] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3076,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1621,(zp true [14,31,47] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,20,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 63 1 [62,61,59] (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z958 u23 23),(zp true [28,31] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z184,(zb 17 2 (by decide)),Z184,Z184⟩,⟨Z1104,(zp true [7,14,21] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk109.1.1.2.1.2,(zp true [26,28,47] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2668,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2668,Z2668⟩⟩,⟨⟨Z369,(zb 44 0 (by decide)),Z369,Z369⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [11,14,47] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2096 u120 120),(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2949,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z612 u80 80),(zp true [7,31] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1507,(zp true [11,41,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [23,63] [40] 1 0 (by decide)) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3102,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 0 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z995,(zp true [31,61] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1782,(zp true [19,28,31] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2522,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 23 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [7,21,37] [] 0 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1969,(zp true [26,38,59] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 51 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1408,(zp true [11,21,35] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2175,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2175,Z2175⟩,⟨(R u90 Z2990 90),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(zp true [11,37] [32] 0 1 (by decide)),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1578,(zp true [14,19,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.2.1.2,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3165,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3165,Z3165⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 3 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1019,(zp true [41,47] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1850,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1850,Z1850⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 29 2 (by decide)),Z328,Z328⟩,⟨(R (R u87 Z1199 87) u88 88),(zp true [7,31,37] [] 0 0 (by decide)),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2015,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z2015,Z2015⟩,⟨Z2768,(zp false [17,18,63] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R u90 Z501 90),(zb 57 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1434 u26 26),(zp true [11,28,37] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z782 16),(zp true [14,31] [32] 0 1 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u87 Z1607 87),(zp true [14,28,31] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk109.2.2.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z162,(zb 9 4 (by decide)),Z162,Z162⟩,⟨(R Z1065 u23 23),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1880,Z1880⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z348,(zb 37 3 (by decide)),Z348,Z348⟩,⟨(R u90 Z1283 90),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2056,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2056,Z2056⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(m.conC 7 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1456,(zp true [11,35,47] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3080,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [21,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1630,(zp true [14,35,47] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zu 63 1 [62,59,31] (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u87 Z969 87),(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z188,(zb 18 0 (by decide)),Z188,Z188⟩,⟨Z1108,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z1108,Z1108⟩,⟨Z1943,(zp true [26,31,41] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R Z2676 u120 120),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u16 Z373 16),(zb 44 5 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1361,(zp true [11,14,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R Z2101 u120 120),(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2970 u26 26),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1516 u94 94),(zp true [11,47,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨bk45.2.2.2.1.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 0 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z999,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z999,Z999⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,31,37] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 23 5 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1187 87),(zp true [7,21,59] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1983,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1983,Z1983⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,51,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z474,(zb 53 0 (by decide)),Z474,Z474⟩,⟨Z1412,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1412,Z1412⟩,⟨Z2179,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2179,Z2179⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [11,47] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1585,(zp true [14,21,37] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3177,(zp false [33,51,57] [] 0 0 (by decide)),Z3177,Z3177⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 5 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1029,(R (R (zp true [47,55] [16] 0 0 (by decide)) u56 56) u120 120),Z1029,Z1029⟩,⟨Z1859,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1859,Z1859⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u87 Z332 87),(m.conC 5 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1218,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1218,Z1218⟩,⟨Z2026,(zp true [28,41,47] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2778,(zp false [17,20,63] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨Z512,(m.conC 2 (by decide)),Z512,Z512⟩,⟨(R u90 Z1443 90),(zp true [11,28,59] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3063,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z786 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1611,(zp true [14,28,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk109.2.1.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z167,(zb 11 2 (by decide)),Z167,Z167⟩,⟨Z1076,(zp true [59,62] [32] 0 1 (by decide)),Z1076,Z1076⟩,⟨Z1884,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1884,Z1884⟩,⟨Z2628,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z356,(zb 38 3 (by decide)),Z356,Z356⟩,⟨(R u90 Z1290 90),(zp true [7,47,61] [] 0 0 (by decide)),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2064,(zp true [31,41,61] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u87 Z2831 87),(zp false [17,33,63] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z568,(m.conC 6 (by decide)),Z568,Z568⟩,⟨Z1464,(zp true [11,37,41] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3089,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R Z904 u26 26),(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1636,(zp true [14,35,62] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2478,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 63 0 [62,59,47] (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u90 Z923 90),(zp true [26,28] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u16 Z1641 16),(zp true [14,38,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2486 u80 80),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z176,(zb 14 1 (by decide)),Z176,Z176⟩,⟨Z1097,(zp true [7,11,28] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1889,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1889,Z1889⟩,⟨(R Z2651 u56 56),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z361 16),(zb 41 4 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u90 Z1341 90),(zp true [11,14,19] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2080,(zp true [31,47,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z589,(zp true [7,11] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1474,(zp true [11,38,47] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3095,(zp false [27,53,63] [] 0 0 (by decide)),Z3095,Z3095⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 63 1 [59,47,31] (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z986,(zp true [31,41] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1742,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z193,(zb 18 5 (by decide)),Z193,Z193⟩,⟨Z1113,(zp true [7,19,31] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1953,(zp true [26,31,62] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨Z2681,(zp false [6,18,63] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zb 47 3 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1385,(zp true [11,19,37] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u90 Z2976 90),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,19] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [11,61,62] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 7 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1005,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z1005,Z1005⟩,⟨Z1833,(zp true [19,31,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 26 2 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1192 87),(zp true [7,28,31] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1994 u70 70),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2734,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z486 78),(zb 53 5 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1421,(zp true [11,26,37] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2205,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2205,Z2205⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,59] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u87 Z1600 87),(zp true [14,26,31] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2328 109),(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 61 0 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 6 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1037 u88 88),(zp true [47,61] [32] 0 1 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1870,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1870,Z1870⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 33 4 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(zp true [7,35,59] [] 0 0 (by decide)),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2047,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2047,Z2047⟩,⟨(R Z2783 u120 120),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 59 3 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1449,(zp true [11,31,41] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3073,(R (zp false [23,53,63] [] 0 0 (by decide)) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z797 16),(zp true [14,61] [32] 0 1 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u87 Z1616 87),(zp true [14,31,37] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 63 0 [61,59,31] (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z932,(zp true [26,47] [32] 0 1 (by decide)),Z932,Z932⟩,⟨(R u16 Z1645 16),(zp true [14,41,59] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.1.1.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z180,(zb 14 5 (by decide)),Z180,Z180⟩,⟨Z1101,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z1101,Z1101⟩,⟨bk45.1.1.2.2.2.1,(zp true [21,59,62] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2662,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Z2662,Z2662⟩⟩,⟨⟨Z366,(zb 42 2 (by decide)),Z366,Z366⟩,⟨(R u90 Z1348 90),(zp true [11,14,35] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2088,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2088,Z2088⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z605,(zp true [7,28] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1490,(zp true [11,41,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3099,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zl 63 1 [62,59,55,47,31] (by decide)) u120 120),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z992,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),Z992,Z992⟩,⟨Z1779,(zp true [19,26,47] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 20 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1128,(zp true [7,21,26] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1962,(zp true [26,37,59] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk49.2.1.2.2.2.1,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 48 2 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1394,(zp true [11,19,59] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2172,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2172,Z2172⟩,⟨(R u90 Z2985 90),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1573,(zp true [14,19,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 6 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1009,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z1009,Z1009⟩,⟨Z1843,(zp true [19,37,47] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zb 28 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [7,28,61] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2006,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z2006,Z2006⟩,⟨(R Z2756 u56 56),(zp false [17,18,27] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 54 5 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1431,(zp true [11,26,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.1.2.2.1.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(zp true [14,21] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,(zp true [14,26,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk45.2.1.2.2.1,(zp false [3,6,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 9 0 (by decide)),Z159,Z159⟩,⟨Z1042,(R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1877,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1877,Z1877⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z344,(zb 35 2 (by decide)),Z344,Z344⟩,⟨(R Z1278 u26 26),(zp true [7,37,61] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2051,Z2051⟩,⟨Z2787,(zp false [17,27,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.2.1.1,(m.conC 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1453 90),(zp true [11,31,61] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2241 107),(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,(zp false [24,39,51] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [21,26] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1625,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 63 1 [62,61,47] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z959 u23 23),(zp true [28,35] [32] 0 1 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [14,47,59] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2505 49),(zp false [3,33,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,(zb 17 3 (by decide)),Z185,Z185⟩,⟨Z1105,(zp true [7,14,28] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2669,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u16 Z370 16),(zb 44 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2098 u120 120),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2958,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z614 u80 80),(zp true [7,35] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1513 u94 94),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [27,29] [40] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3103,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3103,Z3103⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z996,(zp true [31,62] [32] 0 1 (by decide)),Z996,Z996⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 23 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(zp true [7,21,38] [] 0 0 (by decide)),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z1972,(zp true [26,41,47] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z455,(zb 51 2 (by decide)),Z455,Z455⟩,⟨Z1409,(zp true [11,21,37] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2176,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2176,Z2176⟩,⟨(R u90 Z2991 90),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [11,41] [16] 1 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1579,(zp true [14,21,26] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3169,(zp false [30,33,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 3 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1023,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z1023,Z1023⟩,⟨Z1853,(zp true [19,41,47] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u87 Z329 87),(zb 29 3 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1212,(zp true [7,31,38] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2017,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2017,Z2017⟩,⟨Z2769,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 57 2 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),(zp true [11,28,41] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2225 43),(zp true [47,59,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3047,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),Z3047,Z3047⟩⟩,⟨⟨(R u16 Z783 16),(zp true [14,35] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1608,(zp true [14,28,35] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z164,(zb 10 3 (by decide)),Z164,Z164⟩,⟨(R u87 Z1070 87),(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1881,(zp true [21,37,59] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z353,(zb 37 4 (by decide)),Z353,Z353⟩,⟨(R u90 Z1284 90),(zp true [7,41,61] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2058,(zp true [31,41,47] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R (R Z2812 u23 23) u56 56),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 61 2 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1457,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1457,Z1457⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3082,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [21,47] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u16 Z1631 16),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zu 63 1 [62,47,31] (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z970,(zp true [28,61] [32] 0 1 (by decide)),Z970,Z970⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z189,(zb 18 1 (by decide)),Z189,Z189⟩,⟨Z1109,(zp true [7,14,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1944,(zp true [26,31,47] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R Z2677 u120 120),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z386,(m.conC 4 (by decide)),Z386,Z386⟩,⟨Z1362,(zp true [11,19,26] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [35,59,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2971 u26 26),(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z618,Z618⟩,⟨Z1521,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1521,Z1521⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1000,(zp true [35,61] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,31,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 24 0 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1188 87),(zp true [7,21,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1990,(zp true [26,47,59] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,57,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 53 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,(zp true [11,21,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2201,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2201,Z2201⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (zp true [11,55] [16] 0 0 (by decide)) u56 56) u120 120),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1588,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1588,Z1588⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3179,(zp false [33,51,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 5 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1030,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z1030,Z1030⟩,⟨Z1862,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1862,Z1862⟩,⟨Z2575,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2575,Z2575⟩⟩,⟨⟨Z333,(m.conC 11 (by decide)),Z333,Z333⟩,⟨(R Z1222 u23 23),(zp true [7,31,59] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2032,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2032,Z2032⟩,⟨Z2779,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),Z2779,Z2779⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 59 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1444,(zp true [11,28,62] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3065,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z3065,Z3065⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u87 Z1612 87),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 11 3 (by decide)),Z172,Z172⟩,⟨(R u87 Z1083 87),(zp true [61,62] [32] 0 1 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1885,Z1885⟩,⟨Z2636,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2636,Z2636⟩⟩,⟨⟨Z357,(zb 41 0 (by decide)),Z357,Z357⟩,⟨Z1306,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1306,Z1306⟩,⟨Z2067,(zp true [31,41,62] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u87 Z2832 87),(zp false [17,51,63] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u16 Z576 16),(zb 62 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1466,(zp true [11,37,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3091,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z905 u26 26),(zp true [21,59] [16] 1 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u16 Z1637 16),(zp true [14,37,47] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2482,(zp false [3,24,39] [] 0 0 (by decide)),Z2482,Z2482⟩,(m.sepC 63 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
