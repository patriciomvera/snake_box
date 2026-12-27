import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s35724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 1062937482922655764) (lf 57349)) (node (lf 10773348923200854310916) (lf 1144021519950659638) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181295691) (lf 7527028273677414498334) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205487591464) (lf 1144027563506122816) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110510650499207) (lf 3359067) (lf 882806692772347960) (lf 110510650499207)) (node (lf 8560118009301034123400) (lf 136350381604984) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858317001) (lf 1116979577328959518) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 140752454778892) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015049) (lf 9664225324) (lf 9003074047650059616292) (lf 97316511015049)) (node (lf 2007219) (lf 1116992772810670134) (lf 2007219) (lf 2007219)) (node (lf 8120901657) (lf 100059853537324) (lf 8120901657) (lf 8120901657)) (node (lf 8523800691) (lf 7674485120582419595272) (lf 8523800691) (lf 8523800691))) (node (node (lf 6789122479188201341064) (lf 1116982328389730334) (lf 8781713125362212110384) (lf 6789122479188201341064)) (node (lf 21475369016) (lf 927825091356885016) (lf 21475369016) (lf 21475369016)) (node (lf 876647) (lf 1117004865827602478) (lf 876647) (lf 876647)) (node (lf 9408965512754617893054) (lf 104464343203852) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3506491) (lf 104464611803172) (lf 1597579)) (node (lf 1035927981128999074) (lf 136352529055808) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114947084) (lf 1144001175226777630) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 927851482723237960) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399556) (lf 3211625) (lf 1044949473497514064) (lf 7379454317793767399556)) (node (lf 59926403964965) (lf 83572548403224) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353737) (lf 1008898681950552104) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 122607895838776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638256168252850312) (lf 10939924604) (lf 855785095410679846) (lf 7674638256168252850312)) (node (lf 105015777091751) (lf 1144024266179592264) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 139646432968748) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 6125057697579801018376) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797005) (lf 92369916493864) (lf 1044942878441013316) (lf 10805797005)) (node (lf 125907840344261) (lf 7527091320773662916632) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 918834384642506806) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 855777397084340236) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 1098969579281874982) (lf 13221601413)) (node (lf 26940786647049) (lf 1008918479804039244) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 9371765731446508404766) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 9372026965513663807564) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3277173) (lf 8560036937906308562980) (lf 1155085)) (node (lf 61026049810447) (lf 92368640933928) (lf 61026049810447) (lf 61026049810447)) (node (lf 974937) (lf 92367298756648) (lf 974937) (lf 974937)) (node (lf 141303419363505) (lf 1044957720103157796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1253525) (lf 1008889885857439768) (lf 855785095679115306) (lf 1253525)) (node (lf 31339772715033) (lf 131951060025456) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389402717) (lf 1117005965339246636) (lf 8389402717) (lf 8389402717)) (node (lf 9445854496202495295672) (lf 8560054936911655288840) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88521357582479) (lf 136352529055788) (lf 8781713156148537688168) (lf 88521357582479)) (node (lf 40136939708425) (lf 7600959361861928157208) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 8265069186607118663734) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 1153051256375050252) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 882802294725836848) (lf 13356032135)) (node (lf 128105521160359) (lf 1080987063388209187) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 8265060166213724373022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307833233612) (lf 1117024657305698416) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113809185431691) (lf 3506557) (lf 9002803831672416895012) (lf 113809185431691)) (node (lf 11216124826914795126824) (lf 139647641436204) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 2023647) (lf 9371954888128416448552) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 140752455073840) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 878294296917508126) (lf 1153049059365027882) (lf 12282224791)) (node (lf 16711622809) (lf 9371657641756916432920) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738600517712) (lf 100063880069166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832141406) (lf 8707800026287440527368) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 15100813457) (lf 10939760686) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035269) (lf 9371873814539030609944) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 927851479636181056) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 8560054940210190172174) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3309875) (lf 1153014973027663892) (lf 548875)) (node (lf 1368103) (lf 112155286855744) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 756691607138664478) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 1144037459110920256) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 92918464454789) (lf 3375457) (lf 1071957877122252856) (lf 92918464454789)) (node (lf 3154468875) (lf 139651063988348) (lf 3154468875) (lf 3154468875)) (node (lf 123709085573321) (lf 819747494782402600) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 122606285127700) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316510998665) (lf 13087408174) (lf 855777398829170726) (lf 97316510998665)) (node (lf 16443187349) (lf 112159850332224) (lf 16443187349) (lf 16443187349)) (node (lf 16711885001) (lf 1008906378532012076) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 738678308946083848) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161576584) (lf 1144003926154002462) (lf 140750240497714) (lf 7969822190145161576584)) (node (lf 1597507) (lf 83571205570584) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 113258019799086) (lf 1892581) (lf 1892581)) (node (lf 141303956250849) (lf 1098966279404814348) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1062939682751217700) (lf 1409359877)) (node (lf 1384489) (lf 918844288233209928) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1008893184392413214) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 9372026963314640552008) (lf 1925227) (lf 1925227))) (node (node (lf 5033287691) (lf 3178861) (lf 140751448309840) (lf 5033287691)) (node (lf 59926672416781) (lf 819742003264143390) (lf 59926672416781) (lf 59926672416781)) (node (lf 8855446076609906966728) (lf 819747495453573160) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510992432) (lf 114359947485264) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094675) (lf 878288798956634136) (lf 7674728331454972461094) (lf 10403094675)) (node (lf 105015642841255) (lf 112159850725452) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827019) (lf 1080973869248479276) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 8560027915313891016712) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319061) (lf 4295327779) (lf 1071986466437841004) (lf 1319061)) (node (lf 8412634141899923931268) (lf 9150404799263056248856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1116992771199598646) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 7231916387398939181068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3457353) (lf 828755800662409258) (lf 1105927)) (node (lf 57727112224777) (lf 112161125793868) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 1008893184392560670) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 9150593980134220103758) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787531) (lf 3424633) (lf 6789167521225479897124) (lf 112709673787531)) (node (lf 11142328842871013457934) (lf 1080956279210246184) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 581655) (lf 8265042157312772997160) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 122608298541094) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080579607) (lf 1080947480969371672) (lf 1153022671085568042) (lf 2080579607)) (node (lf 66524816023593) (lf 139647641436284) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305037) (lf 1117015860944044076) (lf 15101305037) (lf 15101305037)) (node (lf 1040507) (lf 1153018270757289992) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140627843104918) (lf 139651063988268) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 900803496679899160) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 9371873831031705026614) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 747685508603494414) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852209159) (lf 3211601) (lf 1071953479075741744) (lf 40133852209159)) (node (lf 128104984289445) (lf 1117015863829921888) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843434573) (lf 9371864810638310735902) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897071) (lf 1004392885984198664) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 113810124955787) (lf 3408255) (lf 8707691955289546227748) (lf 113810124955787)) (node (lf 16107577512) (lf 113259361976366) (lf 16107577512) (lf 16107577512)) (node (lf 2023575) (lf 9372062974519473537064) (lf 2023575) (lf 2023575)) (node (lf 8389566579) (lf 1044957721445335096) (lf 8389566579) (lf 8389566579))) (node (node (lf 13745439023113) (lf 107212987269150) (lf 855785096081768496) (lf 13745439023113)) (node (lf 172631513251882) (lf 756688304577249304) (lf 172631513251882) (lf 172631513251882)) (node (lf 1585320401457315920) (lf 123151745286190) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358985975) (lf 8707908112678497615880) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 319523) (lf 107214598045750) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 9371954879332323426328) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 109959484866624) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 8560226076996030562318) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1153018271562596372) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 113262784528448) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388921925) (lf 86865713922078) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 136347764326464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110511187435657) (lf 3490145) (lf 129755124072556) (lf 110511187435657)) (node (lf 15704875170) (lf 819738704729260056) (lf 15704875170) (lf 15704875170)) (node (lf 123709085573265) (lf 927833887449907240) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788341966) (lf 122606553661476) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114910844559501) (lf 13087408192) (lf 1153014974235623462) (lf 114910844559501)) (node (lf 1098979476094877844) (lf 136349106503744) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1007709) (lf 1144014369366392876) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 801728703729385480) (lf 17114783975) (lf 17114783975))) (node (node (lf 253979) (lf 107213658374184) (lf 140750240546872) (lf 253979)) (node (lf 1614019) (lf 918817891967942680) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1144037459110920238) (lf 1876131) (lf 1876131)) (node (lf 1157564758855909600) (lf 855774098549407756) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 765703206855852070) (lf 2483134469)) (node (lf 57727112241189) (lf 1080973874818842696) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 1144001175226794014) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 8855365009061525962828) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3342703) (lf 140753058922600) (lf 11476770955)) (node (lf 26941189349415) (lf 927828394321231902) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728707) (lf 819747499480105000) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 134155385176180) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 89620398587928) (lf 6789194546121779052586) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1117005966950203470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 927853678659469356) (lf 1728667) (lf 1728667)) (node (lf 141303956185305) (lf 6494001586253917896712) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1810581) (lf 112161125400620) (lf 8707800059272789360708) (lf 1810581)) (node (lf 5302198343) (lf 918817891968090136) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 9150485880549023481910) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 9002803818478277361676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 1044928582776586282) (lf 4765048839)) (node (lf 57728185999369) (lf 1008919579315667022) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 1144001175226941470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630988) (lf 1117005965608026190) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918813498284261508) (lf 3539321) (lf 8781415881189735350308) (lf 918813498284261508)) (node (lf 62125695688749) (lf 9664200748) (lf 62125695688749) (lf 62125695688749)) (node (lf 1827033) (lf 9371846801737359360040) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 1004403883784994864) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691241495) (lf 1116999920173121560) (lf 8560172049193664806954) (lf 3691241495)) (node (lf 12416639145) (lf 6715326495137909162008) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 131949717749804) (lf 778319) (lf 778319)) (node (lf 139654823035114) (lf 8781478916191355863048) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10805829785) (lf 109964249595950) (lf 10805829785) (lf 10805829785)) (node (lf 99135754527523827993837576) (lf 8855355973274968883224) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986815079) (lf 9371954895824997842998) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 828750301896310798) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061028098481635332) (lf 3424597) (lf 882803394237464626) (lf 9740061028098481635332)) (node (lf 101716705222793) (lf 1144037461594194016) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750395977) (lf 927828392979054622) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 1004417075240370184) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927820697673220230) (lf 3539327) (lf 1044939578161299492) (lf 927820697673220230)) (node (lf 7717969971) (lf 9664692270) (lf 7717969971) (lf 7717969971)) (node (lf 729161) (lf 109955994992684) (lf 729161) (lf 729161)) (node (lf 13724936103172250681444) (lf 129757338910828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330428896601853558792) (lf 89620801388574) (lf 882809992380973104) (lf 10330428896601853558792)) (node (lf 12819284126) (lf 9150341748868272947224) (lf 12819284126) (lf 12819284126)) (node (lf 141302345441441) (lf 139646432968750) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358953151) (lf 720657313635139596) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368227) (lf 927848737836482614) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 1116976278794076184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 1080976068271767616) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 747685509006147604) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 765702107344224292) (lf 1335431)) (node (lf 127005875314855) (lf 123158389325888) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162573) (lf 1008893184392396830) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 8855355999663247949896) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379382255801213173892) (lf 3195235) (lf 1044942876427747396) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 927825095786348568) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 92367298592808) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946257) (lf 122607358967856) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6493974569610265067656) (lf 113262785069134) (lf 8707655927592038826022) (lf 6493974569610265067656)) (node (lf 11437512781245968695318) (lf 1008916277358231624) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 614427) (lf 123151745286188) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 1044923083607834632) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 927848736896958504) (lf 8781695115361749106744) (lf 1269907)) (node (lf 5167980613) (lf 83571205586968) (lf 5167980613) (lf 5167980613)) (node (lf 1892515) (lf 136347764326446) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 6494001588452941152268) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 882796797167697958) (lf 10000343173)) (node (lf 31338833174537) (lf 109964250021960) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707800064226900869260) (lf 8264961087021922041886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 1008918475039309900) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3457393) (lf 140753461575790) (lf 13624270987)) (node (lf 61026184060967) (lf 86871083286558) (lf 61026184060967) (lf 61026184060967)) (node (lf 1531287651155116100) (lf 927833887450071080) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 141303419363561) (lf 1004399484933111844) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876947) (lf 107212584779800) (lf 8560081977201117233194) (lf 10268876947)) (node (lf 1515577) (lf 1117015862554853472) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 112158508154924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360888) (lf 6494019600652427411464) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551960965571011592206) (lf 123158389325868) (lf 1153051260133146692) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 1116976278525181976) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 8855355989767643299894) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 8707691942095406694412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 140748898172970) (lf 13355786375)) (node (lf 128104447402149) (lf 113260637421646) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297862) (lf 9150485867354883948574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 9372026976508780085344) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43432789794823) (lf 3391869) (lf 855780697229885476) (lf 43432789794823)) (node (lf 35737416605737) (lf 123154966773804) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728711) (lf 8265069178910537269288) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014896) (lf 1044957720908464176) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282175639) (lf 1143997876691820568) (lf 8560226092389193351210) (lf 12282175639)) (node (lf 136901614297257) (lf 8264852997332330070040) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 139646433460268) (lf 1827023) (lf 1827023)) (node (lf 1711436586065690716) (lf 1071961174046523400) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 123705863954585) (lf 123158389325870) (lf 123705863954585) (lf 123705863954585)) (node (lf 110514274869385) (lf 8265069170114444247064) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1116992771468492854) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 6789140487533087719438) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152083657170950) (lf 3408215) (lf 1071954578587369522) (lf 9740205152083657170950)) (node (lf 6789194545579406164104) (lf 131952335093872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 101553901350691461298487368) (lf 9371954882630858309662) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361578709332567834670) (lf 950356287794053132) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 79724190736521) (lf 107212585435160) (lf 8560172045895129923620) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 918834389206007862) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967257) (lf 131948911902764) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 140753864745076) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 927848736225869854) (lf 1153029268558086192) (lf 10330573028832560988168)) (node (lf 139650796011678) (lf 819738698689380376) (lf 139650796011678) (lf 139650796011678)) (node (lf 9445746397716005191840) (lf 1117002666804314158) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445881521099734106334) (lf 765699906978791436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10773096719422698307588) (lf 1080971125167358006) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8560262142083443769480) (lf 756691601904173086) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820872) (lf 1008919572671742016) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457327) (lf 828750302298963988) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3162419) (lf 1071944682177413140) (lf 548869)) (node (lf 11342749829) (lf 109962102112320) (lf 11342749829) (lf 11342749829)) (node (lf 99740291179273090748661770) (lf 8264898036627138740254) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205353373736) (lf 1080987063388209216) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92919001325703) (lf 3391835) (lf 936849888300892216) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 136352529088632) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 123709085573325) (lf 9372062969021915398174) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 950349690858405902) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114908697059465) (lf 13087408172) (lf 1153051257985663012) (lf 114908697059465)) (node (lf 1515685) (lf 100065222819894) (lf 1515685) (lf 1515685)) (node (lf 15101272265) (lf 900819985864507436) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 8559928836122088685576) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969714099905612644488) (lf 1116999920575774750) (lf 9003074054247129382960) (lf 7969714099905612644488)) (node (lf 21475369008) (lf 1008889885857513496) (lf 21475369008) (lf 21475369008)) (node (lf 942183) (lf 112158508154926) (lf 942183) (lf 942183)) (node (lf 141304358969585) (lf 882793497290637324) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1597587) (lf 3522875) (lf 882795697656070180) (lf 1597587)) (node (lf 1035920284480454790) (lf 10939760704) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939107644646129676) (lf 86865713938462) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150634525732254580904) (lf 1008916276016054344) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1138699) (lf 3260777) (lf 1062963872007028816) (lf 1138699)) (node (lf 59926403964941) (lf 1143997877900525592) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085524113) (lf 1080956277062221864) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695729) (lf 14966833312) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674638256168252833928) (lf 13087408252) (lf 8560118003799113007142) (lf 7674638256168252833928)) (node (lf 135802505339063) (lf 1008918476381487180) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 918844280247222316) (lf 1810635) (lf 1810635)) (node (lf 113643491687329514818043960) (lf 6493992579054663139336) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319067) (lf 107213659013160) (lf 1062957276950528068) (lf 1319067)) (node (lf 112713432342661) (lf 7600878297068635340824) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 927841584031465526) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 8707628891700623392780) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 140748629737510) (lf 13221666949)) (node (lf 57727649128485) (lf 1080976073842098252) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028331806735) (lf 900806791725056030) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 1117004866096398412) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206988890263601156) (lf 3252619) (lf 8781397866791225835556) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 900812294115098664) (lf 61026049777679) (lf 61026049777679)) (node (lf 729111) (lf 1144006672785080360) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 1062965521542905892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876933) (lf 1008895936929988632) (lf 7231952432688632627242) (lf 10268876933)) (node (lf 66524279136297) (lf 1144046256412147824) (lf 66524279136297) (lf 66524279136297)) (node (lf 761933) (lf 113258019799084) (lf 761933) (lf 761933)) (node (lf 2056315) (lf 1153014972222357512) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282383) (lf 10939760684) (lf 1153055660595642472) (lf 105014166282383)) (node (lf 57729259986953) (lf 8265042148516679974936) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 8855364996966898057270) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 1153055654421626892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 936845490254381104) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1080987066810892384) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 8855355976573503766558) (lf 1712209) (lf 1712209)) (node (lf 131957302001868) (lf 9372063014101892137072) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 87420906365063) (lf 3539325) (lf 1153018272636338212) (lf 87420906365063)) (node (lf 11216124835161333661736) (lf 100065222246446) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1826967) (lf 9150666016837537234984) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 122608298639410) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 86864371671070) (lf 9003074050948594499626) (lf 12282159239)) (node (lf 136901614182553) (lf 756688303235072024) (lf 136901614182553) (lf 136901614182553)) (node (lf 12986944728738600517712) (lf 109955995140142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832075870) (lf 8781587002582412951560) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 123705863905425) (lf 13087244334) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455598217) (lf 8855446045267516456984) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1008916274136809536) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 8707655914397899292686) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326259) (lf 855780696156143636) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 112163272884288) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197963) (lf 9371702681051725103134) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 1117024657037197376) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92919001325701) (lf 3408225) (lf 140749837697080) (lf 92919001325701)) (node (lf 7181033515) (lf 711652313672171544) (lf 7181033515) (lf 7181033515)) (node (lf 132505178595529) (lf 92363272060968) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374758) (lf 122608298393620) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114908697043081) (lf 107214598701110) (lf 7231889380094826070054) (lf 114908697043081)) (node (lf 1351829) (lf 113259361976384) (lf 1351829) (lf 1351829)) (node (lf 14564270233) (lf 1080963973643681836) (lf 14564270233) (lf 14564270233)) (node (lf 16712130743) (lf 747685508200841224) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822190145161560200) (lf 1144021518340046878) (lf 936853188446388280) (lf 7969822190145161560200)) (node (lf 565315) (lf 1143997876691894296) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1080987063388209198) (lf 1925349) (lf 1925349)) (node (lf 141304291852528) (lf 6272631652368769122316) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1071946882005975076) (lf 2483101701)) (node (lf 26940786663461) (lf 927851487487967304) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871693) (lf 1080950779504082974) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 1117002667073142856) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033517067) (lf 3195245) (lf 1062977066146562152) (lf 5033517067)) (node (lf 59926403915789) (lf 86871082795038) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855378520966094717072) (lf 8264961092519480180776) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225344864161882050265136) (lf 129756533358700) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013707411) (lf 878294296514854936) (lf 8560226090190170095654) (lf 12013707411)) (node (lf 105015642841239) (lf 1144026465202847820) (lf 105015642841239) (lf 105015642841239)) (node (lf 2056415) (lf 1117002666804314156) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 8781388844198808289288) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319053) (lf 10939269164) (lf 140753327603820) (lf 1319053)) (node (lf 1026930679425286276) (lf 819738703387082776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 100063880151094) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 7674638245168773726220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 104465014456362) (lf 1006706695)) (node (lf 31339370061833) (lf 112163273277516) (lf 31339370061833) (lf 31339370061833)) (node (lf 100948774286038799349235726) (lf 1080950779504230430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 1008919574550937678) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758472331) (lf 3449251) (lf 855777398694952996) (lf 13758472331)) (node (lf 1450033) (lf 92368641425448) (lf 1450033) (lf 1450033)) (node (lf 974871) (lf 8855337967672552390696) (lf 974871) (lf 974871)) (node (lf 141303419347153) (lf 140752454991910) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 1062953977073467434) (lf 3691192343)) (node (lf 66524816023577) (lf 6198817661073102192664) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843421) (lf 123153624596524) (lf 1843421) (lf 1843421)) (node (lf 1007723) (lf 7674647250169005228040) (lf 1007723) (lf 1007723))) (node (node (lf 8191210140627843104910) (lf 107214597963822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 9371846792941266337816) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 8855446061760190873654) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 765699907113009166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541666164741) (lf 3244369) (lf 1098975076840013872) (lf 22541666164741)) (node (lf 101716168319113) (lf 1117015865977405536) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412361) (lf 8265069173412979130398) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 122608298295304) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 3441023) (lf 8781478931584518651940) (lf 113810124955783)) (node (lf 16107577488) (lf 123154966773806) (lf 16107577488) (lf 16107577488)) (node (lf 9076798002143725928598) (lf 1144006672785571880) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867109) (lf 1062965522885083192) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31337759301653) (lf 107212987285534) (lf 8560118009296671146032) (lf 31337759301653)) (node (lf 172631513251866) (lf 7379454317788934766616) (lf 172631513251866) (lf 172631513251866)) (node (lf 141302345474257) (lf 131948912050222) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358985967) (lf 8781695088973470040072) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 352291) (lf 900819991971561526) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 9150666008041444212760) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642343) (lf 1144024264971190336) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 8707908115977032499214) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 140750240251924) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 123151745286179) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 900806791724892190) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 1144050653250650176) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110512261177481) (lf 3514795) (lf 130854635700334) (lf 110512261177481)) (node (lf 128654337392778) (lf 83572547911704) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178595473) (lf 1008898681950535720) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144045712696983758) (lf 116009886548010) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97317584773257) (lf 109964250185800) (lf 6789194543922755797030) (lf 97317584773257)) (node (lf 1499191) (lf 9664692288) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 109955995140140) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 828750301493657608) (lf 17114783927) (lf 17114783927))) (node (node (lf 221203) (lf 92369916002344) (lf 7674728341350577111096) (lf 221203)) (node (lf 1630403) (lf 1008889885857529880) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1117024657037197358) (lf 1925351) (lf 1925351)) (node (lf 141303889133792) (lf 7674584201973245181964) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 792724804620124198) (lf 2483200005)) (node (lf 31339370061863) (lf 1117002669690388552) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629901) (lf 819741997895434270) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 9371873843126332932172) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3375473) (lf 1071986464424575084) (lf 13624254603)) (node (lf 26941189349391) (lf 1008893187614048286) (lf 26941189349391) (lf 26941189349391)) (node (lf 1990867) (lf 9371765736944066543656) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 17181597856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677893651) (lf 107212584632344) (lf 855780697632538666) (lf 1677893651)) (node (lf 9076626847213796245654) (lf 113259362353230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1008918473160097836) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 7674593206973476683784) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1810573) (lf 112163272884268) (lf 9002947964452679057476) (lf 1810573)) (node (lf 98531217785703672605851654) (lf 927825091357048856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 900819989354315830) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 1153018271025725452) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3440973) (lf 1062942981286101034) (lf 9597689991)) (node (lf 97318121824421) (lf 1080977173353726030) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967755) (lf 7527172388865490616350) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016382146554406048989228) (lf 1144027563506499662) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3187075) (lf 9002776810074652622884) (lf 1171471)) (node (lf 35737416622121) (lf 109960827043884) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777863) (lf 8265060171711282511912) (lf 1777863) (lf 1777863)) (node (lf 141303419314353) (lf 116011228856368) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893331) (lf 89620399226904) (lf 8707746001783609655338) (lf 10268893331)) (node (lf 12416639129) (lf 711652308303462424) (lf 12416639129) (lf 12416639129)) (node (lf 1040479) (lf 1144046255204073516) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675347548) (lf 1153022668803866632) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805829777) (lf 112163272884270) (lf 10805829777) (lf 10805829777)) (node (lf 99135754527527676485877768) (lf 9150503878454858579992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 9150666024534118629430) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 104464343220238) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205143286557491204) (lf 3473749) (lf 936846589766008882) (lf 9740205143286557491204)) (node (lf 128105521225897) (lf 1144037463741677664) (lf 128105521225897) (lf 128105521225897)) (node (lf 62127843418185) (lf 8855446048566051340318) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324271) (lf 1044957718224109576) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 927828394321764490) (lf 13086605347) (lf 1062953976670814244) (lf 927828394321764490)) (node (lf 11289920813158002606098) (lf 139647641436206) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 991321) (lf 112155286683692) (lf 991321) (lf 991321)) (node (lf 16712114419) (lf 130856850538606) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573011789929414664) (lf 107212987432990) (lf 1062953977476120624) (lf 10330573011789929414664)) (node (lf 17047216310) (lf 756688308603781144) (lf 17047216310) (lf 17047216310)) (node (lf 141302345375905) (lf 918844280247222318) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358887615) (lf 6493920523659648335884) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 9372062965723380514840) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 1117004865827602496) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 765699907515662356) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 792723705108496420) (lf 1597575)) (node (lf 127004935774343) (lf 131952334995520) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114947140) (lf 1080950779504066590) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 918844283468480584) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 1062957274937262148) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 1008889889079164952) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 1144006672784916520) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 116010423418930) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7674566190327676371080) (lf 123158389719136) (lf 8781442903887011250214) (lf 7674566190327676371080)) (node (lf 11437512781245968597014) (lf 1080973871396290632) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1007643) (lf 131948912050220) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 1062937482117349384) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269899) (lf 1008898686447255592) (lf 9003056044246666379320) (lf 1269899)) (node (lf 4899512325) (lf 1143997876691910680) (lf 4899512325) (lf 4899512325)) (node (lf 1990891) (lf 1144050653250650158) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8707610877302113878028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 936839992696242214) (lf 11074084997)) (node (lf 57728185999399) (lf 1144024267454660680) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132620) (lf 8855256897381701435422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 9371954907919625748556) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476885643) (lf 3482023) (lf 6494001601647080685604) (lf 11476885643)) (node (lf 61026184060943) (lf 1144001176435408926) (lf 61026184060943) (lf 61026184060943)) (node (lf 1531274456746983444) (lf 1008898681950699560) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 132507192074449) (lf 1004403882979688484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268876947) (lf 900827138058944536) (lf 8707655929791062081578) (lf 10268876947)) (node (lf 35737953558569) (lf 123154967003232) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 1144026463994478636) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812229816) (lf 6789167505832317108232) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1288081172555055126) (lf 131952334995500) (lf 8707908152260916215888) (lf 1288081172555055126)) (node (lf 8486430125394151096454) (lf 83571205734424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 9150503894947532996662) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 1062953975060201484) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 801737501433020464) (lf 11208351879)) (node (lf 101716705222823) (lf 113262784905294) (lf 101716705222823) (lf 101716705222823)) (node (lf 8191291231262545068174) (lf 900806795214782494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302051044) (lf 1117015861212676192) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 43433863667727) (lf 3416479) (lf 7674638258362913259556) (lf 43433863667727)) (node (lf 62125695672361) (lf 131951059927084) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023635) (lf 927833890537193512) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 1062965522348212272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546515) (lf 1143997876692082712) (lf 8707908131370195288106) (lf 10671546515)) (node (lf 136901614297241) (lf 8855148807692109463576) (lf 136901614297241) (lf 136901614297241)) (node (lf 2089183) (lf 100059853537326) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 7674728314962298044424) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123705863954577) (lf 131954482479150) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035271) (lf 8855364980474223640600) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9372062982216054931510) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 855774098683625486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152083657170948) (lf 3424599) (lf 1098976176351641650) (lf 9740205152083657170948)) (node (lf 8560118009301034123428) (lf 131954482577520) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396716465226540220488) (lf 9150666011339979096094) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110620845065368920025317422) (lf 116011228561420) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 97316511015053) (lf 107212988088350) (lf 8560226089090658467876) (lf 97316511015053)) (node (lf 1515699) (lf 927841588460765238) (lf 1515699) (lf 1515699)) (node (lf 6510288921) (lf 136347495284780) (lf 6510288921) (lf 6510288921)) (node (lf 8121147507) (lf 720652915320127496) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573028832560971784) (lf 1008895937332641822) (lf 8707800048277673082928) (lf 10330573028832560971784)) (node (lf 139650796011678) (lf 83567179038744) (lf 139650796011678) (lf 139650796011678)) (node (lf 9445746397716005126304) (lf 109959484866606) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445881521099733975230) (lf 792721504743063564) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773348923201055662114) (lf 1116999922186387510) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8560262142083443753096) (lf 6715371534432717832222) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 1080977167783411776) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506479) (lf 882793497827508244) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90119) (lf 3195187) (lf 1098966279941685268) (lf 90119)) (node (lf 15369314469) (lf 109964249595968) (lf 15369314469) (lf 15369314469)) (node (lf 13893214411) (lf 8855193846986918133790) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 1117015860944044096) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 110511187370119) (lf 3490139) (lf 1044936279357980728) (lf 110511187370119)) (node (lf 1400875) (lf 1144050657881211000) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 1144001175227432990) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 122608298344462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97317584773263) (lf 9664053283) (lf 1153055656032239652) (lf 97317584773263)) (node (lf 1515669) (lf 1144014370574942262) (lf 1515669) (lf 1515669)) (node (lf 16711950553) (lf 918834384642424876) (lf 16711950553) (lf 16711950553)) (node (lf 8523800631) (lf 720657313366704136) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576596) (lf 89620801880094) (lf 1153051258790969392) (lf 7969822190145161576596)) (node (lf 175926222979120) (lf 1080947480969183256) (lf 175926222979120) (lf 175926222979120)) (node (lf 942147) (lf 1144026463994478638) (lf 942147) (lf 942147)) (node (lf 141304358969569) (lf 1044923083876270092) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 936838893184614436) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 13087244352) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114897932) (lf 918821190502826014) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 9150666034429723279432) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1006739467) (lf 3309929) (lf 1071971071261786192) (lf 1006739467)) (node (lf 26941055082509) (lf 756691608480841758) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178546321) (lf 1116985074618056744) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722499121) (lf 116011631378500) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 139651064135806) (lf 1153022670817132582) (lf 1204243)) (node (lf 101717107859607) (lf 1080976070419546188) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 927851479636181036) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 855774098280972296) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269909) (lf 1144021519011135528) (lf 1071971073275052112) (lf 1269909)) (node (lf 1026932878649893058) (lf 8264961083723387158552) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 1008906378532094006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1153014972490792972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 792727003643379754) (lf 13221798021)) (node (lf 31338833158153) (lf 1117004868713644108) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556239) (lf 918821190502973470) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 9372062994310682837068) (lf 1941613) (lf 1941613))) (node (node (lf 1207006484530044932) (lf 3375481) (lf 1153012775078117412) (lf 1207006484530044932)) (node (lf 11142049619144025096206) (lf 927833891879370792) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 778263) (lf 7527172394363048755240) (lf 778263) (lf 778263)) (node (lf 141303419347177) (lf 140752454975524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220741) (lf 1008889885857701912) (lf 8560118005998136262698) (lf 1220741)) (node (lf 66524279136281) (lf 136349106536568) (lf 66524279136281) (lf 66524279136281)) (node (lf 1024093) (lf 1144027563506122796) (lf 1024093) (lf 1024093)) (node (lf 8523849851) (lf 7674638242969750470664) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014031999119) (lf 13087244332) (lf 1153055660864077932) (lf 105014031999119)) (node (lf 57729796874309) (lf 8855337958876459368472) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 9150512902146787754038) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 720657313769357326) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3539279) (lf 1044931881311469616) (lf 1122313)) (node (lf 101716705222821) (lf 1080987063388209219) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535523156041) (lf 9150503881753393463326) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1144046255204171888) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 3359103) (lf 7674674287159932289060) (lf 113809185431687)) (node (lf 132503030800529) (lf 9664200750) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023623) (lf 1080956277868068904) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 140752455090226) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 89620801224734) (lf 1153055656434892842) (lf 6715326495144419672198)) (node (lf 1116994424628641944) (lf 756688303369289752) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1585320401457348696) (lf 112155286831150) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1720444884563640414) (lf 9002947931467330224136) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1008894837821472912) (lf 139651063988270) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906181) (lf 9150593950447406153752) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1080973869248479296) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 855785093800067086) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 8560081965106489327636) (lf 1106053)) (node (lf 30239724199943) (lf 113260637044800) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634004080183119200394) (lf 86864505962526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 131949717749824) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110511187370117) (lf 3440993) (lf 107764891516996) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 83572547747864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858284177) (lf 900812289283031080) (lf 114912858284177) (lf 114912858284177)) (node (lf 1080995317913796814) (lf 140752454844436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97317584773261) (lf 9664200739) (lf 7674611237864660615206) (lf 97317584773261)) (node (lf 2007205) (lf 123154966773824) (lf 2007205) (lf 2007205)) (node (lf 16711884953) (lf 1116992771199516716) (lf 16711884953) (lf 16711884953)) (node (lf 17114783987) (lf 765699906710355976) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 92369915838504) (lf 1062953978012991544) (lf 1269787)) (node (lf 581699) (lf 83567179055128) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1117015860944044078) (lf 1990885) (lf 1990885)) (node (lf 141304291852512) (lf 6493992581253686394892) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 1098968479770247204) (lf 4630585349)) (node (lf 31338833174565) (lf 1008916278633300040) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724033677) (lf 1116979577059917854) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 9372062992111659581512) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3162479) (lf 1071984265401319528) (lf 9597722763)) (node (lf 11068262641749675245580) (lf 900806796556959774) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8855446076609906966672) (lf 8855256902879259574312) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510795824) (lf 129757338665068) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 89620398571544) (lf 1153035864956862502) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1008919575893114958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 109959484866604) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 1153011673687425032) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1810593) (lf 4496818220) (lf 140753461821550) (lf 1810593)) (node (lf 1026932878448541828) (lf 9371765728147973521432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 1144014369366474806) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 8707655913298387664908) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 882798996190953514) (lf 2617319431)) (node (lf 57728186064937) (lf 1144026466477916236) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 1116979577060065310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 9150666037728258162766) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731940485) (lf 3473785) (lf 7674611236765148987428) (lf 9731940485)) (node (lf 26941189365801) (lf 9664053292) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856315682838) (lf 9150485872852442087464) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 141303419347121) (lf 122608298573866) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2080563219) (lf 1116982327987077144) (lf 140750240432170) (lf 2080563219)) (node (lf 66524279021593) (lf 711652306961285144) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810637) (lf 1144037459110920236) (lf 1810637) (lf 1810637)) (node (lf 17114816755) (lf 7674674271766769500168) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843072142) (lf 10939269166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 7600977376260437671960) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 9150593966940080570422) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 792721504877281294) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852209157) (lf 3375445) (lf 140749300826160) (lf 40133852209157)) (node (lf 128105521160357) (lf 123156242071648) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434569) (lf 8855364983772758523934) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 950373879711924232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 711647915559436422) (lf 3473791) (lf 1153022670682914852) (lf 711647915559436422)) (node (lf 131953274978448) (lf 131951059927086) (lf 131953274978448) (lf 131953274978448)) (node (lf 1777753) (lf 100059182383148) (lf 1777753) (lf 1777753)) (node (lf 8389599349) (lf 122609506697296) (lf 8389599349) (lf 8389599349))) (node (node (lf 31337759301641) (lf 819744752982736926) (lf 8707691961886615994416) (lf 31337759301641)) (node (lf 172631513186330) (lf 8264898033328603856920) (lf 172631513186330) (lf 172631513186330)) (node (lf 141302345441489) (lf 136347495432238) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358985919) (lf 9003056017858387312648) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 417827) (lf 900827140072210486) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 1080947481775046680) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 927853678659469376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195179) (lf 9003056021156922195982) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 1153049057888632852) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 123156241842240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 918821190502809630) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 139646433460288) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110512261243017) (lf 3539297) (lf 17181425824) (lf 110512261243017)) (node (lf 128654337392778) (lf 900803498022076440) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556937) (lf 1080956277062205480) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 122606956314666) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559497) (lf 112161125957708) (lf 855780697364103206) (lf 114910844559497)) (node (lf 31339772796967) (lf 139647641436224) (lf 31339772796967) (lf 31339772796967)) (node (lf 778267) (lf 112155286831148) (lf 778267) (lf 778267)) (node (lf 16577781943) (lf 882793497022201864) (lf 16577781943) (lf 16577781943))) (node (node (lf 221195) (lf 107213658521640) (lf 1153029269094957112) (lf 221195)) (node (lf 1663171) (lf 1080947480969199640) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 131949717749806) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 8707601870102859120652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 801732003874881574) (lf 4630683653)) (node (lf 26940786663433) (lf 1117002671837872200) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132676) (lf 7379517371482252951582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 8855446073854818779212) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403045515) (lf 3408241) (lf 1099008062188847212) (lf 10403045515)) (node (lf 61026184060971) (lf 1080950781652107294) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728659) (lf 900812289283194920) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 17181696160) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677893637) (lf 878301993096364056) (lf 7231916403891613597738) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 1144027564714475598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 1080976068271767596) (lf 1663131) (lf 1663131)) (node (lf 136904835801273) (lf 8560036922513145774088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990879889287708812) (lf 113262784528428) (lf 8707908145663846449220) (lf 990879889287708812)) (node (lf 13893181639) (lf 1008889885857677336) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 9371846809433940754486) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 855785093665849356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 1071950180540858410) (lf 10134560903)) (node (lf 101716168335525) (lf 1117005968225271886) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967695) (lf 8265042151815214858270) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873101) (lf 9150666047623862812768) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603750411) (lf 3219847) (lf 1153014974101405732) (lf 25840603750411)) (node (lf 62125695688745) (lf 112159850332204) (lf 62125695688745) (lf 62125695688745)) (node (lf 2023641) (lf 918826691282436136) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 122608298623024) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671562903) (lf 83571205759000) (lf 8781532978078582079530) (lf 10671562903)) (node (lf 16711622839) (lf 7379409281792660979736) (lf 16711622839) (lf 16711622839)) (node (lf 778271) (lf 136347764326444) (lf 778271) (lf 778271)) (node (lf 1711436586065756268) (lf 936853185225162760) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15100813471) (lf 113262784528430) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485861384) (lf 918817895189413912) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 1080963974449463350) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 1098966279539032078) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 1044932980823097394) (lf 9740205152082650513412)) (node (lf 128104984289417) (lf 1117024659922944112) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192781) (lf 9150593953745941037086) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291503) (lf 140752454746120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927828394321764486) (lf 107214597963811) (lf 1071961175925571620) (lf 927828394321764486)) (node (lf 12282388627) (lf 100065222328374) (lf 12282388627) (lf 12282388627)) (node (lf 729113) (lf 113254932529196) (lf 729113) (lf 729113)) (node (lf 16712114405) (lf 17181597886) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330573028832560988180) (lf 900827138461597726) (lf 1098982774495150128) (lf 10330573028832560988180)) (node (lf 139650796011678) (lf 9371702677753190219800) (lf 139650796011678) (lf 139650796011678)) (node (lf 9445746397716005191888) (lf 927851479636181038) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 140204578889919) (lf 738678309214519308) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 1143997876692549656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 112158508154944) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 792721505279934484) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3440955) (lf 801730904363253796) (lf 1204363)) (node (lf 127005875298439) (lf 131954482479168) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344237589254090412032012) (lf 1116979577059901470) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 9371864833728054919240) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7379454317793297612932) (lf 3342691) (lf 1098986071956291652) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 1080947483117223960) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085556881) (lf 819747494782418984) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 122607493185586) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7674638247921714299016) (lf 131954482741360) (lf 9002803832771928522790) (lf 7674638247921714299016)) (node (lf 105015777091763) (lf 1117002668415320136) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696389844770045978) (lf 136347495432236) (lf 12765696389844770045978) (lf 12765696389844770045978)) (node (lf 13872496543863466164312) (lf 1098966279136378888) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579283) (lf 1008913530189774888) (lf 1153049060304551992) (lf 10671579283)) (node (lf 5167947781) (lf 819738699360550936) (lf 5167947781) (lf 5167947781)) (node (lf 1925315) (lf 139646433460270) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 6494019602851450667020) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 1044926383753330726) (lf 13221568645)) (node (lf 57727112241161) (lf 1144024269602144328) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 9150404802561591132190) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 9150666036628746534988) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3506545) (lf 6789149506826970382372) (lf 13624500363)) (node (lf 25841409253391) (lf 92368640770088) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287651155116052) (lf 1080956277062369320) (lf 1531287651155116052) (lf 1531287651155116052)) (node (lf 132507192074417) (lf 122608298524708) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220755) (lf 918841536568459288) (lf 9002803834970951778346) (lf 1220755)) (node (lf 35737953558553) (lf 1144037460319125600) (lf 35737953558553) (lf 35737953558553)) (node (lf 794717) (lf 1008919572671741996) (lf 794717) (lf 794717)) (node (lf 9187586568371679461560) (lf 855777396815904776) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1288081172555055118) (lf 131954482479148) (lf 8781695128555888640080) (lf 1288081172555055118)) (node (lf 1646665) (lf 1143997876692058136) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 918834387863830582) (lf 15638241477) (lf 15638241477)) (node (lf 3326223) (lf 8707800028486463782924) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 828759099197292592) (lf 13355835527)) (node (lf 97318121824393) (lf 1144027565989544014) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297806) (lf 9371846796239801221150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152652) (lf 9372063005305799114848) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961593105863866925062) (lf 3441021) (lf 8560081973902582349860) (lf 9961593105863866925062)) (node (lf 62126769446957) (lf 136349106503724) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728663) (lf 8855446054063609479208) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 1071972721602969648) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 1144021517937393688) (lf 8781695107665167712298) (lf 12282159251)) (node (lf 12416524441) (lf 9150296712871999160344) (lf 12416524441) (lf 12416524441)) (node (lf 1826975) (lf 1008906378532012078) (lf 1826975) (lf 1826975)) (node (lf 1711436585663037532) (lf 8560172030501967134728) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10805780625) (lf 136350381572142) (lf 10805780625) (lf 10805780625)) (node (lf 114912455614601) (lf 9150512885654113337368) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 1144014369366966326) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 7674584203072756809742) (lf 3195173) (lf 3195173)))) (node (node (node (lf 84122371432583) (lf 3473751) (lf 140749435043890) (lf 84122371432583)) (node (lf 8560081976655523119240) (lf 1144046257687216240) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12396716473473078771784) (lf 1080950780309930014) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735787) (lf 122608298328076) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114908697059469) (lf 9664036899) (lf 8781587017975575740452) (lf 114908697059469)) (node (lf 1466533) (lf 1008906381753581622) (lf 1466533) (lf 1466533)) (node (lf 8120901705) (lf 8321876012) (lf 8120901705) (lf 8120901705)) (node (lf 8523817079) (lf 7674476113383164837896) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094462601) (lf 1008913529518686238) (lf 1153035865627951152) (lf 101715094462601)) (node (lf 175926222979120) (lf 900803493190008856) (lf 175926222979120) (lf 175926222979120)) (node (lf 9445746397715736690848) (lf 1144024264971190318) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445881521099197104318) (lf 801728703997820940) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 100066497888310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 756691603112132638) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 1117005965339246656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522863) (lf 936836693356052500) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155655) (lf 3227955) (lf 140748226986004) (lf 155655)) (node (lf 1026913085091496068) (lf 112161125400640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772262603) (lf 9150341752166807830558) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 123153624596544) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84122371432581) (lf 3318163) (lf 1062950677867495480) (lf 84122371432581)) (node (lf 3154485291) (lf 139648916504700) (lf 3154485291) (lf 3154485291)) (node (lf 114912858316945) (lf 92362064101416) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485263) (lf 116009215361044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114910844559503) (lf 9664225326) (lf 6494019617145101828134) (lf 114910844559503)) (node (lf 2007225) (lf 109960827043904) (lf 2007225) (lf 2007225)) (node (lf 15101272217) (lf 927841584031383596) (lf 15101272217) (lf 15101272217)) (node (lf 17114800375) (lf 7674512142180183867400) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822186296669536392) (lf 107212987924510) (lf 1153055656837546032) (lf 7969822186296669536392)) (node (lf 175926222979120) (lf 1116976278525018136) (lf 175926222979120) (lf 175926222979120)) (node (lf 106994141370981130044981282) (lf 1008919572671741998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358904033) (lf 1062937482385784844) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1044925284241702948) (lf 872488965)) (node (lf 1035927981061849222) (lf 139651063988288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 927828389891784734) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 1080973870054113352) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2885804043) (lf 3342697) (lf 1098992669026058320) (lf 2885804043)) (node (lf 59926672416805) (lf 86871082631198) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353681) (lf 92367298609192) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 122608701145156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422724115) (lf 734173610880778264) (lf 140750240399398) (lf 3422724115)) (node (lf 135802102669479) (lf 1117004867438575692) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 1008916274136809516) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 7674584199774221926408) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269901) (lf 107214597963820) (lf 1071984267414585448) (lf 1269901)) (node (lf 918844288368394372) (lf 8855256894083166552088) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 1080963973643763766) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 855780695619272716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 801734202898137130) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 1117004870861127756) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197523471) (lf 927828389891932190) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478765) (lf 1144026463994871884) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731940491) (lf 3408249) (lf 6494019616045590200356) (lf 9731940491)) (node (lf 11142328842871013457958) (lf 1008898685172187176) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 974919) (lf 7600959370658021179432) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 950356289538883622) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 8707691958588081111082) (lf 1237015)) (node (lf 35737953443865) (lf 1144050654458658936) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369933) (lf 1080987063388209196) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 8560081958509419560968) (lf 1024123) (lf 1024123))) (node (node (lf 8191075032088930599054) (lf 139648916504620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 9150485864056349065240) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 927841587118587958) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 738678309348737038) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666164743) (lf 3178833) (lf 1062946279820984368) (lf 22541666164743)) (node (lf 97318121808009) (lf 1080987068958376032) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750412365) (lf 918821193724297246) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929839) (lf 1144050653250683000) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 113810124972175) (lf 3383707) (lf 8560118002699601379364) (lf 113810124972175)) (node (lf 11879645328) (lf 112159850332206) (lf 11879645328) (lf 11879645328)) (node (lf 1630359) (lf 1116985074887098408) (lf 1630359) (lf 1630359)) (node (lf 68727597867123) (lf 122608298688568) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1253401) (lf 86865915248670) (lf 8707664940288851722288) (lf 1253401)) (node (lf 172626681348122) (lf 6715371531134182948888) (lf 172626681348122) (lf 172626681348122)) (node (lf 1585320401457348688) (lf 113254932676654) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 1153035862943596552) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 100066497396790) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 1008889887736987672) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 1117002666804314176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 8560172033800502018062) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 8707655917696434176020) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 113254932701248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 819741997224263710) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 1144046255204073536) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92919001391241) (lf 3473761) (lf 127556100817000) (lf 92919001391241)) (node (lf 11476942986) (lf 83572547764248) (lf 11476942986) (lf 11476942986)) (node (lf 132506252353743) (lf 918826688060948520) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374734) (lf 116009483894820) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114909770817677) (lf 10939924544) (lf 8707628905994274553894) (lf 114909770817677)) (node (lf 2007189) (lf 131951059927104) (lf 2007189) (lf 2007189)) (node (lf 761931) (lf 100063880069164) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 792721504474628104) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595979) (lf 107213658357800) (lf 1071961177267748920) (lf 2080595979)) (node (lf 614467) (lf 900803493190025240) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 123153624596526) (lf 1876163) (lf 1876163)) (node (lf 141304291786976) (lf 6789140486433576091660) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 140748495519780) (lf 1409392645)) (node (lf 22542605918217) (lf 1008916280780783688) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 86869740470302) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 1144024264971616328) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3285391) (lf 1099005863165591656) (lf 10403029131)) (node (lf 11068532859376786292772) (lf 918821195066474526) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8855446076609906933904) (lf 9150404808059149271080) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488242360368) (lf 134154579869812) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 107212584615960) (lf 8781695105466144456742) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1080977169931173966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 1144024264971190316) (lf 2056403) (lf 2056403)) (node (lf 141303956283609) (lf 6272640657369000624136) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220749) (lf 13086752812) (lf 140753864474740) (lf 1220749)) (node (lf 1630279) (lf 900803493190172696) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8855337975369133785142) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 8781442889593360089100) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 936842191719497770) (lf 2617368583)) (node (lf 57727649128457) (lf 1144026468625399884) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 86869740617758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1080977168588996686) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758505101) (lf 3506553) (lf 8707628904894762926116) (lf 13758505101)) (node (lf 35737416622125) (lf 100065222246444) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777875) (lf 900812292772921384) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 950360688256548912) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080563207) (lf 1116976278525206552) (lf 7674728333653995716650) (lf 2080563207)) (node (lf 11511308765289750265880) (lf 711652307095502872) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794719) (lf 1117024657037197356) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 8560117987306438590472) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 13086752814) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 8265060162915189489688) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1008906380411404342) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 801728704132038670) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 828760198708920370) (lf 40134926082057)) (node (lf 128104447385737) (lf 123158389555296) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 9150512888952648220702) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 936823495659749384) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 936853187104210980) (lf 7600770206283894702214)) (node (lf 1466419) (lf 136349106503726) (lf 1466419) (lf 1466419)) (node (lf 794713) (lf 4295344172) (lf 794713) (lf 794713)) (node (lf 8389566565) (lf 127558315655272) (lf 8389566565) (lf 8389566565))) (node (node (lf 31337759285257) (lf 878301993499017246) (lf 1153022671488221232) (lf 31337759285257)) (node (lf 140200551833759) (lf 8855193843688383250456) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709622460577) (lf 8322023470) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304358953199) (lf 6493893502061884063756) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351843) (lf 918841538581725238) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 9372026936926361485336) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738633) (lf 1008918473160097856) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244331) (lf 738678309751390228) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 747687708834709540) (lf 1204359)) (node (lf 100616656707719) (lf 123151745310784) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 927828389891768350) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803241) (lf 7600977402648716738632) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 6198790635083801870468) (lf 3162467) (lf 936856485370658884) (lf 6198790635083801870468)) (node (lf 128654337392778) (lf 918817896531591192) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178579145) (lf 1116985074618040360) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 116010289201200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844690577) (lf 112163273441356) (lf 8560081975002093977638) (lf 114910844690577)) (node (lf 65424767508531) (lf 927851484065415240) (lf 65424767508531) (lf 65424767508531)) (node (lf 1007691) (lf 113254932676652) (lf 1007691) (lf 1007691)) (node (lf 9372063017957968363702) (lf 936836692550746120) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302683) (lf 918841537642201128) (lf 8707800052675719594040) (lf 1302683)) (node (lf 1613893) (lf 1116976278525034520) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1144046255204073518) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 1153011673955860492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 828753601639153702) (lf 9463472261)) (node (lf 57727649128487) (lf 109962102538312) (lf 57727649128487) (lf 57727649128487)) (node (lf 8117504253868195217548) (lf 7527091324072197799966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 9150593979034708475980) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3441009) (lf 140753327358060) (lf 11476787339)) (node (lf 26941189316623) (lf 1116979578671136798) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852302357) (lf 918826688061112360) (lf 7852302357) (lf 7852302357)) (node (lf 132507192107185) (lf 950356289404665892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243006692703223812) (lf 89620398735384) (lf 7674638261661448142890) (lf 1243006692703223812)) (node (lf 9076653868811560468630) (lf 1080987065535823968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056347) (lf 1117004865827602476) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812360920) (lf 8781397851398063046664) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302559) (lf 123156241842220) (lf 1153049061109858372) (lf 1302559)) (node (lf 15503843527) (lf 1080947480969347096) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 8265060179407863906358) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 7674674273965792755724) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 1098971778305130538) (lf 11208302727)) (node (lf 92919941079177) (lf 1117005970372755534) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532684431) (lf 8855337962174994251806) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 1080987064193646688) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43432789794827) (lf 3375485) (lf 6789194542823244169252) (lf 43432789794827)) (node (lf 62126769446959) (lf 113259361976364) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777815) (lf 9371864816135868874792) (lf 1777815) (lf 1777815)) (node (lf 141303419117745) (lf 1044951123838697520) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893319) (lf 107212585271320) (lf 1153029268155433002) (lf 10268893319)) (node (lf 101717107875993) (lf 7526983234382605828120) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 1144050653250650156) (lf 1843423) (lf 1843423)) (node (lf 1711436586065756252) (lf 1044939576282251272) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 88521357598865) (lf 123156241842222) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595147973) (lf 9371864807339775852568) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 9372026953419035902006) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 6125057700878335901710) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 1062947379332612146) (lf 79791760605869319544422404)) (node (lf 128105521160329) (lf 1117024662070427760) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192777) (lf 1008893186271871006) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438094895) (lf 122606285062156) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394254614662) (lf 113262784528419) (lf 140750240383012) (lf 927828394254614662)) (node (lf 16308953267) (lf 900819990696493110) (lf 16308953267) (lf 16308953267)) (node (lf 6510288969) (lf 123151745138732) (lf 6510288969) (lf 6510288969)) (node (lf 136355885498596) (lf 17181696190) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 84628054252196339615170568) (lf 918841536971112478) (lf 8707746005082144538672) (lf 84628054252196339615170568)) (node (lf 17047216286) (lf 83565971079192) (lf 17047216286) (lf 17047216286)) (node (lf 8302034753247350751392) (lf 1008916274136809518) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204578824383) (lf 747685508469276684) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1351717) (lf 1080963977066709046) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 756691601769955358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 1144026463994478656) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408175) (lf 801728704534691860) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 828752502127525924) (lf 1335435)) (node (lf 819747502366670982) (lf 136350381572160) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827885064449117683724) (lf 86869740453918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063144) (lf 8855365006862502707272) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793767399558) (lf 3178857) (lf 140750643003460) (lf 7379454317793767399558)) (node (lf 24741897609229) (lf 1116976280136253464) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 92363272077352) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913457) (lf 101165807951928) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7674638256168252850316) (lf 136352529252472) (lf 1153018272770555942) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 109960827469896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 8322023468) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164280) (lf 140748226887688) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671579275) (lf 1080971124227833896) (lf 1153051259327840312) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 7379517368183718068248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 900819985864589366) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 6789167508031340363788) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 1062940782262845478) (lf 11074117765)) (node (lf 31339370061861) (lf 927853686511222860) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898083468) (lf 819742001921966110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 1080976069077368908) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7674593222366639472676) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 819747500822282280) (lf 61026049810471) (lf 61026049810471)) (node (lf 729159) (lf 1116985074618204200) (lf 729159) (lf 729159)) (node (lf 141303419363537) (lf 950373881590972452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268876933) (lf 927848735823216664) (lf 1153018273038991402) (lf 10268876933)) (node (lf 66524816023607) (lf 1117024658647875696) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321741) (lf 1080977167783411756) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302006923448) (lf 7674611221371986198536) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1288081172555022350) (lf 136350381572140) (lf 1153052360450097232) (lf 1288081172555022350)) (node (lf 57729259987013) (lf 7527172385566955733016) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 9371864823832450269238) (lf 15638241445) (lf 15638241445)) (node (lf 3178773) (lf 8781713105571002810380) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 104465417109552) (lf 11208417415)) (node (lf 128104984289447) (lf 1144027568137027662) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125265038) (lf 7600977379558972555294) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957302051020) (lf 1144037459111149664) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 87420906365067) (lf 3473789) (lf 8707655926492527198244) (lf 87420906365067)) (node (lf 62126769446953) (lf 9664692268) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827015) (lf 1008898683830009896) (lf 1827015) (lf 1827015)) (node (lf 16846332147) (lf 140751649767472) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 756694358199435294) (lf 9003056036550084984874) (lf 10671546503)) (node (lf 16711622825) (lf 711652312329994264) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 1116992771199516718) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 8560226073697495678984) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 136352529055790) (lf 15100813465) (lf 15100813465)) (node (lf 128106595147913) (lf 927825094444171288) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 918844280247222336) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 8560027918612425900046) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 104465953980472) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 1144046259834699888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12396716473473078755400) (lf 9372026940224896368670) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192090831) (lf 1062965519932293132) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520417992841) (lf 10939924524) (lf 8781695104366632828964) (lf 88520417992841)) (node (lf 1466517) (lf 1080963975791640630) (lf 1466517) (lf 1466517)) (node (lf 5973286937) (lf 139646432821292) (lf 5973286937) (lf 5973286937)) (node (lf 8121147447) (lf 855762003652886536) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715631349897) (lf 1080971123556745246) (lf 8707908134668730171440) (lf 101715631349897)) (node (lf 175926222979120) (lf 918817891967926296) (lf 175926222979120) (lf 175926222979120)) (node (lf 843877) (lf 1008918473160097838) (lf 843877) (lf 843877)) (node (lf 9445881518900173848766) (lf 828750301762093068) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10773348921001831055364) (lf 107214598537270) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 7379454321087469649950) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 113258019799104) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211569) (lf 1044923084413141012) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p35724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88a3e5c8930f951eae2dc861e87af16f41eb86228f3f22743ee479b8da60ba2107c635041d1e5e31c82908e831b242dc85dd04be187a314c3130e360d3a195c15506560dc22e8c5dd04be22a22d4c4d309aa481a2c0c0a7057a0a322b8c7c3115e1f7a219c70b0857142430d873c885306cc8e343fb910e20f21d6c6530fb509b60f38200841f10ac2198538823b10a429c400980c20892002c0090b0204741fd8005041e0c4c92085a91e950016002811d1e7e00243188f630bc218bc7b08629246a09647af82551e9a0eb41868f650e363d549218cf919f61ad439c40098012160c91a800504b23d7c12a8f4d023a3cfc0f5822905fa0c2c1868f4b1e0e3d94093871b0ae2083c7aa831304da0bcc4018797113e1e6c2bf4571a46a001412a8f4d04b23d7c1868f650e360c2c00485cf1ec617441d68e6f1eaa33ec39c877319de33fc3b28f1711ca1eac44487410e7a13b42b8856919ed1d0626a84e90e16061c676833d16ed1ce639c84d50e81002617e8f4b0012083c18985a9823a3cfc0f5830b061a3c1c7b281270dba492c3cf400985fa3d2c91a800504b23d7c08e8f3f03d60eb4185830d1e0e3d9436e85a90f3e1e5c3f58897051a00242c3479fa46a001412a8f4d04b23d7c38d85a90452227c2ff879b877a48ba107c005023a3cfc1fd8f4503de083a21fc6330cb509b6002811d1e7e0fec7a282b51ec6178491a82591ebe1a8c91e9242841f0ad41598f631e02178402d8226800b0c0c08e83fb240a3ccc79f81eb246a08a47a6800505fa3d2c18a82110fce1e6c402811d1e7e07ac1858f07024e0bcc36e9232800b160c91a83fb023a48147998f3f03d608a413682fd06163d2c783820f024e00143f2426d9e663d3418a922a841f04741fd92051e663cfc0f583ad246a08a42c085830ba60a347af87ed0fde09b43cd879f1e9a1f9c4038315087e083a736c59b0d151f961799227041d198e3ca800a823b48d411481ef06063d34185830d05fa3c1c7b28f4b024e1b740f6811d1e661f9418a82f3100a1e6c3f38662823b0fec1d6923503de09641478291016202dc31c863f023a472c36d8ada8cc7084410785d5009e198a3ccc79900150eb61fd8f4503de49241fd8f4503de39b473883ad1ec20aa414e8efd1e7e0a5605881b3034e02f414a86410a710eb61858f07249a3bf401f830d075a3d9245fc8bf11aa2282218c6370cc10eb625b8f5b072210c41d6524d87f63d1414d8f3f0c7207bc148524b8f2e200c17952498b1617147b082a9053a3bf479f80b105291f3646988028f5305e43d487cca48f201c46187eea48b0e441d6523980c213aa460c8af118148d618592391e0d22a602d8222913b23543ff47e587f63d140f782b9056e198a3d2c21f0442005491a465391a61f922efc8a90ca5115e2c387a5113901761c9805d08ae177c1dd52438d2a1a2c3b98f668c6f18d431b8538a48348141948f54a47f1694012821d0b4a009438a8163066948f63198f60a47723543f643fb86163c1c1fd82532473487c7ad830d096e3d9291bc25303de48dc103858b052148de006800f044648d62c9829287f70fec919c30d1ec9205640188d3102948c61c880450b960ea2917c4b71eb648b61c880450b960eaa1fdcf3307f648ae17e8f4aa453234c3f543fb86163c1c1fd921f096e3d6a1fdc3031e9a0c540f486dd06163c1c09382f3100a1e6c3f388030f2e227c11482691ebe16a438d85d307f617ec0278f170d2a3c0408282eaa44f1f9c912c8d51009488e0f6823b062a0fec21fc00705e510e621f852308714886204843a8f77221c3dd4839918620e290fc1ef008a172c10346438b6600cc10040bd8c8602f414a46639e023d8c05b86908cbf197c2c58662a43b07ac02782bd0425486e47387cea43316f430e40f58a6a10da079c0f3002a03d25b3c349067e0d2c5b3521786860d345ce5215809a174c1095213992e17d4695521199ca1bb4671412b83ea47c4012812b03693d660cd80bd0a710a5e05b8639052d3bfe79e8eff05823d62907c6fd241b1c94905c38524132324465882aa40f155c2b8856f0ef214cc22c51fda3fa2ffc62c85f318ad212645d8848a40b3ccc7a282b11e7d480e2ab8503094615da900cb5516b617c45ae51ff81c60f928fed1fd180e17c460251fd8bea17dc63d46278da2189631385890c4947ee11b822b1e5147e62ab85050f1215e28fbc5570906101422d43e5832e071a1ebc3e507ae13aa73dce7b1cfa13aa8fac19f00490fee2e9821487eb0fec26983f48c7b18f431d8538a3e7142c0c351f18332066c01251ef8a160622301c88b0c03236c437457f8c0615fc30051ed91b6222a8f5c3ff083947a62058460a3cf07bc0f8827e8ed3156c27587690a711dd62ad84eb0eea14e2431c66b11de11243d3c7a710c5131626584c50ec147962ac83b5080a120422d51e38aae12241da845ea3c30ed42ab848908b5477e2ab84950a9215d2348c63f052d1a3e34885930d1d47760bc91db8f9e239c3e251d98aaa06443a481bd23af1d840c5c7d7112623ba0c0c18b09ae0602434c0bb052911fe1e3839f08fe20dc46a8868a3ab173c318867a8cbb033c32e51d38a020d1439051d18a9e13bc29e8564a39f065c0e451cd82a206ea8e5cf631ec21a6c7a251c989f615828e3c0af016614e20fec1e703f9) (ReplayFast.packedGroup 6 0x4792050c0a119364a5c5fb86bb16c613ec64c92af8e8a15040c8926e9ce3177431046bb9ce21aea94bd2b10d771aec5fb929716c64a860a486a5a3a2222447386a4a537471c01252978d762fdc9508c892536050493546bb8142326c2a9855d0d7605841f28c870e92474444488e711ca1d8c33b929719211aee64492af193104fe94d813f0d76324c2ab85050a961cec2bc870b03aa322495b8bf68d771aec64552b98926117a35dc0a119361d2435d8bf703224ae48e546bba5621aea942c4c707a51aee9658b6323a2222444888e711261f3c472882f19324a140508c9b0e8a04fc94d908b25962d8c19e8c890e161cec26b8eb50e72154c4c683e50ec6321c35d8605070622a415c9042a5974a6c09f92c98a1a1cec27492c782820612962c74524ad4b0e2a4849b0ae94b061cc9096a5671d1495991cc9e67209c41788e711261f3c4488f32a4e349c492a47d990661f6295fc549093a15da95ec103031120464658810a5772234955c8cb0f914a860508c9b25424aaa95cc8e71112474295bc0a119364ad63a4928f2567062c92b52b183a62af2957c0a119364ab63a292aba4ae4aa692d91d0a54f20f40dd52a591b623643ac45e58aae1792951c827105e239c44987cf112206ec2898564a543028464d85530a36473494fd27323a1218e1ba90948bcb152c2bb8abd08c61e2464a80a11936154c2489203093a32446468c8f0bca0ec41ff8862900b2014472529d904e0dfa94dcc8b0672028464d874925360d54644529b8142326c94cd25124ad4a5e0738abc8143028464552958a9e06442b192719112239c0a49270a4e749cc3e752938e9e1d342d2525f89661d3437147d78fae497c1c1431d81ce116a050c31d01421e146498abd23a2074c0ee888917ee2d8c896c8e7211f0524352c7cf24790c76050878519261e0c55e8707063a32642a08c95211e44b42c585930e8e4744445889111b6224c46c882f0eb20e0c32486a50d461a6c64790ad214a1264310512da25a3262948c0cf0a9a121c2028436a25b153c64a855b131a1d1c8968c8922fa239c3e7928f17ee47fc10f8c8705d20a4416b9069208a0afc819528f82a248f28bec5410a9e209c44488d70706159c3528758a25b32544c6836f17ee321c174829103220b5c834904507060b044178e6f0379423e64a8c990ab61e043a1874f0a82153c849908f070620a441788db1126236444887590d32159a847c69b0d3e424484785b90cb50c7605087830ee60c727adc3fd08790c7664a8c8705d20b5c82f42b182c24a1a050cabd0e0e04fc158873b06720c740508c931932153c64a8541190e1aec16b81dd070a2d8c41784fb112622442b247ed9126224235dcc950fda321a050c2b1157a0784050431d8e0e04fc15887370ab64a3c3bc85d90cca1dec39d8abd131a263c30a860d0d0a1aec35e8c8d1eb6321c64884b30dc60c741108c99225a324c0f0857ca25b0ec427b846b0aa215042b2912d22fa222415b88e710b6113a947c55b157a0ac42929289192604fc383873b251b0ce4932528b905e224c44891d0a51307842bc5263a4c61592158cabd09ae14345b185051926156c4c691d11112224447388930f9e20bc944928317ee074c1f291ff06de0e0c06f821f190e0a3c82182b120b14a262ad9285250f074c8e7528597ee4a0e0a4923c81431c1c09f8737157a156c2bc857d0946127464c8525094e3234647865f0ef2325432483990bb218842de91b8813f027c00680a0a50318347ad527f867a0e1293ec6f30dea1692926d24d070949ee16b8384a4f319f434085a4a4ef14340c252758cda1d8a937c55324dd49ce4738888a397154c8e552718f9e06ea937c5651112239c8e5c7cf11ca472a936c07d010e47c2935c50d1ea93cfe2a98f3ea3ff057c8ff5269833e037c0e351ed89ea47b2933c1e1157949968e8926387024986448925f912620ba92ec5090c2a1cfa92dc88924b3239c47252578aa61c143b0525589f61592929c76124a32394473924f904e0e0279fc5410fde489c46c84c111b6222c2b24f018e0a489a09fcf3f1e0104e609f813900493cfe2a28c989e033cfc64586e51e02326464987470a9647e464a875711b2236c4148383249b0b5c643524b8aae152c2bc4f3f8dca3cfc5fb81d51e02324a924c3b507f13c0629e8f00a4873d843ab524191b6236279fc1b724822d8c0ef8c931e7e3262920c555035a06ac37284f50292064491e87cf0fa2239c46d886d11ae220c64c85450e8e12e43ad851d072e19141fe8413087a323a91ec555032206ea91ac875112623843ab523387aa48be437922b91b62112780cc990e8e3c02438c8cb10e1489e2a987450fde1d84903c8d9240b236c47451ed897a05d43e3c86f11b61f1a8e5c1bb09961d827b2c15503093d8e3ab85651ec347b446c4f5b8e0e156c30285a50e9e19f43bc4f5582b2061279fc54117ee3c1e3728f071e7e3d3646d8f4b91b23d163a387569e7f15543e8888b1e67159426181ba9e0f150428d8f018eae3bf646c88db11164742738c1dd157939be44987d6913b224444988ce907b0e04403c7cf100b239c4134803867e41fa3f7c7450ead1fb617482d720d91fae1a5850102f117963c48785192a326464d866b0e8a1d8a2f1c5e50bc613aa3f2c7130ef500260f885e500111f762cf859300ae)) (q (ReplayFast.packedGroup 6 0x344c19c8355014201bc680814b0f5313ec3d491d0a6e3101421d47a98f5222529afc80d029649563829370957b34645bd80a11a3a347c2a092550a820d3427d854f0dda4d7c68d85f315790ac62ad836f05614e0601b8096a61b0ba4986916ea6bf150427d854f0aca222c448888d11b6224c465886f119e1f241a686ed09721c843938397099617a40bc806526be0fd29bfc14b06352af655e8726a6fb031c012537b8ebe1d143c787570c2a4de6372873ca6ef06140c084e900ca1cf42f483d4a6eb4b343e8537387620ffc33583d3263e1122934c55d24d14dc697a8ceea6df155c2a484950aed4db63c18d20a6d71e1469048b7916e211a9b4c8e110af224c42b536790ea2382961c557258548ae9158850a6cb1c1c1b093638e761cfc3799280a67748bc1e652559a26153c92a8891111a224c46588cf0f924cea9b0c0df01c600929afc4a515a14cee280834d00de17dc99d535d8a9e15929adc4a50122060c27383f8a4cf13e4933535986861bfc3905357865e1d5a978c14925e14d562a484830869499e9338756a6a7231c38e53518aaa05240dd534f88d64c5a8eec06f23b94d369558178a69704c40c2531d89864c72402c80506fd4d264138382a68f121c21a534590564d0e4658846a6834c0c0bc533f8f92232c4158380a67b1304929533ba63605e299cc15503ae02440c152e78aa64b9a99bc4651a654b9e3a492e6a66b1c94462933391ce154c4728760a40b1d2492b481ba40a206a937d26f2663130c2608bf6a65f0d8439c532d8cde33ba7adc6a7089219147ad532b8ab61a143bc877d0e260dc2994c4f90e9249ba18ec55d076a123418e530f8cca4c3a993c34322371bfc39242d59a3615744d580a10392071c1b7877301c6039c6808cef05d2087c68b82d50cde082c88d532581ce345a3f2c55d06de1f92991c55d0d0a039c3bc84e525714c861ff846709f2153c2fb839907620f34225931fa60e210a55ecabd119110861ff8420a5cb1554972531d8aaa0e14413882b11ce232c3e788c903764c6e2658724a63317cc2fb8d28a62f0ec41e953158d62232445bc8cb116d4c4e19d82df07094c46383873aa5f30e641e651e588ea11dc2378d151a26479468b4c978dfa0d242aa81490a024be464b52718aaa49c2348c1f30d214c3e357930d85aa33ba8e6c55523994c2e37c86ff09d60564680530981b633ba79bc4e7030521d644988749e573dac79582311e6d4c1e473885aa60b01bc7a9417b85be2b6a0b8c17b098605c2981d2ab10554c06169837ca5ff0b4c56648b9917622e297ec4d709d21cea97dc1550aba075c0e38189030a037c09d92d48ffb20cc3fe52f991ce209c46287c5070a1c941278178a5ef20c41c252f584160c6a979c8ed0ff322ec3fc52f18e8e1bf45fb52a78aaa4a9a933c721065f0cbc46c4c93a48220a25fbc55317ed0286649926701414a5e96c8720a4a7154c9295285827a051401251d78be20f4a8e5c4e709ca0cc264dc54f0a821d1494b4c978f9e23940dd851b0ec10cbe46d88c6865b0cb4274832e99174a1438e4bf7a3ae06ea5b1c7492395263637684bc8143028464b8c8b19362fdc4c68b6325df0d2c96fc149107a48f24c6cc931932263264dcc930aae322c4c680a1192e05848e7836f1936154c96f88e511ce209c64c8b6325db0d2c1c04c998a0e4b1a649cc9919254b7e4c6816125bd32660508c9709f2153c64c85410aca4bae44588db11b24ba63768f44a5bf157496f91cea58f05641a992c6a5cf1bf492952e583764b8e4038384a5c320141c152df931a028464b836f19361bf496ec7490ec147be04891eea5b747c40da52d98c02231a96bc0cf02454b56043807d00494b4e2ae8197038e47fc06f81030272060a968c6fd244d3d8e2a784f90a823d8a967c50b0309203e40792cd91b6206a965c39909714ade473880ca567231c3905263a4da0602926c07d23e1325692c88c49923239c43b84cc991b1c3438885a4931b263493392b6991320f49474c878a36495a55ec8cb1921263e2ab84a10a0615d24c6cc890142325c645833f131a321c1b288032116263c2a58abd0f0e0dd255ec0a1192e325455e9203191a18942f89084931f32240508c9719160cfc643898e8d3f1a7c3924c91911a1592643c0a1190e324c2ab85070a96322464585771932498c64a8c91192e0cfc37f924d0e4213f464684a3157949360508c97067e2324465882b2499498e2538abc990f3224645898d17ee05442aa80a1192e0cfc27c92a30701263664480a1192e322c19f8c871912028464b8c8b067e26344c7c3651d3e2d8c2809263192520c64198830931b26344c792b70a0e4acc55e52b7a56e324a959c55d02aa0f940cb91ff01be4aca95bc0a1192e13e42a78c8919160cfc931cc990a82498a648c0a10dda325a647c8ed10c322ec4304c87957a152c2ae80a1192e322437f9203191a13f4643857709ae141c1f28b6301ce052c64885510762133443b88e7118a474c3768c98990f028464b84fd08c6129c248849d192a324464785f10aa20ec41ff8725118a239c42d84490cde321a959c139030a060c0438025096a0bec09752b18aaa4aca94bc76124b615922f2c4a70af504fe2f887248143028464992670142324c28285e5027d49d62a99274a39706448e5456189ee11dc2b046bb81ce) (q (ReplayFast.packedGroup 6 0x75c969447f871611fa100c1d30401232e28693649193150493348c3a6464caa45dc54f254522c62a78f32915f142c9ad48ad83224bc2455c1912651229e38292f491371e0c940417b85b205ea44cc5592571225e16c92fe9127155c94447a583e61e923cbc1f30f2d16060f4858090670d2490b4235846a47ea321c23d2429079e0f38642837b15540de45698a9e15a2179c1ed05e5084e0f48212842307a4108428d83d60a321cfc38b073d07ee0f381fa8897154422545678a9e159a3b0c5530ec106e62aa81b8837f15540df47638aa61d8a3b3c5530ecd11462a88450889f154422744498aa21122226c551089907fe0f381fe83f3079c0fc48239066208a28ec8930a39210644988409097224c425479d91861e7243ec8d510f91e6646a8798906f235441b47c191aa1f02443c8d51155215645d88548fe722ec3f9484d91962132442c8cb119121e646d887890a3236c42847f191b61fc243dc8e710f5206647388188feb239c3fa4825904a22c2441c825114d20fe412883e8807221c20147b3910e1eca40bc8af102d1f0e45787c28b0f234c2c3466391a6198a440c8d31159161e44b858690ff226c2c3487d9132161a28ec8850a3921ee440851c90f3220c28e44cd90fa1332426c87b0999210643f84cc8f4721e42664403909a100a1d9c8410765002e3d1800a8f431e84005479d8f3a002a92fc6fd23ff1d240c88bf6a3d3174c10ac1e9042915862a78560837715540dd51df89f6158e2a78562a3a7065c0e8815503911d962a98764a39f1bfc8e9508f8aae4afa7a5c50b267132660ef8c989e4f0d6c935443386b210ca454c1f1115121a62ae91fe87cb15741f2429783e60a5a371c55923d10e961c883a487570e441d544b389661b8a25ac1f310d104be25a812e840f07bc103422583e20892113c1f1044d0a3e0f9828e8af7155c2bd45798aae15e22bbc5570aed15d62ab8574844707c4111422183e2088210fc1f1043d10361ca840c874f0e441d343a987220ea222dc55908b515f62ab857c87770e4c1dd429183e60a42149c1f3052511762ac845c88b3156422c445f8ab2117a230c55908c11e062ad87808ef3156c3bc477d8ab61df2002c0051e4d0be60fa82f8839b15740e64b638aba473a0e3c55d038d07262ae81c8839715740e5477b8ab61dea3bfc55b0efd2af6281936e91cb1c3492f45d183e2174205ec1f30179236628191de9123077406680c7108f009409c81530305019e42380668bcb152c2ab81e10bc9211e5bd80a1108e34745688501069a152c0f092031a2617dc68f86ed0a8a1c9c43bcf4d118d21be07a806a908f152c2ab8505108e1e249448ad0908f2dec0508d1b108e2b4242dc03d086d211e282854b0aae0784944936b0aa6155c2bb8463257e480c2488d151a26345c27f806f0bea4dca3e4c5090c2a1cf2040c1310369019e0338abd16f6020456845658e9e1d34340928124fa1ce20e7c55d039d020668c80811a26028403784fb23a2222444688e711961f242b28847068234048478c110aba065c0e98161038e3c7c07381031a2e11ac8544847a11605e40e98149182115968e8888d11961f2444488e711ca02842b28d1b00de13ec2a787831a3e34843a2884702f20d046808b63182215740cb81d302c2071c073876319de19dc68b484789f6132c64d47cf8aba4a1a2b2c06f09f6153c23b85f50ad22234465884707a60f541d883971a2e4a441cc8d14810302844d585090f9e185425285650e7e1394385870907f20fc46808081243e0d0411290ed233a08c489245658c2a1e0c6908d1909f6153c68f85410aca222c46d88d90a12028442d83411a021c2c9bd485b89f6153c2a085651116236c44488e70a124d7c680870b26f23d2a3e7cd190f9e474444588db10de2224473853d1a36142427d80a110b60d04680870b0e761b9425e816f211e30442ae81d3264a05848548f1f02060f9242dcd1b261a02823e7c0a10f9e304468c8d1b264a074c68f878f056234041a0908309323454406c65f0c92421a3e7cd1b1a321e3c2ad87b708c611bc23a8d171a2a0ed4202854d019e10ec22c84370b861a1c32d47b78a7a1e5627d9294884305240a58c110562340216ac493093e345c68a83b107320f3a100c55d23fe031c07c802502b60f92035c54d00d5019e68c8abd2706019c5bd406b819e06d2033c54f09f6347c2a0856506aa34040a58339111a232c3e4817502f201940508ad100de344c43b8d1b00ce01ac4488893117a222c46d88511112239c42d87cf135626bc099880d1a42156c38382d518224e2410085e90c1218443999293261e1de2100cad110a226a44d6938b1a2e4db41d7938d01ae002c3ca88d30fb61edc0618201093234543248420840321bc42889a907ea0e5c90f84b923d61bbc68a8201019e3e4a9c6c1b90a32112a9b6d38b1a2e0fe41fb8499072e4db468a538b876a12341fc53898a9e479406981be85ab346c68f8541032e074c16a93252152126468a93878cbe4e1632490b6a64b11bc99291e485ab346c39982d509ce0fe41fb8463093212341cb8d151a2e4db6324925587fe106a406c5410a9e159444488e7101a495243bc615094a0fe41fa84e5075e0e5c44588db10de2224473887709721334372870526da1cda95dc14b239313ec2a78179257647229c1cb7b0a12) (ReplayFast.packedGroup 6 0x304421d81490c8a347c2a0935d1112222c90d92412566117434286ed1a421d143a952b381a606e428d8758a547019c1d091ed1a3a3464034846316f6024c30c921587ea0e5c27d8d1f0c0714f437691d10c0612e21d0cd1900d2118c68d847708ea11bc6898d151a2e0ed420284590a9a033c1d0443fa43606e21d1c54d019e4a440da83a323e10e86948843b074210fa8f6c06700d234649518d1b08c647b490a80890126344c23584711a2e3454940c4050a9a033c9489281087548ae2a680cf25b5485603380692546346c172861708c6048c90a8d172456344c23880cf1a294a8e23b846f1a26345c93ec09324f947b668c921523da345a944d25b26b949f6284861b271547b6034846300ce47b468d86172456344c2388d15080a1534067929124fa10ec04492818cae0eaa93ec40500ce185c91582e500d2118c2a680cf252210ec32b80670756080c1af8282a457024c284938aa3db01a48f28477020a47b4689521580d2019c235846f1a26346c17291ed80ce024c03484630c3614241af927d061a0a0a8e4c3990976106c7dbc85510e51e6643480fd018e03343cc4f33889e323c3b149ad8976180444585628253150c1cc933b0975035e28e88ee80d301a406b8129094e346c2518d131a3a17c42488d170762127468a83ff1a3e192499682f588921a9c0b6c7a7117905a61e6922b083504a603480d70922345c2538d1b093a345425192a300ce2dec4d589af1a3e197c3248f33200226b40a3814b02923404608835924d205a40b682f500fe022408180250252071a4d6cd1b1a3e19242a38d13076213fc1ff91c90f0a3edc69081730cd626b43e251c99a364e1468f4fb787620ffc3c28d210cd6112442e930710a222cc20d83c90d4d3cce95180d700d2129c24e806716f626ac4d78131261205a40b782f500fe0224677c10b101b152c96d479987ca09ae0ad802481af2dec68c80d725122234442888924b24aec680826b18220ac46908d1f05c71bf416ac7450ec109ae5bd8d1901ae4a24444921b257d035e68c8d1d01ae2dec03482d5111a4aac27d92a304d6019408182e302e50b5627d856884d72dec27d806900ce14f498485631112222c446888f260e496430092ab117212f425d86e5072e09ac68983991a2a121c24f854d019e345c68d83b105aa05cc1e48cef0cde3cca210c4d707c90b5626584211a4219ac3b2426b8a12186c7db83f681af34645bd8d1d01ae05ac0b7813109f601a49518067135626bc29e85631112223490d934305aa346c135807f0112024c8f88d1300d6347c68a865f074e19242f7c399213509ae17a826b00d50b5625282d51a250bd668a8d1f1a36197c3248f1a81af01a49518b7b0a7a4c2406b8f132392040c171c14702920f9460840d796f614f4984813101ae065c3ca8c1081af019403492a300ce01ac0b48617094a0b948428d1301ae0f24840426b831a065c0dd8c1082d3345468d880d1a3d01a6951806902d23ff41358d1d061e4a04853426b8a0a423c2be8d1f1a2a1e2490a8d1a831f0bd409740699a322dec27d816900d24c3468f40699a3201a40b4853d16f613ec2a792a300ce26ac4d78f170ac63ff403f80891112223492c92ab02e6051c265814b029234046089269004a04a496e81c906de3482034cd1d1a3214f45bd84fb0ac6019c03281691116180425d87991a2a2224983921b2546063c0348c1082d305a4951806716f626ac4d7813102de3c5c03f8089012647c4689806b0bdd05a6951806725fe0b8c0b4826a9d534b6425c4309872e0e6468a80cf10dd09ae68e908304d60c247fe479f880a1162184cd1d1a3e1bb418490a682d305a495192ff16f60b8c68e83c11a3d17be68a83a725810f0627a86ed0a8a12f48f6860109964aca171c50504ef152c2bb4169a5464bfc0338b7b02d23aa4841854b06be0d449018d1d1a02344c68f86ff09ea1bb42a291cf118a231c6488601078212e2135c22921063c5c13b826b04e2024c850902520c6344c2f780330be207f43cf82e2a61f034c0dc530d8a7a1bb42b1860309794bfe68c853d25fe34745bd84fb2546019c8418563111a22141a892bb1a0123560ad812e831f222444593070c0212ec1cb8799031e3454689854d019e4a4421b88d50236345c1fe80d308954c261af8066a5ff019c951835f21050f0e1e18c90a5e316f41d447c78f8e05ca94ad2950e394b4e33187bea57f4a0c5bd52bb9a3e4ae637691cea547078468c81d318222dec68f85410f294a5626383cca51314042b4528787fe1122940c6ed1a3d49f6049861b07f23ede272873c935b4c1c22449a98a2e1d6246ac3af0762345c07387b9880a116a3cec3fd0c8a10ea3ccc3970732063c68942058cd611220c7c61b07e903663a2927481af019c1af806d0506186c062c5bd074901b61028203248901a65bd80d71a2601b40348149081e033c06284bb072e0f049488d1726122352062cb7b0292019c4d689a902de04cc1af8fb7018a1ee43ce818f014a06e206bc06516f605240338229135a26a41de85090c364e2c1fc83f51a2e0ebc1cb88d50976035c06c8029026601d43cc87aea4d70ed41f8526786824aea90bc05909d5485632f8649214547ee0ae80249eb711a4324884f88361124983884e9e6715447ad48e78a1a4dda46dc78326c523562a8938c91a7)))) (q (q (ReplayFast.packedGroup 6 0x45e425b90109357185c39c40e9833e03a40e343bb8cd61d141d1d2590ec501a61dd84ea80cf479403380690a0e0e8c92548e7873246e21d1c06711ce30440aa8ad123ca01a428389ab135e152c0cb83e50aee0e8c0a08183036a00dc9bd48e7a722239a689c8d70ea5239e4738d1e9a03150c8f58fb70971239e5688d150a86479403380690a0e152c64c81910aee340447384f109e6344c68e84890f0a345c69083ff2795239e8f2806700d2141c2a5857708c632646808543279e345c244848f1a26346c1cc93c9098e239c68e86ed0be24f4e25c92d90e39239e8f280690f0a348496288e911d618049a188e6a7a349043d153cf87fe15542a1806700d232640c88d01279634843c28d1d0dda3d1446b93cd8e8e21ea9e5c5550e8a035c96253c980d2019c64c8d0102a215542a193c91a3a1bb437f8c9111ae3d129e4d1e500d2019c79387851a024f1c69048419082233a9e3c151258a1c1442688ea95a301a48f280670a0e423c56853c58b8e0e92411c82311c54f0e3c29310a783032c0da53bf8fda4d729dec35d03014eee0ab809aa7733ad427553b7876a11629dac08302ae060a9d9c88526864a529d8c1dd012206029d7c3ff10f5346624f8d18a75b01041d353ab89d206129d4c53508754e9e02085c707554e961d89286a747143430b83630e7d01a69c88068935b14f42778471073226b2936c54d019e4a44202924d8756170c21d4d19819e10ea09fc5f7264d01a68f2813f00d2344c68c853d09de347c9268d1508e20e642b188891116496430093a70971493668f91e500d2344c68c853d09de49b42358ad11a2e493468e86ed1a3e4a441cb938f89724d9c7a2524d80ce26ac4d7938f252201ac01e924ca4db347c8f2813f00d2344c68c853d09de019c2b18889111a49644429343274e49b468e93a503022b440348d131a3213bc033808f014217dc9d153a780ce26ac4d786ed1a3a143479383611a02236c9628d208bbf161c2ef53a580ce0ce439387210bee1bfc05083571a014e863c187070e7d4e6644f85fa91b71c1c46d413f95a24e4468c80691a26346c9cc8d1d027e14f42b0888d268617c48f2847709de019c9d18180827f14f42b0888d110a13bc19c93a1027d4e8e03389ab135e0194043807d07aa47c41cc806b1a294e861a98066a73f023c0c0539d82aa49a44348138a7371c1c3bc53999a3201a46898d1b08ee479429e856111161804277888d2686239c1cc8d1524db49b456848e780ce12ec25c81310dca0d84473526d80ce26ac4d7939100d649b49c7539789a6139c0c353958c26169209fc13f0dfe34021d0d343110a0e82072c5cb248901a60338d1901ca01a40488ad0a61b2184447530b82aa0622034c0671a3e47940a080670a1614f4277930b08c64c3468e80690ac54c2e033850b0306139c29e84ef07f2185468e86ed00ce142c0c081830672137427184e726160fcc39083971d514e4e0a0938ea3cb019c0ee8ad080d3222c30080670c2a0d8403448d3872e0fda072cd1901ca2b42423c157108d01a603491f281cb346c033850b03ba024407293931a3a4c3468f43a382aa234a072c06703ba26ac4d7846f23ca11d468b8d1501ca038409c83a2a61b1bb429e84ef00ce158c986888d026222140c1818109ba138c273833926161c829c9c067012207749c793918282019a9c7c36103014e3602b827a83930dbc0e452338732150c91984ba875301041d4538ba6ce1d4a9c4c8510c02109425d9385818202029c1c55302961c1442088ef0ecd323e2248c8f0ecd03ae07583e4a6f702b40685379911a4d0c1ea53778942152c28185768f8f1f1c25e537381a605841f2536fa6860f3a9b6c66b0d1e42ca9b5c351211501a628484e709d20fdc034873ca6cb0584389836f06614d8e10c87150bcd4d7e389836f0f014d6e475814b10994cee1cc843f23714ce643087d48e1f132c39044b38e1e0bdc259532d8a361d82995d1c701a1321e64391cca6531d14992c6fd0ecd4c8e01c8098831f48bc25c415d82ba063a95fc0cb257d4a8e951925680cf019c568530f8e924c2637e8760a2370d1488d52ff876a116a96ec0cb00494b6e1cc860280d31b9403452bf881210da90ac14b068a05e2645c3b108952dee2fd887d114110fe01e83a687431bb42f88c8a8613170432d4069872e12e2033c43f1a2a01a40338463242a4afc5bd83a10a86347c17292c11a3a1bb427a854b0bca480c3c38d1306123482960c5050f1215f295fc3a100d2485421f8d151a3611cc689854b24054ace90d930ea3f7058c8fd443f874201a4231806716f6152490a8abd211e15ec68984ed0a0a347421f82e50f0e347c69085450dda0c2618486fd0e8a21b4300887124b2231c46e87670e3a1d4c33285e90c8a1b6a21fd08f0a0a118c2a4857b09da134c2678abd1a26155c68d846d1a2e10148fb845901a6039c21f8c10a54723bc940ce6f037d10fe0a48d1d1a3e1e2c3b58539031a0c2421f886c86131bb42a284bd097204c4184521583c20e828f6c5050f1215d21d0c0691a324a0468a84711a26118c0338093074218648f68d1d242a2dea940c0670742346403484632546344c2358d1725664a0295dd21b11124d72940c2e5019e048c0449280a56701a468c92a31a2611ac68b83a123da34745bd8463080a13ec0e9854d019e) (ReplayFast.packedGroup 6 0x792013c55b0aae15742968075004e1e343c7835f06c20d5439981e50d2a137c270855b09c6157426883751cf63bbc1818ebd06f63b5473481170d9a1b047358eed1de23bcc12483cb055607f21bdc243054a0282013ce8100ea14b428f8ee11cd239d40138ef706060c1417d83071d8a3a347728ef90dba049c2da837b06260c841798ecb0f9a08bc3ed81fe9cef177419082209cd3155c2ae817f0ae3044c0f2451f9d0201d418183071d8a3be401882a50a3d01d6296946300e914a62ad85570f1a185c3c744198b7e106228fc5b529051066137803b040d07ee131947c80eb39f477b80750ab6155c76a878d08320c34187872d1d7a3bbc01882a528d207ea20cc5590a5213842ad85570a3e13443c6878f0e7a1b4436286b91dda10ec7788ef3055210642218d3083f300bc76a8301061a1cb47718eb91d7a049c15281370ae207e203ac5290a3e01d477b9489290e522c21d830d1dda3bc475e82ab08322b5203acef70226156c2ab8e7700ea1e3ca4582e50da60c3475080a080eb045c089855b0aae01d4369878e80eb00c40fb8eed1dce39ac7778e6900960f2c0fc80750f661f82750ce691d7539dea43948b061a3bc41558ebc8a5b39dc29684e10ab6155c28f84d1036a0c2c182830f1d223a8475a878d0f1e522c39e8e990c2e0a9411f80a0a91713842ad855709a21e343c786d30e7952262ad85570dae1e3aa43c55b0aae1b343c754859daa3b9c1258e6aa9070294061c0c304d952061cc8c42a8ff491c179547d8bba015c112547b8c5e0a32a3cc2fd066151de3358d88a8eb17841104ec180b6087a739c44323a939a67348251048a3b02734ce73048e39a2a39c057044551c602b821ea8df015ca36c5dd044551760258074875b0eb4a2e546b8b6a1b743785469814a030e06187e08f771e3477b40c38f76030aa33c53d1a3951961bb8330a8c7156c2ae8376842b013410a545d809e0b0ca2e546180ae0092a2fc353031151762ea82128d7f1afc347542789de15a2662c417198943c62fe8ee991061fa2768c5e1115107e601881f89d733ae47748ed104863aea7abc5070af13b66286873e9d733d5c76c82471d713d5e11f824d1d813c967928247048a3d5a792d0f104a23c923ffcd0b0686353a0fec5cf0b5a509c01881fc8c6318c415a82e10ffe0a32a2dc075107e1ed2a2cc50703c6423aa2bc6770ec538c61d8846b0895387e337846f0899386670f8e1908d638c270bc47508de11dc70b4e1f88ce11c470f5455873211cc8d854538d060edc22c545187d216f401e83aaa887077c9bb543989ee11ac2b1527589ee50e2939c74924e912fe25f84c90ac649cc0dd47238dfe17dc391531988de19ac79887670982131c2b1930d08913cc647688ef10c21fb422484bf0ac53c8e309873c9e43082c890424f9e46090c11b824f1e413c8e791824904623cc2791d4431e45484e05093192426353aa27c0390139513653585f1145d07ee2d6826d03f600cc01882431ee54f8e27793e2a7ff120c2ba5101850e4422870c28727fd434e8699101053a4382881d0e31f2e0aa4881544b850e4162a24c0bd0c7e12d429c489d913a1c92a23c63f052151161509000a88708f485d53ff859a431a5d6c75f175a4ffaa20c50f0ac550fe29f8562a87b14fc23a856284fb07c40f7827ca877193c85b54398a82158aa1bc4a50c320fe29b0c7450e4232543b351f5881600920adc15b26c2057e0ad81cd0396057c8fa4c8d991a1dfaa1ac287226550ce0cd81992863022403f8024a85f02b4078542d89f64d72a15c0e7023e0484100c0cd040150a60498120a84f17f444187e2a84b11bc9f2529fa53e4732a11c2a72195500e0499402a8434dd41b5537d819a4df246ac19d11a9507e390832f0eb9056e0ad8b62a83b17f4a0dc0750f662292a0cc3ff089909ae0af826a840b11cc1ff83b10409504e2a494129083210439254178a06128c1fc52978dda4a5a9f4c54927d1505628184a30af9504e24e857aa82319243a38758a81f140c250857ca81b0e6484f5297a52e12e29ead3d50371502e28e88e0a81336e41ff8dc2a46b151437692350979501e07b849101d950163278758a807186425283f4a8031bfc37e8ddca7ff1c145d453fd8a224d7292dd25b0ac50fae2a184bc87b70fac1ed84eaa7f713bc27a84f117854fe638293e5a7ca158a1bdc55d0ab60dea9fbc6fd0dfe2c120bac14b02e94fd61cc84baa7e74d9c3f751a38c9e0e648d153f18fda158a44ec89d0ac52eb637e86ff17594fbe280888525561c942658174a7db003c1494d01873234029f5c48f0af5224e2a58892a7d3126c2bd523b8a0615e23ffd23b0ffd4f9e0a888bb07014e469c883f0a7cb4ccc44453e3a4e615a29f0c6ed0e414f7e284861507e11596383877b0aca1dfa9eec5dd044d4f6e92087d0a7b3003c04c51c989e247229ebd2410ead002e41f800aa7ab4ce422753cf8e921d829e5c0b105254f26242845ca703015c9c05391807a4912925c3950a71479625c8397086d46e63428458a2f3184c39c47b788ee1eda808d2930ef13ede8e881911112486c8e64d21832206f268fc813102239bc643c8eb190d34760c8874924dd21fe43f83fb073d346e3e581789a2f080c0234d15869a17cc3934c118c361cfa107c4070a9a10dc21a81a1041d2b46120916e935f)) (q (ReplayFast.packedGroup 6 0x193c3aa441388261d4a1eac5f707a9532e28081790e4a01942f48280a9930a1c1b6549380ca04c4a4954c785ae2bc2a62c2df15950cbe197871ea9870b5c337837f0d5e22e441654c185ae0b745bb51ff829247faa5fc2d705ba3032a5ec37f19261d52a5dc66f283152e66498382a96f003400780eca493140c2449248a41f4ccc261920ea63b064498e94aca6734ce422554b5a62a1c928bdd17b230952ce16f82dd014152c66498386a953486c92c94a8a95f4a9c28d9252a95b0644972517ba0ce15cc8bd5197a32e421a999c6fd070a4b94413851b266552ae3248754a9534c2428d9350a94f201498751db82924a0c8ed87eaa32f467c2b99196a94b486c92c81bd0a364c22a51c191111d323e1ff83b1191d521e0f9880d01620092303c6070c1e4a4a8bbc6ff0dfa36b28b1c141290d454e1c984b109d544f632686ac80db01b41414ea989e63aa2423c4d7108d434e26784dd03053ec68698fb1054e0a648b14fb1a3060a8489e4f739f6212dc7b95135a26a0aa414d9152a26b45dc1519134a943054c097549f899e13740c253ab89aa4eaaa4ec5250a6e06d29cac1f503e20cca79bc4d31e6d3b8604893951dc1526e1fc83f30b7a4912a4cc053006e026aa4bccab05b23422a4ac19903ea0be42d091f0831f150c43c407b89fa151c1cc86ed00f3063c1e6400180f2000403d545f82b2517a38fc71f09821c9aa49c4730be23862a3ec6ff067e1bb4a3e4ea99d521c9aa48c159011e0d5c0c4448b89e6122aa47c35d273d25be06881b492db25b44b78024a823155457d8aff160650443a3948d83220ffca05548b930a261c012548982ae02140c14cef8a0e152c2bb808700fa33baa43c095277952160a0835d03094bfe24692fe991f1bf43a4866b191d520e16e837e90a70ffc32485f110a50bd632485f108e60ffc1d882f4a44f1bf42a186ed244d51f6279941ea8d3140c2448576a767151c1cc929690a713f42a386ed07324ecc429841aa71f151c3768399271d518e9b384b8a89b134c2bb54298cd64fd623486aca73b1294a145361892215dc26984d708b614d40e352db8a864fd2391c3430e454a8e37e93608f33151ca08410f821e1e62919c1d32739485627b92da9a2b140468a511b82a24a8a70cc4f1246504a6278812891971e0c465429583e60a5270bce171c31180e27786029a33140488d44038a9a34621d9c50124290e3e1c78402871b0e341d953df8ab64f7a3aec54b0eb9137e12e84dea7ff15249ff53f1816e0a3a95fc54d257d4f0e28293c2839305840e451f58a964fc2734c1df1cd121a60e98868911f1f5c0de43b988be11741dc91f48efb158423b888f0e2322e4358470d8e221c3494992790ef9112623583b1089121ee2aa8747032221ea9f8c1e124053d960e88f64909f0ffc4274f5b87fe151c7ad53e383ae05540c4926925a938c61ff8e30a7bf12c41c9850d0e0e13aa98cc749263126f64de89c51496193453d53958b2e163c31182410c3d4e2e0478620a70316742c78eef0cb64d561c883950a9a49ae067849f086d48d69f888e0a37313bc91a49bda372192432789bca373290c32589b29ddf153477750c382823c9a7a3c8e924821fba79ac391072a4d52345c3950b3a0e4c2cb84910d1510d61c883950a92127421a4f2b87220e4c2cb858f0a06128c1f883f30126187a77cc6ed23853a8e7518f2b047a09248614ef3893a10da778c7510a71122e376848a9ddf0e441ca80cf08791a2e34584589ddb126421b4ee78d161182772c267040d19762ce858f0cb93b8e337866b13c93a8e7b5912f045e43fa127d44d14cd09062528ec4846b093c75182352182090479a4ee187220e4c28583f69dab1d84766c4cb03753b2e2ad84b107263a2e3898e8a9d933b24233847114553b2651f846b14513b161c883930122142c1f94ebd89263aee1ca839323713ae6009801b013a129404b4ea3849e3d1c86e822f222d3a861c8839327bd3a5613481f89d1b143425883930e163a2e0ac84ea9d0b4f8c0dd4e8182c20cd273ec2d1227539ee1cc8a0a9ceb293c1cc8a3c916f11b498b88b70d610386070840b08b539ae3c1939a8ebb12440f0857a891715149c584bc86d3122c935436786d2146c1b3460b8c164e522ecc5d90c7616923aac7550a221d72734c54b1ead1eee288851b24e1190e65f86ed198116fe4f089e30b4914b66a086771aad0de61478291001e0de2294cd590cee350a28fc3ab086d07a60f4864289c3042417344df82124e021bdc1f30526167401243798b16081a0fec1fd1d210a5e058828e83fb3a6414c8e9483f316fc03ac03f040d009ea31802703563a8a013c1fd004e07e403a946309c2156c2ab84d11daa0a941548ebd1de23bdc186878d0f1e1b1439e41fda8c639f2013c52d0ab2157401341f986f215642ae81f9004f07f4013829683f301d401381f9052f518c74241f98ab215740fc80ff01e507e6a3184df09c2156c2ab84e309a23b9c73d94851cd6028477b82971d1605bc3c6852903f21cf214bd48501420c2c294828280eb009ca318e850606518c26f84e109c613441bc80751cf63af4735837b0a3e0284155829f1de20a5c766451f849209041178eef1daa1744764437b8ab6155c1af87ba86f3518c75141fd820a03ca0bfc32106f1045e2ee822080eb155c2ae817f01fe) (q (ReplayFast.packedGroup 6 0x1bb427985470bae4e7c28583bd161a059c2aa840f012a538c57e86ff067e05443909297118a231c1cb92b71922180418d8319075e0fcc1fb8619095a110402854e382825582a5ec1510dfe0d247a288d711ba238c95b888510620c6c38f823706fd525e2e183a4a52b13f494a53d38dda0e729cfc3d11676555c58c513d832211a42aa948305ba209c416921b192222e40dc844722793aa61b8877a87a3175c75483d1273e0ce40a093b0a73f175c0a085d70122142c0ee818302b213cca47939f19be373c6a582d906fe20ac44293270bd217cc4578e56a73f1bb427985d70a160774048818302b24e7c37f87210826231a9cfd4971a12193ca5e43d19d52175c0ee83d106720d249e98141273d4f4e2798cc9271e337a1e8c5d7028213cc2eb81dd27a61bb4a478e2319be0e646a582d907a220ac1bf43d18bee22149a193270e4a373c263835307a14f4e27993d2a9771bfca0f53d38bae0774a4794bb27a6388aa5dd38f1a4e332432782d929794f4e2a1938f073252ec66f4ea98bae07742aa8e070282523c65d8ea90a164ec496383391b4a1bfc0c8874709e61bb4a714ea98282151c6f184f30bee1bb41cc84b927a63aa443984c7067221241e8c3d100ca0602ab1c2d9100955860ac809506ae47caaaec357273d50162a39404aa9f05641a98186a97717dc75452f3a5e60b229e9c4f327a5175e06285d6a94b036c54740d78aaa064406b51e3846a02821b4c6fd24b252948f18764818b54ec1b480c515414b8e0c892e30379468628184890ae90316a9d836923ea2f248d08bed073211cc2f884fd018a2f7c1d883cd10862e6498394ba818b47d45e4839917da11cc0f0840f092203128d0d55d06d254ec8fa8bc903c2544c2a58555036e103ca9685e5094e2fd42bb84d30a860e640c8954f01ae0ce41a4871b07fa0ffc5b98bdf05ca116491883770d724682aa7d52d17ea4c3c47888311732553c5c4555d86d254ec8fa8bc909fa55745f685f108e6150c1cc9295897221cc3008849118e4a52aaec3692a7647d45e484fd2a5a2fd42a18399097221b4a9cd259261d54de7a28c9307010da6aae91f52a761bb41b48a992a6e557c54e5537a3ea152ca9c922715450da6a9d955d23ea140c2a3854b091215d41b485a9153a192437685470322104c68987d107fa54dc0de43698dda13cc38c878b15461bf417188e911d6180444284b90e3a0e5c2f48368aabf19241ff85471a255576a9d84f303224e3c5c794d716f905a61d88168aab7237444288d72436556638e84cb2479555e27e938eaaab518c3aa53dba7b64a3aa89d53b171a54ec5dd81912a25554e2f88d18962f2bec5998b170dfe4ecaaa8c6490c9a2b7a1dac503076a12241f9554f859e0e12aa6c6450ea9552e03287c6aa930d1457a554785d645ea9c8c489076a140c9c89248aa8b531c5a055438dfa52baa9dd2ef02921404a9d925f1c2a211458951e381a619948f148458a86103c8fa81e12a5a37a4706839908e617c406284911bfe0ffc1d883cd108a2144033864d0835031684b80c521414fae3a385472a861bb4436887110f623741ff87531616192458785a98f0e1a1424793eb0b5215d2aa1c547160e1bb49655541a25a235aa9fc7130ef154eea9d8066aa7b21e43e8553b8322548c46b921b26a154e63c3898eaa6f034c8f055338a8e1d5446e88850e4e54cca9ac3ff1a2554ce6fd85f11bc154c6098848aaa5f129c3c5552d8f0e17923d0c7a10f8604daa95c8852a531bfc19f8720aa4f2e94a8ac33f191118762dc861c8baf54545c18be70322175aa92c3ff031d548e2a394d8aa43548416b82dd19ed54866c582cf1a8d547e16c8386aa3b1bb43ab551b99420b3c0505515a5de5452a8cc64f00cd545e06380cd23f5545670381911ad2544e03394d78e8e151ca6b55118be211cc35740d78e92035aa5dc46901b652eaa87c68529b554360378178aa17089c1db85e108c11c5e2cb85a10e2e454aa84c5a10b3a0e5477855078b22166430e55058b1e165c30e4ee78b2e0e4c2ce83951dcd540e2c8859903e207bc30e827aaa03003406854ff815a53eaa7ec2670b91104e2aa81910e8e104aa7dc05301d953e62aa94f9166548c61d383a5246200f42de8282a9f306443a483ff01af035c9844f1f813e3c7a99ac6fd0e924cd2a7bc3ed0c4939f6143864d1cf9143e10f822100be178a212c0bd0a71107e20f850f08491c4638888dea5e30f849784cc7a3ea124466354f589aa135c198421789ae13541999395042d53ce36f8750a9e30e645e554efa9da421a2cdc58b0b361bda6ebc6ff1bad17262e48074a9db4004a75c16f1e3553a62e3924580824912a73c7130efd344e3a3887b1a25539626885388163156c05e80b10a721d3c14954e38e42104c46354e188ce50faa6fc8991c955376279898ca9b7124c22e4c878fa6321a2ebc7470a8e536446b88190bad325614394da8baf0db41438b9287d71bf48ff439d8bee150c1cc8ea8842f085c012438d992a0b8a028c3eb09723244093839d00a2175c09b87c107194e369c682828823104443a84b8a9af536414394d6a9b720641b654d98e8e50129c6d38d013105760cc815ca9af208c1b654d5a4663d2aa69c1d3161d375e37e8dd6a9a31bf427c8c9aa99f44b44444413a48218042a384f30dda12e4209818ea99b) (ReplayFast.packedGroup 6 0x127c4ac40a9a5de0c4c1cd80a9029f13e458b88951062222c92088891032486c2a081910c5902a64a28941032213cc2a286ed1e8a235c470921b10f621d491e81bd29ba12e40a6814f015200d43d04f4d962e3d344454ac3880a121c21d46e79c82192c69d439b8736141c37685451e8a54dc46b88e10672486c43a923d22ee5372316c7471e8a21ec91e836d037a0e0c1b587590dce18b40a680a705660bcc14e8ac2a7d7152424d8576a5a31efc09b417b82f652cc56452118c9e19246854f5586a63d521cdc39b1797151437692d092b7035c54b439ba4222af49f593e90f0e4bbc1cd4959819e0b94035943302450e6e279895b12b22f2c2a286ed03223d1446b88e1243621ec43a923d037a02a4a6e84b9029a053c1cd87a0a7d74fac90854a9a5de2a8a9f5d2ef27d613cc2a286ed153a2af47a288d711ba2a5490d88850be255629f5c54909e6127406786ed27d54c0e9818386a68b51f45475211a4222afc9778bd6a4232afc908952d29520d2c54b5211957e52a41a58bd10e8e4d145df84fd0be215143769210a95306441c092a710562214376870e83771f5c0dd45a98b521a1424785230a4a11642728778a74b11949d2547d81b60b5c4474cc7951e0b5c54e4bf789f21bf40a494a90f7622246638bf6a89b13e458b4f578a923d5aa08c54529b93d5e7ab857709361e2a917c6ff067e21021e9c6ed0a8a0ec427e94110e3e0ce40c2818902620194a6e922f07a550462a284fd118e2334300884929ba4c5c098806503054fae2a28f4511ae238443d93e790ea47961fe91e4a73f136429c538fa4161c7a9b7c5451e894d2e42f844ea68b47d454b5315857606f2951c74729721d5a923c549090651343cf5211aab61d5a8bbc147269544f69308b16a237120c2bb4ccba6de2232663c51326b92c5e2a0935c8d5f1abc0b6844e958b1e1c9f4470f89861c3a561d24705192afe2af80d691a7151c3ac851708350ebe1d788d293d7129c3c3857c908b11cc94a45d7867e0d2c5d5444789f20cfc9f3439d8dfe52d206bc5d700a2141c2a581df0aee39a438c839d01ae32643c59177091e111c2aa81910e921d844748413031e0ffc6ff4447894e2c5206bc39d0bae0144283854b03be15dc73487192a5e211402885d703be050428380d7067206140a3925e81af211406b839d00a2175c64c81df0a96141c2bb8e690e321e2c2a184f30aaa123c4f594f9162e1bb49e387452546111c88d49eb8dfa150c2798af7276653e2422c0d7073a01442eb8c99036e077c1ba8141081e27ac422833906920cfc0c08db51966022c1cc83a7211927ae0ef854b0a0e15dc73487192a5d21161ce80510bae326406b84f3160a1bfc4228b4881af175c02881df0a963264901937722c651a44f580d706920cfc55f40d78a8613cc56180d7266a0ffc2f98ac495872cbc1ff80d693d7175c02881df22c632641ce89eb06920cfc65949eb873a01442eb8c9903be152ca349377240613cc5a18b050dfe054459a913d15c11c9e1cc8726908b4ecc59043d18cde2bca1cec5d700a2141c2a581df0aee39a420787190f0e0f440a08c99073a0ce40c088450946523c04380670cbe189c1d388590c9a27ac1cc85f1236927ae6cf8343196921666d38343197921161ce85d700a2152c64c83d11cd21e1c2798b13161e2bd4376864906864c549f5439d8bae01440ef854b193205041e88e690f0e13cc283857708c621642518491291e019c1ce89eb0dda21124f5c64d09e64a54a998de8873b2b0c1ce48598a8613cc5898b0f15ea1bb432494ba873b37941ce8cbc87a301442eb81df10b20f44376814113d60ce41a4833f030232c40478b0293d7175c02881df0a96141c2bb8e690f0e21641e881410dda13cc231855513d62b0c6638491291e52cc66586ff02a24e3c2f894b5108219341d88d42999713cc6d98dc71a1e0e642f883b129064d141e64cc78bae01440ef85070a9615dc734878710b20f440a089eb15861bb42798b1f160617c437f872511a220c4a418ade95871bb427987190aaa37545a08e270dfe0544248948f1c9e48441d885f7108127ae2eb805103be152c734878710b20f4437684f3240651a45618b4116661bfc0a8913d15bd0f4642c80510bae39a43c385070a96077c2bb8463198e4a540a083d106720cfc0c08ac313d627b46778af69587150c901946928210f462eb805103be152c0a085070aee118c663929510b2150c2798ccb273e19241e88ac3291e51f457b539f9996175c02881df0a96141c2bb8463198e4a5442c84f31b662c7c37f815109224e3e710913d1a59332e2eb805103be152c66388591cd21e1c2a184f32406458ca3494110dfe1c8446388d1248220c4a5594c506fd331e42c80510bae39a43c381df0282331c19c833f03022bfc4fc89f719dd331e2eb805103be152c0a088591cd21e1c2a184f30a0e15dc663939f29c6523c9c78daf297a332aa71c4f3271e2c6a9cfc1df0a96480c8b18aff297a2b22663cb410946523c9cf4ac38bae0144283854b03be15dc561955f198d0f4616f85f307a14e7e713839d19c94c560ef854b0a86458ca34953519714a562a183990be24a5242cc0511932175a393c4f30a8612e2256c7d910b10f4698a872686330d2419f8caa80a30f445868051158e0d2459d86ed0a8e54da028c3d11676))))) (q (q (q (ReplayFast.packedGroup 6 0x238446e87ed110a158c9ac84631b420d4c963815d276206042698ddf25aa11ac0708deca63b23843f6944c90b7153429a885b23e1208e143864b06da208c3ac52718fda50e292fc59f0cb549362f8871ea41f19bc9ea4f5981b619bc164406d81261864a0182e500d9347e68f80a91eb2347c054819100ce535c5c6441189f2151c37684131116509c033864f29b2344c20888e0a3b315049384d1f8152325c0c88d1f00cd475e3698792a37353640334f59976a2ec43a384f91eb22ebc376854109f246e43ab813111c23d5c3f6846324e93d665da8bb10e8e150424c86ed1eae04c48dc4f57819e15340358535086e1d5c1cb946281eb0e5c07a4d1f9ad233963a38287250632c69ba836c992f1504a67942c990f1f443ea92cd0ff20d9c16282ef04120cca4a2c49d019e47d42a5886300d654b429a819b086e10ec2e1865b075618cc006803d248e03dc08d48ab89e64f82431d1f50a96033c24e941300d61e2c29a8403086e195c36683ab007a048a401c6ed10891a7e27e93b28baf4b74406413f89fa04fa1b4c54d02820d740c09315010647c40da94a125b9031637b83108153218c2af869f06d203143af80a90e3206dc1ba85d706ba251440188aa8baf175c34fc69f1932218a4a2c5071ead1a7e34f80c512834b84987469f8d3e0d2c06286fd015206448ec8749261e23a4966836d05662e62431c0c50ebe1c644a247d3963e0e64594469f818a1d7c1b48351128241fa1b4c0a90d3e4c6c34f80c501520da495a8cb086d31f4c34f80c50dfa02a443183852666483c41381510bee49646d9876506d2371c33b8d6090c71f4c05480c50d3e325c43185070abe1d7c38c81b706ea42543c593eb17ef4ad4455c0d71b79218e37e8bab02a2321c68f831b110a08dca5e47d38d3e03143af81b70e321e34431469f81521a7c1a4834b16e63264054869f06921f4c062469f8d3e529c062469f81521a7c4558349069632645b948ab8d3e326434f80c50152497c2618149107a4cd45b993770bee2f2234fc0c501521a7c1a487d399be14f4455469f818a1c643af878d0152422c1a9869f19be2fdc5b9469f992e50ca205c2cf05b2329a062c0a9036e0644062840b1bba50041ba833f02a247344018ce529561f4c1ae8885102233ac8eb831a8817102c92685070d3e3d641c18827243648f40a394849eb303140548f5926370d2419f8cb09eb31a7c0628191081602a498e8ce5196217cc2fb8dd51b661e1ca07469f8816493428380c501521a7c19c8349067e32c498a931b1eb11a7e92680c50322102c05494ad06ba422c83f87870ee61a7c84454bd89e61c9234fc381254e20ac26184cb02a2221434f8dd4a95b102c92680a91cd21e1c41e524d818a175a924d24d086d031620580a924920d2c0628c9917e903162058c9901894b8e1678af0818b49241a58349081602a45b992e3173203145f69249069602a4205855f01ae2f540c894a328fa034c5508bdf211e134c8fb40c58f0e4fa40628bd4a5c70ce41658b9905ae2fb43c3940f27d22f24918940d17a9492620580a924923264a5552498816326420580a9297a4c74a5692e30bd205240698b9901b62a845ef94dd17da17cc2f88b731792024c92454dd8f0e543c461c533118552f620580a9297a0d44845878729ba4b7c16e8beca9bb33f416b8d50a97b20f43c393e929795316a198b72a97b52f45b9953b19a952f61698b992a76360a9e0c2d305b233f298dc78727d6503c6de8db3074e503298ac08b02860602972c64d20cd475e11b84f3264d3d666ea82d71ac133960a892e4907b52cc67282d91aa1102e054840b107a54546e7483d8152102c41e83490696337c5f381412aba2cea41ec0a90816397c38c92df17ce0d4c963908b20fe134c3c987731a96363c16794a31676034c06d94de8817102c2eb80a9107a3d624d1c53d116120f61a4833f19620504a478b028baf02a42eb883d032247349418baa88171c640db93c1081613263c683772129102e0a080a9262a0d240c8835302b21c4c9ca84f91eaa0604269850b00ca268ca47808b01064744444888d24364d0c91e81bd0992034c57880db1666248c58f815d004a1b8c205868508b62d0423191d693473d5426983530302056438993951346329c0ae91d11112486c0de80d301b6336c56592d5018e066c371840b288e02fa98ac353211641fc3b99089028206440548f550a164c6ca47931515e14c6e0c8931b262b14f48e888b111120e1490d9314a63713e46bd8ca723a217dc444888d2436221498d923ca9574bbc5fa543385a62e629e0c0a91eb20d2c0c8853d116245de1c18b89059e2e627acc1910a7a2566458838087373d6414740a98e320e6c054875f128b1e343af9095128306dc1bb47a18a8a4ba2223c49f087102a60548141088e053c054839b0f420ce41a4833f030232ac0478afc888f053c054839b0e320d4c4a0878d21160d246708a7314e20d4c0a080d702ba060471d808b0106111a4a0c0a9028202a41a981590e264e540a7839b03021e841a48941291e022c04180d702ba246c2238b2292830d4c0ac8713272a2504376854503221d1c7a288d7192a02824a0c3530302276465080d702ba022c0418d7f088f00948f884468f4315143769536888f15349e040a981520e6c0a792ef2a4d053e223814e8c5b) (ReplayFast.packedGroup 6 0x144c9a851958cca1202301c06f24cd15660a481be890b15642028485273e1e7a209d195079246720a7c4132372053c0ee860325de2f545cc853f032222c4a6c8b88829f053c8dc544186a20a0a8dcc41303ba180c27c94dd1112486ca20854109f2180ca6e888b2482104c0ee94cf23722ec2209c6030826538c57884f9165214fc9ae88951062536456f54e3829e104aa6fc3492601104e58984f929ba222c2098b08a9bb2c5c9ae853f1be94f561a58386a49701141d551778962492a301d3d50c0645dc0ee814f23a222544189545070552ae4d188cea7ab4f543018191029e45dc0ee91d11112486c0de80d3297a52ac59951778c06053c8e88889112a486c418928322ed53661678382a97b1a149e453d58c064f540ee94bd029e2d22a5ed1d1295b54e444454ab81b62bc29ead1d1111252ac92c921b25064f52a55c14f0c0552965838477161d52862a087ee8c07518c301949b83ba2c4aa31c7471ec71bb47b151f3810a47ca301d1d128c6180ca49c88b0a824904a0080668c0747440db855f03ca222490d945f093e222c067860328c7222490d94408c0749043768603072e553421c545fa5062edaa20d283177550ce7b08758a8031d1c3258758a7c31014242843a892f10ec24b83aaa7af1bb44314619a94a2a621f8c61907e14f2620293c8a7ab4c3c5fa415d827a0572240c40509024eda9d9c7d524362184444944108950ede1db8898999711ac6659438a15311dc854530da61a50e27afcf5f21f608bc895539da56623a29bcc46f1bc14c561ae9314a53713740ab929aa6b319dc6b541b9831606e2993c14103014bd62f993268ef7054c09d81828233030408c470d8e1a1dea959d2cd06d949b69aa8a1ca15311ac6fd4e19aa0e479a4f5c02b0b6607fa4c6c33f06962e92467c2dd070523161559066912353045ca82cf17091f1e458838289cb172c1d544a3a77e20ba1f5c48724d90f560fa81f1066d046608c812301a6118c225419981ae2efa095d4b305b23372094c2d301410316172939c80a302a40628051144a288c5dd83eb1c1a04ac6f485f1033251642838df508e61394660808f06ba523c98a8189026204ec2738157025200941d88dff092203820ccc0a900a20fac706812b1bd217c40cc8dab0dfe054427980c517761c642aa8e070f2614f42b0847711122234648888526860ec43928dff06720f546fa8487215104ae0548051018a2eec048850b0f8e516425184e502563302272c3eb0152014470681991b561bfc27983430be613923e3c0510152381c02880a90a7a03145dd850b01220fac70681991b5605442798a23144a05048b19489198222442f99327118a233c90d87ed032206e42b180d308c6046a1f5c0a900a206646d580c517761f1c6f483eb198225160a0948e87d71bfc09f834307d51f1e06280a900a22eec0cc8dab0dfe13cc0a09163276222bc66083390bd2139699383eb918a4adc1f58d6e8333014405480c5177606dc0cc94590a0e37d42728e0d0f8e37a4a2f94931ea913962839491198251646fa81591446289425389eb0aee148c4a28de90bee0d4ca2f8f5500ca021c03e81310276009470c84e508ca37fa4a2c09128bd066606280a900a206645dd43d589e626b423883990262523c0c08cc100ca0f520ccce070f8e37a429e84f3144628940a08353291e06640c08cc11bea01942fb847107324de42b147c78122142ca2f43d381ae37d2028c3d30f8e0142431c7470a8a4f5a028c0c50152218c5db83d3036e014438c8067128a1d1c325953090c713cc376854507a60314054871900a254b45de886302624fcc4c647c7a8b201421e9c0c50152155402887c71762141c37684f323ea377c9598df10be20f4c6d081510dfe1c744628c91076237b4248827687a737c42f8850702b209dc283846309220f4c6f652b38a0e129c13b412b86ba4c5409591eea41f0ec423283ce89cb0384a2984e504463d661bb83348f8f2afc02841698be20ffc0b443eb82a24bd2062c0a90f8e0314703920f28260fac3c38e0d093a2af438c81b71ade019c4a2828705a20514941926d0faa37fc3fc8f5887d71f1c05483eb1c29483e05487c7018a381c0b395131be9459623683b101b6483a7e1c46d262d3d5e2e1865a8f8f3f0c028849d019e1bb42a28501029206443a38f5702621f1c4c6806510da4acc08d4fc38152031437685450e8e3f0c8b292830fa249043a992638c96019a8b2c0d71be1210628083450dfe21027e1cfc300a22b140a480a922ca0d344568ac5094e140438c8cc3019e218c2a286ed05ca04c4aa58122a2cb014438c8863220b04c41e04fc380a202a4456952d2a7637da3dcc4870f71031606280a90322019c94187bb0fa235bc68fd2cd299103162af80c480a302a406280511a3e1c646f78a15143213cc3768545019e0504035819900ce14d47e193590f25208e2c9865a8a3f033c2a6806b0302066429a80870b22147a2d1c19108231d1c4114199a4c601aa095c4e7293503162088d1f0152033c2a6854109f21c640a0806b00ce4e0429a819b03321bb49ac87931f860604043807d25aa04ac2c881ef0b4603127e1c30706063f0c88282ab053e47148b286398c7212d29acc0cf0a9a127c20184370c8a0e5caaa44119a3e02a42a084f90282523c3768411140e282c65b87470eae)) (q (ReplayFast.packedGroup 6 0x4bee97d8066aab72b34aad94591089556e283854b0aee4ee62538acca5f74bec56653b78a0e078ca485331aabe511c3bc467f8cfe4eda40ac34f102a46b2996d30724b24a1c2638766a503152c0f08576a4530564198511b8a92446a893d28111c141f69b4875aa0f34904a00481ba07e206c9e7507789ee11c4a9190439ec250fa77acef50a1e449a81fc74729913cc633b83ff1e62515a251c4a30705401e26093bea007131c2284fcf8a9654ea030c06104453ad62a581d50af13ace0a4956a9d5b150427d84a32afd3a7616b83829d370d8c2154e998f0a39a213bc50704ed39de0aa8ccb828222c61b0927690ff053c05447ab89f24a24987479b904e22ec458925909824cb23bfc37323a51d060b08b628e6b0cf494c46918dfa0d2c9294657a66254cc44445db86964b9a2c2c6570b4911ee27b83b119950f6e37a85b90e710f5e233943f2ab6222218fc38b10fd0a26383877e84c316f41d541e7882e0f1c1cf405f84c2176c02f8303051211ec2c287410bba088475687350ba2177418f83251d3a40747e783db07ae00cc2d9907320e2105c111801500ae3c441e3839f07f620e43f0886b03ce0a34823869120f11d0617d90348e570f841d2461f8a0e15f22c2c7ab0c3e1cd439585dd0b0a3a7239ac5dd0b0a3a6a395c7350e66177474c80088c3f17743a090770b0b0c7c110447b9fee3fc418f8116851309842ed805f06060a247f78ff108f64004803874088f717447e28e871d12177481f85b30446015c0308f0509d600ac39a83db07ae3ff47fd83c7082e0e7c41c886b051a400c35e82e8851b1a6423d428984c2176c02f830320861774395879b04423ab42ee85bb0c3e1b4c35e85d106260c8473b82230092015c7598029051a4084825812703da079c3ed87cd05e60a242c28662851b4164146902e9d673c247868eff051939de2ee8223002a0a3a23dc44308f51e6e3958ead0ba2177409381ed0f363abc8168fd51d6240fc1eb80330b6642741c583db214e105ca378f1d00960f1c1cf88350cc6028c053828f20ad0f6e36a83db0c491e6e3958ead0bba049c11082231cee0c4c1928015235a1f343ed879b0526162c30f86d3096e3ad475983d7213d1e6e3cd81e720411e6e3cd9058a07f135c1928008851b079c31782a10fb648a414680a71fa53ab639a87330bba0884111832500c23acc9dc472b8e5616f42dd85b9213612dc85a472b8bba40fc395861f0da642da395cead1d561774395503f8d920ba23d5d03f20fa16e436488230f55410e130805f0f36410a83ec7332085401e39990069d330c7c83e472b8e6a0d54004405f8e561ccc83640098012089402f84ea8e573fd481985dd1d323a5c2ed82610e5608941b2805f29120f5c31185bb1fea4184ac3c4b720d51cae2ee8e991d2e0c941eb9061096e0c1c83545db84c2176c395832704411cae1308ff12066561c2ed872b0c3e16f42dd9039096e4102ac4c11105d9561e36990428f571b243d5426184e6098481943ad875a07fa0f3c2a103cd561600a800f0135160600a800f012d09b62d9826d0fb648a43178580a35b1b7417945b58b6a00cc0ff4215862a08528d2c22d03fd424e8d290930ae646b2ac1c1612ab2560629b81ceaaff0cf41c04175867a05d2abec1db282955ee029942eaaf32144300841caaef074c1f25361832e073a99cc49126c112fe06d81bd097e4ce29ddc18527760602ab5c1910375559e0938136aa7b0ffca9e489d89f22272a8dd5672ad54e16a8d82d305b233da10ac6530f9a08542c182f2883b0e6496d9385083955d6834877320d955ce2d385d307961a842fe55718b5607a41cf88370fcd55be2318e84aadb15740cb9176a95b52b4873c4f90ad1062e3a2876303164d422bac5050a9615d286bc50d0e7508de86b90e7046e42f2ab5d01b203e09348135569832e072aab3d567048608fc8425567a0ca091c82e5565a05a3fbc25b902280d3178c034555f8c820a42aadc5510a7e4ebaa78d4f117ad552e1b9954aaab31c4c3c0536181ce4d840ed85230a4e116caaac4e7038d55360ea9376aa9705540ec81cc96c707545b153e387920e7a9b6cacd0ebe4bec033484599fa33e467986ed108a47d467852fb99e633fc97d8cfb244e33f297dccf319fa4b0467c865f0c924db4851847308d233c467a927d05d252cc83352c1894e4b020cec36125f606749f1536d99f233cc3248cff159a12449b68cf4aa7714143c28578a7471c1c3c193a2aa73053c028553780ae097411153878d2a14143c285790a924e1c679461182b21c2c1ad93948c1318443049292a66306443a493310ad1146e92c921b0a3554d62a09400a6c3076c9b0472389fa1c8a96dc4f125b5526607c9498a913142ca4453898a864e221d0c4f107414cee1de933a8acb1e0c2b253c78aa64f1a23fc02d08fd3d5e7ab8436aa67064492c921b0e923b52a98c66b1d99549e33b8aeeaa270b5c16e8accaa1f07745885507a8a200f41d585c70e79146e0de81bf0a361312a7cc6d10d8a10e2a71c6170e7d3b3690d92590ec61d9428d8ecca7fb49648be48bb904e20bc45d92590fda4ff4262477d8bea1df2a6ec395072210f2a67c7450eb14e7e19d8384a6f30f243be52818fda2c5a933d45711de036c94051b98682229a854d1b9215237928dcc47726f146763f68e6f285a) (q (ReplayFast.packedGroup 6 0x318c61b84fd0be20ec42a8922e8fff3a640ef8e690f0e09dc231801f073a0454a2c91f50922041c31382cb0ffe38f4721854510aa34dc1bf8873992650023ffc7ff10ab0ce499347ff85961ffc42a8e511c560ffc27883990762150c1bf8827105220ac983885126864e9420d86970799215616594b10f3120362a883ff279a235c3cc47ff9c9a398463d83ff0a8e21ec94e47818282060a1cec01f0596077c13b84631cd21e1c2838e990abe1e04083811528b247d4248839d0c4f0554abb439d828206040c1833902b20e747058e111be637f462685470f320ffc229c87b11ad0e76028862708a631146278c3309fa17c4324839c8f03007c73487718f0e0baa3b7c62504e609d40c046279bbe035c62145ad8a8e13c41cc84b910e621c442a88dd11a5114e6f8836981ae312a1aec0a9155103be16b8aee819725fc0548a76805f353c0548c1a803f00bc73487870a0e077c2a58e990ab6050400f81b5293a065c065836901de0d748b19315276a540c3b791f086d3050464c81df28b247d4a47883d2966114c16c87ff06d1114e67180a91809032e0a081df0abe019c0659459291e114c16d8df1189612d606b8e0a88a712d45fe40cb8282077c28380cb06ba458ca4293152a0624449c3401f828200bc73487870a0e077c74c8277003e52249da81570306042ca4c83e508a603be0ef85ad0c4e2a9200fc1df1cd209dc3c3802f02823a643b8945923ea523c08581810672007c41e94b301de0da66a780a11a6a4f4c69440ef805e39a43c382cf05b2328a00fce690f0e05040ef8771291e3a648fa862528b209dc24885070a9600bc00f8067019a042c3bd837b0282434c0c181810cbe523c07e855b034e0c1c17d830301de23947d885330c860da411a47718a0e077c73482770a961e1c017801f02823a64244835d22c6521498a8f652a06054c01289110edf1dbc054891e8edf52fc4bf462783be52cc0548ce28b5b0b7c59f80a9156912d665f80d7196d007e063801f22c612260bd845380ce032e56082db161d007e05680c70196066c010801f003a003c0a0855b09561224371876b02fa4a6c22990d2891305042738f3708a75214ac2402f9cd21e1c28381df0a963a6413b802f08a605041ae948f22c6521498a826d24264ed4a4f84e702a6122424181a702fa25bc05686e289130d74a8181410ab612ac06580250b1e168437b81a722ee1db48ba9171096e402a229c02f1cd21e1c74c8453012a022c04182290a96077c0b38c9902820d740da95030a6a5254406858f0b4216741c895050dee196c188843d04ae26f488c9183201e45fc8b3916d024e1c6c18a881488a700bc0ef826c87bb2aac06b8b0884db05049de402f83be00bc0a0826d1932141c7aa818284db077c82f417d8ab61dac8e384530a7103be26e917726da471c29c80b58b3e1032058c55b1d1501660cb897312e247c2017c1df04ee05f4098802f011a02d455e8e690f0e197c058403d82ae485a017c17d0262077c02c854b036a065c0cd8277005e3f340299406805f077c0be81310a9601640da8197005e32641b8402f82fa04c40ef8059293a39a474c82770f0e53dc8328f7b005e03bc3c0854b036a14c42ad803d096a51247b9862681df1c4c3b793ab20d20c0ca38901b206616b411883ac80b3077c13b8e690a0e00dc085809b02ae01642ad8e9709d61dc482f40b58206014c2a5809b157a122405a81b5015a25ba05ac0b5032e03ba0bec1df02823fd2058c1df04ee3a6473487870a0e152c97d8c99007a05042ad8fa9036a042c90980b102fa0f7455e80d101664034a4f932b0eda45c4805803504d905f608595852776026c068817d060601642138ed6a01b05f41818ed79d6e1da2136c0d1014600740a081670ab6527c995874d05f251c482d838b03da049cab387bf0cc6013c25b90bb061a4472058c1df0282152c7d481b504ee3a64734878729ee326497d85070ab6431c76b900d22fe02c40199139054209b42879116a18f3ea42a581df028206d42838e6904ee3a643c392fb193217a48635213885a0f8c1d350c783ee156c74b8ff520ce02c40199045054209b431380a120660214a8d822502fa178a7d4c1df1932065c1b8905e9ee74ee480d44b58282077c28381ef0606081c0c2858f270d030e15585b3018500f60a0808d007a00ec01b8625036a419490984b52035166e15190c6896b503c83382ab05423ea47ce84b50b363dcaa07c6392771208e2c48822a773411414f8f7a8613166c18453878a96077c0ab936d10193d560aa8370885f10bc32f43699eaa07c42878945290a458c9da8153044e542c17c859706d212aa9b6c1532535114e31e845308194bee0ef8fcc99ef1b5c17546278c4e484c8324ac5958a33da678c4ff02e92b162be81e1159915f62be8ac519f614148478acc958b33f4033955b16ee0d2c2be8abd19e22b1467c88778be21bb42a288770e3d33d638c878a958b15f42a4955b16ee2b148fc806719fe33ec67e884586960e3637e838d115515f6422857d0f0e4bea2bec8450afa33ec679c54b23f115f66798845281e33c49b68cff19fa1bb4393886d260e4e1c29293b90afa13543bc86650d0a4e9467a5387908a4ee42bd4845a70e33ec4228accaab7556c67d8acd28b24b04ac5558d8f1239a2ac5d55b19f64e1e67e8cf9270e) (ReplayFast.packedGroup 6 0xe7a1f7c109006e07fc8d28229048e40c482881fb00ae137c0ac809b07de0612117c5cd0ba654dc818402b83ee21cc66b82450c8a08bc6c2802b05420aac7bc82a7208a16cc4f587db0fbe1f843e183fb0f66079c82786e7073e39341de90510daa170425b90570b760c048238127042a40c412f8e708dcf091401581af0dce05bc09b8007073201da439c64503ee08bc6c28307060a21cc25b86e688530444175422f85420aac7bc82a70c8a08bc21481af0dce05bc8248ce3060e415a671c2a7054219141558f79045e10a40d786e702de412467182fb208d338e32282a705420aac7bc822f035e1b9c2da87e311061f7c46087db0f9a10a40b79049208a049c8d683131c3a51ac32590591c66414413986d30e66338a719c0410afe0ef41e583a7085a413a70ec645054e0a841558f79045e06bc37385b50fc6220c822842902de41240b3871906ca09cc12d8635206255cc82c904f022233da117c1af045d10a615082ab1ef2170415082ab1ef216cc3228041005610a40ff422f84920914117905100be4122214c7df0fc21f0c3d98dbf077a09841d38635085a10a26dfc077000e04da6c2c8472045335e80f82a12091293641b8883073e19342fe4873a0ae0a8485a4847a1360a8482646e7a88a3fca31ad051054242aa2e2c5bd248917060d78ff2886300ec77244298796413a0fec1fd1ef20a647ba41fd854a0a6c80c40b3816641147bd829f20360c347bd829f20360c2c7fa906b0dce41ac7bd829f20360c2c7fa804510e502ce42380b303fa10a42e281b3034e170421845c59d2e0a6474745c1835e17142e185c120460a6483045c59fea0a647f745c18b82561c0d785c30b820a64ab24429816607f44238e93035e06cc0d38ff30c6e19842e085c319ae415a059c1af061a211c2e2803f01a2198431a80e501663a947538428816702cc25b8eb11d5e10a2059c0b303363a1c74481b30a71211e35f86af108e29348298299205206bc01f9001061a42d407284b721352936153829d203200fc0d7830d1499335e25b904c949b3fcc82b84b701ca4132423c6bf0d5e411483382a1203606bc01f884690e712dc83048479fea0c3483586e7896e039483046bf8d7e0aa415190448d7f414c14d90668d5f3dec7c3829d1ef10a0635782811c751abe34a884702c255dc6c280e705ae38cc347846f0cde42940839068850321a42ae870f1c8a47d428292811d6a4ce470e84631c660ec4423870b02c255dc6c286bf01a6041c08182d70cde3b7435780690bd217d4373828119ad211e6df884717ae0cf40e9870f1c8a293471d92c11c82391c2a28d3b10e6520a526c84717ae3ab4723484783a6065c3878e45149e29342869233108e3d949468e3a908f1c3c722854b149e29343738847028206d2644c1e300a11c3e72386ed0e1e38ec8e887cb90c6222a387c70f17ae077c0548c690a0e05043738f648e1f1c641a585010dda15148b68c6926de322447088dd1c761f2c43a888522ce12e4387871f1c3a0f243f54c89a3a2222c9208e450f42391a373ce4706724a3471d86e718d24b7c6448bd706a636fa373c3390e8e15141c0882924821d5c3ac86ed0a96075472291f90dcd45c627986ed07024824a94516d81522cac0a781e11c75459e281954d0f163ad288ec33d24c909de0ef8276898b23a43e88749098a48f2608c5090e160d6460850c7898205e285fd323013200dc0da486d90da4b6a807c1c90a6e4d7a806c1dd00a1400ea99934882330ec41ff811923d53cce33b8f328a2f145c80147fd8ffa2192805d49903693ec619f83809bab0f9400d802101e1374e0cb855d1b9712c4a84486d90da4c1c9d24dc38e0e10aa57fcaff104d36e62868361030d0676286819c9a0313f43768d009b5f0be41884da78762034c42e844a9a170e649074cad86fa201c9414c3b83a650aa5d3c1d11ced06ee0dd8dd495ff4964a2b49f982920d2c99949f783ba25120ddcaff037607740e981e1174e30ec64b8dca83773ec46e985451b4e1d1c0dd8c3b1cee2e9c27a8aff13ee372c9ae888b24821d6444a8831032e0e0c6859211054e0aa46dc80cf00d60c2c7ba49f7832e15144fb89f91b5d06ee7d88dd315fe15143a38555032206ec5d3928323b21f446e588790a9614142bb908f092250220ddcda7199625140a38d0b195a0b640dd4daf8a96141490193390aee423c6d78dc308c6043c6dc81b507fe04c490891c89f631d1c38c8fb1174e3ea47b18dca9f63369c1a586ed26de238c41883811b4d3ea67348f5f803e1e2a7aac5090e7d3cc629f84671e61211e28680c7019a211c03e92d50272054c93b4847908e062279bc0cf0a9a065c91981b49daf19dc3b243f98a120fe274cc4550d1d3a2e0fa81f1065939362d593e29bbf19243554ca3994642fc11e8f5e994707dc1248f5e98bf07441f249bd829e035a4b7c74525c24c2242ac471284d1ffe0a9813b116103ae0ab80ea8f030d7c4d547718c0250421cec5f1271d007e734839d0ee2007a34fc19703910e761ce801f0596077c13b84631cd21e1c2838107022a51648fa84910c4e1e040a381590ffe014442a896f067e1bfc34f496f986a30fc61d86ed25291a7e028896f18ae1a7c63e496f80a213cc2a1896f18b61924376941e92df150c27980510be20e64a5a92970c9a307a42acc5318be)))) (q (q (ReplayFast.packedGroup 6 0xc2c0fc830d04d216ca12ac00101060a8c14e825504e23c3c77d8e951e3109c620c830d215e0c2c132c4b71ffd09560158f09005600048138083053a406c1518f7504ea042417680010056409c041829d20360846369902e80170c0c80d8f751e1209c4270400181060a8c14e802b00020f241e282110016001e181901b1eea3c2400380ae84230c2c024c1af1ee9002e00083c9077a020c151829d0056002c7f78f051ff23dc47fa8267007653f4084809f01364eec17e90052756015c0ab850d1fee1c6c7f8833304760c5465740358ca608a410985d3062a0a1c108400b8056020c0058001078a0f241518f75204a0a7480d800719ee40ba005c03500020f241de838b01060a8c14e81eb061a0bf425b906b1e3a41ec7c482670076042404d9499024e027c0248fd502ce029c9699566800f04240888f168003020c14e802b0002406c186830b0b65000600080830016001a117c10900ae137c112809b02b24b3a005c2a300160c2c02dc30d1ee212dc7c4400b8bd216c41cb838b03d6172418582fd06060b9c08480fb0222060402d83f5045e029c78990831ff241bc016804b03ce049c005422f845e401478e816f04a22daa117c4b71e0a3fdc36e822e80b73f5425b8fc4800f00042f4839701060a8c0158f7500b6405c0598fc704aa001c1609021205651d417383210212044466b8f09204a0fd41288cc4800f17a413282230bc2001a132c397001a005402b80d1022240941fa84171ae5001e00380b31f8e40ac1328417204a0444195c2ed0dae40ba132c5b1073e173c34b862f106a0fec44088a50cf247542fc902f0ebe110c38c878b0dae409212ac083005600041518f75019e0b9a059c0fb05cd016e01585d300b602cc784823d075902ce015808305463dd400084e080b700ac04182a31eea001e01a86a28003020c151802b000200b401a86e7000e0a8c13383ee800f0a8c14e85c08003020c14e802b0002160c2e9805b203640cc12a8257061a41740038f0e80b700042e985830056084c059802b01060a74151800100b6174c109804b0b9e08a42d88f75202e40ac12d8cd704ca079c81286c30851099641f87b500ee05bc351405b8b9e174c11485b10b82084c1328f751f8e405c81580fb00b650bc2208455204a1a8420b81e707f620e4452886b0afe11e438c855f205e1b043c942658ba6160c059c26504a640dc186822f2081001e117906a8003020c151829d005617040598007045216c404182a30002094c12e8f771f9217fc01f80ad01f6228406888370b75000601580b3000e084c11485b101060a8c7ba8fc7202e03ec12d8cd700020e7c1fd88a50bfa1a5417540019eea16c432681af0bfa3fbc452816f0f660002059c22901660e2c04182a3053a07ac01580a7243a0cac44f88a50f661604109804b00ee198c099863504a61b9e7ba86a3835e3fba31acf77035e3fc22c0c22901060a74015901b2066095ca2e8f0e865708a42d885ff0bfa19341cf883f0f6a0cac80d903304aa0c3482e871b20d50cae114945d042509761328253206e1c6c18690408427084c78582531e11084e12e8267202d02ce2d887e7149a1fa2003c22901660cac2d8808305460a7401583ef0b82099c13885811eea335c207839f035e20d441d83fb1fde194c3e188a5042608442ff8007068a04da2e0d01b1ef60c340d785b3a0d612dc7fa40b3845216c404182a3053a00ac15e82bf075a0fbc2d985fd114220dc1cf840f082e16040598f7b0216418a2d9c6950d4216cc1338f75204a40bc0848cf68b673f34834905f20c655d474c458184ce3dd47e3803702124dea1f7cf091df60c340d78f1d096e3c121d6c04d283601342d885fd0c9a516c726432b8ba60f2401685b12ae207a432690f0845f1c6c2d8802d04a208bc1cf864f0c9a1bc445f857e845f20ec1fd88c1114a1bc4325857e8107020c117904c81070cac1de802b2032172c90f8229075a41240418f0d083210c412b9051208a40c42d386a30ba617f444f830d05fa194c3e69057208e1b749114083875a4124015901901060c3482b43ad80560c0c80c40838056406490f822906560ef4041903104a6096482290510d461c6c2bf830b114222947f987c10f6600a40b78dbe810700ac80c921f04520cac1de804d075a3fcc014816f00ee1eb404183e9824e08521d6c02b06164062195c02b203208bc916904c845f00ac80c830b061a3fcc25b905681070bf4823402b854e0a8415590451ef200ac7868109010602be13882e681070a841558f79010600cc2e0408385420aac7bc85c103ee335c150802b1e1a0aac7bc82a7208a16cc322813107de1f6c3ef87e10fc6194c3e183fb11060eb431a824701060ef4057822f0bf902be1de82a100563c342d986450c9a1a841cf904f07c6211a041c109006e138412e903101060264024805300aa47a41f2831306e2412a041c25d206200dc0b3808307d202bc0568fcb009e47a41898315208e412c19581c706e10fa6ab38137208e049400381f5004a47a42d0831305f10eb62d982a1054e41141558f7900563c340fb8cd707de1f841fd8109006e191413a858107d2026ca4c93bb00ae3f2c28690310ede08b41d686bd20a90fa6150802b1e1a16cc0fb8645077a0fa41f68d85209e105c1cf4581806e027c2c083bd07d203446c285bb881e) (ReplayFast.packedGroup 6 0x4dc691908f0a0a34ac0288c1309da504c34a86ed0f160ac49b78d032a56237209bc11900ce157c6968649026e057c60993391a4a11a4562866f05ae1ab445a81b3a4821e620afc137023234b432485470d2a103c32f80511a5642dc3c28d2f02be1244692953102fb235ca67415f823201446958505250104de08c8ad2825b13cc37694ba82330464281854b0aee118c8fa8695157a197c56a80670abe04b416b8ac4825b554434a9546824b0584682411da5c21d8a08cd37723ea2b6a072c0d715b903769078065023102ce0ed92c0815f0dbca73408383e207bc13d4069a47201a203cc4f1073211941d8807880ef098ca374073a07a091c80b40718e12181439f405f829646e202dc01b004605948a9404ba246090c88940498dea1bcc94992792735010e02e81ce8083010c1d3403f83c64b0201ac15503a20f940cb900b030500ae1108ec1043e165c006815e803b1c8c96c8726802f01948ed400b83c6187a003cd5906de307a002c00508d64cda002cd2708ce348a001d4f30ea21b8418840018056020c15180051eea0004811800719ae0a7480d800b204a000c08480fb1e123f1c02581af019e3fbc0b78029002e01c40398251077a409c2de83a8802f06bc7f7802902de1ebc3da87c11106559c80e8301205a171481386a10e360f2c128857e800700ac04182a3000a3dd40009023000e335c14e901b00063a4474781b3034e012400b90270e3201042e2902f23ae2af413040178e321c6c81685c70dbe1bda001c0050056020c14e901b05463dd40038cd70002408c00590251d223a3c001901d002e409c2d386a10366069c0d780491fde0c4436f80352056173c00e83cb02de00a402f85f8806b3a44747863d0ea21dac817401d8b9e0b9c1148034802f00ac0418007000a335c0009023053a406c1518f75000640740d78311002e514478440179fde049c1518f7500820a7480d806502de00a40c095670f7e08544aa894f0c961cb4394894924ba0982001c00b204a01041c88e911d1e07d417f8fef0006409c2de81b3034e51440248f0903021b840b785d920561a6481786d305da2fac30d82608007002c81286a1060240b42d782ff1fde07d402083911d223a3c31781eb0366069c02485330dc2005c01f8003113e059c0b786531e12137c80b85d3243a3f1c056805301a2009404c812d157a0f9c1ec902f0ed21e3c3a8867f285d005e11482e680071a842d78fef007e228445188870f82205c1a7831305f2005c00e812501a204dc207800300521944374887d0b9a174c1098225202d00fe2bf85fb079617342e98f09042608bc80b400b80823a447478111085a4bc40689027036606bc00e80ad238e3fbc1d38fc7077a0f8c784816f0052094402580770f5e1ec43e088172ace4074a7486e1205a18a417c4005800e000404182a3053a00148308f8321020c3484e8e9521321c6c0059097022206bc7fd82fd20e2049c01f909f0dae0bb41148267102a01160b78f14807f0c5481c825305cd002e1518f83035e0a7483082a31f063a5484c86a1007e0c3484e90810e3616bc7fd800b040e0bf42c490710dba049c0228f15045e40e42e9823b0165011612880ae80170a8c7c1829d20c23a5484c822904ce094c78a800b20710016003808305460a740158045243e0c2c186822905fa00147bd905d20d63fd482d805b20c60374832826f04b23c3c819816f00520fa402687ad00ee0ef427240dd824e1b742d782290d421c6c0578f0f04ae40cc2e980b3862a17ec1799225114102be38d80ae80b7011421680e4800b172c17e921f04520c3418582a3086209a4129805b000a02cc77d8f7f1f0a3e247b88f7d01ba3dda002d0a1210641cc85380051ffa40ec06ec3150e3605bc0938814816710b4922405ba43e094c13485cb08620bf4114830b00b63ffc83a8f19210a40f40b7802907d201343d6807080b7487c12985cb08620bf4114830d06161a8402d821304ba3fc481a9037015f0f2c2bf816f0052017e09388a10f8204da02dc6a10b4e08a42e9800b1e263c74788871b006b00d49cc400baae6227c329828703d1001e000808305460a7401583030016169c747901b1eea408c02080dd00b6409421680d10366069c0568fc7000e0cac114825b202e174c15e81e90fd2220c1d383bd0bfa17fc34a86970e3240bc815817d0f15016e06e805b015e3c2202dc6a101ba169c1e5805b1f8e04740599017042240ac02f82ea8423173c2fe889f0ca60afc0f440b384b602ca08ec2290165016e03280d3014e012c02d40dd8b4e042407d81111e123f1c81280a700961a8402dc05b20560b0422191d50422037202dcf091f8e0f2c02d901704b60ba402fc6c1205d016e2e9823d0bfa3ba490e400b8c5e002c181901b1eea409c139805b204a0c1402f804d023a03ec7e380a7057a095417442398d3208e212ac6950d7a40ac11cc5d50886037433d8211904a1ef208ec21105d90126020811d26550006041829d0056000402483032036409c139821105d1016e36a95888093095400080830056016c66b902700923fbc0b7829d203600b41c582710602407409392d1042b09947e385d1202e08e410a4271872e5592024c02b00b6020c151804884cb07ac053804b0cc5016e00080830546016c7c281af061a0994857405b81060a8c14e830b00b6)) (q (ReplayFast.packedGroup 6 0x297c191844114ae1e142ab85050e0e0fa40a38eb512f2016c91e87d114b649041aa931108d31b949b744418852297c1918269127e28441a5844112f2075452d869f13e2115637f8426888309a449f92ef142110a62148a5a88631c2c1f44429864609a449f8a110862110446b88dd11c6486c92c888510624b1421489f114ae1c2c28283e9078a051c4bc8ecd037e0e1415d89d4888315143f794cf0dda295c19185050882294c3c488931231110632589b4886309a449f8a1106460d2c52b8505067a27c438583c512f20d1c4cc804914a61514216d5332006064446b818b08271a6ca67432384d224fc50888f7071216742d08a5109f60c8c52f8a5b0a822c5c3a288891116223444a9259248222149a18831258a27c420989790852295c38583c50ea214247a28a2b19361d8c1c08383299e1bbc37484c70e060d1c315869b10fa55b4450854d0bf628fc76492f888530d2c37e88aa88270c8c52f8a5b04d224fc52884fb255d0c8e5288269127e2844010801b064625e452d8ead13e205841b783fb856203c49b0432384d224fc0c891d914b509a619189f104d225e420992b514bd0c8e1fd8c9914a109a61fd8a510a0e155c0ec815522a610a44f8874107ca375419182688853104c1fd8a5103b2141c0aa8557062639dc38b442791561bb443188c688270fec00f8a5087f7296c1fd8a5714221bb443f897903a2104ca688a5e8827284443f89790d3e27c43a386ff067e23221fdc4b1072614341fd8a5f27be02c40aa89f11f6e25e21fdca5b255a27c41f7c0271d190fa62ab850522a50f9e0788c5e87b31c2c1e2c55d02c2454a1e1c52f0a5613aa1dcc4f7269d0eb61d682a5053e44ca1d6cfa705323e821d4cf8f1f3e0a847dc439f9c0219bc6b842398c5608e21c5c5050f0a1cda1a7c3b107323d6a195c65f0c66196c2c485c325221a3218dc54b0af50c560569501285d0be69d6804103690bce1d8839907fe483c98f844a84eb2c5c26082d484e3154406ec4650762150c1cc87a319221334428884310c20372137c66b217109a628392bd04ed099e11f911e84cb09e49ee828284c70b5c08e425d91da21849d2422f867a0cfc5c34225845a45aa0cec539084e4caa024c70b06b20892003c0670092352c1178d55033a2e241a5800725ce3562003c75f04c601246a5825d1a1e307c003874084c701246a5822f1aaa2b7c12bc1e100a101260ce8b8904ba343c033826301420d1c0248d5504ae09c49e094a684af01241328d548093019c0ce8b8904c602841a38049107a095c6568c1e84af098c033819d1712097468780a1068e09bc12b4263833a2e2427d806704ce01246a88269183e098c2b4888924b209746878cfd24e609c66ac826f85622b7a134c19d25422e22133cd5504ce09961328c1e84cf019c0ce8b891aaa0d2c2af825d1a1e2b7c0e982b10f1a4daa132c14f00a22b7a12ec26504ce097460f822f15be01446aa426795be0784132cd4b04ba3edc60f426388ea11bc23b8adf1a72350c35d8d2c84c3052c37f8d1907860eca12ec06704c2352c946825c84c309846ac8adf03a606745c4814b045e4ce408c952d1aaa350c6a88551076217c4420426184ba0ce43a4929900cd097656f81d304ba09840ce8b891aaa0d1484587930f1a019c37f814b20fe1dcc67e908904c60e1482e88271056475c17292b725564214050831b047a0eca131c2bb056a3f449f8904884c309746aa86ff00ce2b7c0e9819d17120d1474f850102964ce408c8d4307623244927425d845e352c8e88895106206745c48067067a01246a8927b19f9096e3c385a8833b067456f4243a90a00d210ac3b108ca0b5c337951102da4a1a0cec9c51386077410a8d4b0486307c0aa94d50c4e095479b89f7033a34b40698d431a7202849908d54842b077410a8277094e3ea2121cfb71a1e05040ee900d1e4e3552024c22f1a96474444a8831111a4aac12d87830e0e090c1178d4b09f60e1416580491a1e052c0bc93c10142019430b835f13560a0c92e86f52496104c6964049938a270c9e080a106b2012212dcd590486095c687814b0e0a08bc6a58cfd23a2222444a92b724b220c418d876505720e1212bccfd1ab208bc6a584fb04ae307c45d87bb233a0e14477876323a20aec28d888884af05846ac822f1a9647443a482568487270c4e28339067a343c1a380a1009235641218c1f0e9233f40b0822f1a96474412bc88924b21d8c2948adf04ab039cabb42439386271419c833d1a1e0d1c05080491ab208bc6a587bb233a23bc0ae87630cca4744444851b01a633f42948adf092649f49e483b905ca48c40448145019a345a024c6170f06236c4d584d30de61bd4024927926c508be10a81e115bd0896282878929c5085656f81190a0a4b048478d511a72152c940953b092235646a182138cd6081443088ed026f1d243b14119826e046400f91f515c2046409b91f528862af410991f52886007c734878b1cee2a9a109cad515b654cc46b879915bd03960728aa6842311a43248745299e19ac99688d681cb039456a41f582aa317a0f5d4431f5104de08c8277026e34a42538ad283d30bac8364119823207a469481eb2a5a2b4a0f5c1191a5e019c08c8b7d03d6176c69541eb823207a46798d2883d3046409bc13715a5057e3a2811c826f0464696811900ce) (q (ReplayFast.packedGroup 6 0xf642848a05076211ac0e983e501a63ccc4e7416580f2016c49c803f02ca2862218c53f27c905960c884fb23b24d4490d87d9111223c4134842902ca15a2216c5251cd50eb61d690d921960a6c7c843e782aa008400d83e680f301e402d891080f300fc02d807904d10f5e105910080f3289403c9381141501e650c81dd09de1d1c1eb81911cee25ca01fc05b04d216742cb858f0aae01e4746891128b200fc5058a1d0cb22894324801f09be289c34483750cd646a203cc05b00f2137c4b9415f83b6423a03cc05b04d2057c03c42e18cd60d3a0afca250aa206441ff893902be1f44941415f8e8e063a03cc05b14161414234891080b701e40af895700b6057c17085571d1a27fa02dc15f05c21334216807900b6007c95a8a8880b70c4c282855700b61c1c95a895c82bf0b842828557099a10b40c8807904d214640af893500b61c1c958895c82bf14140af893d08d223e20afc3ff0a8e057c4a584530f31057e47c81910862051c009801b0f12057c02484a7127624ac04e84652ad64a9c1258f668a330b8413485190aae3a34734801f0f1206ec50085450422242ca2c89ee8a330b842ab8e8d099a10b40c882690b3a165c28d8e69003e1e241ba86890a524ac428c45298962155c2a5801f2a1239a43c4859d0b1e14a4325865b2352069c33594dd149d14a648194591365146e3a381910aa20ffc0c787d1239914663c2878914fd13961ff81910aa211e62a1847887df4d5448d42e185c201e44a384cd085a0fbc4fa815103224a9c19d899d13ee246a270c7490e8e2a22266c2e100f213344a384df8a0a1574258854b032e3ad43c29508899b157474683f70efd13063a8854b2ad910b613482e112fa01e4494958d12fe155c746859d0b2e09dc00f846313161a241ba866b21250b8613482e1085a13044c3826905c210b426084cd15124f7c0a386a4899b09a4170842d0982195c237816582ca29ea260c7470a821334260819124de1a940a883ef1401130626680130046008400d84c11316222492c920507de25b2266d3df028e0e4c258850d01621c1c2a087470aa2004c011802100361a944b684c11112222c44a8819260e490441887591e8a0e0c1c086e506720cec86b89610f063a6c4bf89750d3613bc1d884491922146418b836a89831504a1c856712ea118c76288fa885b0b8403c8269125210b42a084c10322222490d81bd01b624ca216c07912ad0b8603c8269085a0fdc4ab854107ee1c1c1c8859d00421304444888b260e4904266894b0f060b844998293127623e49aa893d274a38c41cc82c122ad1336a9a892e898350e4a13893b08c611bc750894a885b01e4134859d0b4210b43a38751174e2574ab6854d127a3cc4499442d8aba01e42ce85a11512255c3a88e8d13fe481447787ed085a14ecab6442d84d250e451c856708c611bc0b28ec516810fde0aa93de879f05846ea432381e20f92170c3910726142430a8ea124ba0fdc1af8eb882cb09a423584631d4228e20afc4a11d4101e603c82690646057c17087470e6a059421683cf0292064493391d913b10f3e3a3897d09f60f3c58b442d89620c8c03c855704d2152ca84818d0a0a057c17087470aa210b41ff8547042211e44bf8789112623ea23cc879098910b6191807902be10b417041658026008c010801b02ca25b437c91fe885b151423c897725be10b41a38a430092265a23cc5450a0a11a423c847b8a0a1e24961447991f610b448e446983c2423a170c74713164a0c0c892df23b21f4419e834714e6490450089a50092151453f87590f32191452784351249057e2d080790b3a0c8c3a882692ada14ec2a5854d02be29cc5278ead14020f642848a3d1cea49944d6816f08f5057e13480790b42167419187512ada152c2a6874705c2290439a89f507b2142451783b1073211944ec874704d20e442ce80210b2e19dc79986930526057c15991548773034c7994389894a3a82170c5a10b3a1d44ab684f50a9a14ec3a38389162e3ab464d8f3f1112222c44a84cb0e061c0492c924110621d8ca2b84290eb20e041c186710b5e0d1c1dc88f513de115ca91880105c10ee644a88310702223495593430e320e241ec850911e627444e983b902de26b2191c26900f216742d0832308d21d244c387512ada152c2a68a6f14963cc44f143cf91124964a2b896a87730ec423583b902f20f3c2d5834716f511a603c8a8888531d24335876286474a0c90d888906464744537432384d201e454492830fb223c43a487630cd6141453d8789085101e623c874700f20524941819125be55ac3e891d906724b34920836d064615143ac829d13710c8e23493c280f31c1c191847902ca09a4260897d0f0a1414383835527861cfc2a286e50bd24dbc4718831099a25fc92e92c312ea01e44bb44cd9d3a25aa260c4fb162e2254418896b29b225a20b2c1670026008c010801b02ca0fa4260896d1d5a25f2260c19125be476419e89f488f30c8c4c38149247a486c44491d114de14143c284299126248a191c42906460fec4ff432388520c8c27a847907f627d44e5913d29b111e621483fb134d110648e8799122d0fee1b78021003605841fd4429867a0c8c2148ead0e8e15142ce8021070220a4920875913720a4c00081d3123510a619e832324ca29ba191c5050f0a3ad2134c2690852) (ReplayFast.packedGroup 6 0x2492065c55f01ae28f4514930f11de39bc941893b28b2244a03dc00b007e01ec00f893b146a140451c92ef0dda4dbc4ba88dd03aa1a7c442952913d901ee01f80232a0a002c13483b101ba078407880cb08da068421a829300a217c44c3807b12ed0a4e2a88a831306291c3a38547291a1e620d0c54b07220e542ce858f0cb2197477940f183c2152c2ce80210b2e163c00d82b12ada0684149822701e21db42bd9413020e03f40818659293a0c2c1828279046a02844c8899f1cfa265a078c54b2ada07845b184d72502041c07e8103293a0c2c1828279075a478a06ec54b0042006c06e956d01e206860ea83e52ad2135c3b68eb481bb007c01f82be8047002c01f826901ba0e2401181a1003e0afe47c891f25de23ea0d0c7870042006c0ea82be8047152c01f859d0b421d44ab681a1123e0fbc2a585a10b3a1d44ab6855f0026008c010801b07b2292c06b948a87b3152c2d0859d0ea255b41f883d912ed0fc62af80d70152077c49e41a18a9616842ce87512ada12c42ab950907220e5424d843704ee06841f88951015224a21f8c91f07df4bbc4c38bcb13150e26a9685570aa212c41c483ff0a960784a8484e1031a065c1f78a8508f2260a1f7c051130e0f66913898a8713155c258854b26aa0784a848a4700a2065c4bb4323a40e533a15fceb509ae0c8a06ec0dd145e00fc51a94631471037606e82bf04d213dca708889260e38c4069921b0a7e0ffc235800b007e0e241ec83ef13f60fc4947898287e3189c4a88ead15050fbe1f7898302c255da1f7c191097e277a1ecc4f729c222249838e3101a6223495588851116490429f855107b255dc313816125d213dc4ab826113fd0f661f7805107b10fbe4de83d9a42a261a1c4c0dd057e09a401f84f729c2222c920853f12461d1c3ab891f0dda248a15fc269007e037415f826908d613dc00589030ad2225441894d912110afe23582bf26aa292a15fc7470a8249d444592410eae4d543768a4681bb03741f78a4081bb00fc134800b1236165c2c782bf0c46267453585f708ca13f41d880dd10be4d0c97c40dd94d617dc23283ff0762112c06980d712fa074cabb90b121421b5c06e42bf85ca11941ff8a6b0762035c4be81d301ba55dc069844b13b2219441894d91371037653584fd0aa2051c0b089f50dfe037215ec46507fe0ec49d2851b0895025e04b83f28017244415e803f057e28641c4800b12e6095c510400b932a288413481db00161e1c50e8f2b086217cc50289e909fa0ec4236813f119a212498b83cd00de24e4a2c8e7a8017076c4ca8a210722004c2cb858f0036002cabe941312722814311809d1cf617dc0378f5c871300fc51082bf1432289c1c4859d0b4213021c4c6fd12e632248ff8938857f00fc51082690712133415f83f107b1133623784670a310fc629f8a0b032e13321ecca21144e1bf43a484f927c90e2601f8a2109f20af44ca82690712287423783f109be158c446888525ea0f62218c59d0b2e1a34807438987120fc64b9953914410e2634a83f1140a3b8449c8a2124da0ac450589e908ce0e221f8c995144211ac5129275111a221409f83d9856227a215ec03f144209a448882bd12720fc450c843107b1146e16182bb0582441a218c39128062814235843112e6075c4a2443189f215a4444921b139e036c69043d984d200fc48882bd12720fc450c8a1d08de289450e8a2109f20f621f8ca210aae141c9db8c8912e6055400f87168017516450581e30016505423184a7140a28944298a1c857b244401f826907220af450e9403140a0fc450c84310a3349b45054431894e28841c885a10b1e103c2328a251cf61bdc37691b287e328749368a0b0722500c5028a2520ee019a15ec59d00420a4c488803f144214041f8843113d21bfc1a285190296273c51089e90dfe1a54134859d0b2e006c113868d0579146634a803f144209a47958a1908de227426fc54114490af633786950aa25414502915d225e0ec423682bd109a4d2a218c3f10d2a00fc134859d0042165c21883bd2a0a273c149868d0cde45741438066893306448b244318d2a00fc5108501122228147958a19093210c415f449984d200fc34a8f2b143211bc2ce8a210b2e289c34487910e9219ac99291bf11de12643f6943f141510c6158891087e31a54488803f144209a41c8859d0b2e17a42f88a051e56024c50c83f508de1264505853d284e0ffc4449319260e289c1c489e9139e1a343ca8e1f12e6034c1b795828713509c44688852572289215fd53912e5063e3ab924126a501e61c883930a0612841f8405b86de1f940b0958080b30ec423593b2807f016401f805b04d228644888a270712281423580791dde191451287470a8250cc93a4079807e016c50c8a0b0a7e09a41ff8389140a11ac03c89390aa228943a382bf12e606448ef818f11150afe02d8a25007e2864505853f04d20e24502846b0b3a00842cb801b0562074c4e78293044e546450583b1072239ec427904d057e40e21c4c07900b624e401f8a1909f609a41c48a1d08de28941ecc5412926158a0b2c391072a1534776405980f200fc02d82690e92286449c891109f605944b983d913d21c144b98a190ebe09a4009801b00b21334505853f284a28741c48ec9086113362ae84b10a9a5422229c3730f9d0f6650c874902c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe541c984590cca1a541c8932911de1fb4a16803f252211c44e941c181fe0704005848f0a9647b20e0c00b01fe096c4f289df0dfa0e4c1ca848f08b219942c789e30e8a4ca447488eb0c02490444286ed0a8a1d4c32283e709e61c744e985e903664e444e841b38dda1c9a07fc59d0b1e06cc07f89d30cb60f9a07fc1b308f203fc4ef81d5089503fe23c831d03661c1c1f480ff081e274207fc00b07220e5401091e1076a070407f94fa881f0c740d9878513b6278c324858f0b3a103c32c839111cd11e60d989db0016278c23c89df0a9651a440189d088f30c747e781b2863b06cc1f989088367278c48489db13b2002c1ca839308f225ac073831d08b62744231848724ea06cc4e944799212002c1c884792522274a23cc9db13b2278c484847913a211dc93a81b38366222a23cc54100160e5424692ff1d8a034c499942d1112486c690444b937a25aa061c911123a0b5c48440318062030a220c361259110d6389933083cf16c40f340a7853a029a1c5c707071503ae0e880ea886303e4a7f43fb9dce002a1f9c68b00150fc675d800a87df3af400543e79e6a002a1ecce8b247d078e0f18cee879f103c99d43898a8647221c2c093286d0d8e7e693f120890afe0c885410f8d0ace14382cd20890936155829f2275029e15980a728f5091e07d8101008d08de15382a91ee908964d791868097012c1128237046608ec86e404b849a012c11f8247222d093685e90bb049a4302112c22b04620892137c58b27d9067e9f8819e84db1cb46d7426989ba14e20e5cfab1f260a9c7de419f8396067c147424184820a9c1558f991f5e0b0c7b74241848244648c082c31fc509061528f9b05723efa0d0cc770dda31d20b2c0db037901ee2ce858f00f5057e376871e81e31bb49ab88aa80f7196c21a40798a0a057a01fc93313b609044e840359eca0d8c01a402387220e5424e8549086d005e10582cd220d002e13680f100f201ec011800b007e09a42ce85970342005c0b2897d12360ac40e9868914e61e4413741659e5623ec0ea83ce802f0e441c980d702ca140c7958917157a12540ef83f3002e23e2136c0f100f201ec011800b007e09b406b81651e565454485416592360594520426d81e201e4011803f04da27d4795890a84db03c403c807b0046002c01f81a104da25f479588fa84db3ec4414924104da246c0ea8abd0882248a136cf2b02ca29043cc8a6e834324747958a6681e301e403d800b04d213e407881a1057e09b41f38569111223ec90d928f121509b615f84f904da15a20d0c07b09f2002c03c8023007e09a40b281a104da439ca70846f148509b644592410a7a4ba44ab824f869649920d0c09103ba09b477040f180f201ec011803f04d206842858ecb049e0774078424f857e52b449241a1834223e403d84f9001609a403c82bf0ad2222490d94ad06964a0c12742bf88de2472127c24f00f229ec03d84f9001609a42378569112a20c493d896b001601ec27c826908de15a444a883124f60fec4f241a1849e01ec27c800b00f2008ca9c8957069605940d081d312fe25dca1e889510620e220d0c2690016008c03d816503420d2ca9c84f90abe01e401f82bf08de15a444a8831070a0ac41c4d27b12d50e1615f82690b3a165c34487911dc642e215fc97f0d3e29fa0b2c0cf02c9093ea31807a81e3142ca488ee080f309a4005802300f603c403c824f28c6248a127c39126aa0904a0181a1049e0ac4a9c892912ee13e4a7088951062222490d834b25060e144b082d312d5093e9aa84f90e1e2694a7088951062537c4f241a189f21bf4a568c9b08ce292a03cc0f100f6008c00581a100f2251c1278391280626749aa8a41057e29cc15880d712f90afe1a594a705a62762127c1a1004601e448d41a1849e008a078c07b0046002c07881a1049f510c120891a834301e44fa898d22e229ba03cd1f500f103c603d800b04d213e407881a10ad2222c92089ff0a824ba20d0c46712164d544f740f1a5163ec204bc6ed031d01e61c880130726006c28180790942025a06ec1d702aa47ba03dc03f00f629ac13491d11112496406e8a850e92515c4ef40dd807e002c03d8a6b04d2008c06e895123a2222490d928313062a0c75683fb13f5037628580dd14ee090448f40dd94d60e54258839308de509c444888b24b249042148a851d9627ec7db8983032e05548e98a830eea1e642a68a4680f700fc01191f5123d008e03d803f004609a40d080f114d628d429e8a8308de037493a40f18b42163c03d803f00461e4c37b950501e2093c77c8a6e81e316842c7807b04d200fc00580230f26068437b9505072211bc0788a390be2509c8db91c3111a12dc80a814112ae0d2c9f740f184d200fc011807b034211bc0784293a5d6158a0d0ca3114ee299c53d846b01e3509c37687ca81bb222c92094011381032e0a5884080f7155c258854b00f6032c0cb9508819701ec2af8023007e032c4bf8a7714fe4c3c06b88ef148639bc941894b28b22472065c07b007e09a40658a35150a260c21488ed11de218473782052506291c4a89459123d032e2ce80230b2e01ec344803f2a0a09a40658975131611b42f8866b191e46f44bb849d11f5032e005859d0046165c03d8689007e541406584fd0be2095c06e834b266a249206ec26911f217c40ef90ad0cd6) (ReplayFast.packedGroup 6 0x1c6e38d8af08ea30c0437047418cee0974a2b4739868e547a39bc70b06aa1cf2301c4710c051cb61a393008e57360c6de820b19a91ca619e834719550c763a3831c8e4736441438d4c8e3f18dc32d42f389e21194179471d8cd621b238dc7490ba51c5e14e94ce8e2315449d7470f859e128a1fcc091094a0fe2350c8070d411c3619d8f208e130b3c57546f795c20b3c57946f19ba233841058d9086b30d644d545178cee3b5c28b94568dcf1c2c91446e189d60cca36fc2ef28c906260ab807d0311178e241879e89d713ac030c5e300c11b763a485d31b1d1b0e9f984bc8d7f197c16e92e48b9f2d7c1a38c0884c719b43a28262839b1b94780406382b20d4c389939506de1a0c0eb81cd0b9e039c00580628d5f19bc9fa46a58e8e038a351c39918b11a8616c939e8d3303bc59f4697859e1a4e16c8ca48d172bbc1678adc84e7120c9b8425f84e6097c341468985f60cda341c71306de3a02306c55b0c223a34465442d8d8e1acc21691ec87e355bc1f8405981b601640b24021872a0082302c3550f061ce4302860d11364a4c259467fa4862c5a13dc01903e200440f791e704f60b9404c467ba5264e6a33cc74f0c1519c616b8ae28adf1f9429b81c88adb50041abcc93119d0ca607387b8842f3a745c94175837604ee19e933f02e9038e16b86490a7d023e3a4811c80c7075ca4884d32aba0d5c047815924d24c5409d815b042e009419480e300c5113641584cb26990f0e35688b3116a4c1c92089a9089901762a885f10762032a021c36f02c21c4c2ad84950086072480781cd0a6214dc02e87e50ada13aa021c36f02c21c4c24a85730ade1f94057853700860f0a32ec64d000d196690392728caf1a1411941b983221d240dc4655833e00022cec59d0e19194eaaf939a8ca341e4474435b89f215043a3837f105220ac4179241110a1fb43ac87250d42158a03bc50d06b61cf40c38077066918f61ad870b21ad18d69df88208c5f1c142fc462980024a92313c0912715183e14385fc8a5340fc29494d88c0f183c30392792ab1188e0fd804a8b0b19542c2462189d2135c1af86170e79187e2a581d50af5174e33682628b730cf4402445b884a12c21dbd55f08490ea606d8f3285eb0bd4729866f1b390bd63369476853f19bc17a41d98a0e07640aa818284cf1a0c1db424b84560b94a188120847f16e48a383a9053e43a2119c0e70926117444c85352aa9013602685d3283908ae1ca845a83f708cc11f81fb049645bc1159124849708b41334233a1da438c12582331e5a07ec86245ff847e43b4871824b1e5908fe2ff8f53047e3d222ffc24515a10e4e1c9839508b2002a207c543081d00160028d3d1a6211c4692445b8726116c00545d98aa2549222dc49308b517462e885d8883f11cc1cc841e8bfb000482942378bfa08dc81482a51f0d17f680d88c51ef516f607394da896312c42de45fb851e4fc405d81c68bf31d24143939d279d0a6614c82a51f4917862f090e28b7b16f42cdc5f90556166a2fccf8d05423e722ecc5d921b117ce3a4819128424a0a2f0d13f053e3eca2efd18505563eca2ecd173054244ca14dcf9721c60a6c86a45d5832232c494745d18ba243cc14c914a8ba30a74a1144db89ba136c19842a787fe0e2211dc2cb22060a9c1528fc084631c1c7aa4073846201cc81b4231846242141169026846308c411d901e8b9f403c76881cc8b2b165473645cd82ae47ca2e4c5330eee11822e3c1d3032e21a49349285036917162bb857b0a0a1e2a2e1c5af0bbd06e622c845b0cca034c0dc87668b8310149a345bf87fa11622dec4b121be44ec14f8fac81e31bf407845bb8706209c4178275a4b21fb413a45b38d7e1aba151c5b30b76432c1518f908b770aac1508fa08b673eec879829f2295072e25881cb049a436a270c5ab16ce16ca117c4e1045e34322dcc3a905460aac86445b3868e0cec5d445b18322256201ac50d006905e698181788b5716ac5b48b6716e116ae2d58ca9068a32fa2d5c33d16ce32ba2d4d25d0a120c1c39b45a780023e1c829829f2051168627984ef09ea2f922cec74d0e9e49e4646458f8c2227ca2c1c47520861e622c0c219066900861c9800b07de008434284608aff11ac301456980de1ea22b3c61113f914fea5c87588a573d5c32f45299032209a28dc6490e221e621d2c7490702494c803882e84df0e9c13783a48a330d7c79144f78b7a1caa1f1c3e3087d13861a5822f16f10296052803089bf09ec02580a0899b202c8d644c18b721b1c31044bf899e5392097c1af004a069c09741e7882e079a258c4b1054a0aa414d90ce896312847ca82991f45128614e82a71f15121e15282a91d850ed61da8df688f317dc5fe444b86920cfc5fd402180360084076440f89e24b2a1f4c54d24910ed63878e44851b0e646f44239a0123d0c0b79148809f013c11c41e783ce0f1c41c886b051908e616180a504710e8e57582d7166d0c762b48541286507f60fe8f7283830d7c6e140ff8a9648ea01fc00b01fe00fc2498908807f16742d085970b1e0704484803f0b7d07062ce85a10b2e163c2df80ff07e227940e089d900160e4c1ca84590cca1d1418e89df1d42274493a83a311110c762a084f924b64ca201fc0ff0382276401f89df1d422744238935513a500fe0e089d901fe0fc44f285410016)) (q (ReplayFast.packedGroup 6 0x157c12283771dfe2b141568d9923463602122c0510bee2d5462e884518b5043621c824500a2310c08684791ed509166b68e131bce37f46f987450e8108f644c817f88ba134c2918576821b311c6288677184500b636b86c10f0e00b417380758aae152c0f092810236133c2698075018e033c0d3845f0b1616342068ef0805b00b41734061906a2a2a016c0610dae1b4c36687870f1200b405081e1023647d406680c7019e05fc1d3828f021a0f1c850410da36a43e41509150805b018436986c10f0e1e240168ea321fe09148cc810d234d00b68fa80610dae1b4c36686c10f1209dc0f092810236134c26b80cd018e033c22f9577074e0a3c0168fe9237608f487d402d818e0a3c06781e10abe00b444e8fe7078e0462016c443005a0b046ba8c2700de1d5a11ed15905420b042be40618dae1b343c3878900c20b9c05081e10236152c063828f2406046c06780cd02fe0f2c1e49025074e453c15091b082ff33446678bcb19990186173824904a21b4c36087870f12018475190eb21ea0436190817f2a960d92030c24904a2043436b86d30f0e1e2411e87b31d7e3f74872806105860b0486690ef06421e92161c2ad0bee01bc13b8b96855b35e46be8d7b04ee21145c740618aae140ca0b84e700c108f61248251047a04341e582ad0f12155c1928fd71fb2141c1b283211fb50ab636b82cb0d2a157c221847d10ce220434e81e10232046c06082ad0fe220a41bf410d8dae1b4c36687870f121984086921f07ea0b0c27840978a8a025a161d21f07ea1a542af84eb064e209420b8fe905820b0c8ac92372255105e90f830d0f7a3fac7f68fe70b5e105a3ded21f05820de4016d15b005a4542275c1e109d50c9e90f823d04a2221c2fb806f07960f245dc912923260d4c103410d8cc2019c36b86d30d9a1b043c3878905ce220c08684eb064e209444e82c10f7a0a5c8ac489d9fbe3fac15082971fc11ef641282c1052e1ef2412cd6d1ae235bc2a284f3012d1ef6221915b005a47d48a893ad274e4f248af8dff0dda37f2275ccbf193e330c028867717fa4ce465c432784920c9c7ee829723ea43341608d6d0bee358a193c25111390c967418fd71fb2143c193832509d5198603386d70d9a1b0417386610f7a01d4086858b27962092330c2e70dae1b4c36686c10f0e1e244418643113e0a5c330489f80ce227c8e082a121fd190e6608cbf1986190c99485451e8d227e124825121fa22761e591f5110f37ac6f3838d1bd1220e17386d70f7b078408d44f195822c445898b15160e1bf43a284f10a8a1ef2330d15d049243422c4c5890b261982436c86d08e2119c6f0487d81f255ea439cbb5068a369200ac01527b121b66f184651bf1149e29393a88133026413f486b8a9a2b0a103c221043e162400682068ef3557c3bc4865802a003c04e48638e160d5492e485f84d60f923f4c7e90505214e8fd8332909f0784a09484d8e9e4a4c646821906e1179e26984d50bce4042424c5051125211e7db81ba908736946b4820b197509c6278827090830774861483f9bde0e646f145c98d0a17243bc483d867a4b7a0ccc199178d036e5558ae501b62c2a41dcbcf07322f0a41ccb1900de2b1a351c6a318c912d625a8df0906f2ec406b8bb8906b256c54f47e7955a2adc2f88ab48eaf2e4406b8b968cf31d5c6c6465d8732316a197c6ed065d1906aa087988ad71d3433c41538a8e533a05bc0b71cae197471c40b78fce351c3248d32807b141c2ab949f275606040c2803d02a602da29cc64b0c9e390205bc557096202f41bd80b70176047c2b585390c82000a3dac7b51905025e37e8745012d076e0ed81610bf5209600090b2887338440288c4e83f3487c0fc8438902f520462240f1989a03c41a1cbfd068630ca078c74501e231322ecc7490bb223a42144807aa66235a402d205261e3432400c6ed17711fa601b938c8fcf192c3278e34886f10e421b85350e3d1f8e3f18bed0c9e2f423f1c64b0c9a2f523f0d36703651f663ec864b0c9a37d23ecce0d0c9e37c23e7cde5073237c23e5c8d724b2036457247c7958201bc583466d8f8e19b43358d668f8f4d646fd47c189fe19ac1d893828f7b1bb42fb818e8f6b321463f8c6910063172392ce0b0c9237ca38acc0d05ae306a2c0c7150b01166e0b0836f0e26166a334c6ff067e1c92333cc7f05ba30822c3c6690cce161a1fdc00b01ce08ac1fd4791a9b232723bad4d915e511fe1678aec882f105c23f474b8dda1462145c74b05160db215cc2b928311c8697a920926251a260ed856e8d071024924459b8d121a0a28cc6ff067e482c39044a1867e109a154c7a1157105960b280db0f221f52108c547042103260648774854b1bd428c41e7854a166a016c02d03cd0a9615484a0849b0a94126469d8d3a1ed233ec6810cfa1a1400585a48b7b1a1446185bc84c31404130441d8a8610723ddc5432af1147e0ee851e8f733bdc77a412d8a8a04b2316d3550c5900ae0f8802a8f6b0b0473947b380ca328a3d8c4651a011ebe0e88f36842b36f46d98dc7042a35823d6cbdf042a2e623d4c0a915151e4643083f884bb19dc12e8ed68eeb127c910476fa61a0fe61ff83f88c0f1c4c0b0836f07aa181a3b4cbf1067a37623b2c74927fa48123abc2871a911d4e005849307250fe62328c8a8123024430a939707f1) (q (ReplayFast.packedGroup 6 0x5749be8a45146629543a089dc88432f1c5ee8b970e822f4a090c045082e4ddc02387890242118c24d848f164e2c7459883ff032e152c3dd885d2a4e4e92090c1bf01a6105c023802d0f1204821b1c5530e0a4d6c962412195ba2bbc345828706c5011620b8075008e00b43c483f526ee1d1425392810246048426784d30182033c9d680d30a8a110c0228c650d46316460e94050c9e235c470930724b2215c1fc87630846108463740458a8a155c2ac87d1243618049208827299e0e0414a8001023234dc1cc804525b5110e2a2874517a62f1c5c38399280a193c46b88e1260e496442b83f90ec6108c5ee84218cca16fa20bc0470f1207540f08ab70d16400a1fac745156e151456e825da00613140c881d9a59a490438b836c80eb011c3c4807503b209da03ac0470f121e1c733802d00ea09740ec93771c562d1499c81231ca2033c6cc8e43077f1d243a0425d830607662538b4483072fc46408e670a9615dc26a84d725be17cc19c86df0ed101d60f08b44808f01d402381d9008e065c03a93770a9600b43c387890aae060c12e8dcb077e0ed41fa84a705410fd62a5857709ae0a8499c88690246114c060815d26fa29743d88a3a877f126c96b82a18dee0fd212ecbcb0307011c3c38183150e2a245a484a710d24a04129937d09ae05742294183808e065c03a93770a9600b43c385570dfa372c0c184a7267221a4940812309ae033c229815d26fa29644f08a3704ba29220c1c007020b4b8c150404780ea4ddc0168787020a09dc2838141258e1dec24d848f0d96060c0c090d306ea002c0ab8303008e174400380a917963082023c557052a09bc0239486820b01d49bb802d0f0e1e2408280a9077e129c09180cf17963174aab83b4881b1f8419343bf80ea1e1c0548abb00ea1e1c08288450f5104160038105064a01445af834b261e23c4418837f07270b3c6174325838a09162ed8b5e838b4bbc5504105990a01445a440758ae609dc03a40fb89e61bb42a286c280eb075407d81e10f0e01d442292ef157501d60f08aa303c22a2c5468075059e2a3a07dc78703c22a8404bc34b15722d240a49542805b1e1c3c486c10dae00b41228097020a09dc50f83931772071458880fb04a7152c2e384d72501071658882e5197e35b403393771bce4fc41bb806f084104163c48245012e00b40828b10821b0efc6484097848a00b436b86d30d9a1e1c3c482770a96025c0ea8197019a071417280fb01be06d4033828f060a0c2c11f834d0219071613b81d501b603340e2825305cd0ab614382c484a7019c2a5857709aa094c20640f397962c4a066cbbd17962eea04bc6d704ee091401687870f1203cc172810523ea4a0421c805109da2ff462880cd012d03ce122802d0d9a1b0407982ad0abe0f72190cc5101ae37da160c83716a50ab62a59247035609ca13fd1ff189d063e2a2818e83b3141c0ec83052615091601686c10dae0e4c36986cd0f0e1e242af82770a960914156954d03aa065c06d8577038a135413f82e501f64ce406f81b5051e0c2c18282c1064213849ca85c6864308fc0508ac51a5614b40378f50858325342e3427f968e0ab40ea82c11689094e19c837327e209fc000825329da06bc2d342c181a60b2c1c188292482209c92c93070e8a2bbc56e8517280a2cc49238b2684ff0ccc17e827e855b09dc06982cb055a0b948fa928109aa135c27682c117e60c9464142c181f6034c165832105821d1420b4421850e3cf220bc383104e20ac90d9259255615643b08c0718b2132c1a3950c858332047158ce700de0b02190cb9717e22dc45c3832106fe0ce4270837728f23c92190c745104e20a492c924128ae50145ee886b17a50ab61658320848b152c36b8277005a1b341658787048a07540cb82ad05ca03ec06f81b5051e04c41858305082e1084221834b06fe1dc4414444396ea2e2c1a4823e8843001c2108bf4882f2f2c003841708430d2c11f441796e60d24a5342ad855a2d2416582c3070510361b993f106a2420c8428f13210e0f2c000811887eb2a8c1e3c34b074f0dfc161d3d710510ab6165894085432f2c550834b294d091636b82cb0f0e091417282c2848b1b5c13b802d0da61e1c15682e7020a47d402882a1190a2d8462e86ed069209140378f6d060e3d3a156c27705961bf4173810523ea4a0427682a10692091490640db8a9607545b184d70aed00b636b86c10f0e1e2401682e5055a036a193c5452a39036e58881bf04ee157c5898b1501b62a4a0dfc54b03aa10842bb40db9556035c0a482e3161223bc9e48e6f01b606fa156c02d05ca1b5c16587870f1209dc2a583270aee135c1f282ad06410c9e36b802d05ca0b2c3c3878903aa0c84161c277058601d4a54432186422ada192c7d70ab10c868018b4685872aec4b78ab882f314041a5814902f101d64fc896f154100b636b86d30d9a1b043c38789005a01d2160c34702920e0c41592ab218e52ba03ac07505cd0ab63d480a904a32aec4228ab882ff05fc22f423d96262c5455588ad152503362fb8887069a2eba03ac075019904362758642819b157c8fa81e12502046c11e84d7018e033cabb828f021a094406680a100023c6a150c05118122f2c60542519ed23ca47b58f031e820b041508ac4819b4a040f0811b018e0a3c06791f5019a0e9c26b957704ee) (ReplayFast.packedGroup 6 0x7540cb81c9077311540dd41c798364bbc6a740d9a2e2353a020c54b042a00b43c28041038e03642b981df035607540d183d10771136654684338a8a15b21e8c557080a09cc295863309b218da06cc5052726446c21983d115462a342a2865101b10f462a585c508c615142278ae1166a0b74325940111be22e41e886ac889f1d1406c88e911da4904430940102322b5c1d8866b0f82113c9b98ace81b303642148ae888674e4c1dcc3b915462a343de8a8a87730ee457082dd00890ee621982dd077110ce5538ad708470644335818a87731d14801811d0cd62ac212ec5452801071e0208785042a00b40e3857303be2a740e381d50a962d0c55a85450845071e2829393157a446c54e854b0b8a118c3a3825d032e2d0c58d8b2f09ea0ec41b181bb02c2071c1dc8aec84bb1d1c5a18adb156a151412e40418f0a085401684330082077c0ea858d0fae098c16e804529721b0a131c641154d01069c9804104c50d5e5eb8b7f0e8a192c2a286af0eb1098e1318aa3151a0d5c361426397ae098c5c8458d9546163454540418a96171423187710c92197c02047719656098c57340418082046416e87708083197c1de839921361ea4020882929da1eea3ebcb2b155e2b543dec2dd200510ce3c28215005a10cc0ea8b250f671d1c5a18adb156a201ca024433a7262a7432f854b0866065c3d983bd28d204643de833d037605840e385fb05d60c54258830b03691ef63a3865f164a193ca0288e310621eee843838706be12223d9c65f0a960be43d944338ce20e0c1c082cb09120ce419e81bb0f76186c219830d28811eee32f92310f672c9458d85ef0c9e2b6a338c747104e20a49208671280a354ca998c1a8ce33904a998c62854f36d41538dc8873b2c0457b867107391eb69b4841a8f53214492088d28f471ea454f479f970e02a45a6479d82c20dca3bdcb5b01522faa3b5c4050906446c92385c50ed612fa3b8c2eb20cd1d867208c630f0a02a471e471b970208445bf4717982a084460b45b98b724b12361c64902a51abe32c8b908cbb2bec1088af88b1b13149208799152d11960f784b087974c3c61e4215842a077c01693931f51085623283cb042a19742c687850d3b075434f87691bb2065c1c0882710564c1c9558b4523ea4ce47158e511b3233c43378131274a01ac721458d8a96065c2ab8dcb005a07542e2866123ea4ce42c68a871c5e043c27f81b5026204ec6ee816107ca367474c82f5020e0b5c834458d8d3a1abc413858d07051abe92c84288d3b1d242e98d888cc31c6c5a4465d88ca08540168e610f0a39942acc7491cc236545a091f5267201e47138e4f0e8238fa232c3cb042a11942ac87850c8716fc640416d8c9a05b226cc4d90f3d156610a83cb08ca15642df8c848ab300b43c58505042a0f2c232854b0ab2171429191f508d212442edc5bf18b6319c1098c708b7f0524ab5858d85ba001a2acc02d07960784291d5451d662ae228bd2df157111960168c7d1cc21e14732874903221314966836d000e0a1c6ca43cb842a00b45f88785075d05b6102816d28510ebe5fa850517da2a848fa846925022f245ea849104262f7a10ac3cb0e3200b43c580070ab20ebc8fa825708ca0b7420b850106960f3434f9339042a0dfc415882d110a22e4aa98e1b1c4235ec32686ae879b319c62d864d0be211cc35894b5117a131c425865d0799105e8fa855f17aa148c20b4465a3ea152c2af8bed1c7e145c7138501032e1a7c99c81bb1c9e1bfc0a5855107620ffc23287bb0f450ebe01683cb0ab21c643c58b411542071434f800708be1a7c0cb80070a96140ca34857708c60d2c28082dd16522c0c59995510dfe052c2a894b5290617a4413882919220ebc9c4455983c207540e24523a6721eb45e4451798fa035c71f441797aa035c5af43cb800e0f2c38c802d082e07540cb8abd09d6033c24e807b00d6094c09184f185d20c1470c44eb8d3e2a845a0845f86962c7c581955311a220c4a414417805a105c55e81c500a231f45af8c5b069617c422e8c7108da530c617445d819e1524561832b248d105e0f081c5838a2ae21e5c02d19e901167598aba805b011420b878909d6105c022878908be3134aa68de71c2200b422e8df3032e07542a582f907320f2c033445d83aa126c22e445f8f12011420b845f177209dc275c4a71621117e3c480450f0e105c7098e11005a117c6f9847d80ce11e6403952288bf384424d854b0a8a108c22ed2d71621108e0c885530e8a06ac9a895330fa2235c43c879d299d105e0228787082e38542af8423064237dcaa695571bd5110e46e87a0884738542118c5103aa065c37685451e8a238443a9411026201ac58a442384ae2c521e9c3d3189d105e022802d0f0e1e2420b84a703c247d409180cf081a21a499c80db00160dcc0ae8bcb14464df2206c0510872310c62287450819105e02280f280eb0a1c79c4047a80a0b3ca5c40458f0e1e24023804500ea00b420b93771c5a2d1c2538123019e4eb46ab8e4507320f2e32790971e2a426c1e586c52131105e3c3878903c22d1a022c075008e1e2420b9377008a09dc24d84a7091e09dc23181218e8a2c745988b2715ba0ffc2a394050c9e238442b83990835011620b937700ea1d14023802d0f0e1e240228121094e4ce443492810246002c26b80cf08a6)))) (q (q (ReplayFast.packedGroup 6 0x21d418f84b884f309e458843a982221e14020827c865f1264572427d8abe2c4c58884f10e8e2af413ccb07046b17c40bec32f064d04460208111005a08d40be93391bf647d46f28e0f0f1601e46f883bf1ad508d6020802d0222383c6258e0d0e8a1e2c282817d23ea4a046f28463092237ec1d883a91ad505f6016811100822c3a088c54b008200b40be827903aa18e439985c5085e0fcc3368111021e07c40f7827d046910be01682790c7205f4020866d05d607542a585c5085e0d541818067052e0dcc2e8466d82fa09e40cb81d50a960c140da4235846a264a31cc02d0f150e6e2d38eab07350c861908e1284f305f4020802d0f1609e40f08b1306aa019c325866c84f301040be802d0f1618e42a585c5085e019c11f8279212119b658a8b1315ea0c8e962854506450e7e336839e8c7300b40be878b008218e2243cedb090e39fa31cc0670a96171413c835f06060c1411f81b52122197c31c849d05da0eb213cc35506e908fe3ec864b04f105f6337817d008200b43c581d50a0a4c2c2a585c51ba6019c11f8671035e1a9403c810f0fb253bc49b46a596262a4c32594ee847f191432f807909062c5411f8b128ce307540cb854b00ce08549f8879d07c919be1bb817c8bbb37cc12b8c4489e30f7458843e18906127411f43c38cbe1f64a774279893a2c4a11fcb0b0a8a0c8c214417d82fa075483f4215836a0c2c11f417da0fe07840208067162a2aac58995330a8a192c0be4123850609e41f085dd243103d696d8de681cb1bfc9bf40d9860a0bfc1984041842a00b402081e101ca1e2c7d480d901ea046408d849d019e01ec1b181230f3e0b2c356834b10ed046e0f080f502323ea408d8197039208bc2be83c308470b5c2f886ed271d0f0e2a286a51a6d046e0f081190f3e046c12b88031829046e60e86411a6d03d60f0842300f611741b181e1093a033c08d80d308d213b432591f50a960f0c3a385450dda1e8424588e1026221d403580f509710f0e32582dd29463164637854508da0f0c3378c2c8847192c16e8fa923ea0784092819703924ce41e384f10ce2108c3288b9e8ce32f1c5ee834f172d13c65e9865117410f1e1e385470ad90f1e16e85452802238c41883c724fe36ea1a7c66f069d049616e8fa923ea157c092841d09e2095c2d9c42316a913c6a9188d710321d1c5ae819129921d5a272c5470e8e3ea48fa84630922146c900825703221c445ee441d97a6095c5ab41258cbe192c8fa81e1024a076ca91864111c620c41e3841c884717c4239851a883b316423990a283b71514a0088d711ba486c442928318ca314c1a586ed249904963258463092204942a395230c82238447188571062076c1e3c34b2905076e63786a324a9049632582dd0a8a500446b88df243622e494186b118ca17c462940d9842a00b40728fa90f1601040f08125170a00bc6a7819703920d2c06c81ba824b085401680e51f5201040f08125093a033c03d812306c6076c3bd4363819e078424e812323ea065c12984f100d5076e1658eb3078e31ea092c215005a03947d4878b008207840928beb0ef62f440cb81c92a4606ec44888e3067e4bda092c215005a03943c5804103c204940cb81c903760cf40ed864f2a46238c418837f059e04b46c941dba2e238f2092c02d042a01040f080e50f161d7c8fa87612a46235c470921b10ea4a0c63d81b318ad039602081e10a96085401687850a0a4e4c1f985c508d2124432f80e503b60464092871b171504963a3846306c6065c09286490f3214e446b88e124b2215c43a84231a8a0ffc20e44238422495c68341259a7626c4698810f0f8204942e3436386c6190438b8c2086c734ec60a84231a61076e21980e482a71d1c32582dd0a8e548c28d88d711c217a492c885710ea054ca78925517c1054e108925717822e8c20786e50e6d03962a581e10b8a1244231850508d24e4c8fa81db17de2e143f18bc517a22f6c0a9854501c9076e2a581e10b8a1244282846907e647d427281db1aa626ec08c83631a7d14e61aa81610e1653bc9ca81af0b8d0d8e27f83b1021e0d8c2e381610375076e8fa850508d2152c0f085c509221d1c272865f0a7219c416585450eb2238c41881db2afe06ea0edc1e106aa076ca7781af0b6519c62a2853e8a731d1c000853903b61cd40dd44e58e8e18646a98c1b1a6a139469f46198e8e197c338838307020b2c16c83390a56318c62b8c050c9e0e64918909a8a57064494187d1259a49041b6829d02bf15143ac40e587320ffc3d640418a960854016855f00823ea429580e50ae606ac0ea81a302be2a340308a8b05ba0f4430c94a282bf07540af877185ba192c357834b070e20a492086ed0ea91abe7598ab68d5b3acc60e40e58a56085401680411f521e2c0728a8d153e1e8c3258197039219ae5488651867e04b231bc145036903962958215005a01047d4878b01ca065c0e4835d15ba2b3c117845486bb0b742a2940111c620c49ea8b01067a520a072c52b0082085401680e502bf2b749778aa681cb039455e85452802235c46e921b110a4a0c55b87e70696057a072c7470abe197c2c680e50a8a13d4a0088d711ba486c4429283156e1bb424595291a2a04c41ae8aa506a253ba2c6c6490c9630540548d368a5700b40208fa9153a085401680410f162cfc1a592ef156a) (ReplayFast.packedGroup 6 0x2c3af878b0316077c79380c186ea077c2838ccb0ffe0d8432f811905da13a4a4380c10e790f46055814103161d7c055812106ee002c0cec78b03be3c9c55e82770a0e152c0168cf719961ffc1b084dd09d20154a83819d0a6a069c0cd843d051e208c11383d12776175c152925e87a300ec04583ad0982137a0cec54b0aae06d401b819d0bae07bc2cf800287530b743259172824302ac13b8463048a1e24a21849b091e04845a2418b81561d7c0c5875f0f12090a191cdbb1b620bcc6e2418b974e1e2a055c0ab07c20ea4191818b198e400a0d1c1ab03460f420c5cb5b08662d32055c3e10e8a0ea41918553005a01941328545068e10540c88eb32a6613140c5887911ae4b343ac836d0d360a740558630882b2ad4200c56d154d0f861d4875f0f160ebc191852287530c8c3c4824507522a7a1e0c273086247da139c2730d6a178a1d4c2450f120c9634586ae86470c94016854b03aa0054281857707da4ddca348abd077a0f0408c83a90fc60c8a1e0c3250e8a00b42a581d5002a140c2bb83ed26ee51a455e83bd0e6a04641d4c75f0f16197c1d4865d03750ea60b0873707ca33dc43e830d046d0c960ea854b005a00549bb82450ebe19842ac42458ebe1c6412282772a5e09140ef850707521c643af8c990f164fac5e5855f17ee2ae2122cbcb064a095c1d48244864b0ea45e5832487531c641d0c75f04850e7e0ea87190a9600b400a93770f1500560cb8015003642fa121c19703aa152c01685570f16372c9bb839b002a141c0aa814104850e6e0cb854b0aae372c0ea802d094e4a040df84d509ae03e41c4c4530b8e06d41829394802b065c85f8015001a0064029885e86c714041a587a1084e23842658d1a84cb4cf413242e1976e1e245dc42658702113492941af868e45a20b7c46d074101de1b086e7060201da091c0cf0a8a504425c8131072e21ba088c3a10885036eab4810301b5030618685d0808306442ec402d805a01040888123018205bc3c2801f1c16095c20082b1189505be09191f5008200b40608de503c2152c08886390a0a17142348463092237c46fd83ff1be24e4c033865f176e1f64a7583888183048c8fa81e10a96044419c8041005a019c0b7865f0fb203043c28505272617141f98463092203d40d794ed02620c3c170874704ca14e42a284530eb213a446f873d117217a41cf86a685c338546f48dff0e3a37d2132c7470a8a13d43ac88e110ea099440b84ba84cb151427a940111ae238492c887b10ea12ec20a818f9bee10a46f640f5977a2eec5d88baf05c22eca060c04100ce00b4088812302de1f6432f81e10a960ce42ab8fa90f16063c0d794ed02620c2c07a886905620f042d5826501821db406d81072ad10306060839a81eb47d40f084390bba1e644708875063e095c07a431f9886200c62642798a8e095c0c8880d1bf9063e8fa855f05822ee4158818e82df019c8fa81e108d2516403d849909da1414165845d06c60c7c21c83a90e8e192c12b8c471886122c2f8816f116d048e0918041005a2c3a091c12303aa010413c878507c2157c27843e184f21e140918573008207540d581df0a96019c5558a9316262c44325850107771d1c2a286ed064e344c9f388e084f317ac0168123034606ac2b9854b00820f441dd80668247044402083e102461e1419c82790d3e2a4caa48b108247048c2f5c041005a0f9e58a823f961e2c2411f8b12835f019c19c87d90cbe53bc0d78f8687c301040168b0f024601042af83e10f0a13c21f0c12300822c4c58a8b09047f1f2c361412382461e14020802d047d0eee589834d962a2c2c2a294010776235a11fc23f161d0c2600094ce847f019c2a585c5162608fc1f08b14824700b40208b0f005a3ea42f58abd00822a4c5898123104618741848b070dda17c485741238082019c01685eb0f1617b4589864b02220d34389854b0672155ca778123035e0c2c3b6839a82470ce474583e70a9653bc0d7814506160bfc06c94f523f615dc1758409087a048c56045ed805a01042f585ed0221063e2798bbb175e20045ce87470be21bfc0c745ed9f5217b2200c401176d17b6aa48a928bd701045884499893a4b5a217c71f087910061a281ba8783059c41983411b510ee65a98051177109f69028b9c84f3141c9854235a56a31f210ac8051aad0446020802d02221e1413c82151c1a382c12b8c4b05620ee210ac27902221e14020802d23ea078400f854b0aae019c11a819726720ac400583630cbe1f6410a827d1c222eec6d58de900ba37fa13ec1af0182002c434827d078253bc17d88d526fa283450387b1140508560da83051dd60edc10a43c19bce35b46fe834f1be508d603391f503c2007c21c864b0e8e0c7c11a8c4d1bce06442a2940111ae0ea42ee865f08e61c446fe849121450ea68fa81e108ba0ea211ad1f504ae08d462143a9989a379c6fe8149093235b218fcbb904ae2d4a13cc1110f0a0104016827903aa1a7c18f8e0d0772382a18fc2790222075434f878500822c4c5888af5025b498c096427d977204b45ce4279808200b458781110f0a010413c81ab04f909e60888785008200b41d485730346007c2a5855f00ce2c4c555890d16222a4c278864b01ae0f443a38b0b04f21d1c28083bd0a8a1bb41e0832702fa344ca0f813511c217ac2f684010df6)) (q (ReplayFast.packedGroup 6 0x33c24e807b08ba13b40068131007204f434180ed029205cc89687c481db31644c08c6f286211b431291fd2141038603c808101ee02940f0807f005a0d2c070865f0b1a421c18386ed216903861a591f503c2127403d9105001b033c03580ed0a6a00341f44079805a029403c82b10f0a038499c808101ee059c8fa8109078e34ac67d8d41069e34da084c0a52672002c434819723ea078403f802d019e127403581bf04a6513c18281012a0501e601680a503c24ce40cb808100fe000c2a5878b0b8a01e40858103050206d4abb81610262020407b864900fe02940f0854b0b8a118c8fa8003060a197c153833d232d020607b80a523ea078403f80030a9600b404087850a0a38a42e2908f09fe042c08181090c32354a084c1e10a96065cabb81b502c204c40ba4081814a01fc016878b01020424097cc7b038e3acc091c2cf1b25042607b802d00ca0d8a040d1f503c2152c0cb933901c20ac40058a751c4a06ec10084ff010204ea07bc0a503c201fc001854b005a03dc08487850a0a171484781151c8e1afc003410982460424016800300fe029432180f6824702948fa81e100fe000c2a5802d032e048c3c285c51c5e042c08184ff036a55dc098816102763772091c02d014a0424001807f01ee059c34e8242821300b4001807f014a03dc1a5850101c2029412b91f503c201fc016806518b6001c2f882dd079a0e1c22e882b18e24d0c7e140f781ee39843c28e6481ef095c63e80e1869607842a58065032e0e0441592ab02e21fac0988147036a03e41f240a5814a007c07b80e109b22a82070c0f701c202943c2810901df03bc3574109805a0194052878501c203dc1b18b451572531c0bc40f780fe0384052801f0f0a03a654e8ab525de2cfa070c0e103aa152c01680a5003e0054281857708c62af41de869f032e1e14032811901d2192c1ae866b153d03a616e8aa116062d1459484f502960cf432694830a3220a44159389255612dc0bb40e181c201fc0ea80a50d3e06ec2a5802d003e005455e83bd0f0a046459286991682193c32840e180fe0754052869f03761e145a08b3f09e61d2a01ad1d3006a18441b940c7a3a6430c1b9403582aa12ac01a80e9027102b664c837502820672052c0a50a8a029403f8003168615b457040a580062d2203fc7870f12000c03f81df0a0e4fac1da802d04ee0f8c36584a703d6090c64c8b4906ea02946ab91a31c5902960548aba80ff0294253928109da07848fa807f0f0e1e24001854b048602b412b8d57032214a46cd40ad9906317437687a111c221d40918727076902ae2a581d52a9a0052052c0030f121e1c1218abb168e1e1ca54407f8f0e1e240018e6717ea4bbc642839b073d013e62c8c6f0426319201bcc5b18e2319c63e82dd02d9000e3af8003006e0fcc0f0854b005a1e2c2e281150216127432f804f010e05041b081e30b2216640f881ef0c4e00f426f404f815600dc001875f0a9607842e28491093a197c016811523ea01fc1ba80a50e8a02b4063804f21221cd49088d04818f0ea495a81ba815b02b41d48716815b06ec6318b5b18ae31b4382814b04e1029603f8003006e1d7c2a581e10b8a1274248878b015647d41d785db046a06ea03fc0ab006e000c3af854b03c2171424e802d0206042c3c585050e160d5406883770cbe42447c08fd3014a4082027cb7f170208445c24037800607843c482450156129c13b875f03061d1494091f50a9600b401b82cb0d821b3408082e5021205fc4328377051e01fc1b284e128e2463c7da918b22423f94027918c80ff135c26a80d9036a149c21086ad05460c0c17e94f4806f091405587890006129c94084d709a6078413b875f030647d42a5802d0aae02b41ba80f701c20f0414780c7006e03e4115817f0cca1ad435c813724a20ce411784e10ba201fc13d82fd025d031e21f80e1051e1d7c08f8053018e00e40d2813d0616372c01283ad137d03de3af80ab015a0dd412287890006129c94084cf03c209dc0c1874523ea152c016855720be03dc14a8545031623a49289241061208ba0c5c75f042a495c0bdc2cf1abd03de005874500ca047c06980f70646495c4749251248208bc19e940517a503de08f805301da03dc01c944f027a26fc090c683286103de08f805301da00e409e830b0d060dec1d640ad848a02ac3c48003094e4a0426b84d509a6078413b875f03061d148fa854b005a057405680e107820ddc21f80d907aa031c07c817f04ce092c33294730ec60cd419c9250818f1d1408f81b501a6063429a84590cca1d8c4778e6f037a1a8c84640ad82ba135c26a875f001602b401b80c702424e5401280571eb102b63af811f00a602b40da819b01ed048617d8351013a015c1bb833681db01ac29a885b016700441f440ad85fe0c14a3240ab800607842a5802d07421d7c05985c501b6040c3ce9576811709dc08181f480ab1d241b640038ebe02ac0c5812107a2155c016854b0a0e077c3c59469258e0dd488d8277199605043ff83610cbe137427384e900aa000c0da8535033603440458cf701da1184a85859504da137a045c2a306f6022c17680ac81a30c341f040ad813605ec01d8fa722e60aac86c4003806e034499580ad0dc618eca79800307c3106439e43d1815605040558277005a04841e884ab07da02140468095077a) (q (ReplayFast.packedGroup 6 0x2b3416b851880f345c40dd406583aa2d142758006806b00d401ec03d00ca4bbc1fa8b4680cb094455b403d812e2d1201ac0030c3e126c01a848308c619842a281d5089e0a845a34039963e2c745e58b20806b2d0c59f8845168100b642685e680471c1c282800307160c1c39f401f841e169200ac00327fe134c8fb84830a9215ec20288d9296e06ac9244003805a000c00a8023007200d413b84a7022a042c0328087003e141c0f0814119960d84033865f09d2034401e4065804600540018039006a09dc2538f5e806b47d40f0854b006a1c64960878505c2171424880f4806b47d45d78bb10abe0b045dc9339176603343c38bb717760a7c5c640238072000c032802304ee077c28380150006152c2ab80790f12020401a92c706ea019c32f87d9212100d6255819701d6372c01a4081805a0054011827703be01e43c48095011a152ca3483ed018e002c04283bd19320504060407f85c64b146d4407b9bee4c3c6f94079802a000c2af824309e1008e01c80031525005601c80030a9600540f0945908d2033c011893709ae14142e383b8802b00e4001801500cb007c5494015802a06dc032800300721e2c282807b001602b454940158072000c0168015003e01e200ac01516a501e60328003005a1e2c5558ba700290196001806700721e243c3849b048609dc5dc8bbb16a62ef437e819110362e3201cc003007201943c280a5010206dc2ee855f0f0e12d48fa82571bce11cc03c8725005a197c21f8279073201fa040c03900ca1e143c380a523ea01e400180810bba0c7c625408180ca1e1c01c865f0006019c05281e10a9600b42ab819701b61db4040403980ca1e143c380a523ea078403c8003005a033c24e8023001a00e41f483fd0116095c70585450aaa019c3a3819128165002045c0a5019e12748fa81e1005a008c00680390a961a0c17f846909ae135426780650f0a1e1c03c80030aae04f4182830f01da02e42c88253286231341a180e080cb029403c854b03c202ac2e28491005a045404591f5000601942a2843f016a019c32f87470fb21d6446b88e11032496442b884b0322032c07c880d1c02378402a8399083e0a1489a40f99bca37ec27a87cf241d032e0c78df0816b01e40458545014a152c0f080ab0b8a12448fa800300ce1d1c3ec875911ae4c1c05a8c4b188a31446238205188502d60558003014a152c0f085c50116019c32f802d021604540cb81b5061608da055c08b014a47d40f080790006157c3c480b50bba0c8423e80aa816b0e6c05240ab86421034626408b814a47d40f080790006152c0168469019e127401184d309aa135c2768505001a1714139803905fe1a0c04582571c26379c6fe83b1027a0c149e380b91b51022e2a58079014a078424e85c5019e11a426982730a0a47d4001839b0e8e022c62840a5800602d43c280a501560f9a05ac079014a1e2c05580030abe2c3c58884f103aa1a7c57a8345025902ae05280790006019c05587850a0a01ec1a68b0e80f701ec88d40ab80062c4405580a500f2000c0168065019602d42318b0f02222c1a05ac0ab0196140403c80a5016a000c033854b005a01945878b070c961d1c1dd8327034e23743b5816f161502d6280800300ce029403c854b0169032e280800300ce029403c854b157a125405ac1ab161e192c1dd40ab800600b40b38015155502963c38003005a059c05587891622059c11e408b8aa631346218c470a021bf407d838d064e0ec40b593d080ff12448d840798006022c6fa807900fe47d46f481e1005a019c32f843f0fb217ba045c079000600b403f81e123ea11a4067849d00460034282803907d647d40f0854b1c1a17146f48e11087237fc1d885f1056215440658daa80ff000c589407b8906152c0d140158a96075455e801480f3000c2af87890f0e384403c824307a501e600187891446289424d807903c2033c129843880f3000c3c38e150f12384437e8167005a02ac13f400380f202948fa81e100fe000c2a5802d00f61e1428283f30b8a423c23181150922197c07c80b50116042464c814106ea078c1d489c681170784282908f23ea022c084c35702a62e2a05acbf5150e02d207cc3f317de29f405ac14103c501ee01680a500f247d40f0807f0abe3ea403d865f087e03dc07c80b5083a1e7c2c682dd2a46235c272810928aa0662084c5b316b902d607c807f014a01e47d4878b00f603dc0f082b1016a2ddc5c38119045e108a07cc07f1f5201e405281e10ef602d45c240f797da105c5f8407b80fe3ea401680a500f247d40f0854b00ca155c23480cf093a01ec084800d08ba133c26a84d709da1dec01c813d060a0bfc187868301da02e42c894312966138407b879f0c9603e412b8bc717ba2dc42fa88b681f303845ae40f796be095c5f840ed875610da070c62523fa1bb48cd40b9a72a518442940b580fe1e2c05281e10a9600b42ab819701b604243b6865f0103020408a810b020606d4abb830b09ba116a040d3390016065c2a59281037e135c25f80f9017202d42e34079805a029403f81e10a9603dc07087850b8a04542318505211e01e4040800301da19042198d3a81db197c63486670c9245ea070c0f700fe01e404080a5005a0384076865f03c216348fa843f21361a8c3208137a3ea076c69b40eda3ea07842a5806508d2) (ReplayFast.packedGroup 6 0x193c09280a918ae0114636405d81ee0d2c02e825705ba0f3202ecc7d1c4e393c0c881651b2901263ae800b1126135c0f085fb00b9008e2a580031cd2010401a80490046001c56d8a8d04c60754a9d811910062b72011c0490a96010401a800300f2193c0308b0f004603fca9d8b0710062c42011c7470006005432f854b006a157c0ea8aab03220f7458880230aea13dc231808111ce2c1a040c5e9121e2c3c48885472342186c3048b0b09124e6c38886651166377a032c0d7063d018603c864f002a197c2a580031cd200d4030831b01fe54ec231806501022a7c59f856f06b9019637691c5060e467c2d6834b1529018603c80031cd200d40ea80610102008c2f4857508c6019426c8a9c80cb019416e851a810303a455b8641153d01860ea80031cd200542af871901d21dc403040799626152c01a80792a76000c07f8e690abe2d145a08aa101ae2ae42b7845e80f32c4c0ea80031cd200d403c8ab91242248c5a28b411542008c2ba955105ba4a0c2f484630faa486c45c88270d560df43328347273615ac565407983aa157c06b8ab88093152c0208035009254ec03c8119000e555c56e40798006152c0208049006a54ec03c80811622193c00180490636118c2a5898f006a096c5838b0b008b1bb41cc80448103151c2a5953b04b639a4040855501520212040c64f0a9615e427684d70636118ca9d898f04b6020455b8b1d16620e640cb83e507fe4e246d340818a9615e4276898f0dda533447088dd10ea22140d99529155a15bc57b407996260104024854b006a54ec03c8ab9157e2d1203cc0030a9601242bc84d7006a54ec4c7825b002a065c1f285fb05f20c540da8305168a39a43e98aa115e20d2c1439142809300d412d800b000606ac03c8505004615d4024842d0daa07bc0f984b111fd01163a383ff008901e603c85550102151c001803504b639a44de808596622a7c0c887472a7a4a0a03cc0031cd2152c4c781d501022ab455b84fd155601e4545408183aa000c2a5898f006a096c55c8081166606440b28af0810326f4715404f86a605640a1808d030d010601a801500060104734854b063654ec02781b70102129c04285dd036e02a45e981371c79021612b8e428103152ca9d8b0901522c9a027c0030a9615e426b80352a7603fc18d8e69002a013c2538491001602040428b57182a318c0ed8c44810b0c6c248800b0a9615e426b83e50bf603f402e89b10b8d02065248c67021e171a027c003002a152c2bc84d7155e17ec82c8ad5050e2b9a020c1e1006a00540018041009e14140118b0915aa245c48a8b29009215142b68b24809f39a45848b2725de2a5a024c8db11360c1c17d88e4808300540ea8aae806f33041a08daa806b00d42828003112600da01ec06f04c900de01e8037000639a40208aa1153a13645494041800600d47348aa115462a4c2a380031cd2141475a8a8b0a96263c2bc81ab0aea010495a8a90808b151c83e841a807b00f401b4043954e0b64552403d800600d4282854b0af206ac75a8575007a2c545a4804515c22aec3a3852a807b005401e823f0a46151c3d9856d04c500f6001898f007a019c5898479155500f60b380350a86010402187450e6a2b3c01e8aa880872c0c19e851680831414001870b06aa012439f873b013e1b1c36a86e5061a17fc0508acb04764a8a01bc037006a141400a80031cd23ad454b8b2b16122b543a28aaf007b14ac8014037802a2ca201ac035002a000c2af8e69006e010c01e91f50bca1d740f0865f009e0c846fe8e0b189a01046f9404f809e02045f9404f809e02045e98bdd00821dea040d0b70b1a18646a7404f809e31ea01ec003002a00dc01e4043800639a45a28c8117e238442f285bf1cc100de2a585570c3e3ad40ea819709ae140c6e583e527e200dc07e805d137e171a01bc19705f22c9ca068b1c806b00d401b8003002a00f48fa85e503c201445e587b4807b000c73480150abe020401e8060806f00d400a80031cd2001c01b81c5010100de2f2875d23ea157c12b83d3006e321201ac0350006155c2a5861f1d6a07540cb8dcb09aa135c1f2804301fa0e22021ce6901022f2c1504035806a005400185570a963ad40ea8197000e135c6e583e527e201740218b4880bb075475a84d707ca187c2a585e5020e03f432f84650b8d010e0828b12806b000c7344015800639a4001884f006a2a4c00180150a0a3ad4555814911b22c1c2ba8483161611ec0424015806a2c445498b130102000c021801516162aac0a488d9160e0174042c32f161d01760018043155606442aa874711b22c1c27f854909364fa40d585450dda4a0c3e8860123ca21e2021c8d9160e187c021849b09062bd4587805d1615020658880f3162900d600180350aea11ec24180810006141475a8a8b15322a740c89344810300d400185051d6a11ec291854500ca1004a898eb280cb2b6c55a847f1d6500d601a8aa100ca2a2c0c88a8d0a522a3a032c035153e2a8400188d9152a187c24d8a9d0e8e17c45e5817d15460cfc0218a90806b00d4032800311b2021407480ef0a020202042c8d9258613b41928081a5de01e6376834b0a8a2ab4154874706c623840be8875079212e2032c1c5168900d601a80031d6a13b430f849b00862364032807915ba0d7459f407986961bb403c835d073a))))) (q (q (q (ReplayFast.packedGroup 6 0x403402b815500c607d40cb8f4b04aa034c035840b263613e41bf8827105620bc3fa9307110a1fb407280eb050e0b14105872b29c2336a075cca7027e35ea072cdb31b8e0fe46de4057981230bc143834929be209c4158819110a0d9c1778057187e1c84334813f18fa17a44578c5a80af3024389815906a60ccc8f781810fba015ca368c5b052217dc8a240db81560184026801d000629b45378d8f13ee0b3c66f828701b6055403181f50f5e535412a8dcf01a638e47118e4b04160b143fe83f881b7403463b40ab80c2013400e80ab09f2036c0e980e505ba0b3c6ca8b9913c200fc02286570696360c6c4838124c25382072c01d009a02ac27c8097049e2e6206dc4f92a7230bc06bc2cf012d02ae030804d003a000c5f38d8f06960b3c1438cad18ee074c1588dcf0dfe052c1bf882710564adc44292ab01ca08241058cdf009a0d2c030800301b60b940554061809a007406b806081d314f425140d789f203169718af1012f536425188270a26144464a4061803a000c59d404d803a000c7038a23144a018402681d3012e05040aa81f5291e1ebca6a825501a633046fa8de9264237fa04bc01d00c201346b78287056236ac37f81d30006381c27c8a2514462eec1a2814b01ae195c0228dff1bea119c1ff94e111124adc98380e50412082c66082e5018a03a404b82b8818b0b940e993f1018a09c46f440e9857a44dc2528de881b74114a658797052e0c0c11b40d7803a35bc143800301571e4c0429058812f0d1406982b7057603140728de910261e9c2244061803a000c7038c4f029e10e4026cb13003b0134055806102aa17ec04b801d0e8e035c4fb85450d2e036a070c79305d244fa06bc747009a02ac03081550bf6025c00e868b01ae150406dc0010a7d035e0aa85fb000619e46c680c18c1e411482c86cd05d502ae02680610d3e025c00e80ab015a15043a3856d018225444a68beb172e01140238bd28183150427d8ead02f6128a056c00314d629a46e68be51b1a0cf4167837f104e20a440c9241207e548c2898e372802011472a40ab812e0074001868b011615042d084a2812f013400e80031c0a287c51080ad012e53543d78de720ee37ca04bc01d0e8e01340308197000638142a0855b177213ec9ae888b2482548c3ac8df30002153405e955f04d217ea028c1411306260496383530a16060462c807d010e41dc9158c64809b02ac02889f7009a025c00e80c1180e033616c80cb8a82031e27784a2818302ac02889f7012e013400e8191057e14a4349405180a202ae04b80ab009b00746268191012e150403080b91b5201349638d6d09da18d481f40b98e8e4a3c2ea87d1050a18a204bc003003a31d40c88e050a523632030c01d00c207440e980b9012e150454f84fb017f1a2c251409780c2074c04b40b980c2074c056c01d1621018600e806103ba543c04b80ab803a1a2c15f8ab6812f0074045c0031671018600181e500a30074028800300c2168458b4061912a20c444592411112486c00e804d00a215043a394d92802548c3ac864500c2022c20183fd10f630b2045c12f17d50186632928317a501460018be518ea00bc6c6404d989a2ee40178d6c80531914201401da8c600a4001806100a21a7c00e80ab13ee0c64026401d8282000c50a8a190dda369402489f71e961ebc65d8de3003a37ba028c0610052000c0a08051015230a404589f71806537c41388291032490481f9523031a01ac630408b800601440548ab280a3000c62480511619018601481dd00062c3416180b48053518c04580610052000c34f898d009b025c00184551ab900a604581d300062a6c0d6808b03a606ac0cb80610ab6000c280834b015a1a5405a882710561fd495b8885255602e457e8aeb0276473c68c83b301ca14a437580290416013428a82608173074c0cb800306de05842cd81cf0412034c57582cf055902d6a6c8aea815b000c3c982eb07463b7c8b78303076e1782055c00305863ec457e408b80c2022c43f944d112a20c4a6c92ed169d0296a9a94d91855025e16783a681170184001808b16b230a41a583810a5220a4289924103423d12045c00303224bbc045408d8a52144c2b6408b8a522e4a042d4470bf613a43bc406580ca312a040d37d0c6e009203cc5412a6a11bc91a4061a8c60182007c0bd051e0a4414b843d001e162c24b4065a802517a030c003176a01246b4802f18920ac46d2887308a901765da802f189101260018b0c808b065c2a680cf00d6171c0a2826b01be03242048797017d010614382cd21c244c41169106806b54d42a08f61285900be0c88ce48047192ca19944c802b4c74a9a4003806a005400180410046078442485e50cbe01140038067023200bc6a78649079e046a017c1e10232001c2f288490092200c017404983c20464003875d0016224c26b831b0bca21242a58e690d120f94117857d01fa108c4dd85c6808b000c3ae85e510920054024804500ba313470882791c1501760228003002a01240f0831b08c6179432f875d282a2124734943b01ee39447308e2b1902150c1ff864d07324a0c256841a808b000c00a804903c20c6c231889309da1d742f294151092157c02287d900ba01941b4405d851a37a46ff8e0d0a8605a2022c003002a01240f0831b08c6179444984ed0eba50544248e6900ba) (ReplayFast.packedGroup 6 0x2145a9819101261e0c5ce8b6900ce0dc45c680db051202ce10580ab850e51d48844093977615045db84111719021604c803709de01a45b48bbb00ce1c1c042878301862ebc06d8a9300ce2e341438b69059a2e741058937127221a42de8045043e2ecc5d8910708d6193c07a4085977615045db864b05b6160c03c877d1762024c549403780d20264383808501561e0c06184fb016600dc6608dab189e37a40a580f68167021403380b3186600bc6ad40b381321c1c034808501561e0c754874d0a66030c03380f901fa0fbc1b882890d021a1405980fb188600bc6b140b3893e033c20180b30b0903f600187c703ca3c7a07dc5410c0615fc6f640f997fa00bc64f40ab815636ac7068c4f029606445898e8508ee11d42378de91bea37fc2a680cf01f102ae055806681f312041958ac281ef47749474075859a01d207ad10f0d9e443206dc783288e194a042c09900d2036c38387830186021401b8cc11b5637a40a5856881e7087c07c408580ce021465489e713d2367c6ad806f20ee0b346d08045013e0b9c7a4408581e603dc079834100ce21a40e980f5043e021407c8d6520ee358a07cc20b050e444207bc0670f8e2b9404f82e7059a3d2207ac19707de21a402281d300d6280c182944f260903ce0338995132632d483b8cb7158201160e9804481b7019c2ad80db006e33046d58e0d05b62c4c4348d6f05d2087c105828722264454763911f002e0c0c3b982950f2e03be9f882412175036e03380db01db00d40dd40db8a8213ec03380db01da160ca918a1b143a23843f68b0f0ac653841748463187637ea076c4fb00ce03b45058a071be201e45848ded05d2123461d40ed8e8e150427d80670ab62c5c44592410eb254d46b5864514362874587828701b9036e0a58067006a32f46f283410ad1030e30a85a881272ebc35d8bb280d3024c00180690132036c70385451ad2030c624801b1c06168c03340eb832240fa06dc067012601a404c80c3003603ac5dd80db176e150427788e100f21fb45498bb30ac249f45d740eb812601a404c80c3003603ac076401b86a21c4c3c1878124ba09ec9d086f30dea008433e801a81db4a8462740eb89f6019c032c541162e2224445921b248254d403240c3813201a4049835106de05849b2830105fa070403182b126c2019c17587e927e20eb2034c04d000601a47028e070c2e380c0618c4900ce06442a284111ad1030e001806901260ac4586406980d2026430b861b00ce030c070cbbb16a62edc5c685410b45030e0558e0d189e1edc6f440ab806a312c0178d6a80d3024c1a8871306de05849b2825f01b21604745830105ee01a405787e500b61d3c04c83590c161a341c880e70186089204cc01d00cd01a6049835126ca0bdc2cd825906de3a2c0b0858104be1c4c026855b0006026430d86130c2e1cc41e292930c164d7c31986870c7e42a4034853103920ac40d58067095e072a04cca210c0e1e4a00dc02d2735004e00d859700260fbc11380988127024c02680031c0a381c5da8da506be052c27a854501561b9437986f51e8a235c47088df10ea1fcc25e84b9026a04cc40c87f500ce000c5098a17142a08a46b48287207e0d9c28a819505e203ac70186170f0619f4118865301c2378a075c64b05a20abc2db81ff0fb6198c1068587058d02ae0018e07009a38142a2806700c6380ca0088d7243602ac9478c488157000c703804d1c0a151403380631c06500446f87f311c221d446b88190c961c1c1af842b176a13d450c8a150ab635a4168828706ce0abc17781f7062204c40d484bb107e0394586409380ce00740558dab177603ac1878dab01d61bd437986e51ade019c143853d09f6052c511870706be153c2ad935d1112222c90d88190c024a3c1b384b9189e024c30b878324ba19f43298de901c345248b083170219024e27d853d26ba222c3008dab144628940708b1306be019c0e980e501260f0a075cd6f00ce0a1c29e870706be156c21580631bd2383423b879501c2313a072c869032e153403580cf026204f42e384bb0102135c26e839708120a9421740e182962c4c0338d6f1c1a0b446f48a23144a074c07087d91bea197c829839904de426a070c1d3032e14f42b0888d2556222c30084fb00d60374098864509764de40b940ab80ce007405580db09de449a055c067003a150427d80ab09f61c1c1af855b0856018c58b8067006a379483b8df1192e312c6b582870e8e150444592410eb2191450d8a1d00ce2c3c06ec54d032e074c06785fd0b8e02f4aaf826881b71504a9a8f45176e1b9403140ab8dca3d32031c7830f0101360018719009a018c05580db000e4e140508349074d036e06d8719009a018c00189f715b1036e38c804d0156018c00180db17060d2c96f805705622b6206dc0ab0006018c4c68719009a001c22a8d0881571c64026806680c71c640269463000d00160fa81970282150427c800300c201ac0738005052501867a5830501b9015e0018c18803b000c00e804d1c22396c5408a8300ae018443482b103a636646ec82cf050e018c4fb81550f5e339c10f82550bf6390c10580171ca2038423391110dae4432031c0031cb61da49324061809a00740018e5b1c2232046cc82cf012e130cab54057809a00745a2404d803a013403080ab01b613e40a081dd13ee)) (q (ReplayFast.packedGroup 6 0x1c1c1af801b00c6185c01640998a821e0c38380a5019616c419c80991e0e435a04cc2bf013203f2065c0a50196042c0668b4b12be2584465410b8f061c1c1af93a30036018c30b8929124e00b675486f5274216743bb802c819725945a68969119502962a084fb1d5a4d740498889112a1b9490d883100c64a0c05294d90e722fe2052c96512d2181460740978196002404b819113460e0a04bc0a50196001c05f800909de025c61740cb814a001c00482dd059e365203bc15900ed029600480bf0082013405280ca812b05042a0953511c2238c3f688310ac2025407c931315524ec461a40f9954a4ec45ff409593ee025455640a5814a03e416e82cf05b2042c5648c0516de07747db850d258e06ea085cb9513ee2bb207cc0a501f2143408592c70e2a07740588ada821703e408589f72966211c60d410b954e02c442340f9969a02c45c240a58a8213ec251854109f64d74444921b25062254418888b2482029438a40f386be0b9489840bf801201045d380bf0f06036c01b80f901e6001a040c19703a649a404040f382122e645d58287059e44fc550886905ca03cc5b9410989f6035c88e8d60807f00fc4988a8f171e011483b8b90820b2e9c16782d9007e24c45478b65008a0d7c0368b9120ee2e3a07ccba701f100de3c1835526ca00dc180806281f303e407e80cb01330b3c16c803f126202645b240fd8a8224b45bb892f09de026409484a281f31e0c27d8ead162e024c44a86e51062018c01b80f90e721e4207ccced0e5a028205fc041174e002405f800701f22fb407dc4fb0a7a1c3c6ca40f9817e001c00480f589de03a2077c4fb01d30b7407440d18f2e0a5c07740bf8012065c0208ba7017e0dbc158869f06aa05849b282eb0356073c17e93f101a20eb456d40d1801201045d380bf0562544c06540bf817e06ec0658ead112102fe06594c105ae0b747568cec816315042d882bf03221d1c8be82df2436206491e928f06d6130c0a688150125006e30b801a80330d84383878300320c3c86b40998f060d7c3c088db0dca02c2020c009009a007402080070a82026460e82bf0d1627dc05082d319f5026627780bf009f07d40698155137e270412a87af00c2350469b876f1a550106004801d009a2e1c00384fb1d5a2c5c686888924364a0c60e82b115b9005e04980068013013c00b80090c1a0262004c04f002e156c033801d0a1a4e8c1b08707174e1e0c9d080711d52435c297830d0012008406d837111960a244c989cd0d7a010200cc70706c21e0c92e93a30a1a05541fb8185030e232c0eb80190022026a058c4ed0125013e00b804d000603e40ac804f1c0a332c0ee8b0c809f005c07c8159009a013c708949b1995013e00b80f902b20d4c38980f50ab60504033801d0a1a3a346658db903ba06ac06880fb01fa0bb4244804f0e7a0c0419986e128e61f7475b8e7910460a44126404f85da51440828067028205740ac83530e264e5402785cd07da0f7c01292bf0162197c3ec8486820b0bb40339585020a0a3c0f3410589de529418e40fd80ce1504ab084ef294a158c444888b10324904a9a80eb1ad503e607a800301f203d400b809906c2050407e8dab1c1a313c0a881911d0a03fe23b8b13276237a207ec06701ea03ec02e884681f7017462540e18a1a0d8439e830d01c2012c26e850e81f3381c7018da51892019c2a293db280103de286830b01a2060207ac017174e0262070c3610a1a1cf4187830d1b7251c402540ab8a1a1cf4034c6e50125019629e864b2866474202ecefd2a69005e034804d0006005c0328e051c0e2ed402e8783006e35a4624802f00cd017600180651c0e02ac6b4805d00cd02ae00b806900b6019a032c0170e2601a42a78067003a0d54032878324ba00dc01080750dca1bcc37a80ab177624dc5b48b53171a2ebc2a0874711b6226c33e84ef032203ac14382cd2a7e179c40e881f10422064292820910e21fe428e88d70972103c16282c7088a1d6c1cb8bb115262ecc32285c0815f150433f40ab802e019c00e806500d21e0c01b802100ea1bd437980ab1446313c6b7867d03220a1c941953f0fa21d0c95940ab89f61e0c01b802100ea1bd4379871306aa497403380ab0292064401789cd1ac619f4a9f867b1d0a14cc231846b28a6359a055c7470a821e0c01b802100ea1bd437986e5086a1c4c1aa925d00ce2ff44b88c231886236c44d867d050e0b34a9f85e70a66082405587f711160b14a13885501a611ac62294bd188d02ae0018601248212e43ad88170c8a000420181e4812715047a640758f060d54389860525fa4e52032c069002e019c02d80e109f601a400b806700b6019462792830a7a4aea032c4fb00c9016e00e835506de05842cd82b10d3e4d949b082ed03560bf49f884b1104622a201bc59b015e3b4402d401780d2000c04c8037002e019c03a878306e235a442180db01560a2203ac00300ce32ec7038e030c960b6c1b88d6905d245cc14387972265005e0018037176a01a465d80990e0e005c3c180c31bc635a40378093013e019c06d82e700e9024e0018cbb1bc601bc4218d6914322854434804500ce036c10f883f050e3cbc042c43f2215005e0348003006e381c70180670c962c347018cbb00ce0b6c6d2886905d235a4421821f22320a1c3cb8016806f02640348067006e) (q (ReplayFast.packedGroup 6 0x15843198da30902367a00dcdad1f6e3142008c00900262e9c033801b005a06ec00891d0805b54d446b9259006a09f200dce0f006a2ef2009c0130012019c00d807f11d24904a9a801da9a2382a00dce1318a254e458a4019a24e533a009c0090026019c00c81bb1b5a54d446b925900fd0066033801b0032383c70588590e0a109a00cd53511ae237492c8885240a384c00c8cc2803700443a385410036383c5db8e0b0e0a07444fb916309f252949f2401b8a8254d42b088d724b248145de8deb03a2458a00cc4f925e9004e03380ed00ce13ec0048b1700232224445925924824814a9a8e0e8013007400c8009006e00b2004c0030036004400e8a6d14de00644658be70012001c0098c770196337a016c003003600446e7801d14da29bc00c88cb17ce1e0c003870701b6363c143802d19be030c1058e2300de2cec4348045043e38e47978399010900b60088003003600240038d8f050e0b3c00e801901b629b453788cb17ce0cf40798b3a8033006c0088003003a00645f3802d2186077459d402d80360044001801d00322f9c5d38c771b9e0544008800300360074004801917ce2e9c63b80071cae0b74ab540198022000c00d8009000e395c16e80191d6631da00cc0110006006c00480071cae0b7400c836f0562058417593611b1e4fc4a1a40198022000c00d8009000e395c16e8dcf067a363c143801919be0ba4105802d040e51c408b87a521c23ce41249138805b444c8838303288e034200cc0110006006c00480071b9e363c143833d032e395c16e801d0ab60d7c00c82eb22623b3caaf905d004306b42124019803a0d7c0088003003600240038dcf1b1e0a1c19e8a6f14da156c0e990490f2e421c06e80b68023007400d8009000600b43c180110032023401080db013a183403a886316b2250c5c986e50de61bd45e1854527f603ac33e881d1cd621c42928533081e12e45e7839724d62a6a04ec0130f061c1c0018371051251d404e836121ae3b6418686bd0d66174204ecb6d174a0f5c5c9408d970626dc4dc88ca8033004c3c1800302ce008406d9385003205741aa807510c61bcc37a830f00b202341a380cb12f63154614889b11b619f433d806f050e179c735821d1e7644c42928537013e4df408981b4811b300c0178ca080b3000c7598c188033000c9c2872900b60dc465682891872300c0598c2880274e8c01080a48023007401687830e0e006c0048003003200dc06d8013018600445c98b83050e2a6c0018b6d17262e941058b831286251c4348045043e20ec5e7910b0c9e525c8874011806e00643c187070186000c9c280db00b20044173809f012e0a1c41c8f38802321a40e980190f061c1c06180db0006023400889d7145a266c04e828700de3c32046c03710d2087c3c185bd07de074c38380c301b6000c022808d11b6135cabb80d3019a0a1c30790450d6e0f6c36485e6819b32846bb8d871afe01bc179408d87de21a40e98303060a0bec46a937d0b4e52740fe86b71cd5018e04c838280b3000c9c289b71372342469380a109ea0cf40378ad906fe16f4022882b1a7a34cc9a18d0a8027002400d801d005a00dc00c87830e0e0d7c0318617011a49749d086e50de60c3c180830d04f6004c33e867b09ae179c46a8e6b043614940408059017f000c54d40598f06185c02c85452545016600182cb0db219143aa88e310620e0419e8afc805b006c0048059017e000c0168d4718e606442948d8a805b00b4a5980cc805b000c01680cd81c60c4c06a804d0a8a0332071c00301c610cc68440e38706209c90d928f01ab10cc02b402d85ba00b44fb8b82819b06443a3956b111e4a8c1c180e328fa053406a8827103221ec1b5828b071e20248d640bf80b2006c0048003017e31cc6a3802f1b1502fe219800318325484759405b983220f468440598e8e007400d8009000601645d38b8317c6192c2a2875911c620c410b405980b21d1c00d8009000602fc6a38cdd0256016c27a8545068e06ec1bf882924821d6405b8197000604ec0988b3703a601aa05fc059001252cc00e801b05d202fc1b7835500b606bc05040bfa9660e0c02680bf0c96026205fd4b30006342405080410416074c434821f206502663a388292482057a02cc01d06be006c02c836f05621a7c0b0936505d606ac9b082fd27e2000c1d68ad8812f000c575408d86be1bd48bc40598036002400180591a1210cc0dd4059803a1c1c00d80090ab6000c19e838110521804920808d14ce298c6a3952309ea151471a8059166d0236004833d070220a4920860100361e64026808d003a1c1c00d855b000626dc4dc8d33008213d42a2805983a60392026c433158901060018ad8805b0b7456c401d80360134001801d1a91006e0048041017e025c04c8007005a0644066801b2746016446589a101fa159a02cd3df028e0fc200dc191000e1e0c383895312ae006c2778b73298a03f45d5835510c6236c2b28b991792134c26b828700b22f7c2e480d3190e348207ec6a1251d0336950802c81970b641a38cac814b1e0c383835f0c2e006c92e827a805b002402080bf012e026400387830e0e000c4c2898709de006c46585cf18122d7c16c802d06aa218c21a8c2f18b60a1c0379049226215c479d402d96be30242e78c3f0186052c62d837d00de4d0200dc8cb0f06) (ReplayFast.packedGroup 6 0xd601a87970476177c88140358bc20a6414d40198ba21b14025400f8012003c01a801909f62c5c4448895243620c49418c5129b230c201fc19f209500d6004803506e6003c3a38541003213ec58b888b112a49044188759007e195201ac00f003213ec3a3854100122c5c4458895248220c43ac8035007f074c3ba8b148033003c2a08009177a2e6c16780c6801f1d1c2a08011001e006468e806d09f62c5c444888b24b2490490294cf2a4630cc61b83cb0b7615343b18aa90596199424f80cf007d01b62a08d1d255a2d4201fc64508761b6c05e861703f2079a00cc00f0e8e1504008800906e6006427d8b171112222c44a9259248220c490294cf2a46191432a81ad03a606ac01f94d915c500fe9028d5b1b424f8490294571b450066007800906e615040088013299e19540e9854100da01d2009c8d704ea2382007c541007e347427d801302ba1d1c008800900060ddc58b80af11161b9492094cf2a46191400c854d001e00040d581e529ba100c06484470a66101c25982a30606172c90f820307b1003e2a6800e8033311400c8c24807f004c2a08d1d16a62d3c00cc2cf0b75004e01f806f09f61d1c2a08011001200640d681ab162e2224445889524b2490441894cf2a46191403c807f0026515ca6c807b27c237f203fc74715ca1a4457740798a8213ec58b888b2482533c3238747015e16bca9188951062222492c881902c20c4c385835500f20a1c81f9457279e53643b1836703261c04381866505de07b48d683311016070c22b8a0f2792282203cc54109f62c5c4459241299e191c3a380af0b5e222440c831315ca128c64d8905120e0a74380870300aa0d9c22b81930999006601f84fb003101be27d81d30033150401a8018807f15040048003007e1e3403780758f562a7a037c16103a617eca258bcb172d00fe008803f00db2a4c08285ba80bb19dc9799456807f0d540b0870b272a15740ae801100120fec4348255008a0204290803f00da14243a887c8807f1d1c2a0803f00ba515c79888ef24e22efa02ecbcd20ee2f0200ad00318ed004600a8003002200247038e570dba397a00ac009002200540018d4d1cb21514a0088e31062000c7048d4d119e396200ac0110012000c02e878f002a31cc701806f1caa4bbc054807517c501be0018d470a8a01ac5f1806f00eb077459b406fa18611040e681ba80d706443a292830fa20764801405d8022000c02e8015174e2f2c72a405d8022000c00a8be3000615147018d4714c229946c59521050e16e4047838300c614a495186730cea209c2d781930dd2206422b84cd06cd00560088014809b1cd468440158e8a000c00a85d3009900566b4865904ba019a008c0090022005402e8e65190a38540038191295501961c188270f36486c92c85130a223b5202ec01500220174a338c7c80bb0054008800701ea00dea338c4e802b000c004878f002200547328e15000e0b7402e8bf503a200dc0f4405d89f6004400480151c2a39940748006802b004400a8e0d14f629e4003874901f62fb40aa8ba71cc21bf427c853d27ca2d0403082550f5e385a00ac009002200545d391d3000e13bc0a0837306a603a470880ff295900de0a081d1032e055400180090f1e0044030825500d60bd43478e17095246fa00ac011000e00549549272803b074cabb879d2ad100565cc80ef1add004e37e85f90a261eaa008c00300121e3c0088015002600dc00e85410f56353c09185ba806f15043858355006e01742dd8f3f0dca1cec97e84ed162e222444588192482533c68e8c1b053a1b7c1b3405d9a3a312a01bc355006e1c2c3a285410b763cfc372873b09da2c5c444888b24b249043b194cf00ba074c23f8ada80bb058401a85fb19f20ad482c40378a82019c8e8888b2482533ca69803582c200b62fd8000802b004c008800900061e3c00a85411a3a00b42dd856d1e7e52cc37289f70c7a008a016c14106a6019ca9a88e10fda2c5c27692c71eca0774555402397962b7200dd26907f64b5200ac745002a00b444885ba802b019403340138012004c6a98e0f23a2225441894d91b2d004e008800900061e3c009874700ca474444a88311d3a33fa009c54100ce54d432588e111be1fb445c85611bd60054709870b06aa1424608873f198613bc2f482db0b0601e43548df7232a3802008c0090022004c00d81bb2552481200dc0110012004c2a08d1d0e8e006c0168765006a303c554802316a100d65d38b791522114c27784e70b0601e45d08329174500b62a084fb162e128c8be888b24b2490420987628037150468e801b0eca0f2c0168c0e80371d9400d803502aa114c5e58b00806b2eb45bc82d5005b481ca9a401b8e8e1504348856d1a19004e009801b03763ab45f78ba71f6e31fa00dc541003600b4756856d1a2100b638c80b1157630845b0802383ba0d8404a939280372e9c00d805d1a21006e7568b8b154613bc229858300f2139c5eb832917c1004e00981bb1cc6375c25040138026006ca9a82dd11c60afc4188c8306fe0cfc620401b984221fc6ab40138e8e15040098d110046376a009c01302aa114c5a393f70941004e7568bf317160cfc37f82dd06b50046009800900061e3c0088375003600b44238c4a805b019c2a0802d2a6a192c1b088d711c246ac92c87ed0cbe0f6c32d92050852)))) (q (q (ReplayFast.packedGroup 6 0x30a2007c3550e161f243a28003004600b40178c4918aa003c601402d8006019c9c2805880530a1c89982cf059a32ea011c003158a35a465080cb1851005e3a2855300062e0c5ac8b9301d606442a2882110321474a6b88d707fa2f3c01494ce802705741aa870b000a0044001855d02c2074c43483e5272a49a412a800b008a02040128521036200640098301061a0ccc370946d04463b44284872f0b124f1412386d880271f240098745002d006630b82e5286200ca00bd3f101a6033400b828700320acc08082390d9a00b482940199992334c1df8cd8802f34f469987411a4d004e3a28bd917262f3c3a08bc2801f0d1c01e40058026001400780091aae13e43768016802700140078009006a006461082bf03221d1c2a084ef23a24a7c049888911161ba490d8819248248f4690836d06d61d640a6947f014d00160078541000a004c68e87ab1839004e00980050a8234740078aa68027004c1b080050a82347400787470022008c0a081dd272625a44b28c0f0122021c03e84ef182648ac9fc84711829008e4208012800b001401a800f0045001600981d7006a003c2a08005009d00d65d380128033003c0334013801e004400480670032004c5c58c971841004e3a385410d2a34745a6896312ce13ec3488017162e128c1d28c9b002630743728889111a0b2c19c83470df2131c3808703299e1bbc92c934301421f2432287630c2e304c332862b0db6170c5bd846325f100660078067001200645c584fb1d5a2c5c6888889112a4c1c418803525da355a01ac4fb002e1b9400880090e160d543e48d2f15c2058400489c9138e004412a9577008a351406983f91a75006600780670a82006401a87ab0d1616ea01ac0090032003c0338747006a13ec3488735162e3434444816124b233ec12a852d0ec500d600c800f17962e1a00cc00f00ce1d1c2a080110032074c1d28f3f0b76004ca67803b05960ce4372870b0f92191438c8695151a13ec1a391d10dd2326c0508889111a131c38186170069006600780670e8e004400c803900772a3439a8ace80733cfc2a08013299e19142dd82cb0dca0e9419c87190e8e1a5438588970f92028430b873d09da2c5c64d8889111a131c3808703006b49649a187630cca18ac36d84630b5e240447e8ad30b862dec97c4019801e019c3a3854100220024434801909f6128c00b8b17074a004c16586e511120ce41a394cf24b2028432287630c2e020c310866507ca49a422987530db6057408180250067080ca204019801e019c3a385410022002400c845316f2051c9028f0111d61b94408862101420cec4538b76803324bc496816104aa2ddc0228b811e622dfa007c7470012003c00c803303a2077401a8b47029e014a01ac5411a3a1eac55b40338012000c00c878d001e00cc01a877f009500d60a0874706a64b1c0c084ed0a1600d401c803b00a602a45a340539ec6320a01dce130dda024a01cc14113ee01f404380732a72384c67482d9057d00d61a9815902824eac9ca92c70a1613440c0815d03ea065c0218053006a4c5401d83b520ee2c82019c019006600e4025c00906ea000c3c69094807300cc004877f001d00ce01980190a8200e468e8bcb156d00e6007835302b205049d59395258e142c268818102ba00cc004800300321e340fa819700a600d498a803b179600e483b8b26807715340da8dcb25b900d6029949905ce026c01d80348067002400180190f1a003c2a0804b00a20dd468e89f70282059c2a08069202601b419c830305f60c1c87b9189235e00cc09395670f7e1f0c3e687df235a16d4ab1920480db06048c8807d089601bc19d8c3c80d327dc078405182aa114a025c1410a820d4c0ac815d275606049ca80431a3a05041a98181010e01f40ac93ab272a4ec44fb805100de012c98783492ac5012e4b9922b0819010e0ac801a803300440078141174e00640ee81ab0086002455d8b150dee0afa021c5411a3a010c9568aa8808714341b0870b2a9e010c02584ef00d21cea021c5411a3a16ec79f80430dca185c39b404b8a82347427791d10156222ca2894f92482548c6224019801e14345d38009258e012c00c8abb0a8202e458240198096003c0a088b102ae00245d3836103020044043809100e600641658101022a08ac28f82bf00ea37aa00cc009001e05045d388b102ae012c1b08181010e004404880730a1a4eac4fb80f7258e0064038806d00f10066004800f02822e9c458815700960d840c080870022024403989f70a1a4b1c00c80799f6e32ca00cc009001e05045d388b106c2060400889f709c64eac28692c706ea006203ad0771bed01ce4c4898b18ba48ac83b8c688097003c1b08141275603dc0048ba70a1a4b1c1ba85410022012c0398d1d155101ce0a08361275614342a0920511d24b3492094a1299e1b9432284410e7a0c4417783670da60a142e8404b8a823474007814106c200444fb88b102ae4eac07b8009174e14349638375030201bc025947100ea1b4c0394075a3221ee411690f6809705045d383611162055c4fb806f275603dc28692c700ea07ec0254075974e05041b088b102ae27dc037818109c64eac28692c7003351c400c406f8302021c07c895f12c241dc9158c0080330d8407b80e100321b449f88297023d01b6110862280973b64997830f2755) (q (ReplayFast.packedGroup 5 0x749f88723001a37441b9833d228100360008003001200140058d4d1b2200bc63c801d01be4fc443481d30e4629c4539801102ba009400c8ce1068e4122005c001000a00240018e08800300140088009000600043c6800b17962ce463a81911a920ddc33c8d8d229a535c05e8797080638da005cbcb000a00040048003001e002c3a28b39001a0142007c0050002003c00b808b0e8a000c3488a9a802f005c007c001000a002c5e581d30e8a000c6a480ad001b35240b082552aee19e46c68e4901a60b3c02e400b80062f2c7024001800200140048003001600341bb800f0092007c96288f1106202d495a8056803f000c57e400d974e0002005c0010a1a0d84002800900062e9c1bb800f001607744fb8067158a34240c480a1043e1c32005c0010012000c0028ba706ee003c2868361002205040ee93b111624e4c0c4814709ce021c00f87050016008c24f800c8047481447492cd2482548c6bf80eb18c1002e1ca800b12fa124c0dc401f83ba163c4fa8d5d187248ac0c894d71b6d003e0ac870b01b201da000c0050e8a003c000801f000602fc026800315d600a457e401f801e005e0028048800300143a2800f0022000c0248041002e079405a8a9b0a8a209c04c806b0066496432780010a52515c591955f288e0634635854d0909005e0018709012e1d140018017035a06ac08e804700c619dc591864527c22cb200bc287002705842fd80c0801f003c00280110006004c00f80170046016c03340238006008c01592b5005e3572015c003187230a4014c2cf0b71008e0018d69189236940c8862e803f0044172835f0c2e020c004837307f6114c0e9862102b60c3404482828027000c0048005001e0dcc0088013003e00b40118029270a16e47598c38805332ec6248da500be203c075401f80060dcc0e9801d033e00ac0738029003e019a014c74500064e1439485b906fe357457f8dc0803f35a442191008027000c5c18ba51726005c5b6828703a6082c0cf802b2211003e0018009000a004c007830d06020c3c37a86f30dca0d54385801106ee005c74594f50662136c19691cb09c600a430b82e5070a08641419507003e151401a87ef100e306200fd355093e007c31640358006151401987ef11ae238440c887501d631542078c608053058c1aa8e8b0e16000c016802328da088c39f85930b2e0a44a8b80290d9a0a8a007c011000a004c004801706aa0ddc745870b0f920574007861705ca1884a3282ef05fa51040448039006a4d542a680cf093e048201ac545006a00ca01cc0030be6306201ac003050e0d9c40c88d72a4637bc0358c608067000c5628d6900d6) (ReplayFast.packedGroup 4 0x77426489f703ba0d84861939306ea102ca388065181230fc3868c2e801f002c0008007000a002400684ef018900360e88155028201441a9815d03024eac9ca80428017000401b80010e9200145d38e110dfa13e429e93e5162605540008a23144a000c03082550f5e21b46fa4005801a00140058001000e14f427d8d1d0726128a006c005001600040038109000a002c00080070022002427d800d09f61d2434880d71b310036062835502c21c2c9ca815d03a621a41fd92690102009429d80190816128a005c0050002001c5cc928b29b100160028001177636ac27d853d25124812002c001000e2eec6b7828700160014627400b83224d449ba8054800b00046b78161000a37d43a48f311bfe095458940058002288c5128011008a2c4a000c00d00020024001800500162cf40ee89f719c2003c6e8805106e61bc419d8c79015239741b0939328e24482007c1dd028229c4793815906a6057472e81810152006c63c400d8002000c004800500162fa400692ef18f20d2c3a38d4d14e229cc0088d91059e0dfc4149241280a38ec0228b3c801b00040018009000a397459e8001000600240028be90002002400180051a9a3644391802f18f221a400e93f1001a0d7c1aa86f106e6087c884400d800200240018005001635346c8802f18f2))) (q (ReplayFast.packedGroup 3 0x1472f8e07000e29bc53680111b1e007402282cf050e034c0738e391c9619dc1ff82c90ff61fe43d388ed08a2131c3a487671dae19941198e4a800b00240008005169200240028001001632140078007004e00446ce8377050e005c5fa81dd13ee412c1bc8797051e0a5c8109091014600c47c04017800e367414382cf03224a0c06587d119d64b3417294c922663b4c82f8743051e02ec010400f801200140008e148017001400080091692000400480051c2a074c0038a89150e00446ce801d008a0b3c14393f101ce391c8228e53020e119c82740058002003c002946715710016007800b0002001c00280090006) (q (ReplayFast.packedGroup 1 0xc00280010012397c0038be71b1e003c63b800b167500460038d8f050e381c167803f00260dca007c7492506064468f87d08017074c00080030012) (ReplayFast.packedGroup 0 0x58001000600240028e5f1c0e001c6c782cf002a00340e880108017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35724 : (runProg 6 (evenMask 217) (s35724,get4 s35724 0) p35724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h29 h31 h42 h64 h78 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s35724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R Z7184 u16 16),(R u1 Z3 1)⟩,⟨(R Z908 u26 26),Z4512,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u45 Z1904 45),Z5200,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2653,(R Z5773 u96 96),Z2653,Z2653⟩⟩,⟨⟨Z174,Z3733,(R Z7355 u16 16),Z174⟩,⟨Z1040,(R Z4722 u126 126),Z1040,Z1040⟩,⟨Z2076,(R Z5310 u126 126),Z2076,Z2076⟩,⟨Z2818,(R Z6100 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z385,(R (R Z3991 u8 8) u86 86),Z7484,Z385⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z4846 u8 8),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u43 Z2252 43),(R (R Z5444 u86 86) u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3011 43),Z6742,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z612,Z4242,Z7682,Z612⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R Z4959 u86 86),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2495 49),(R Z5563 u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3263,(R (R Z6924 u16 16) u31 31),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R (R Z7299 u16 16) u31 31),(R u65 Z30 65)⟩,⟨(R Z984 u87 87),(R Z4580 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1967,(R Z5221 u86 86),Z1967,Z1967⟩,⟨Z2677,(R Z5800 u126 126),Z2677,Z2677⟩⟩,⟨⟨Z193,Z3794,(R Z7383 u16 16),Z193⟩,⟨Z1102,(R (R Z4749 u8 8) u126 126),Z1102,Z1102⟩,⟨Z2092,(R Z5335 u87 87),Z2092,Z2092⟩,⟨Z2852,(R Z6256 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z404,(R (R Z4042 u8 8) u126 126),(R Z7523 u31 31),Z404⟩,⟨Z1391,(R Z4875 u8 8),Z1391,Z1391⟩,⟨(R u109 Z2314 109),(R (R Z5472 u86 86) u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),Z6779,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4306 u126 126),(R Z7798 u31 31),(R u78 Z699 78)⟩,⟨Z1769,Z4994,Z1769,Z1769⟩,⟨(R u113 Z2518 113),(R Z5664 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3323,(R Z6963 u31 31),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7318 u16 16),(R u65 Z68 65)⟩,⟨Z1001,Z4632,Z1001,Z1001⟩,⟨Z1996,Z5257,Z1996,Z1996⟩,⟨(R u113 Z2725 113),Z5834,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z247,Z3847,Z7406,Z247⟩,⟨Z1164,(R (R Z4789 u8 8) u96 96),Z1164,Z1164⟩,⟨(R u43 Z2213 43),(R (R Z5380 u96 96) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2875,Z6332,Z2875,Z2875⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4101,(R Z7589 u31 31),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1421,(R (R Z4899 u8 8) u126 126),Z1421,Z1421⟩,⟨(R u45 Z2332 45),(R Z5491 u86 86),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3104,Z6813,Z3104,Z3104⟩⟩,⟨⟨Z755,(R Z4360 u86 86),Z7843,Z755⟩,⟨Z1841,Z5022,Z1841,Z1841⟩,⟨(R u113 Z2553 113),Z5688,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3413,(R Z7033 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R Z7336 u16 16),(R u65 Z130 65)⟩,⟨Z1024,Z4693,Z1024,Z1024⟩,⟨Z2048,Z5287,Z2048,Z2048⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z5869 u126 126),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z330,Z3878,Z7432,Z330⟩,⟨(R Z1224 u8 8),(R (R Z4812 u8 8) u86 86),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u107 Z2236 107),Z5411,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R Z6492 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4192,(R Z7626 u64 64),(R u107 Z557 107)⟩,⟨(R u90 Z1455 90),Z4936,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R Z2456 u64 64),(R (R Z5530 u87 87) u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6870,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4414 u87 87) u126 126),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1875,Z5041,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z5754 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3495,Z7102,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3560,(R Z7226 u64 64),(R u1 Z14 1)⟩,⟨Z936,(R Z4559 u96 96),Z936,Z936⟩,⟨(R u109 Z1925 109),(R Z5206 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2662,(R Z5782 u96 96),Z2662,Z2662⟩⟩,⟨⟨Z179,Z3758,(R Z7359 u16 16),Z179⟩,⟨(R u29 Z1056 29),(R Z4732 u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2080,(R Z5315 u86 86),Z2080,Z2080⟩,⟨Z2834,(R Z6172 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z391,(R (R Z3996 u8 8) u87 87),(R Z7493 u31 31),Z391⟩,⟨(R u90 Z1349 90),(R (R Z4860 u8 8) u96 96),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2276 107),(R Z5449 u86 86),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3033 107),(R Z6764 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z616,Z4250,(R (R Z7711 u31 31) u64 64),Z616⟩,⟨Z1678,(R (R Z4964 u86 86) u126 126),Z1678,Z1678⟩,⟨(R u113 Z2506 113),(R (R Z5570 u87 87) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3307,(R Z6930 u16 16),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7303 u16 16),(R u1 Z37 1)⟩,⟨Z989,Z4592,Z989,Z989⟩,⟨Z1976,(R Z5230 u87 87),Z1976,Z1976⟩,⟨Z2681,Z5813,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z207 1),Z3810,(R (R Z7387 u16 16) u64 64),(R u1 Z207 1)⟩,⟨Z1111,(R Z4772 u8 8),Z1111,Z1111⟩,⟨Z2096,(R Z5353 u96 96),Z2096,Z2096⟩,⟨(R Z2862 u64 64),(R Z6271 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4056,Z7546,(R u65 Z437 65)⟩,⟨Z1397,(R (R Z4881 u8 8) u126 126),Z1397,Z1397⟩,⟨(R u109 Z2319 109),(R Z5477 u86 86),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,Z6788,Z3080,Z3080⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R Z4329 u86 86) u96 96),(R Z7812 u31 31),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1780,Z4999,Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R Z5669 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,Z6975,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R Z7322 u16 16),Z88⟩,⟨Z1005,(R Z4642 u126 126),Z1005,Z1005⟩,⟨Z2017,(R Z5272 u96 96),Z2017,Z2017⟩,⟨Z2748,Z5844,Z2748,Z2748⟩⟩,⟨⟨Z277,Z3860,Z7413,Z277⟩,⟨(R Z1172 u31 31),(R Z4795 u8 8),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u43 Z2223 43),Z5385,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,(R Z6372 u31 31),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z519 43),Z4107,(R Z7596 u64 64),(R u43 Z519 43)⟩,⟨Z1431,(R (R Z4903 u8 8) u126 126),Z1431,Z1431⟩,⟨(R u109 Z2357 109),(R Z5500 u86 86),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6828 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z773,(R Z4368 u86 86),Z773,Z773⟩,⟨Z1853,(R Z5027 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z5692,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3434,(R Z7054 u16 16),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z150,Z3690,(R Z7340 u16 16),Z150⟩,⟨Z1028,Z4698,Z1028,Z1028⟩,⟨Z2052,Z5291,Z2052,Z2052⟩,⟨Z2794,Z5972,Z2794,Z2794⟩⟩,⟨⟨Z341,Z3882,Z7449,Z341⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R Z4819 u8 8) u87 87),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2240 107),Z5416,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u42 Z2952 42),Z6552,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z567,(R Z4196 u86 86),(R Z7644 u31 31),Z567⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),(R Z4942 u96 96),(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5546 u87 87) u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3238,Z6874,Z3238,Z3238⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4476 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z5050,Z1879,Z1879⟩,⟨Z2628,(R (R Z5759 u96 96) u126 126),Z2628,Z2628⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7237 u64 64),(R u65 Z22 65)⟩,⟨Z958,(R Z4564 u96 96),Z958,Z958⟩,⟨Z1944,(R (R Z5212 u86 86) u96 96),Z1944,Z1944⟩,⟨Z2668,(R (R Z5786 u96 96) u126 126),Z2668,Z2668⟩⟩,⟨⟨Z185,Z3762,(R (R Z7373 u16 16) u31 31),Z185⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z4739 u8 8),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2084,(R Z5320 u86 86),Z2084,Z2084⟩,⟨(R Z2838 u87 87),(R Z6236 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z395,(R (R Z4012 u8 8) u96 96),(R Z7500 u64 64),Z395⟩,⟨(R u90 Z1357 90),(R (R Z4865 u8 8) u96 96),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2300 45),(R Z5453 u86 86),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z6768 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4260 u87 87),(R (R Z7747 u31 31) u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4971 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R Z5580 u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u96 96),(R Z6938 u31 31),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R Z7307 u16 16),(R u1 Z41 1)⟩,⟨Z993,Z4608,Z993,Z993⟩,⟨Z1988,(R Z5234 u87 87),Z1988,Z1988⟩,⟨(R u49 Z2694 49),Z5819,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3825,(R (R Z7391 u16 16) u64 64),(R u65 Z226 65)⟩,⟨Z1149,(R Z4777 u8 8),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5361 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2866 u64 64),(R Z6288 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z459,(R Z4066 u87 87),Z7568,Z459⟩,⟨Z1409,(R Z4886 u8 8),Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R Z5481 u86 86),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3095,Z6794,Z3095,Z3095⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R Z4338 u86 86),Z7819,(R u94 (R u78 Z716 78) 94)⟩,⟨(R u43 Z1789 43),(R Z5013 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5677,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3355,Z6980,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R Z7327 u16 16),(R u1 Z104 1)⟩,⟨Z1009,Z4656,Z1009,Z1009⟩,⟨Z2022,(R Z5276 u96 96),Z2022,Z2022⟩,⟨Z2755,(R Z5850 u126 126),Z2755,Z2755⟩⟩,⟨⟨(R Z296 u86 86),Z3864,Z7420,(R Z296 u86 86)⟩,⟨Z1205,(R (R (R Z4803 u8 8) u86 86) u96 96),Z1205,Z1205⟩,⟨(R u107 Z2227 107),Z5389,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,Z6456,Z2883,Z2883⟩⟩,⟨⟨(R u43 Z531 43),Z4112,Z7613,(R u43 Z531 43)⟩,⟨(R u90 Z1441 90),Z4925,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5504 u86 86) u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3153 u93 93) u126 126),Z6845,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4388 u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1861,Z5032,Z1861,Z1861⟩,⟨(R u49 Z2577 49),Z5701,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3462,(R Z7058 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3710,(R Z7346 u16 16),(R Z162 u8 8)⟩,⟨Z1032,Z4706,Z1032,Z1032⟩,⟨Z2060,(R Z5296 u126 126),Z2060,Z2060⟩,⟨Z2801,Z6008,Z2801,Z2801⟩⟩,⟨⟨(R Z349 u87 87),Z3886,(R Z7463 u31 31),(R Z349 u87 87)⟩,⟨(R u29 Z1267 29),(R (R (R Z4824 u8 8) u87 87) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u43 (R u42 Z2244 42) 43),(R (R Z5422 u86 86) u87 87),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨(R Z2968 u26 26),(R Z6616 u31 31),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4214 u96 96),(R Z7660 u31 31),(R Z586 u16 16)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z4949,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨Z2480,(R (R Z5550 u87 87) u96 96),Z2480,Z2480⟩,⟨Z3244,(R Z6901 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4488,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,(R Z5054 u126 126),Z1884,Z1884⟩,⟨Z2645,(R Z5764 u96 96),Z2645,Z2645⟩,⟨Z3528,(R Z7174 u16 16),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R Z7294 u16 16),(R u65 Z26 65)⟩,⟨Z971,(R Z4572 u96 96),Z971,Z971⟩,⟨Z1959,(R Z5217 u86 86),Z1959,Z1959⟩,⟨Z2673,Z5792,Z2673,Z2673⟩⟩,⟨⟨Z189,Z3767,(R Z7378 u16 16),Z189⟩,⟨Z1096,(R Z4744 u8 8),Z1096,Z1096⟩,⟨Z2088,(R (R Z5325 u86 86) u126 126),Z2088,Z2088⟩,⟨Z2843,(R Z6248 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z400,(R Z4024 u8 8),Z7508,Z400⟩,⟨(R Z1383 u31 31),(R Z4871 u8 8),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2310 45),(R (R Z5468 u86 86) u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,(R Z6774 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4288,Z7760,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u42 Z1742 42),(R (R Z4977 u87 87) u126 126),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u113 Z2514 113),(R (R Z5584 u87 87) u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,Z6947,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R Z7313 u16 16),(R u65 Z63 65)⟩,⟨Z997,(R Z4616 u126 126),Z997,Z997⟩,⟨Z1992,Z5253,Z1992,Z1992⟩,⟨(R u113 Z2714 113),(R Z5830 u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R (R Z7396 u16 16) u64 64),(R u65 Z233 65)⟩,⟨Z1155,(R (R Z4782 u8 8) u126 126),Z1155,Z1155⟩,⟨(R u42 (R Z2176 u41 41) 42),(R Z5375 u96 96),(R u42 (R Z2176 u41 41) 42),(R u42 (R Z2176 u41 41) 42)⟩,⟨Z2871,Z6304,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z486 78),(R Z4084 u96 96),Z7573,(R u78 Z486 78)⟩,⟨Z1413,(R Z4895 u8 8),Z1413,Z1413⟩,⟨(R u109 Z2328 109),(R (R Z5486 u86 86) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3100,Z6806,Z3100,Z3100⟩⟩,⟨⟨(R Z746 u16 16),(R Z4352 u86 86),(R Z7829 u64 64),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5018 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),Z5683,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,Z6997,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R (R Z7331 u16 16) u64 64),(R u65 Z118 65)⟩,⟨Z1019,(R Z4666 u126 126),Z1019,Z1019⟩,⟨Z2043,Z5282,Z2043,Z2043⟩,⟨(R Z2781 u126 126),Z5865,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z318,Z3874,(R Z7426 u31 31),Z318⟩,⟨Z1212,(R (R Z4808 u8 8) u86 86),Z1212,Z1212⟩,⟨(R u107 Z2232 107),Z5398,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2888,Z6476,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z548 107),Z4117,Z7618,(R u107 Z548 107)⟩,⟨Z1448,Z4932,Z1448,Z1448⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5508 u86 86) u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6860 u31 31),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z810,(R Z4404 u87 87),Z810,Z810⟩,⟨Z1867,Z5037,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R Z5705 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,Z7072,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3718,(R Z7350 u16 16),(R Z166 u8 8)⟩,⟨Z1036,(R Z4714 u126 126),Z1036,Z1036⟩,⟨Z2070,Z5306,Z2070,Z2070⟩,⟨Z2809,Z6054,Z2809,Z2809⟩⟩,⟨⟨Z380,(R Z3976 u8 8),Z7469,Z380⟩,⟨(R Z1306 u93 93),(R Z4841 u8 8),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2248 43),(R (R Z5427 u86 86) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,(R Z6712 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),Z4228,(R Z7672 u64 64),(R Z590 u16 16)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z4954 u86 86),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2484,(R Z5556 u87 87),Z2484,Z2484⟩,⟨Z3258,(R Z6919 u16 16),Z3258,Z3258⟩⟩,⟨⟨(R Z904 u26 26),Z4500,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1888,(R Z5194 u87 87),Z1888,Z1888⟩,⟨Z2649,(R Z5769 u96 96),Z2649,Z2649⟩,⟨Z3540,(R Z7178 u16 16),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3553,(R Z7185 u16 16),(R u1 Z7 1)⟩,⟨(R u90 Z923 90),(R Z4554 u96 96),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1913,Z5203,Z1913,Z1913⟩,⟨Z2654,(R Z5779 u96 96),Z2654,Z2654⟩⟩,⟨⟨Z175,Z3735,(R Z7356 u16 16),Z175⟩,⟨Z1041,(R Z4724 u126 126),Z1041,Z1041⟩,⟨Z2077,Z5311,Z2077,Z2077⟩,⟨Z2819,Z6110,Z2819,Z2819⟩⟩,⟨⟨Z386,(R (R Z3992 u8 8) u86 86),(R Z7485 u64 64),Z386⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R Z4847 u8 8) u126 126),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z2273 107),(R Z5445 u86 86),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3016 43),Z6743,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z613,Z4244,Z7683,Z613⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z4961 u86 86),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2496 49),(R (R Z5564 u87 87) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3295,(R Z6925 u16 16),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7300 u16 16),(R u65 Z32 65)⟩,⟨(R Z985 u87 87),(R (R Z4582 u96 96) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1968,(R (R Z5225 u87 87) u96 96),Z1968,Z1968⟩,⟨Z2678,(R Z5809 u126 126),Z2678,Z2678⟩⟩,⟨⟨Z194,Z3797,(R Z7384 u16 16),Z194⟩,⟨Z1105,(R Z4750 u8 8),Z1105,Z1105⟩,⟨Z2093,(R Z5336 u87 87),Z2093,Z2093⟩,⟨Z2853,(R (R Z6264 u16 16) u31 31),Z2853,Z2853⟩⟩,⟨⟨Z405,(R (R Z4044 u8 8) u126 126),Z7526,Z405⟩,⟨Z1393,(R Z4878 u8 8),Z1393,Z1393⟩,⟨(R u109 Z2315 109),(R Z5473 u86 86),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3076,Z6781,Z3076,Z3076⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z4308 u126 126),(R Z7799 u31 31),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1770,Z4995,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R Z5665 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3327,Z6967,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R (R Z7319 u16 16) u64 64),(R u65 Z70 65)⟩,⟨Z1002,Z4636,Z1002,Z1002⟩,⟨Z2006,(R Z5268 u96 96),Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R Z5835 u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3854,Z7408,(R (R Z268 u8 8) u14 14)⟩,⟨Z1167,(R Z4790 u8 8),Z1167,Z1167⟩,⟨(R u43 Z2214 43),(R Z5381 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,Z6334,Z2876,Z2876⟩⟩,⟨⟨(R u90 Z499 90),Z4102,Z7590,(R u90 Z499 90)⟩,⟨Z1422,(R Z4900 u8 8),Z1422,Z1422⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z5492 u86 86) u126 126),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3105,(R Z6817 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z758,(R (R Z4362 u86 86) u126 126),(R Z7848 u64 64),Z758⟩,⟨Z1847,Z5024,Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z5689,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3417,(R Z7036 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R Z7337 u16 16),Z139⟩,⟨Z1025,Z4694,Z1025,Z1025⟩,⟨Z2049,Z5288,Z2049,Z2049⟩,⟨(R (R Z2786 u86 86) u126 126),Z5870,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z331,Z3879,(R Z7433 u64 64),Z331⟩,⟨(R Z1227 u8 8),(R (R Z4814 u8 8) u87 87),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2237 107),Z5412,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R Z6504 u31 31),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R Z4193 u86 86),Z7628,(R u107 Z558 107)⟩,⟨Z1459,(R Z4937 u86 86),Z1459,Z1459⟩,⟨(R Z2457 u16 16),(R (R Z5542 u87 87) u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6871,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z821,(R (R Z4416 u87 87) u126 126),Z821,Z821⟩,⟨Z1876,Z5047,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z5756 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3496,Z7114,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3561,(R Z7230 u31 31),(R u1 Z18 1)⟩,⟨Z941,(R Z4560 u96 96),Z941,Z941⟩,⟨(R u109 Z1931 109),Z5207,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2663,(R Z5783 u96 96),Z2663,Z2663⟩⟩,⟨⟨Z181,Z3759,(R (R Z7361 u16 16) u64 64),Z181⟩,⟨(R u29 Z1057 29),(R Z4734 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2081,(R (R Z5317 u86 86) u96 96),Z2081,Z2081⟩,⟨(R Z2835 u87 87),(R Z6204 u31 31),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z392,(R Z4004 u8 8),Z7494,Z392⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R Z4861 u8 8) u96 96),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u107 Z2277 107),(R Z5450 u86 86),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3035 107),(R Z6765 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z617,Z4252,(R Z7742 u31 31),Z617⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4965 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R Z5577 u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3312 u96 96) u126 126),Z6933,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7304 u16 16),(R u1 Z38 1)⟩,⟨Z990,Z4596,Z990,Z990⟩,⟨Z1979,(R Z5231 u87 87),Z1979,Z1979⟩,⟨(R u49 Z2682 49),(R Z5814 u126 126),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3811,(R Z7388 u16 16),(R u1 Z213 1)⟩,⟨Z1114,(R (R Z4774 u8 8) u96 96),Z1114,Z1114⟩,⟨Z2098,Z5358,Z2098,Z2098⟩,⟨Z2863,(R Z6278 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z440 65),Z4060,Z7552,(R u65 Z440 65)⟩,⟨Z1398,(R Z4882 u8 8),Z1398,Z1398⟩,⟨(R u109 Z2320 109),(R Z5478 u86 86),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,Z6790,Z3087,Z3087⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R Z4330 u86 86) u96 96),(R (R Z7814 u31 31) u64 64),(R u94 (R u78 Z711 78) 94)⟩,⟨(R Z1781 u106 106),(R Z5000 u126 126),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2525 49),(R (R Z5670 u96 96) u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,(R (R Z7324 u16 16) u31 31),(R u1 Z89 1)⟩,⟨Z1006,(R Z4644 u126 126),Z1006,Z1006⟩,⟨Z2018,(R Z5273 u96 96),Z2018,Z2018⟩,⟨Z2749,(R Z5845 u126 126),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z282 78),Z3861,(R Z7415 u31 31),(R u78 Z282 78)⟩,⟨Z1201,(R (R Z4797 u8 8) u126 126),Z1201,Z1201⟩,⟨(R u43 Z2224 43),Z5386,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2880,(R Z6400 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u43 Z522 43),Z4108,(R Z7608 u31 31),(R u43 Z522 43)⟩,⟨Z1432,Z4921,Z1432,Z1432⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5501 u86 86) u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6833,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z774,(R Z4376 u87 87),Z774,Z774⟩,⟨Z1856,Z5028,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z5698,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3437,(R Z7055 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z155,Z3691,(R Z7341 u16 16),Z155⟩,⟨Z1029,Z4700,Z1029,Z1029⟩,⟨Z2054,Z5293,Z2054,Z2054⟩,⟨Z2795,(R Z6000 u31 31),Z2795,Z2795⟩⟩,⟨⟨Z344,Z3883,Z7450,Z344⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R Z4821 u8 8) u87 87),(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2241 107),(R Z5417 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2957,Z6554,Z2957,Z2957⟩⟩,⟨⟨Z568,(R Z4200 u87 87),Z7647,Z568⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),Z4943,(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,⟨Z2475,(R (R Z5547 u87 87) u96 96),Z2475,Z2475⟩,⟨Z3239,Z6875,Z3239,Z3239⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4478,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1880,Z5051,Z1880,Z1880⟩,⟨Z2633,(R Z5760 u96 96),Z2633,Z2633⟩,⟨Z3517,Z7163,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R (R Z7271 u31 31) u64 64),(R u65 Z23 65)⟩,⟨Z959,(R Z4569 u96 96),Z959,Z959⟩,⟨Z1949,(R Z5213 u86 86),Z1949,Z1949⟩,⟨Z2669,(R Z5787 u96 96),Z2669,Z2669⟩⟩,⟨⟨Z186,Z3763,(R (R Z7374 u16 16) u31 31),Z186⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z4741 u8 8) u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2085,(R Z5322 u86 86),Z2085,Z2085⟩,⟨(R Z2839 u87 87),(R Z6242 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z396,(R Z4016 u8 8),Z7502,Z396⟩,⟨Z1360,(R (R (R Z4866 u8 8) u96 96) u126 126),Z1360,Z1360⟩,⟨(R u45 Z2301 45),(R (R Z5464 u86 86) u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R Z6769 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4274 u96 96),Z7748,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4974 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z5581 u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6940,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z7308 u16 16),(R u1 Z43 1)⟩,⟨Z994,Z4610,Z994,Z994⟩,⟨Z1989,(R Z5248 u96 96),Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z5822,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R Z7392 u16 16),(R u65 Z227 65)⟩,⟨Z1151,(R Z4779 u8 8),Z1151,Z1151⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5362,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R (R Z6290 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u42 Z463 42),(R Z4068 u87 87),(R Z7570 u31 31),(R u42 Z463 42)⟩,⟨Z1410,(R (R Z4887 u8 8) u126 126),Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R Z5483 u86 86),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,Z6800,Z3096,Z3096⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4340 u86 86),Z7821,(R u94 (R u78 Z717 78) 94)⟩,⟨Z1807,(R Z5014 u96 96),Z1807,Z1807⟩,⟨(R u49 Z2529 49),(R Z5678 u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,(R Z6981 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3674,(R Z7328 u16 16),(R u65 Z115 65)⟩,⟨Z1016,Z4660,Z1016,Z1016⟩,⟨Z2025,Z5277,Z2025,Z2025⟩,⟨Z2757,(R Z5852 u126 126),Z2757,Z2757⟩⟩,⟨⟨Z300,Z3866,Z7421,Z300⟩,⟨Z1206,(R (R Z4804 u8 8) u86 86),Z1206,Z1206⟩,⟨(R u107 Z2228 107),Z5392,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2884,(R Z6462 u31 31),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z542 107),(R Z4114 u126 126),Z7614,(R u107 Z542 107)⟩,⟨(R u90 Z1442 90),(R Z4927 u96 96),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5505 u86 86),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3179 u64 64),(R Z6847 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4392 u87 87),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1862,Z5033,Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z5702,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,(R (R Z7060 u16 16) u31 31),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3712,(R Z7347 u16 16),(R Z163 u8 8)⟩,⟨Z1033,Z4708,Z1033,Z1033⟩,⟨Z2061,Z5303,Z2061,Z2061⟩,⟨Z2802,Z6012,Z2802,Z2802⟩⟩,⟨⟨(R Z350 u87 87),(R Z3918 u87 87),(R Z7464 u31 31),(R Z350 u87 87)⟩,⟨(R Z1278 u26 26),(R (R Z4825 u8 8) u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (R Z5423 u86 86) u87 87),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨(R u90 Z2976 90),(R Z6620 u31 31),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4216 u96 96),(R Z7663 u31 31),(R Z587 u16 16)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z4950 u126 126),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨Z2481,(R Z5551 u87 87),Z2481,Z2481⟩,⟨Z3246,Z6905,Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4494,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,Z5055,Z1885,Z1885⟩,⟨Z2646,(R Z5765 u96 96),Z2646,Z2646⟩,⟨Z3531,(R Z7175 u16 16),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R Z7295 u16 16),(R u65 Z27 65)⟩,⟨Z972,(R Z4574 u96 96),Z972,Z972⟩,⟨Z1964,(R Z5218 u86 86),Z1964,Z1964⟩,⟨Z2674,(R Z5794 u126 126),Z2674,Z2674⟩⟩,⟨⟨Z190,Z3773,(R Z7379 u16 16),Z190⟩,⟨Z1098,(R Z4746 u8 8),Z1098,Z1098⟩,⟨Z2089,(R Z5326 u86 86),Z2089,Z2089⟩,⟨Z2844,(R Z6250 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z401,(R Z4032 u8 8),Z7509,Z401⟩,⟨(R Z1385 u31 31),(R Z4872 u8 8),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2311 45),(R (R Z5469 u86 86) u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,(R Z6775 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4294,Z7761,(R u109 (R u78 Z653 78) 109)⟩,⟨(R u42 Z1746 42),(R Z4978 u87 87),(R u42 Z1746 42),(R u42 Z1746 42)⟩,⟨(R u113 Z2515 113),(R Z5585 u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,Z6955,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7314 u16 16),(R u65 Z64 65)⟩,⟨Z998,Z4618,Z998,Z998⟩,⟨Z1993,Z5254,Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z5831,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7399,(R u65 Z237 65)⟩,⟨Z1158,(R Z4783 u8 8),Z1158,Z1158⟩,⟨(R u42 (R Z2177 u41 41) 42),(R Z5377 u96 96),(R u42 (R Z2177 u41 41) 42),(R u42 (R Z2177 u41 41) 42)⟩,⟨Z2872,Z6312,Z2872,Z2872⟩⟩,⟨⟨(R u90 Z488 90),Z4088,Z7574,(R u90 Z488 90)⟩,⟨Z1418,(R (R Z4896 u8 8) u126 126),Z1418,Z1418⟩,⟨Z2329,(R Z5487 u86 86),Z2329,Z2329⟩,⟨Z3101,Z6808,Z3101,Z3101⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4354 u86 86),Z7833,(R (R Z747 u16 16) u31 31)⟩,⟨Z1833,(R (R Z5019 u96 96) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z5684,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3378,(R Z7012 u31 31),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7332 u16 16),(R u65 Z126 65)⟩,⟨Z1020,(R Z4668 u126 126),Z1020,Z1020⟩,⟨Z2044,(R Z5283 u126 126),Z2044,Z2044⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z5866 u126 126),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z320,Z3875,Z7428,Z320⟩,⟨Z1214,(R (R Z4809 u8 8) u86 86),Z1214,Z1214⟩,⟨(R u107 Z2233 107),(R Z5401 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,Z6478,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z551 107),Z4119,Z7623,(R u107 Z551 107)⟩,⟨Z1449,Z4933,Z1449,Z1449⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5522 u87 87) u96 96),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3183 u30 30),Z6863,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z812,(R Z4408 u87 87),Z812,Z812⟩,⟨Z1869,Z5038,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z5706,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R Z7074 u31 31),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3719,(R Z7351 u16 16),(R Z167 u8 8)⟩,⟨Z1037,(R Z4716 u126 126),Z1037,Z1037⟩,⟨(R Z2072 u8 8),Z5307,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2810,(R Z6070 u31 31),Z2810,Z2810⟩⟩,⟨⟨Z382,(R Z3984 u8 8),Z7474,Z382⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z4842 u8 8),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u43 Z2249 43),(R (R Z5428 u86 86) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3002 43),(R Z6715 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4234,Z7674,(R Z591 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z4956 u86 86) u96 96),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2485,(R (R Z5557 u87 87) u126 126),Z2485,Z2485⟩,⟨Z3260,(R Z6920 u16 16),Z3260,Z3260⟩⟩,⟨⟨(R Z905 u26 26),Z4504,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1889,Z5196,Z1889,Z1889⟩,⟨Z2650,(R Z5770 u96 96),Z2650,Z2650⟩,⟨Z3542,(R Z7181 u16 16),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3555,(R Z7186 u16 16),(R u1 Z8 1)⟩,⟨(R u90 Z924 90),(R Z4556 u96 96),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u109 Z1918 109),Z5204,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2659,(R Z5780 u96 96),Z2659,Z2659⟩⟩,⟨⟨Z176,Z3739,(R Z7357 u16 16),Z176⟩,⟨Z1042,Z4728,Z1042,Z1042⟩,⟨Z2078,(R Z5312 u126 126),Z2078,Z2078⟩,⟨Z2821,(R Z6140 u31 31),Z2821,Z2821⟩⟩,⟨⟨Z387,(R (R Z3993 u8 8) u87 87),(R Z7488 u64 64),Z387⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z4848 u8 8),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2274 107),(R Z5446 u86 86),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3018 43),(R Z6748 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z614,(R Z4246 u126 126),(R Z7684 u64 64),Z614⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z4962 u86 86),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2502 49),(R Z5565 u87 87),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3296,(R Z6927 u16 16),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7301 u16 16),(R u65 Z34 65)⟩,⟨Z986,(R (R Z4584 u96 96) u126 126),Z986,Z986⟩,⟨Z1969,(R Z5227 u87 87),Z1969,Z1969⟩,⟨Z2679,Z5811,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R Z7385 u16 16),(R u1 Z195 1)⟩,⟨Z1107,(R Z4768 u8 8),Z1107,Z1107⟩,⟨Z2094,(R Z5337 u87 87),Z2094,Z2094⟩,⟨Z2856,(R Z6266 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z406,(R Z4048 u8 8),(R Z7530 u64 64),Z406⟩,⟨Z1394,(R Z4879 u8 8),Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R Z5474 u86 86),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R Z6785 u31 31),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4312,(R Z7805 u31 31),(R u94 (R u78 Z703 78) 94)⟩,⟨(R Z1778 u106 106),Z4997,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2521 113),(R Z5667 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3328,(R Z6970 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R Z7320 u16 16),(R u65 Z71 65)⟩,⟨Z1003,Z4638,Z1003,Z1003⟩,⟨Z2012,(R Z5269 u96 96),Z2012,Z2012⟩,⟨Z2734,Z5836,Z2734,Z2734⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3858,(R Z7410 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1169 u31 31),(R Z4792 u8 8),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u43 Z2221 43),Z5382,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2877,(R Z6348 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4103,Z7592,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1423,(R (R Z4901 u8 8) u126 126),Z1423,Z1423⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z5493 u86 86),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R u45 Z3108 45),Z6823,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z767,(R (R Z4364 u86 86) u126 126),(R Z7851 u64 64),Z767⟩,⟨Z1849,Z5025,Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z5690,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3432,(R Z7037 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3688,(R Z7338 u16 16),Z141⟩,⟨Z1026,Z4695,Z1026,Z1026⟩,⟨Z2050,Z5289,Z2050,Z2050⟩,⟨Z2787,(R Z5871 u126 126),Z2787,Z2787⟩⟩,⟨⟨Z333,Z3880,Z7447,Z333⟩,⟨Z1246,(R (R (R Z4816 u8 8) u87 87) u96 96),Z1246,Z1246⟩,⟨(R u107 Z2238 107),(R Z5413 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z6532 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z559,(R Z4194 u86 86),(R Z7632 u64 64),Z559⟩,⟨(R Z1464 u96 96),(R Z4938 u87 87),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5543 u87 87) u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3236 u31 31) u64 64),Z6872,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨(R Z828 u96 96),(R Z4420 u87 87),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1877,Z5048,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R Z5757 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3498,(R Z7129 u31 31),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7233,(R u65 Z19 65)⟩,⟨Z953,(R Z4562 u96 96),Z953,Z953⟩,⟨Z1939,(R (R Z5208 u86 86) u87 87),Z1939,Z1939⟩,⟨Z2665,(R (R Z5784 u96 96) u126 126),Z2665,Z2665⟩⟩,⟨⟨Z182,Z3760,(R (R Z7370 u16 16) u31 31),Z182⟩,⟨Z1065,(R (R Z4736 u8 8) u86 86),Z1065,Z1065⟩,⟨Z2082,(R Z5318 u86 86),Z2082,Z2082⟩,⟨(R Z2836 u87 87),(R Z6232 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z393,(R (R Z4009 u8 8) u96 96),Z7495,Z393⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (R Z4863 u8 8) u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u107 Z2278 107),(R Z5451 u86 86),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3037 107),(R Z6766 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,(R Z4254 u86 86),(R Z7744 u31 31),Z618⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4969 u87 87) u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),(R Z5578 u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3313 u96 96) u126 126),Z6934,(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7305 u16 16),(R u1 Z39 1)⟩,⟨Z991,Z4602,Z991,Z991⟩,⟨Z1982,(R Z5232 u87 87),Z1982,Z1982⟩,⟨(R u49 Z2687 49),Z5815,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R Z7389 u16 16),(R u65 Z221 65)⟩,⟨(R Z1116 u30 30),(R Z4775 u8 8),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2099,Z5359,Z2099,Z2099⟩,⟨(R Z2864 u64 64),(R Z6280 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4062 u86 86),(R Z7556 u64 64),(R u65 Z446 65)⟩,⟨Z1407,(R Z4884 u8 8),Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R (R Z5479 u86 86) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,(R Z6792 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R Z4331 u86 86) u96 96),(R (R Z7816 u31 31) u64 64),(R u94 (R u78 Z713 78) 94)⟩,⟨(R Z1782 u106 106),Z5001,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2526 49),(R Z5671 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,Z6978,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R Z7325 u16 16),(R u1 Z91 1)⟩,⟨Z1007,Z4646,Z1007,Z1007⟩,⟨Z2020,(R Z5274 u96 96),Z2020,Z2020⟩,⟨Z2750,Z5847,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z284 78),Z3862,Z7417,(R u78 Z284 78)⟩,⟨Z1202,(R (R (R Z4799 u8 8) u86 86) u87 87),Z1202,Z1202⟩,⟨(R u43 (R Z2225 u41 41) 43),Z5387,(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨Z2881,(R Z6420 u31 31),Z2881,Z2881⟩⟩,⟨⟨(R u43 Z525 43),Z4110,(R (R Z7611 u31 31) u64 64),(R u43 Z525 43)⟩,⟨Z1433,(R Z4922 u86 86),Z1433,Z1433⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5502 u86 86),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3143 109),Z6842,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z775,(R (R Z4382 u87 87) u96 96),Z775,Z775⟩,⟨Z1858,Z5029,Z1858,Z1858⟩,⟨Z2575,Z5699,Z2575,Z2575⟩,⟨Z3439,(R Z7056 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z156,Z3707,(R (R Z7342 u16 16) u64 64),Z156⟩,⟨Z1030,(R Z4702 u126 126),Z1030,Z1030⟩,⟨Z2055,Z5294,Z2055,Z2055⟩,⟨Z2796,Z6006,Z2796,Z2796⟩⟩,⟨⟨(R Z347 u87 87),Z3884,(R Z7452 u64 64),(R Z347 u87 87)⟩,⟨(R (R Z1253 u86 86) u96 96),(R (R Z4822 u8 8) u87 87),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2242,(R (R Z5419 u86 86) u87 87),Z2242,Z2242⟩,⟨(R u42 Z2958 42),(R Z6608 u31 31),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z573,Z4206,Z7648,Z573⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),Z4947,(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,⟨Z2478,(R (R Z5548 u87 87) u96 96),Z2478,Z2478⟩,⟨Z3241,Z6876,Z3241,Z3241⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4480,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1882,(R Z5052 u126 126),Z1882,Z1882⟩,⟨Z2639,(R Z5761 u96 96),Z2639,Z2639⟩,⟨Z3519,Z7165,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R Z7286 u64 64),(R u65 Z24 65)⟩,⟨Z960,(R Z4570 u96 96),Z960,Z960⟩,⟨Z1950,(R Z5214 u86 86),Z1950,Z1950⟩,⟨Z2671,(R (R Z5788 u96 96) u126 126),Z2671,Z2671⟩⟩,⟨⟨Z187,Z3764,(R (R (R Z7376 u16 16) u31 31) u64 64),Z187⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4742 u8 8),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2086,(R Z5323 u86 86),Z2086,Z2086⟩,⟨Z2840,(R Z6244 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z398,(R Z4018 u8 8),(R Z7504 u31 31),Z398⟩,⟨Z1362,(R (R Z4867 u8 8) u96 96),Z1362,Z1362⟩,⟨(R u45 Z2305 45),(R (R Z5465 u86 86) u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u107 Z3045 107),(R Z6772 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4276 u96 96),(R Z7753 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4975 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z5582 u87 87) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,Z6942,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z7309 u16 16),(R u1 Z44 1)⟩,⟨Z995,Z4612,Z995,Z995⟩,⟨Z1990,Z5249,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z5828,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3827,(R Z7393 u16 16),(R u65 Z231 65)⟩,⟨Z1152,(R Z4780 u8 8),Z1152,Z1152⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5373 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2868,(R (R Z6292 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u42 Z474 42),Z4076,Z7571,(R u42 Z474 42)⟩,⟨Z1411,(R Z4888 u8 8),Z1411,Z1411⟩,⟨(R u109 Z2326 109),(R Z5484 u86 86),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3098,Z6801,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z719 78),(R Z4344 u86 86),Z7823,(R u78 Z719 78)⟩,⟨(R u107 Z1815 107),(R Z5016 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z5679,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R Z6993 u31 31),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R Z7329 u16 16),(R u65 Z116 65)⟩,⟨Z1017,Z4662,Z1017,Z1017⟩,⟨Z2032,Z5280,Z2032,Z2032⟩,⟨Z2763,Z5863,Z2763,Z2763⟩⟩,⟨⟨Z314,Z3868,(R Z7422 u64 64),Z314⟩,⟨Z1208,(R (R Z4805 u8 8) u86 86),Z1208,Z1208⟩,⟨(R u107 Z2229 107),(R Z5395 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,(R Z6464 u31 31),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z545 107),(R Z4115 u126 126),Z7615,(R u107 Z545 107)⟩,⟨(R u90 Z1443 90),Z4928,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5506 u86 86) u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6857 u31 31),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4396 u87 87),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1863,(R Z5034 u126 126),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R Z5703 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,(R Z7066 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3713,(R Z7348 u16 16),(R Z164 u8 8)⟩,⟨Z1034,Z4710,Z1034,Z1034⟩,⟨Z2063,Z5304,Z2063,Z2063⟩,⟨Z2805,(R Z6028 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R Z351 u87 87),Z3926,(R Z7465 u31 31),(R Z351 u87 87)⟩,⟨(R u90 Z1283 90),(R (R Z4839 u8 8) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 (R u42 Z2246 42) 43),(R (R Z5424 u86 86) u87 87),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨(R u90 Z2987 90),(R (R Z6626 u31 31) u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z588 u16 16),Z4220,(R Z7665 u31 31),(R Z588 u16 16)⟩,⟨(R (R Z1621 u93 93) u96 96),Z4951,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2482,(R Z5552 u87 87),Z2482,Z2482⟩,⟨Z3250,(R Z6917 u16 16),Z3250,Z3250⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,(R Z5056 u126 126),Z1886,Z1886⟩,⟨Z2647,(R (R Z5766 u96 96) u126 126),Z2647,Z2647⟩,⟨Z3536,(R Z7176 u16 16),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7296 u16 16),(R u65 Z28 65)⟩,⟨Z982,(R Z4576 u96 96),Z982,Z982⟩,⟨Z1965,(R Z5219 u86 86),Z1965,Z1965⟩,⟨Z2675,Z5795,Z2675,Z2675⟩⟩,⟨⟨Z191,Z3774,(R Z7381 u16 16),Z191⟩,⟨Z1099,(R Z4747 u8 8),Z1099,Z1099⟩,⟨Z2090,(R Z5328 u87 87),Z2090,Z2090⟩,⟨Z2846,(R Z6252 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z402,(R Z4036 u8 8),Z7510,Z402⟩,⟨Z1387,(R Z4873 u8 8),Z1387,Z1387⟩,⟨(R u45 (R Z2312 u41 41) 45),(R (R Z5470 u86 86) u96 96),(R u45 (R Z2312 u41 41) 45),(R u45 (R Z2312 u41 41) 45)⟩,⟨(R Z3073 u64 64),(R Z6777 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4296,(R Z7762 u64 64),(R u109 Z657 109)⟩,⟨(R u42 Z1749 42),(R Z4992 u96 96),(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R u113 Z2516 113),(R (R Z5586 u87 87) u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3321,Z6959,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7315 u16 16),(R u65 Z65 65)⟩,⟨Z999,Z4620,Z999,Z999⟩,⟨Z1994,Z5255,Z1994,Z1994⟩,⟨(R u113 Z2719 113),Z5832,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,Z7401,(R u65 Z239 65)⟩,⟨Z1160,(R (R Z4784 u8 8) u86 86),Z1160,Z1160⟩,⟨(R u42 (R Z2178 u41 41) 42),(R Z5378 u96 96),(R u42 (R Z2178 u41 41) 42),(R u42 (R Z2178 u41 41) 42)⟩,⟨Z2873,(R Z6320 u31 31),Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4092,Z7576,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1419,(R Z4897 u8 8),Z1419,Z1419⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z5489 u86 86),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3102,(R Z6810 u31 31),Z3102,Z3102⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4356 u86 86),Z7834,(R (R Z748 u16 16) u31 31)⟩,⟨Z1837,(R Z5020 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z5685 u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3390,Z7023,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7333 u16 16),(R u65 Z127 65)⟩,⟨Z1021,Z4670,Z1021,Z1021⟩,⟨Z2046,Z5284,Z2046,Z2046⟩,⟨(R Z2783 u86 86),Z5867,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z323 u8 8),Z3876,Z7429,(R Z323 u8 8)⟩,⟨Z1216,(R (R Z4810 u8 8) u86 86),Z1216,Z1216⟩,⟨(R u107 Z2234 107),Z5408,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),Z6482,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4120,Z7624,(R u107 Z554 107)⟩,⟨(R u90 Z1453 90),Z4934,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5527 u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6864,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4410 u87 87),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1870,Z5039,Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R Z5707 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,Z7076,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z172,Z3721,(R (R Z7352 u16 16) u64 64),Z172⟩,⟨Z1038,Z4718,Z1038,Z1038⟩,⟨(R Z2074 u8 8),(R Z5308 u126 126),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2815,(R Z6072 u31 31),Z2815,Z2815⟩⟩,⟨⟨Z383,(R (R Z3989 u8 8) u86 86),Z7476,Z383⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z4844 u8 8),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u43 Z2250 43),(R (R (R Z5429 u86 86) u87 87) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3005 43),Z6725,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z599,Z4236,(R Z7677 u64 64),Z599⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z4957 u86 86),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨Z2486,(R Z5558 u87 87),Z2486,Z2486⟩,⟨Z3261,(R Z6921 u16 16),Z3261,Z3261⟩⟩,⟨⟨Z906,(R Z4506 u126 126),Z906,Z906⟩,⟨Z1890,(R Z5198 u96 96),Z1890,Z1890⟩,⟨Z2651,(R Z5771 u96 96),Z2651,Z2651⟩,⟨Z3543,(R Z7182 u16 16),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3557,(R (R Z7187 u16 16) u64 64),(R u1 Z9 1)⟩,⟨(R Z932 u86 86),(R Z4558 u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u109 Z1924 109),Z5205,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2661,(R (R Z5781 u96 96) u126 126),Z2661,Z2661⟩⟩,⟨⟨Z178,Z3756,(R Z7358 u16 16),Z178⟩,⟨(R u29 Z1044 29),(R Z4730 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2079,(R (R Z5313 u86 86) u87 87),Z2079,Z2079⟩,⟨Z2827,(R Z6170 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z389,(R (R Z3995 u8 8) u87 87),Z7489,Z389⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (R Z4859 u8 8) u96 96),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2275 107),(R Z5447 u86 86),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3031 107),Z6758,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z615,(R Z4248 u126 126),(R Z7687 u64 64),Z615⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z4963 u86 86),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z5567 u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3298,(R Z6928 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7302 u16 16),(R u1 Z36 1)⟩,⟨(R Z988 u87 87),(R Z4588 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1973,(R Z5228 u87 87),Z1973,Z1973⟩,⟨Z2680,(R Z5812 u126 126),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R Z7386 u16 16),(R u1 Z206 1)⟩,⟨Z1108,(R (R Z4769 u8 8) u86 86),Z1108,Z1108⟩,⟨Z2095,(R (R Z5338 u87 87) u126 126),Z2095,Z2095⟩,⟨(R Z2861 u64 64),(R Z6268 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4054,(R (R Z7545 u31 31) u64 64),(R u1 Z414 1)⟩,⟨Z1395,(R Z4880 u8 8),Z1395,Z1395⟩,⟨(R u109 Z2317 109),(R Z5476 u86 86),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),Z6787,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R Z4324 u86 86),(R Z7809 u31 31),(R u94 (R u78 Z705 78) 94)⟩,⟨(R Z1779 u106 106),Z4998,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2523 49),(R Z5668 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,(R Z6974 u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3654,(R Z7321 u16 16),Z87⟩,⟨Z1004,Z4640,Z1004,Z1004⟩,⟨Z2015,(R Z5270 u96 96),Z2015,Z2015⟩,⟨Z2743,(R Z5837 u126 126),Z2743,Z2743⟩⟩,⟨⟨(R u78 Z275 78),Z3859,Z7411,(R u78 Z275 78)⟩,⟨(R Z1170 u31 31),(R Z4794 u8 8),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨(R u43 Z2222 43),Z5383,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,Z6354,Z2878,Z2878⟩⟩,⟨⟨Z512,Z4104,Z7593,Z512⟩,⟨Z1430,(R Z4902 u8 8),Z1430,Z1430⟩,⟨(R u45 Z2337 45),(R Z5499 u86 86),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6824,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z772,(R Z4366 u86 86),Z772,Z772⟩,⟨Z1850,Z5026,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z5691 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3433,(R Z7053 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z149,Z3689,(R Z7339 u16 16),Z149⟩,⟨Z1027,Z4696,Z1027,Z1027⟩,⟨Z2051,(R Z5290 u126 126),Z2051,Z2051⟩,⟨Z2791,(R Z5872 u126 126),Z2791,Z2791⟩⟩,⟨⟨Z335,Z3881,Z7448,Z335⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R Z4818 u8 8) u87 87),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2239 107),(R Z5415 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2947,(R Z6540 u31 31),Z2947,Z2947⟩⟩,⟨⟨Z565,(R Z4195 u86 86),Z7639,Z565⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),Z4940,(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R (R u29 Z1487 29) u30 30) u31 31)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5544 u87 87) u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3237 u31 31),(R Z6873 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4474 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1878,(R Z5049 u126 126),Z1878,Z1878⟩,⟨Z2626,(R Z5758 u96 96),Z2626,Z2626⟩,⟨Z3500,Z7153,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7234,(R u65 Z20 65)⟩,⟨Z957,(R Z4563 u96 96),Z957,Z957⟩,⟨Z1943,(R Z5210 u86 86),Z1943,Z1943⟩,⟨Z2667,(R Z5785 u96 96),Z2667,Z2667⟩⟩,⟨⟨Z184,Z3761,(R (R Z7372 u16 16) u31 31),Z184⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z4737 u8 8) u87 87),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2083,(R Z5319 u86 86),Z2083,Z2083⟩,⟨(R Z2837 u87 87),(R Z6234 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z394,(R (R Z4010 u8 8) u96 96),Z7497,Z394⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z4864 u8 8) u96 96),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u45 Z2299 45),(R (R Z5452 u86 86) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R Z6767 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4256 u86 86),(R Z7745 u31 31),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4970 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z5579 u87 87) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3314 u96 96) u126 126),Z6936,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R (R Z7306 u16 16) u64 64),(R u1 Z40 1)⟩,⟨Z992,Z4604,Z992,Z992⟩,⟨Z1985,(R (R Z5233 u87 87) u126 126),Z1985,Z1985⟩,⟨(R u49 Z2688 49),(R Z5816 u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R Z7390 u16 16),(R u65 Z225 65)⟩,⟨(R Z1117 u30 30),(R Z4776 u8 8),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2100,Z5360,Z2100,Z2100⟩,⟨(R Z2865 u64 64),(R Z6286 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z455,(R Z4064 u86 86),Z7558,Z455⟩,⟨Z1408,(R Z4885 u8 8),Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R Z5480 u86 86),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3090,Z6793,Z3090,Z3090⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z4332 u86 86) u96 96),(R (R Z7817 u31 31) u64 64),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1784,(R Z5012 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5676,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,Z6979,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R Z7326 u16 16),(R u1 Z100 1)⟩,⟨Z1008,Z4648,Z1008,Z1008⟩,⟨Z2021,(R (R Z5275 u96 96) u126 126),Z2021,Z2021⟩,⟨Z2754,(R Z5848 u126 126),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z288 78),Z3863,Z7419,(R u78 Z288 78)⟩,⟨Z1203,(R (R Z4801 u8 8) u86 86),Z1203,Z1203⟩,⟨(R u107 Z2226 107),(R Z5388 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,Z6454,Z2882,Z2882⟩⟩,⟨⟨(R u43 Z530 43),Z4111,Z7612,(R u43 Z530 43)⟩,⟨(R Z1437 u26 26),(R Z4923 u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5503 u86 86),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),Z6843,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z776,(R (R Z4384 u87 87) u96 96),Z776,Z776⟩,⟨Z1859,Z5031,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z5700 u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z7057 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3708,(R Z7343 u16 16),Z161⟩,⟨Z1031,(R Z4704 u126 126),Z1031,Z1031⟩,⟨Z2057,Z5295,Z2057,Z2057⟩,⟨Z2797,Z6007,Z2797,Z2797⟩⟩,⟨⟨Z348,Z3885,(R Z7462 u31 31),Z348⟩,⟨Z1254,(R (R Z4823 u8 8) u87 87),Z1254,Z1254⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R (R Z5421 u86 86) u87 87) u96 96),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨(R u42 Z2963 42),(R Z6612 u31 31),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z579,Z4208,(R Z7651 u64 64),Z579⟩,⟨Z1617,Z4948,Z1617,Z1617⟩,⟨Z2479,(R (R (R Z5549 u87 87) u96 96) u126 126),Z2479,Z2479⟩,⟨Z3242,Z6889,Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4484,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,Z5053,Z1883,Z1883⟩,⟨Z2642,(R Z5763 u96 96),Z2642,Z2642⟩,⟨Z3521,(R Z7173 u16 16),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R Z7293 u16 16),(R u65 Z25 65)⟩,⟨Z970,(R Z4571 u96 96),Z970,Z970⟩,⟨Z1955,(R Z5215 u86 86),Z1955,Z1955⟩,⟨Z2672,Z5789,Z2672,Z2672⟩⟩,⟨⟨Z188,Z3765,(R Z7377 u16 16),Z188⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4743 u8 8),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2087,(R Z5324 u86 86),Z2087,Z2087⟩,⟨Z2841,(R Z6246 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z399,(R Z4020 u8 8),Z7507,Z399⟩,⟨Z1364,(R Z4869 u8 8),Z1364,Z1364⟩,⟨(R u45 Z2309 45),(R (R Z5466 u86 86) u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3047,(R Z6773 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4284,Z7755,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1731,(R Z4976 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z5583 u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,(R Z6945 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R Z7310 u16 16),(R u65 Z62 65)⟩,⟨Z996,(R Z4614 u126 126),Z996,Z996⟩,⟨Z1991,Z5250,Z1991,Z1991⟩,⟨(R u113 Z2713 113),Z5829,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R (R Z7394 u16 16) u64 64),(R u65 Z232 65)⟩,⟨Z1154,(R Z4781 u8 8),Z1154,Z1154⟩,⟨(R u42 Z2175 42),(R Z5374 u96 96),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z2870,Z6302,Z2870,Z2870⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4082 u96 96),Z7572,(R (R Z480 u14 14) u26 26)⟩,⟨Z1412,(R Z4894 u8 8),Z1412,Z1412⟩,⟨(R u109 Z2327 109),(R Z5485 u86 86),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3099,Z6803,Z3099,Z3099⟩⟩,⟨⟨Z724,(R Z4350 u86 86),(R Z7826 u64 64),Z724⟩,⟨(R u107 Z1827 107),(R Z5017 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),Z5682,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,Z6995,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R Z7330 u16 16),(R u65 Z117 65)⟩,⟨Z1018,Z4664,Z1018,Z1018⟩,⟨Z2041,Z5281,Z2041,Z2041⟩,⟨Z2772,(R Z5864 u126 126),Z2772,Z2772⟩⟩,⟨⟨Z315,Z3873,Z7424,Z315⟩,⟨Z1210,(R (R Z4806 u8 8) u86 86),Z1210,Z1210⟩,⟨(R u107 Z2230 107),Z5396,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2886,Z6474,Z2886,Z2886⟩⟩,⟨⟨(R u107 Z547 107),(R Z4116 u126 126),(R Z7617 u64 64),(R u107 Z547 107)⟩,⟨Z1447,Z4929,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5507 u86 86),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6858 u31 31),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z808,(R Z4402 u87 87),Z808,Z808⟩,⟨Z1866,Z5035,Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z5704,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3465,Z7068,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z165,Z3716,(R Z7349 u16 16),Z165⟩,⟨Z1035,Z4712,Z1035,Z1035⟩,⟨Z2066,(R Z5305 u126 126),Z2066,Z2066⟩,⟨Z2807,(R Z6040 u16 16),Z2807,Z2807⟩⟩,⟨⟨(R Z352 u87 87),Z3946,(R (R Z7467 u31 31) u64 64),(R Z352 u87 87)⟩,⟨(R u90 Z1284 90),(R Z4840 u8 8),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2247 43),(R (R Z5426 u86 86) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z2993 u106 106) u126 126),(R (R Z6628 u31 31) u64 64),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨Z589,Z4224,Z7669,Z589⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z4952 u86 86) u87 87),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨Z2483,(R Z5554 u87 87),Z2483,Z2483⟩,⟨Z3252,(R Z6918 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z883,Z4498,Z883,Z883⟩,⟨Z1887,(R Z5193 u86 86),Z1887,Z1887⟩,⟨Z2648,(R Z5767 u96 96),Z2648,Z2648⟩,⟨Z3538,(R Z7177 u16 16),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7297 u16 16),(R u65 Z29 65)⟩,⟨(R Z983 u87 87),(R Z4578 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1966,(R (R Z5220 u86 86) u126 126),Z1966,Z1966⟩,⟨Z2676,Z5798,Z2676,Z2676⟩⟩,⟨⟨Z192,Z3793,(R (R Z7382 u16 16) u64 64),Z192⟩,⟨Z1101,(R Z4748 u8 8),Z1101,Z1101⟩,⟨Z2091,(R (R Z5330 u87 87) u96 96),Z2091,Z2091⟩,⟨Z2847,(R Z6255 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z403,(R Z4040 u8 8),(R Z7511 u64 64),Z403⟩,⟨Z1388,(R (R Z4874 u8 8) u126 126),Z1388,Z1388⟩,⟨(R u109 Z2313 109),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3074 u64 64),(R (R Z6778 u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4300,(R Z7765 u64 64),(R u109 Z659 109)⟩,⟨Z1754,Z4993,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z5663 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3322,Z6961,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R Z7316 u16 16),(R u65 Z67 65)⟩,⟨Z1000,Z4624,Z1000,Z1000⟩,⟨Z1995,(R Z5256 u126 126),Z1995,Z1995⟩,⟨(R u113 Z2720 113),(R Z5833 u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,Z3843,Z7405,Z244⟩,⟨Z1161,(R Z4787 u8 8),Z1161,Z1161⟩,⟨(R u43 Z2212 43),(R Z5379 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2874,Z6326,Z2874,Z2874⟩⟩,⟨⟨(R u78 Z496 78),Z4096,(R Z7577 u64 64),(R u78 Z496 78)⟩,⟨Z1420,(R Z4898 u8 8),Z1420,Z1420⟩,⟨(R u45 Z2331 45),(R Z5490 u86 86),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3103,Z6812,Z3103,Z3103⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4358 u86 86),(R Z7841 u64 64),(R (R Z749 u16 16) u31 31)⟩,⟨Z1840,Z5021,Z1840,Z1840⟩,⟨(R u113 Z2552 113),Z5686,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3412,Z7031,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R (R Z7335 u16 16) u31 31),(R u65 Z128 65)⟩,⟨Z1022,Z4672,Z1022,Z1022⟩,⟨Z2047,Z5285,Z2047,Z2047⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z5868 u126 126),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z328,Z3877,Z7430,Z328⟩,⟨Z1219,(R (R (R Z4811 u8 8) u86 86) u126 126),Z1219,Z1219⟩,⟨(R u107 Z2235 107),(R Z5410 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2924 113),(R Z6490 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4190,Z7625,(R u107 Z556 107)⟩,⟨(R u90 Z1454 90),(R Z4935 u126 126),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2435,(R Z5529 u87 87),Z2435,Z2435⟩,⟨Z3211,Z6869,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z816 78),(R Z4412 u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1873,(R Z5040 u126 126),Z1873,Z1873⟩,⟨(R u113 Z2613 113),(R Z5753 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3493,Z7077,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z173,Z3722,(R (R Z7354 u16 16) u31 31),Z173⟩,⟨Z1039,Z4720,Z1039,Z1039⟩,⟨(R Z2075 u8 8),Z5309,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2816,Z6086,Z2816,Z2816⟩⟩,⟨⟨Z384,(R (R Z3990 u8 8) u86 86),Z7480,Z384⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z4845 u8 8),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u43 Z2251 43),(R (R Z5430 u86 86) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3009 43),(R Z6740 u31 31),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z608,Z4240,Z7678,Z608⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z4958 u86 86),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2490 49),(R Z5561 u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3262,(R Z6922 u16 16),Z3262,Z3262⟩⟩,⟨⟨(R Z907 u26 26),(R Z4508 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u45 Z1892 45),Z5199,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2652,(R (R Z5772 u96 96) u126 126),Z2652,Z2652⟩,⟨Z3546,(R Z7183 u16 16),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35724 ok35724)
