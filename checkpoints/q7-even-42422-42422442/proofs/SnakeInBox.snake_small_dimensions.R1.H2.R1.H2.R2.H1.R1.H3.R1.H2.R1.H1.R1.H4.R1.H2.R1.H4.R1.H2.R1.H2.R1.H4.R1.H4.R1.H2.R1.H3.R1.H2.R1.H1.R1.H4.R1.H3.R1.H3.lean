import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s26650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619862257680) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 9371864807339775852568) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434569) (lf 1117004865827602496) (lf 62127843434569) (lf 62127843434569)) (lf 7986913395)) (node (node (lf 92919001325701) (lf 123158389325868) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040386703) (lf 116555749425180) (lf 16040386703) (lf 16040386703)) (node (lf 1630359) (lf 1004399483322499084) (lf 1630359) (lf 1630359)) (lf 2056429)) (node (node (lf 44531361898505) (lf 1144030866671910996) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279021593) (lf 92366493286440) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826975) (lf 738678309214519308) (lf 1826975) (lf 1826975)) (lf 3490079)) (node (node (lf 972865490711134356) (lf 927820695592353808) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 99135754527523827993837576) (lf 100059853570102) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500509225) (lf 1044949469739221048) (lf 66527500509225) (lf 66527500509225)) (lf 3424597))) (node (node (node (lf 1597579) (lf 107212585173016) (lf 1597579) (lf 1597579)) (node (lf 128104984289447) (lf 900806791724777500) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912858317001) (lf 1144050653250650176) (lf 114912858317001) (lf 114912858317001)) (lf 16712114389)) (node (node (lf 10403029131) (lf 1116992774085738550) (lf 10403029131) (lf 10403029131)) (node (lf 11215908654132547092496) (lf 1008893184392396830) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14564368537) (lf 122608298491966) (lf 14564368537) (lf 14564368537)) (lf 8523751521)) (node (node (lf 114910844559497) (lf 684626315713904656) (lf 114910844559497) (lf 114910844559497)) (node (lf 69823216705591) (lf 954855487496159272) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 7231916387398939181068) (lf 1892581) (lf 1892581)) (lf 3457325)) (node (node (lf 1279072873654419468) (lf 1116976278524887064) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7181295691) (lf 918834387058524214) (lf 7181295691) (lf 7181295691)) (lf 7449976939) (lf 3514795))) (node (node (node (lf 11074117765) (lf 112163272884252) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 136347495268380) (lf 15771984011) (lf 15771984011)) (node (lf 1745107) (lf 1144026463994773580) (lf 1745107) (lf 1745107)) (lf 17114800375)) (node (node (lf 24740957888517) (lf 112163272884288) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466533) (lf 1116979577060016158) (lf 1466533) (lf 1466533)) (node (lf 1827037) (lf 1044957720908464176) (lf 1827037) (lf 1827037)) (lf 3326211)) (node (node (lf 10182981046450943836164) (lf 756683906530738192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1630403) (lf 123151745237036) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8560226080294565445652) (lf 7047258149) (lf 7047258149)) (lf 3162431)) (node (node (lf 123705863954585) (lf 83566776385560) (lf 123705863954585) (lf 123705863954585)) (node (lf 100344827939109294114897932) (lf 109955995140154) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722712141) (lf 3285391))) (node (node (node (lf 40133852209159) (lf 918841536971112478) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879669903) (lf 112155286831132) (lf 11879669903) (lf 11879669903)) (node (lf 974937) (lf 1117015860944175200) (lf 974937) (lf 974937)) (lf 1121531563521933528)) (node (node (lf 87420906365063) (lf 139648916504640) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407757334) (lf 9150512888952648220702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 7674611221371986198536) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 10671562903) (lf 1116971880478621712) (lf 10671562903) (lf 10671562903)) (node (lf 1630279) (lf 112157702848556) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8707655926492527198244) (lf 7047274535) (lf 7047274535)) (lf 3457353)) (node (node (lf 10773096719422698307588) (lf 1143997876692008984) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929465414) (lf 1117015860944044090) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773485263) (lf 3219847)))) (node (node (node (node (lf 90119) (lf 1144021517400522768) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 8265096191712208519192) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434513) (lf 113257214492736) (lf 62127843434513) (lf 62127843434513)) (lf 9224480056519836713138)) (node (node (lf 110512261177481) (lf 136352529055788) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176731336846) (lf 1117015860944044060) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510288981) (lf 122606285078542) (lf 6510288981) (lf 6510288981)) (lf 2089087)) (node (node (lf 10035389090457605750796) (lf 1117015863829921888) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 67624193450035) (lf 8264961092519480180776) (lf 67624193450035) (lf 67624193450035)) (node (lf 123709622460577) (lf 6272631652368769122316) (lf 123709622460577) (lf 123709622460577)) (lf 3227941)) (node (node (lf 2080612379) (lf 954842293356625936) (lf 2080612379) (lf 2080612379)) (node (lf 114912455598217) (lf 1144014369366425654) (lf 114912455598217) (lf 114912455598217)) (lf 128108608430249) (lf 3408215))) (node (node (node (lf 1089541) (lf 1144021517937393688) (lf 1089541) (lf 1089541)) (node (lf 792726454291169416) (lf 1116979577059786780) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114912858284177) (lf 9371954905720602493000) (lf 114912858284177) (lf 114912858284177)) (lf 16712114389)) (node (node (lf 13624270987) (lf 13086752826) (lf 13624270987) (lf 13624270987)) (node (lf 11879653521) (lf 819741997492781086) (lf 11879653521) (lf 11879653521)) (node (lf 16711885001) (lf 1004393987374891044) (lf 16711885001) (lf 16711885001)) (lf 8121098305)) (node (node (lf 7674638256168252850316) (lf 79167790219280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292319) (lf 1116985074618597416) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 801717703244398604) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 10551960982613777399822) (lf 8264852997332330070040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13758980235) (lf 9150512902146787754038) (lf 13758980235) (lf 13758980235)) (lf 7181262891) (lf 3260771))) (node (node (node (lf 1006706695) (lf 7516479516) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 927841584031383580) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 9371900865823608832078) (lf 1744981) (lf 1744981)) (lf 16577880247)) (node (node (lf 112709673787525) (lf 116561319460928) (lf 112709673787525) (lf 112709673787525)) (node (lf 2007205) (lf 927828389891932190) (lf 2007205) (lf 2007205)) (node (lf 2056415) (lf 1099000917376532542) (lf 2056415) (lf 2056415)) (lf 3457287)) (node (node (lf 117108257235077) (lf 79169132527632) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926681079912863791333380) (lf 109955995140140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 792727003643379754) (lf 7852564517) (lf 7852564517)) (lf 3440961)) (node (node (lf 123156108132504) (lf 83570400264216) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912724033677) (lf 123151745286202) (lf 114912724033677) (lf 114912724033677)) (lf 59930162339885) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 107212987826206) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040468647) (lf 7516717084) (lf 16040468647) (lf 16040468647)) (node (lf 581655) (lf 122606285029384) (lf 581655) (lf 581655)) (lf 136905708339416)) (node (node (lf 113810124972175) (lf 1144024269602144328) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974220161190) (lf 9371900839435329765406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 8560081958509419560968) (lf 15101305037) (lf 15101305037)) (lf 3424537)) (node (node (lf 10671546503) (lf 927820693310537744) (lf 10671546503) (lf 10671546503)) (node (lf 6912860231) (lf 1117005965339246636) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 8707718976887310499876) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 11342749829) (lf 954846689523925016) (lf 11342749829) (lf 11342749829)) (node (lf 131405532717199) (lf 1144050653250650170) (lf 131405532717199) (lf 131405532717199)) (lf 17114718439) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 89620398735384) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 1008889886931681304) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 116555749425216) (lf 62128917192781) (lf 62128917192781)) (lf 1675405039932162148)) (node (node (lf 7379454317793767399558) (lf 100066497396790) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62125695672361) (lf 1144050653250650140) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288969) (lf 122605076414478) (lf 6510288969) (lf 6510288969)) (lf 1148555360443678942)) (node (node (lf 88520417992845) (lf 136347495825443) (lf 88520417992845) (lf 88520417992845)) (node (lf 1564735) (lf 92363272175656) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 8707601870102859120652) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211559)) (node (node (lf 10671579283) (lf 9150593946049359642640) (lf 10671579283) (lf 10671579283)) (node (lf 7969930299079227113608) (lf 954863182198341686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835670185) (lf 3359067))) (node (node (node (lf 2483134469) (lf 13086588956) (lf 2483134469) (lf 2483134469)) (node (lf 1044931881915941000) (lf 1008898681950502940) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 123709085556881) (lf 8265096220299510841420) (lf 123709085556881) (lf 123709085556881)) (lf 16443547861)) (node (node (lf 1155085) (lf 7516741690) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 8264961087021922041886) (lf 63225878470707) (lf 63225878470707)) (node (lf 761931) (lf 1004407181514620964) (lf 761931) (lf 761931)) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 900799095143366672) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 139650796011678) (lf 1008906378532012076) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990891) (lf 1062926485121597452) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 105014166282395) (lf 756688303235072024) (lf 105014166282395) (lf 105014166282395)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (lf 15906726091) (lf 3211625))) (node (node (node (lf 4765048839) (lf 136350381572124) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 1144014369366392860) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 1144027563506401358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2039929)) (node (node (lf 112159649513604) (lf 123158389325888) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638441930803) (lf 1116979577060065310) (lf 34638441930803) (lf 34638441930803)) (node (lf 2056395) (lf 1099008066416705644) (lf 2056395) (lf 2056395)) (lf 3375377)) (node (node (lf 1237015) (lf 1143993478645383184) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 123151745286188) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 1044949473497514064) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 319523) (lf 8264961083723387158552) (lf 319523) (lf 319523)) (node (lf 8707854109071898132676) (lf 109958679560250) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906676941) (lf 3277173))) (node (node (node (lf 79790579942186610048679940) (lf 1144021518340046878) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819194023) (lf 1117002666804314140) (lf 12819194023) (lf 12819194023)) (node (lf 1777863) (lf 1004407179635572744) (lf 1777863) (lf 1777863)) (lf 8523833403)) (node (node (lf 10671480967) (lf 113262784806990) (lf 10671480967) (lf 10671480967)) (node (lf 35737953558569) (lf 1116979577060458526) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810637) (lf 1044909887320424456) (lf 1810637) (lf 1810637)) (lf 3391773)) (node (node (lf 1253401) (lf 1116971880478670864) (lf 1253401) (lf 1253401)) (node (lf 13893165191) (lf 1117009263874179116) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 7010555475006696325162) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 10846928731713944436742) (lf 1143997876692058136) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8781650092566125265038) (lf 1008916274136809536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7584211053) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 954870333587488792) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 1143997876692451352) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750363153) (lf 1117015860944044096) (lf 53331750363153) (lf 53331750363153)) (lf 16712114419)) (node (node (lf 2885787659) (lf 100063074762787) (lf 2885787659) (lf 2885787659)) (node (lf 35737416572945) (lf 756691606333358110) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120901657) (lf 122606687879206) (lf 8120901657) (lf 8120901657)) (lf 9408965512754617893054)) (node (node (lf 97317584773261) (lf 139648916504688) (lf 97317584773261) (lf 97317584773261)) (node (lf 35738356211743) (lf 1008898681950699560) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 7010528436916257636364) (lf 942183) (lf 942183)) (lf 3195179)) (node (node (lf 10478164980977407000588) (lf 9372062961325334003728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262142083443753096) (lf 1144014369366474806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9150634525732254580904) (lf 3318163))) (node (node (node (lf 10000343173) (lf 10939269148) (lf 10000343173) (lf 10000343173)) (node (lf 10994520700901422022666) (lf 3892674588) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1008921229322158224) (lf 1008918474234003532) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523800679)) (node (node (lf 15944059559941) (lf 139651063988282) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920815357025861650) (lf 86865714036766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 679963) (lf 1004399485335765034) (lf 679963) (lf 679963)) (lf 3252619)) (node (node (lf 46731190509587) (lf 711647910256951312) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543153) (lf 4295442476) (lf 4362543153) (lf 4362543153)) (node (lf 1597603) (lf 9002866868873060663308) (lf 1597603) (lf 1597603)) (lf 3277113)) (node (node (lf 8191210140627843104910) (lf 756688307798474776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100344827939109294114947140) (lf 9371954895824997842998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943787) (lf 3195245))) (node (node (node (lf 7305658333200028598407) (lf 86865713848350) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532859376786292748) (lf 7516667932) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9003002018649834406036) (lf 9371954912317672259668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121131065)) (node (node (lf 43432789811215) (lf 13087146048) (lf 43432789811215) (lf 43432789811215)) (node (lf 65425170178103) (lf 9371846796239801221150) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810525) (lf 7674512142180183867400) (lf 1810525) (lf 1810525)) (lf 3522833)) (node (node (lf 3691192343) (lf 9371765723749927010320) (lf 3691192343) (lf 3691192343)) (node (lf 7822338331541218279556) (lf 1008916274136809516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 7010528450110397169700) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 1368227) (lf 83567179153432) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898083468) (lf 116555749425210) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856897103) (lf 3277175))) (node (node (node (lf 92919001325703) (lf 13086752812) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040583339) (lf 1144026463994478620) (lf 16040583339) (lf 16040583339)) (node (lf 2023635) (lf 1004380791624548364) (lf 2023635) (lf 2023635)) (lf 2056435)) (node (node (lf 1187857) (lf 116559172206676) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 92362869407784) (lf 66524279136281) (lf 66524279136281)) (node (lf 778271) (lf 8707800026287440527368) (lf 778271) (lf 778271)) (lf 3359007)) (node (node (lf 10330573028832560988180) (lf 9371846788543219826704) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 44535120437257) (lf 1144037459110920236) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 855780690384846896) (lf 62129454227529) (lf 62129454227529)) (lf 3539279)) (node (node (lf 12282306727) (lf 9371846792941266337816) (lf 12282306727) (lf 12282306727)) (node (lf 53331750412365) (lf 927853678659469376) (lf 53331750412365) (lf 53331750412365)) (lf 7584211025) (lf 107212047908880))))) (node (node (node (node (node (lf 155653) (lf 107212048302096) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 927825093638864920) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523123217) (lf 1144026463994478656) (lf 44535523123217) (lf 44535523123217)) (lf 7852679219)) (node (node (lf 110512261111941) (lf 10939662380) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040583311) (lf 1117009263874179100) (lf 16040583311) (lf 16040583311)) (node (lf 2023575) (lf 76971384438796) (lf 2023575) (lf 2023575)) (lf 2007277)) (node (node (lf 44531361882121) (lf 123156241973344) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511308769138242404392) (lf 1116985074618040360) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843297) (lf 765699906978791436) (lf 1843297) (lf 1843297)) (lf 3522847)) (node (node (lf 972861642219094152) (lf 9150512881256066826256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99135754527527676485877768) (lf 1008906378532044854) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 8560226106682844512324) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473749))) (node (node (node (lf 1335443) (lf 1116982327987077144) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 954849988058529820) (lf 128104984289445) (lf 128104984289445)) (node (lf 123709085573325) (lf 954873079682203720) (lf 123709085573325) (lf 123709085573325)) (lf 2040053)) (node (node (lf 11476770955) (lf 1116999922186387510) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333661736) (lf 86868935147550) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101272265) (lf 114359947386960) (lf 15101272265) (lf 15101272265)) (lf 8523751489)) (node (node (lf 114910844690577) (lf 9150269686876188377104) (lf 114910844690577) (lf 114910844690577)) (node (lf 69823216705567) (lf 1008898683024703528) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 8560081960708442816524) (lf 1925349) (lf 1925349)) (lf 3522861)) (node (node (lf 1302559) (lf 1143997876691763224) (lf 1302559) (lf 1302559)) (node (lf 5302214667) (lf 9150503894947532996662) (lf 5302214667) (lf 5302214667)) (lf 7315742763) (lf 3539297))) (node (node (node (lf 13221601413) (lf 113260637044764) (lf 13221601413) (lf 13221601413)) (node (lf 128654337392778) (lf 139646432804892) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728707) (lf 9372062994310682837068) (lf 1728707) (lf 1728707)) (lf 16712130791)) (node (node (lf 42334217805837) (lf 113260637044800) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466517) (lf 1144001175226892318) (lf 1466517) (lf 1466517)) (node (lf 1810635) (lf 122608297689144) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 10268876947) (lf 756683909751963664) (lf 10268876947) (lf 10268876947)) (node (lf 1663171) (lf 7516667948) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 765702107344224292) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 123705863954577) (lf 83567179038744) (lf 123705863954577) (lf 123705863954577)) (node (lf 130306155323595) (lf 112155286831162) (lf 130306155323595) (lf 130306155323595)) (lf 62129722712109) (lf 3342703))) (node (node (node (lf 13745036271621) (lf 954870333990141982) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040468651) (lf 113254932676636) (lf 16040468651) (lf 16040468651)) (node (lf 729111) (lf 1144037459111051360) (lf 729111) (lf 729111)) (lf 136905708437736)) (node (node (lf 9731956871) (lf 139646432993344) (lf 9731956871) (lf 9731956871)) (node (lf 105015642841255) (lf 8265096195010743402526) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820701) (lf 792708304966385672) (lf 6241820701) (lf 6241820701)) (lf 3293461)) (node (node (lf 10268893319) (lf 1143993478645497872) (lf 10268893319) (lf 10268893319)) (node (lf 5302198343) (lf 1117004865827602476) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 1044925280483213348) (lf 7449927751) (lf 7449927751)) (lf 3539273)) (node (node (lf 10773348923201055662114) (lf 900803493190172696) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 100948774286038799349235726) (lf 1144037459110920250) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718443) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 878288798956634136) (lf 155655) (lf 155655)) (node (lf 31339370061863) (lf 954846691403137048) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750395977) (lf 1117005965339246656) (lf 53331750395977) (lf 53331750395977)) (lf 2007157)) (node (node (lf 110512261243017) (lf 139648916504620) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 1144037459110920220) (lf 1450033) (lf 1450033)) (node (lf 5973385289) (lf 1004392886386851854) (lf 5973385289) (lf 5973385289)) (lf 8523735103)) (node (node (lf 10035389090457605750792) (lf 1117015865977405536) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 67623924949035) (lf 819747498674798632) (lf 67623924949035) (lf 67623924949035)) (node (lf 1013431976714764496) (lf 6493992581253686394892) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260709)) (node (node (lf 3959660571) (lf 9150539902853831098384) (lf 3959660571) (lf 3959660571)) (node (lf 128106595131529) (lf 900819985864589366) (lf 128106595131529) (lf 128106595131529)) (lf 136904835899593) (lf 3424599))) (node (node (node (lf 2483101701) (lf 89620801110044) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881915957412) (lf 1144001175226662940) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 123709085573265) (lf 1117002666804641864) (lf 123709085573265) (lf 123709085573265)) (lf 16443547861)) (node (node (lf 11476885643) (lf 116561319460922) (lf 11476885643) (lf 11476885643)) (node (lf 11879645328) (lf 819741997895434270) (lf 11879645328) (lf 11879645328)) (node (lf 14564270233) (lf 1004396186398179364) (lf 14564270233) (lf 14564270233)) (lf 8120967233)) (node (node (lf 7674638256168252833928) (lf 819734300642738192) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325175) (lf 1144006672785473576) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 7010564465713276665868) (lf 1925351) (lf 1925351)) (lf 3195187)) (node (node (lf 10551960982613777367054) (lf 711652311524687896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15772278987) (lf 9371873831031705026614) (lf 15772278987) (lf 15772278987)) (lf 109412288176133265261412394) (lf 3309923))) (node (node (node (lf 2617319431) (lf 10939662364) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 1008906378532012060) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 1008919573745631310) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975)) (node (node (lf 79174300680324) (lf 123151745286179) (lf 79174300680324) (lf 79174300680324)) (node (lf 2007189) (lf 954849988058808350) (lf 2007189) (lf 2007189)) (node (lf 1728715) (lf 1099000917779185732) (lf 1728715) (lf 1728715)) (lf 3293449)) (node (node (lf 14295441557) (lf 1008885487811002384) (lf 14295441557) (lf 14295441557)) (node (lf 97926681115943859833552900) (lf 112155286831148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 936846589766008882) (lf 6778560549) (lf 6778560549)) (lf 3473729)) (node (node (lf 123156108132496) (lf 1116976278525018136) (lf 123156108132496) (lf 123156108132496)) (node (lf 130306155323533) (lf 7516717114) (lf 130306155323533) (lf 130306155323533)) (lf 13429734148749317144652) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 1116982328389730334) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819243151) (lf 136347495432220) (lf 12819243151) (lf 12819243151)) (node (lf 103367511432038938879508502) (lf 1004392885984198664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905574121688)) (node (node (lf 13892722831) (lf 954875282128011340) (lf 13892722831) (lf 13892722831)) (node (lf 1107989974220161174) (lf 1008893185466564638) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843421) (lf 8781442887394336833544) (lf 1843421) (lf 1843421)) (lf 3473689)) (node (node (lf 12282224791) (lf 954842291477413904) (lf 12282224791) (lf 12282224791)) (node (lf 5302181895) (lf 1144027563506122796) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 9003056033251550101540) (lf 16577798375) (lf 16577798375)) (lf 3440973)) (node (node (lf 15369314469) (lf 1008889885857677336) (lf 15369314469) (lf 15369314469)) (node (lf 8781650092566125297862) (lf 918844280247222336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718415) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 107212584779800) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 9150593950447406153752) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750395921) (lf 1117009263874179136) (lf 53331750395921) (lf 53331750395921)) (lf 13724918087124272316500)) (node (node (lf 7379454317793767399556) (lf 107214598045750) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416605713) (lf 756691601769955358) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288921) (lf 1004407180038225934) (lf 6510288921) (lf 6510288921)) (lf 1148555360443547838)) (node (node (lf 88520417992841) (lf 136350381572208) (lf 88520417992841) (lf 88520417992841)) (node (lf 35738356244535) (lf 1144006672785031208) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 7231871351402665394188) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 10671579275) (lf 9371954874934276915216) (lf 10671579275) (lf 10671579275)) (node (lf 8560226109437932765320) (lf 1008906378532094006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1117020816129425608) (lf 3391835))) (node (node (node (lf 2483200005) (lf 100066497314844) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 92366493253660) (lf 1400875) (lf 1400875)) (node (lf 123709085524113) (lf 954875278705459276) (lf 123709085524113) (lf 123709085524113)) (lf 2023543)) (node (node (lf 15944059559947) (lf 13087146042) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289668611578869858322) (lf 819742001116659742) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1007709) (lf 1044957720103157796) (lf 1007709) (lf 1007709)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 79172353622032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356228145) (lf 100063074762796) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 1098955282677432332) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 105014166282391) (lf 6715371531134182948888) (lf 105014166282391) (lf 105014166282391)) (node (lf 44535388921925) (lf 9371900852629469298742) (lf 44535388921925) (lf 44535388921925)) (lf 15906726059) (lf 3342697))) (node (node (node (lf 79187223900077411688054791) (lf 136352529055772) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 59926672416805) (lf 4295442460) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470204565) (lf 9372062995410194464846) (lf 134704470204565) (lf 134704470204565)) (lf 8121147509)) (node (node (lf 112159850864772) (lf 7516717091) (lf 112159850864772) (lf 112159850864772)) (node (lf 31339772796967) (lf 1144001175226941470) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 6493884492663606050824) (lf 1663131) (lf 1663131)) (lf 3408145)) (node (node (lf 1677910035) (lf 819734301314039824) (lf 1677910035) (lf 1677910035)) (node (lf 125908377247941) (lf 7516717100) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1098992669026058320) (lf 15638241445) (lf 15638241445)) (lf 3195205)) (node (node (lf 352291) (lf 819738702581776408) (lf 352291) (lf 352291)) (node (lf 8117504253868195217548) (lf 1144024264971190330) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307833233612) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 4295327779) (lf 84122371432583) (lf 84122371432583)) (node (lf 11476983951) (lf 1144024264971190300) (lf 11476983951) (lf 11476983951)) (node (lf 2023641) (lf 950373879711924232) (lf 2023641) (lf 2023641)) (lf 8255332411)) (node (node (lf 113810124955783) (lf 1117005970372755534) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558553) (lf 1144001175227334686) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 7674701293364533772296) (lf 794719) (lf 794719)) (lf 3440925)) (node (node (lf 31337759301641) (lf 1143993478645547024) (lf 31337759301641) (lf 31337759301641)) (node (lf 1646665) (lf 1144030862041055276) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 8707655929791062081578) (lf 16577781927) (lf 16577781927)) (lf 3408207)) (node (node (lf 10847144912192706764834) (lf 7822320290746845429784) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8781650092016033906830) (lf 109958679560256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946225) (lf 878285499884830736)))) (node (node (node (node (lf 1204359) (lf 1008895936929988632) (lf 1204359) (lf 1204359)) (node (lf 57728186064937) (lf 9372062965723380514840) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843385361) (lf 1144037459110920256) (lf 62127843385361) (lf 62127843385361)) (lf 16712114419)) (node (node (lf 2885804043) (lf 100066497790006) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446953) (lf 9150341752166807830558) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101272277) (lf 122606956314666) (lf 15101272277) (lf 15101272277)) (lf 8523817073)) (node (node (lf 114909770817677) (lf 139651063988336) (lf 114909770817677) (lf 114909770817677)) (node (lf 69823350956087) (lf 92366493450280) (lf 69823350956087) (lf 69823350956087)) (node (lf 942187) (lf 8707628891700623392780) (lf 942187) (lf 942187)) (lf 3244331)) (node (node (lf 1279072873654468628) (lf 83567178907672) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663051) (lf 900819988549009462) (lf 1663051) (lf 1663051)) (lf 1117020816129196200) (lf 3375457))) (node (node (node (lf 11074084997) (lf 4496818204) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380184383522) (lf 4295327772) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1008921229187940496) (lf 9150593979034708475980) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523800631)) (node (node (lf 24740957921293) (lf 109962102112320) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 900806791725006878) (lf 12282388627) (lf 12282388627)) (node (lf 1007691) (lf 122606955462698) (lf 1007691) (lf 1007691)) (lf 3285391)) (node (node (lf 46731190542357) (lf 711647913478176784) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441187619047669808) (lf 109955995090988) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 9003056020057410568204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326265)) (node (node (lf 8191210140627843072142) (lf 9150341748868272947224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100344237589254090412032012) (lf 1116992771199991862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15772246187) (lf 3244397))) (node (node (node (lf 1122313) (lf 89620801388574) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786243596) (lf 136347495383068) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9002984002601856041108) (lf 1117009263874408532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306077753)) (node (node (lf 9961593097067773902854) (lf 136350381572160) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 65424767508519) (lf 918821192918990878) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 936836692550746120) (lf 6510321749) (lf 6510321749)) (lf 3391763)) (node (node (lf 2080563219) (lf 79169132642320) (lf 2080563219) (lf 2080563219)) (node (lf 8412634141899923931268) (lf 109958679560236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8707628904894762926116) (lf 16443547813) (lf 16443547813)) (lf 3375433)) (node (node (lf 1400995) (lf 1008889885857628184) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 1117009263874179130) (lf 44535523139655) (lf 44535523139655)) (lf 69826572574799) (lf 3424633))) (node (node (node (lf 110512261111943) (lf 116559171977260) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 113257214492700) (lf 16040419471) (lf 16040419471)) (node (lf 2023647) (lf 122606285062156) (lf 2023647) (lf 2023647)) (lf 2056427)) (node (node (lf 9346855575561) (lf 116561319690324) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953443865) (lf 92363272060968) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843423) (lf 8781587002582412951560) (lf 1843423) (lf 1843423)) (lf 3408159)) (node (node (lf 10330573028832560988168) (lf 918813496337596432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729259970569) (lf 136347495825452) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1044931877552980016) (lf 66528037642313) (lf 66528037642313)) (lf 3211601)) (node (node (lf 11342766215) (lf 8265060162915189489688) (lf 11342766215) (lf 11342766215)) (node (lf 62127843434573) (lf 954875276826345536) (lf 62127843434573) (lf 62127843434573)) (lf 7584210993) (lf 900827137522073616))))) (node (node (node (node (node (lf 286725) (lf 1116982327450206224) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 9150512885654113337368) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 954876376337989696) (lf 62128917192783) (lf 62128917192783)) (lf 8255365235)) (node (node (lf 92919001391241) (lf 13087146028) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176731369638) (lf 1144030862041055260) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 9076798002143725928598) (lf 122604942196748) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1941725)) (node (node (lf 10035244958226898321416) (lf 123152819290179) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11511308765289750265880) (lf 1144006672784916520) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12986944728738600517712) (lf 792721504743063564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 972865490711134344) (lf 9371873810140984098832) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 99135754527527676485861384) (lf 100063074795574) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751456828358694338600) (lf 8707908152260916215888) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539285))) (node (node (node (lf 1597587) (lf 1116999920173121560) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 1008893184392282140) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858316945) (lf 9371900862525073948744) (lf 114912858316945) (lf 114912858316945)) (lf 136905641205973)) (node (node (lf 13624254603) (lf 1144021519950659638) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 1116979577059901470) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711950553) (lf 127558315409512) (lf 16711950553) (lf 16711950553)) (lf 8523620417)) (node (node (lf 7674566190327676371080) (lf 9371630615761105649680) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 69823216672799) (lf 9150593959243499175976) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 8707655913298387664908) (lf 1990885) (lf 1990885)) (lf 3178801)) (node (node (lf 10551960965571011592206) (lf 711652307900809240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99740291179273090748661770) (lf 9371864823832450269238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449960523) (lf 3162467))) (node (node (node (lf 13221666949) (lf 123156241842204) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 100059450884124) (lf 26941055131685) (lf 26941055131685)) (node (lf 1990867) (lf 954876378217087054) (lf 1990867) (lf 1990867)) (lf 16712130743)) (node (node (lf 81000834017446539126980612) (lf 113262784528448) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2007219) (lf 900806791725056030) (lf 2007219) (lf 2007219)) (node (lf 1810587) (lf 127557509644344) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 14295408787) (lf 9371702673355143708688) (lf 14295408787) (lf 14295408787)) (node (lf 1613893) (lf 136347495383084) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 792723705108496420) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 123705863905425) (lf 900803493190008856) (lf 123705863905425) (lf 123705863905425)) (node (lf 130305886871749) (lf 113254932676666) (lf 130305886871749) (lf 130305886871749)) (lf 59930564993069) (lf 3375473))) (node (node (node (lf 40133315338245) (lf 1008913529518686238) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819243175) (lf 116553870213148) (lf 12819243175) (lf 12819243175)) (node (lf 680007) (lf 9372063005305799114848) (lf 680007) (lf 680007)) (lf 136905708437720)) (node (node (lf 113809185431687) (lf 139651063988288) (lf 113809185431687) (lf 113809185431687)) (node (lf 135801968418983) (lf 954849989938020382) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241755165) (lf 7010555456314998652936) (lf 6241755165) (lf 6241755165)) (lf 3375385)) (node (node (lf 12282175639) (lf 900799095143661584) (lf 12282175639) (lf 12282175639)) (node (lf 6912811079) (lf 1144026463994478636) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 1062939679261130788) (lf 7449927719) (lf 7449927719)) (lf 3342667)) (node (node (lf 10773348921001831055364) (lf 918817891968090136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 136347495825466) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943823) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 878301993096364056) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 9150539907251877609496) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843418185) (lf 1144027563506122816) (lf 62127843418185) (lf 62127843418185)) (lf 66528306159701)) (node (node (lf 7379382255801213173892) (lf 139651063988268) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416605737) (lf 136347495825436) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901717) (lf 1004396184921784334) (lf 8120901717) (lf 8120901717)) (lf 115457101795695841518534718)) (node (node (lf 10035389090457605734408) (lf 1144037461594194016) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11585104751532957909018) (lf 9150404808059149271080) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8302034753247350751392) (lf 738667308461096972) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309861)) (node (node (lf 2080595987) (lf 9371900831738748370960) (lf 2080595987) (lf 2080595987)) (node (lf 128107132035209) (lf 918834384642506806) (lf 128107132035209) (lf 128107132035209)) (lf 136904835899561) (lf 3473751))) (node (node (node (lf 4630585349) (lf 107212987154460) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 92361929850908) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085556937) (lf 1144024264971518024) (lf 123709085556937) (lf 123709085556937)) (lf 2007269)) (node (node (lf 13624500363) (lf 123158389325882) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 7379517371482252951582) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 1004399484933111844) (lf 16711884953) (lf 16711884953)) (lf 7584096321)) (node (node (lf 3422724115) (lf 79168729743376) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833759) (lf 9372062974519473537064) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 855760899175546892) (lf 1892547) (lf 1892547)) (lf 3227955)) (node (node (lf 86441664369572064459407374) (lf 9150296712871999160344) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893197963) (lf 8265096208204882935862) (lf 13893197963) (lf 13893197963)) (lf 16040960235) (lf 3342691))) (node (node (node (lf 4764803079) (lf 7516741660) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 100063074762780) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632900) (lf 9150593980134220103758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783927)) (node (node (lf 918813498284261508) (lf 123156241842240) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134152365310100) (lf 1008893184392560670) (lf 134152365310100) (lf 134152365310100)) (node (lf 2056403) (lf 1044951125986181200) (lf 2056403) (lf 2056403)) (lf 3244301)) (node (node (lf 14295408773) (lf 79172353753104) (lf 14295408773) (lf 14295408773)) (node (lf 117111747322053) (lf 113254932676652) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 104464342564920) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 123156108083344) (lf 1143997876691894296) (lf 123156108083344) (lf 123156108083344)) (node (lf 130306960629957) (lf 136347495432250) (lf 130306960629957) (lf 130306960629957)) (lf 13429734148749317144620) (lf 3178869))) (node (node (node (lf 40134926016521) (lf 1116999920575774750) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583345) (lf 139646432968732) (lf 16040583345) (lf 16040583345)) (node (lf 1777875) (lf 1004399483054063624) (lf 1777875) (lf 1777875)) (lf 2056315)) (node (node (lf 10671480971) (lf 954875284275494988) (lf 10671480971) (lf 10671480971)) (node (lf 1107986125593821334) (lf 9150593953745941037086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 7674647250169005228040) (lf 14832804045) (lf 14832804045)) (lf 3522841)) (node (node (lf 12282159239) (lf 1008885487811166224) (lf 12282159239) (lf 12282159239)) (node (lf 13893181639) (lf 1008922871206674476) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 7674638259462424887334) (lf 15638257863) (lf 15638257863)) (lf 3457357)) (node (node (lf 1026913085091496068) (lf 83570400428056) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8191291231262545068174) (lf 927851479636181056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144045712696983758) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 900827138058944536) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 9371954879332323426328) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843418129) (lf 1144030862041055296) (lf 62127843418129) (lf 62127843418129)) (lf 1675403390463279188)) (node (node (lf 1138699) (lf 900819991971561526) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 756691602709479454) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901705) (lf 122606285127700) (lf 8120901705) (lf 8120901705)) (lf 1148555359906676926)) (node (node (lf 97317584773263) (lf 136347495825475) (lf 97317584773263) (lf 97317584773263)) (node (lf 35738356244511) (lf 927833887450071080) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 6494019602851450667020) (lf 876645) (lf 876645)) (lf 3260711)) (node (node (lf 86871821664394) (lf 1116971880479064080) (lf 86871821664394) (lf 86871821664394)) (node (lf 8560262138234951729288) (lf 100063074844726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1117020816129425576) (lf 3440987))) (node (node (node (lf 4630683653) (lf 107214597963804) (lf 4630683653) (lf 4630683653)) (node (lf 32438613270539) (lf 1116985074618007580) (lf 32438613270539) (lf 32438613270539)) (node (lf 941365585509941392) (lf 9150539935839179931724) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523817079)) (node (node (lf 24740957888523) (lf 136350381572154) (lf 24740957888523) (lf 24740957888523)) (node (lf 11289920815357227327522) (lf 9150404802561591132190) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 761883) (lf 1004399485067329574) (lf 761883) (lf 761883)) (lf 3219847)) (node (node (lf 1220629) (lf 1116971880478375952) (lf 1220629) (lf 1220629)) (node (lf 4362592313) (lf 1116992771199516716) (lf 4362592313) (lf 4362592313)) (node (lf 1925283) (lf 7231979437793722482700) (lf 1925283) (lf 1925283)) (lf 3178809)) (node (node (lf 8191075032088930599054) (lf 756688304577249304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 42336231399437) (lf 1008906379606097974) (lf 42336231399437) (lf 42336231399437)) (lf 16846282987) (lf 3391851))) (node (node (node (lf 9597689991) (lf 139648916504604) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 112155286781980) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406084) (lf 1008922872280514644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528440393785)) (node (node (lf 1171471) (lf 10939662400) (lf 1171471) (lf 1171471)) (node (lf 65424767508531) (lf 900806794409476126) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056347) (lf 7674476113383164837896) (lf 2056347) (lf 2056347)) (lf 3440913)) (node (node (lf 2080579607) (lf 819734304535265296) (lf 2080579607) (lf 2080579607)) (node (lf 117111747289221) (lf 136347495432236) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 6494019616045590200356) (lf 16443613413) (lf 16443613413)) (lf 3260741)) (node (node (lf 417827) (lf 9150404799263056248856) (lf 417827) (lf 417827)) (node (lf 8707854109071898132620) (lf 112157702848570) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999) (lf 3342709))) (node (node (node (lf 92918464454791) (lf 10939269164) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040419495) (lf 112157702848540) (lf 16040419495) (lf 16040419495)) (node (lf 1777815) (lf 1004417075240370184) (lf 1777815) (lf 1777815)) (lf 8255266875)) (node (node (lf 13892837519) (lf 1144027568137027662) (lf 13892837519) (lf 13892837519)) (node (lf 66524816023607) (lf 9372062969021915398174) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 7674728314962298044424) (lf 778319) (lf 778319)) (lf 3473693)) (node (node (lf 10330428896601853558792) (lf 900799097828081680) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 40136939708425) (lf 123152819290156) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1062942977796014122) (lf 15503777959) (lf 15503777959)) (lf 3440975)) (node (node (lf 10847144904496058220550) (lf 900803495874592792) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1712209) (lf 1117002666804314176) (lf 1712209) (lf 1712209)) (lf 7584211049) (lf 89619861569552)))) (node (node (node (node (lf 1597575) (lf 1008913529116033048) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 819741997224149020) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192721) (lf 136347495825472) (lf 62128917192721) (lf 62128917192721)) (lf 2007283)) (node (node (lf 5033287691) (lf 100063074869302) (lf 5033287691) (lf 5033287691)) (node (lf 62125695639569) (lf 9371702681051725103134) (lf 62125695639569) (lf 62125695639569)) (node (lf 14564368585) (lf 122607358967856) (lf 14564368585) (lf 14564368585)) (lf 8523817057)) (node (node (lf 97317584773257) (lf 1144050657881211000) (lf 97317584773257) (lf 97317584773257)) (node (lf 69823350956063) (lf 1116985074618204200) (lf 69823350956063) (lf 69823350956063)) (node (lf 942115) (lf 792710503989641228) (lf 942115) (lf 942115)) (lf 3260715)) (node (node (lf 1279072873654468620) (lf 1008889885857382424) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302231115) (lf 9150485880549023481910) (lf 5302231115) (lf 5302231115)) (lf 1117020815994978472) (lf 3408225))) (node (node (node (lf 13221568645) (lf 13086752796) (lf 13221568645) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 123151745122332) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 696403) (lf 9371954907919625748556) (lf 696403) (lf 696403)) (lf 113039213253971786519593014)) (node (node (lf 42333143965709) (lf 109964249595968) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 1008893184392511518) (lf 16308953267) (lf 16308953267)) (node (lf 614427) (lf 122607358115888) (lf 614427) (lf 614427)) (lf 3293443)) (node (node (lf 46731190509573) (lf 9150296708473952649232) (lf 46731190509573) (lf 46731190509573)) (node (lf 565315) (lf 112155286781996) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 792721505279934484) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 9371702677753190219800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100344827885064449117683724) (lf 1144014369366868022) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9224444023324234301610) (lf 3211631))) (node (node (node (lf 13745036271623) (lf 86865915412510) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879669927) (lf 139646432919580) (lf 11879669927) (lf 11879669927)) (node (lf 9003002017000365523092) (lf 1144030862041284692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121032761)) (node (node (lf 87420906365067) (lf 136352529055808) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638307680295) (lf 9150503881753393463326) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321741) (lf 7674584199774221926408) (lf 6510321741) (lf 6510321741)) (lf 3424531)) (node (node (lf 2080563207) (lf 918813493921529872) (lf 2080563207) (lf 2080563207)) (node (lf 8412670170696942895236) (lf 1117002666804314156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 792723698129174564) (lf 15369543845) (lf 15369543845)) (lf 3408201)) (node (node (lf 1466531) (lf 83570400378904) (lf 1466531) (lf 1466531)) (node (lf 61028197556239) (lf 1144030862041055290) (lf 61028197556239) (lf 61028197556239)) (lf 69826438324303) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 116561319460908) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819161231) (lf 1117005965339246620) (lf 12819161231) (lf 12819161231)) (node (lf 1826967) (lf 1004392886252634124) (lf 1826967) (lf 1826967)) (lf 17114816755)) (node (node (lf 26939175854093) (lf 1117009266760155220) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524816023593) (lf 954855485616783400) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 9002947931467330224136) (lf 1827023) (lf 1827023)) (lf 3440927)) (node (node (lf 10330573028832560971784) (lf 9150503874056812068880) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 99135754527527676485877828) (lf 139646433361964) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 1098975073886732336) (lf 66528037642281) (lf 66528037642281)) (lf 3375445)) (node (node (lf 100616656707719) (lf 918817894384107544) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523155985) (lf 1008918473160097856) (lf 44535523155985) (lf 44535523155985)) (lf 7584194665) (lf 954852740864573456))))) (node (node (node (node (node (lf 548869) (lf 1144003925214478352) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 9371873814539030609944) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412305) (lf 1008919572671742016) (lf 53331750412305) (lf 53331750412305)) (lf 16577880243)) (node (node (lf 110511187435657) (lf 136350381572140) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071953479747289230) (lf 123152819290140) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777753) (lf 1004407179904008204) (lf 1777753) (lf 1777753)) (lf 137455329968348)) (node (node (lf 10035389073414974177288) (lf 123158389456992) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638576115755) (lf 819747495453573160) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890896033) (lf 87970325921804) (lf 123709890896033) (lf 123709890896033)) (lf 3195173)) (node (node (lf 1269787) (lf 8265096187314162008080) (lf 1269787) (lf 1269787)) (node (lf 128107132035269) (lf 1116992771199549494) (lf 128107132035269) (lf 128107132035269)) (lf 136904835915945) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 1144003925751349272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 86868935032860) (lf 128104984289417) (lf 128104984289417)) (node (lf 123709085573321) (lf 1008916275210747976) (lf 123709085573321) (lf 123709085573321)) (lf 16712114405)) (node (node (lf 11476787339) (lf 10939269178) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333628944) (lf 1144001175226777630) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 15101272217) (lf 129757338665068) (lf 15101272217) (lf 15101272217)) (lf 8121098337)) (node (node (lf 7674638247921714299016) (lf 711647907975233552) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11732696719620923932726) (lf 9371954888128416448552) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1876163) (lf 9002803818478277361676) (lf 1876163) (lf 1876163)) (lf 3211569)) (node (node (lf 10551960982613777399830) (lf 711652308303462424) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893214411) (lf 927841586313281590) (lf 13893214411) (lf 13893214411)) (lf 7449960491) (lf 3195235))) (node (node (node (lf 13221798021) (lf 123158389325852) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 100059853537308) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 9150539936938691559502) (lf 1728659) (lf 1728659)) (lf 17114783987)) (node (node (lf 112709673787531) (lf 116559171977280) (lf 112709673787531) (lf 112709673787531)) (node (lf 1351829) (lf 918821190502973470) (lf 1351829) (lf 1351829)) (node (lf 1827019) (lf 127558314950712) (lf 1827019) (lf 1827019)) (lf 3424519)) (node (node (lf 10268876933) (lf 79168729874448) (lf 10268876933) (lf 10268876933)) (node (lf 46734412161093) (lf 139646432919596) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 855774099891798052) (lf 7852564549) (lf 7852564549)) (lf 3408193)) (node (node (lf 88521290481808) (lf 1008889885857513496) (lf 88521290481808) (lf 88521290481808)) (node (lf 130306155323589) (lf 116553870213178) (lf 130306155323589) (lf 130306155323589)) (lf 62129722466349) (lf 3408241))) (node (node (node (lf 40133852209157) (lf 89620801781790) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637135) (lf 123151745286172) (lf 11879637135) (lf 11879637135)) (node (lf 974919) (lf 1144050653250650224) (lf 974919) (lf 974919)) (lf 1121531563521933528)) (node (node (lf 10671497359) (lf 109964249923656) (lf 10671497359) (lf 10671497359)) (node (lf 855784546461073558) (lf 9150539910550412492830) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 7674638242969750470664) (lf 15101305045) (lf 15101305045)) (lf 3408153)) (node (node (lf 10671546515) (lf 918813493921579024) (lf 10671546515) (lf 10671546515)) (node (lf 4899528711) (lf 113257214492716) (lf 4899528711) (lf 4899528711)) (node (lf 6912794663) (lf 1098968476816965668) (lf 6912794663) (lf 6912794663)) (lf 3375437)) (node (node (lf 10773348923200854310916) (lf 927825091357048856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100949364644900102929432590) (lf 139646433361978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452495) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212584730648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061861) (lf 9371900836136794882072) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388905489) (lf 1008922871206674496) (lf 44535388905489) (lf 44535388905489)) (lf 66528306045013)) (node (node (lf 7379454317793297612932) (lf 107214597996598) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055115281) (lf 139646433361948) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973385241) (lf 1004399483456716814) (lf 5973385241) (lf 5973385241)) (lf 140204310388927)) (node (node (lf 79724190736521) (lf 1144037463741677664) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957843482) (lf 9371765736944066543656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1013431976714764448) (lf 7010501415318493364236) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162407)) (node (node (lf 3959676955) (lf 1008885488885170192) (lf 3959676955) (lf 3959676955)) (node (lf 8560262142083443769540) (lf 927841584031465526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108474212521) (lf 3539287))) (node (node (node (lf 1409392645) (lf 10939105308) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915957384) (lf 819747494782369820) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724066449) (lf 9372062992111659581512) (lf 114912724066449) (lf 114912724066449)) (lf 2007253)) (node (node (lf 7453250302387237781643) (lf 7516667939) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 7600878300367170224158) (lf 32439284424723) (lf 32439284424723)) (node (lf 761939) (lf 122606552809508) (lf 761939) (lf 761939)) (lf 3162371)) (node (node (lf 3422773267) (lf 79169132396560) (lf 3422773267) (lf 3422773267)) (node (lf 17114325151) (lf 100059853537324) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 1044912086343680012) (lf 1892515) (lf 1892515)) (lf 3277107)) (node (node (lf 88521357615247) (lf 9371657641756916432920) (lf 88521357615247) (lf 88521357615247)) (node (lf 8634004080183119200394) (lf 954863184077553718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846266603) (lf 3178857))) (node (node (node (lf 2617368583) (lf 13087146012) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 1116992771199516700) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762089264516544363790356) (lf 1117005965339525198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781943)) (node (node (lf 112159850864778) (lf 123151745310784) (lf 112159850864778) (lf 112159850864778)) (node (lf 1499191) (lf 86868935311390) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 1099005866588143720) (lf 1728667) (lf 1728667)) (lf 3244303)) (node (node (lf 954846693886673028) (lf 1116971880478507024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 112713432342661) (lf 116553870213164) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 114359947362360) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 303139) (lf 819738699360550936) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 139646432968762) (lf 130305886822541) (lf 130305886822541)) (lf 15906726093) (lf 3195253))) (node (node (node (lf 40134926082057) (lf 1144003926154002462) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468623) (lf 109958679560220) (lf 16040468623) (lf 16040468623)) (node (lf 1827033) (lf 122604673761288) (lf 1827033) (lf 1827033)) (lf 8523833451)) (node (node (lf 113810124955787) (lf 112163273179212) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974220062870) (lf 9371954882630858309662) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810645) (lf 936823494652919816) (lf 1810645) (lf 1810645)) (lf 3375389)) (node (node (lf 6715326495144419672198) (lf 79172353916944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13490512007) (lf 116555749425196) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 792726996664057898) (lf 15638257831) (lf 15638257831)) (lf 3539277)) (node (node (lf 1368103) (lf 1116976278525181976) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 954873077803057216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946281) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 918841536568459288) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 1116976278525575192) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192777) (lf 123152819290176) (lf 62128917192777) (lf 62128917192777)) (lf 1675405039932047444)) (node (node (lf 1006739467) (lf 1008913531129298998) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 756691603112132638) (lf 62125695672337) (lf 62125695672337)) (node (lf 5973286937) (lf 122606553661476) (lf 5973286937) (lf 5973286937)) (lf 1148553160883421374)) (node (node (lf 88520417976457) (lf 136352529055856) (lf 88520417976457) (lf 88520417976457)) (node (lf 69823350956091) (lf 954855485616947240) (lf 69823350956091) (lf 69823350956091)) (node (lf 876647) (lf 765688906225369100) (lf 876647) (lf 876647)) (lf 3162411)) (node (node (lf 1279038238836817932) (lf 1143993478645940240) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8560262142083443769480) (lf 1116992771199598646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1049465172316979368) (lf 3539291))) (node (node (node (lf 4630814725) (lf 13086703644) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 1144006672784883740) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322190992) (lf 9371900864724097204300) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121147447)) (node (node (lf 42333143932939) (lf 136352529055802) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289920813158002606098) (lf 9371765731446508404766) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 680011) (lf 122606687027238) (lf 680011) (lf 680011)) (lf 3227907)) (node (node (lf 46730922074131) (lf 1143993478645252112) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362592305) (lf 1144014369366392876) (lf 4362592305) (lf 4362592305)) (node (lf 1990851) (lf 8707718963693170966540) (lf 1990851) (lf 1990851)) (lf 3211577)) (node (node (lf 8191210140627843104918) (lf 8264898033328603856920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 59928551661581) (lf 9150593966940080570422) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819) (lf 3178861))) (node (node (node (lf 11208302727) (lf 139651063988252) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 123151745237020) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 9150593983432754987092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8121131113)) (node (node (lf 43431850270731) (lf 7516741696) (lf 43431850270731) (lf 43431850270731)) (node (lf 34638441930791) (lf 9150485867354883948574) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956932425629850) (lf 7674485120582419595272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457297)) (node (node (lf 1677910023) (lf 9150404794865009737744) (lf 1677910023) (lf 1677910023)) (node (lf 8412670172896167502018) (lf 139646432968748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 765702100364902436) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 1351843) (lf 9371765728147973521432) (lf 1351843) (lf 1351843)) (node (lf 8707854107422429315212) (lf 1117004865827602490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856929871) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 4496818220) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819193999) (lf 1117004865827602460) (lf 12819193999) (lf 12819193999)) (node (lf 1728711) (lf 1044909887320645640) (lf 1728711) (lf 1728711)) (lf 2089211)) (node (node (lf 7600770206283894702214) (lf 1008922877850550356) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339772715033) (lf 819747494782402600) (lf 31339772715033) (lf 31339772715033)) (node (lf 1040479) (lf 8560226073697495678984) (lf 1040479) (lf 1040479)) (lf 3522845)) (node (node (lf 10330573011789929414664) (lf 9150485859658302554128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259986953) (lf 1117015860944044076) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8707718980185845383210) (lf 1908841) (lf 1908841)) (lf 3457359)) (node (node (lf 10847144912192639614982) (lf 9150485864056349065240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535523156041) (lf 1144024264971190336) (lf 44535523156041) (lf 44535523156041)) (lf 62129856913457) (lf 89619861864464)))) (node (node (node (node (lf 1204363) (lf 89620399128600) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 86865713807388) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553901350691461164236816) (lf 139646433361984) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16712114405)) (node (node (lf 9597722763) (lf 107214598438966) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 86865713922078) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711885013) (lf 14966587448) (lf 16711885013) (lf 16711885013)) (lf 8523817025)) (node (node (lf 114909770817673) (lf 684626312492679184) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638576148511) (lf 1144006672785080360) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 7010555458514021908492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326251)) (node (node (lf 10478164980977407000588) (lf 83570400133144) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5167996939) (lf 9371846809433940754486) (lf 5167996939) (lf 5167996939)) (lf 1925227) (lf 3440993))) (node (node (node (lf 10000375941) (lf 112161125400604) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 7516553244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 679955) (lf 1117004865827897420) (lf 679955) (lf 679955)) (lf 16712130803)) (node (node (lf 42334217707533) (lf 112161125400640) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089971177395601554) (lf 86868935262238) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608356753915930) (lf 1004407182319927344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3318163)) (node (node (lf 10182981044251920580612) (lf 9371657637358869921808) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1614019) (lf 116553870164012) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 936836693356052500) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 88521357598865) (lf 819738698689380376) (lf 88521357598865) (lf 88521357598865)) (node (lf 100344827939109294114947084) (lf 9372062982216054931510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941613) (lf 3244399))) (node (node (node (lf 40133315338247) (lf 107212987432990) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819243179) (lf 109955995140124) (lf 12819243179) (lf 12819243179)) (node (lf 729159) (lf 9372062998708729348180) (lf 729159) (lf 729159)) (lf 113643491687329514818043960)) (node (node (lf 113809185431691) (lf 139646432968739) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407855638) (lf 9371864810638310735902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 7674593206973476683784) (lf 6510321693) (lf 6510321693)) (lf 3178773)) (node (node (lf 3691241495) (lf 79172353867792) (lf 3691241495) (lf 3691241495)) (node (lf 8412670172895966150788) (lf 1144024264971190316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 7010555471708161441828) (lf 7449944167) (lf 7449944167)) (lf 3424585)) (node (node (lf 1351717) (lf 1116976278525132824) (lf 1351717) (lf 1351717)) (node (lf 61028197523471) (lf 123152819290170) (lf 61028197523471) (lf 61028197523471)) (lf 13503584177088541573222) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 123156241842220) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583335) (lf 1144027563506122780) (lf 16040583335) (lf 16040583335)) (node (lf 2023623) (lf 1004396184787566604) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 44531361898509) (lf 1117009268907638868) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023577) (lf 1008898681950535720) (lf 66524816023577) (lf 66524816023577)) (node (lf 2089183) (lf 6493920523659648335884) (lf 2089183) (lf 2089183)) (lf 3473695)) (node (node (lf 88520954912905) (lf 9371864802941729341456) (lf 88520954912905) (lf 88520954912905)) (node (lf 99135164195684672269221896) (lf 1144050653250650156) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 9003056039848619868208) (lf 62129453998121) (lf 62129453998121)) (lf 3391829)) (node (node (lf 12282290311) (lf 9150503878454858579992) (lf 12282290311) (lf 12282290311)) (node (lf 53331750412361) (lf 112157702848576) (lf 53331750412361) (lf 53331750412361)) (lf 111225344864161882050265136) (lf 954870333050617872))))))
set_option maxRecDepth 524288 in
private def p26650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aec6798cef000a04fc102809519ce09e413b8cd70d661c3c358872505461ca405246bb99de04fc10286bb0d621c3c3d8814119bd1ec63db8005027e1ee409f821f19ee02543d88ce68f7307e459947b79bca33ba3d8c2750bee33ea35dc7250d76001404a81d716a61ca405285b904851ca60eb8dd68d77001409f8205012a339c05180a719aa335c07e82a08d6705040278cf3054e07d2342c6b3001d172e0e881f303ea0b740278cf304ee335a002c09519ce00142ac8cf90492338429181d704aa33541e2c0a304850a9e2b2827919f505060e882d703e607c42b2804f19f609ec66b4005812a339c1638cd90282000c0028029005e00d466a8cf5078a33e412482a719c10f161e78684854f0b2467e82c119da180c677813f040a025467381d70146032c06880f907620f3c67c82430b3e16e467d80a5078a1aec15387250d621ca415b82d105a633cc2a1c27119bd05061638cd9012a339c0a08cf904aa092466a8ce10082028c06580d101f20ec41608ced025a0b2467e8cf90a8633bc051813f040a025467381d70486167c2dc8cfb014a0f1435d82a70e4e1ad43dc85ca8d77180c0ea85430b9618443db82f505650f161648cfd058233b430181d519de04fc102809519ce1f343e786b10d6a1ca439387b1056e0a9c16982f51b8e337a0a0c2c719b2050466a804105920b0467e8ced19de0f1434283b1079e33d42a386bb04711a160208c7318ea03442adc6850d0202821e2c449089633d41afc33f06970f3c1af4239867a151c225834a82830b1c66c81410d0633f20a0c60b012a339c1238ce103ae16cc0558c7318ea04d411c82c119da33bc0a08cf50ab61a041e2455b867e0d7c6e68dda879b127422c43c5879a0f1426b42b38d621ca415b4141825a180c19e854708961aec1a580c3028108e604a8ce7048e33840eb8238827f025467381d7027e156c0f68013008233541238255056633822adc13f1b9233d419e809519ce14f42ac855b19f233f412a824919aa338402080a3058e0b0466c8ced19de0344225803507621aec1a546c58fbe1ca235fc17b0c2b1b1437641418c2a050435f87d29bd30cfc1af4dd58ad2165a370c33d069618543aa86df8f821f421dbc27f19e504fe1648cfd012a339c0eb8c73058e3364677813f008207b46e4855319ea33dc225821b0cb62bf46ea8b02827f33bc1608ced058e33641648cfd03ae33540178dc919ea0cf42a3844b0d760d2c09f83b719f215642d981ed0473004c121413f99aa372467a82c919fa151c1638cd9005e0cf422582c119da33bc35d834b025a180c04a8ce719c208e435886df0e4a1f3409f81410c2602f418082ff054108e604c82c719b20b04676812d059233f430181d519de025467387170e5208e411e82b7043a169c1698cf319f609fc66f46bb825a180c0ea87510eaa1ac435d87290dc21f4415b861305f204fa6f3c7e10e4d373e3ef870e8f5b1ae438946e38a3e1b0c3d645b18b4608ea2d7c5af0b62135a30bc16d05dd0ace6eb8cf884730264123823884471f8438c40958446373c11186170566025230bc1d31bc50ace6f1821d860e374a04ac2c719b2088c10e8dc919ea0b2467e844b0a8e33bc0eb82b3002602540f685530ab233dc67c825d0cb633842d1823f0e2e1ac437142b3858e088c10e8dc919ea0b2467e8cef03ae0acc02081ed0aa633dc32d8cd90896151c01a833d0c2e1f4435d87550696336c1d8811901990ace67782b31bcb0b446e942b399aa0b1c111821d1b9233d416482c119b233f42258547006a0cf46778ced025a180c15987290d621b7c3a887cd028204fc1a5861301860c0417f8afa9bc709746704223844637861648cfc856704b41594ddf8e5237763ef87349bb70cfc023855d06b53766224844b19ea0cfc023855d06b9375e2d982428447088c66f4dd5893e116a371c7cd0c2d1afe35f86e28447088c6e9c2c119d915863ef8716844707441638cd919de04b430182d3056e1ca435887cd0446372467a854708961964309422399de0b4c0e88603058e336409682b70e561ad43888205044633dc2b081f29ba31c443f0872a9b9f0994679400b80160ada1ecc4f107b1373624e8dcb89de11626e4c1d7008e15740f645bb8fae1c220f3c5450066079a056c5bb015a090a6e3c21f059233dc67e85f70a7e157c2c14dc583a6013c0fa4dc38da237063f386f89b7f15442c94dbd8aae1a1a6ddc46b0dfa1f743c54db997e61a6c5fb49b385fa0bd417f89b29b0b10342bd8d849b6f2c0c2bf8b5c9b6b08bc11485530b2516763e587608b3713ec25184330a1914862ce85210b3536ce27d84a50a1d36c627d8423074e0fb26ccc4fd1b3136be6c881bd0733064c0134393873211c41c945b58b6e16d426b4dad8956060a6d5c4ab030936a63f1877e9b4f138c22781991b4b1e043ee86f29b47137c0cc85051b431bc43f1879c9b3f0e741dd4d9d894613ec2138d970986142a6cdc4fd06da0e9c21083ec9b330db41f84d9786da365627d842707d9364e27d842d09d2142a3f7c6f90fce1b923bdc4ad03091d4e38087a10fdd02ae0558242883f0de41a4841f0ea61f843bd4d9182ce06440de4d8f8a9e164a6c6c5cf0ba214ea6c5c4f90312361a6c4c47f08e6022c1ca4d87863217ce0af81a6814b33ec67c85f319cd028605080a509ad) (q (ReplayFast.packedGroup 6 0x50628c800719e60004676800519ba073c2b28cdf04ba099c6708cd7060e026c11f871b0fae1cb415a40298d0633e4069802919f5034e0038cf3000233b40028cdd039e098c134826f19c2337c66b814105ba013c38d87ad03ed00a63418cf9000e33cc0008ced000a33740e780d30fc21c640a08ce104c2097466b8cdf009e0b740fb87130fae1efc01441e1800a337410480368283073c183824d0b61034e3418cf9000e33cc3de80298d1617c42ef400983ee002411f4007800e001466e821d01a6001e0028cdd039e001c66f826504e209fc13e8ce719c233ec66b824505661c6c3eb8709006d001e0028cdd005233840038cf9049a0502003c007028300a4670800519ba00dc0f0870519ae1f7c141856119f5001e0148ce1000233b40028cdd039e0914673826b04da335c67d85a70aca371438787110fbe1f8438287a70d0633f42a4860303ca001c28f4029800233b40028cdd03b6097c13c8ce719f615942e5870f0fbe1c1401b825104a60dcc66a4001800a33740e78cef0002339c10781e305ca1c143ef870f0052337c0a08cf303ce338413b86b319ad079e0a08cf30052337c0f182e50e0a1f7c677800519ba0004673820f0ac2078435c41418052337c0f182e50e0a1f7c38b870f19de001466e800119ce083c0e782d7028207cc0f88ce10a2e150a014c02919e6078c17287050fbe1c5c0028cdd039e09c413f827d0a2a33820f1c001076e339a014ccef0002339c199800519ba083c0ee81cf00523384139827519ae079c66a834b19f202942a282530546144c0f141e799de001466e800119ce083c28d402999de00046738333000a337410781cf18e631d412282e50e0a1c1c3ef87e10e2e1c9c15182a101f2181c1408cd7013603f411e8cd50b4633e406783b1079e33d4014855b019500a6172870d0f321d5c014803f19b208e40f3460799ce17ec67d451b84a203f417282a10a27379c38342e599de001466e800119ce083c01b400185ca33bc162873519fa1c1438586590fbe1f0438b87d1000a33743038cd50002097c670824b0a92184428d85128c0f0b94000800519ba097c6708607049a33e41628735058633f43868cd90f3200cc3ab8cdb0232033c1d883cf047233d2303c00104be3384172800519ba09941358cdf03c2335a289c00519ba073c13586c285cb0004069ccef000a3374104826519bd033e067801301a5080e2548484803712b40c140018406006c6798001058a33bc67b8cfd0cb6025419a8b548407001400d8cf3000208b43948cf919e633bc19a801b000233dc32e8205000a1cd438387e10e6e0c0c1168c75058a02545e6826906421a0434a8c2080030814677800519ba088466f82d700020cd4181865903cf0b1467e401b8c2633bc0028cdd0412337c10b8cf70ade006c0f38cf90a2615342cb84a9058a199200dc1dd0c0e0b9400d82028c2733cc0028cdd0c26338439c824b19aa336c08c82aa8e7333bc19a8afa8c2733bc309870f0fbe1c1439ac00519ba073c16282c319fa33642a4803303c9144e2a6856f04421652000c1cf0e6a1ce43ef87c10e1e1c2c0f981f10a2600040f241e7800a337467781cf0412337c1338cd70e52097467085a3013608f438d87d70e12079c1618cd88e53001466e824d1bc51b0e3618cd68d770b0c0c145618b4e1aea28accfb19ae0ace2d386c2806f001466e81cf006d078602781cf03c207d4289851703c6158436141e1839e1c3c38887df0fc21c1438c81e30a2a1b0a01bc1e3056607842a28cfd006e33e2361c09b04791aee2b286ba8d6b15942ef46b189ce1162335c6450cc712a42c886668c27001466e825d04be337c67982090281161628b81f68ac31584382445386de009a00dc01b057d0ede0ee800519ba0944122825319aa33841b9ccf90697028c6eb40378aaa001466e8029006e00cc0188cf519b2335419f845306950ace0e7854903c508ee0028cdd048a090c670421f841233ba10ecce7027f083c67740a7856a002e1688cee800b002c0538ce1000a169c67d851719de0b0467682b305a20eda006c6c30fa9001609f800b19de087c67b82c919fa196c1608ced001a157c67d8005076d025633184730cd5001609f8cef014e33840e98005040a02546738333043a0b4411d83031bba1c5a006c2c1001a33b2159c0a719c2074c16382c919b233f4096860305660dca006c13f0016087c67b80a719c2074c00282c70592336467e86030a7e0dcc35887170f4a08f4006851e86e704fc0058cef043e33dc32d853f040a1ebc3e685850c260dcc6ec400b814e337c67081d3027e0814677800b058233b416981f30e221ad439580a719c2074c1638cd9025a0adc3018de08d77074c387871703ea150e004823c8017146409f80a719be33840e982050d760b041638ced19b2002c09680090a851c96151869b06051aee6778cdf05a6374a35cccfb0506335a005c0a719be33840e98005027e081428b8519047a1c6438d86b50d7233bc388872d05a6002c0f846af8b4e33ea2a1c2b71ba207c2153c6af001d029e09f8205012a339c67780a7066633cc16382c90582336467e8ced025a180c0ea854319be0b4c15b872b0d6a1c4415381f28a8733bc04a8ce7014e0ccc1388cf2814f1aec6798543000a025467387250146029c66a812719ae03f44a4472583a2) (ReplayFast.packedGroup 6 0x36c45a54cd98bda1b4239fc3c512922d4c14e82ab1af614846c9873f1695335e3e88b5485d313941744cd5826a0502130c4e304c131d6256866498e71914582c6230cc92c0e320866496030d1c1be45f389f22bec2f98b5706221e023dcc7b916ed2bfe3568b7a8d7b003c3cc86bc8d8718bc3614afd82aa05e257dc4f9064a17ca57ccb5115ef1ebc5aa4a9382aa0c043bf4a2d843a1b4a4e2c59d0dd51dc65528a9f0d522a8a36cc74f0db117b63f387708ad315a42f649b1878a0a640be84a31b26033c68e80bd16c21aa45b147d585360a644a6417d878a0044671806900da27120bac17d08c605d23e9c1c3129115f62be8b528fa31a6c5a947cf89d61c5627d81c10e291efe2cf87488eaf11043ab446188c6118417045178882145a3dec0bd07fa0422052c44101491eee2c0849500da0d8c20183828f731aa45ba47b78d3e2de23d8c6a516fd1ebe3538b528f5b1f2c3e447a788ea120c33247a189e21a1a3c3c69d16ad1e0627f86410d251dfe0bc817b026a04ec0378b4f16920f3622084ef0c5e0f323bbc6ad16f91d5e3108dca8e9b039c0e646cf891e1b3a3a0c6a316e91cfe06780bd1a391b0e22084ef0d851cd60b08501037e06d40c2818101ba1cd239cc6a116a51cde09d8b4f0283188c0a04735828601ca399c32b0d251cc609d819a8e5f1104361472d829a0514013472b8af60e0a174c0bd03310b9e173848305d11ca632682dc88b3110431784588e4b13ec38a407d810e36aa039c07d00e6009a38ec7e30e7d1c6621e834708991c5e3f387308e2b129c28747138bc61c22387c3630e171f9c3c3846a8e13191c325853a8e0f1f2c3bb470380d605ea1e2cafb078a2c0c3548b008d9f04ec0bc46cd89f607da361c14b08b11ae60748d9a8d67191433246b187061abe23481768d1701ac0bb46138322009a303c491083214120a0c441028117de0758d9a8bbf110435845cd8e9e1c0a2e5c32905d516ee27484310a190f1657d83c5160a1a8c58045b18dfa0b7c2d1c7dd0e6516863cf859f8fba1ba22c2c6430c7e14ea2bac46b0dca1f9c3c343c5878a2bea16bc2d70df115ce24984f3031e024c0d345618cfe19f429d455b888a19f4304454381d20fb228dc44109da116228cc44108b1145e1a684548a2b110422a43c58c4619041e28664805316b401445138316066a1e2c64109fe121c256849f094a26c457e8aff09b613cc33b8693062228b409d81e315260cb457b8af905e605640c58179076f066c1b9c21d0dcd078e0c4815503c6069a049c7ef02f102460aa8288802302440088092869715a42a685968667178c2f4853a864f01ac1bf43078276098621e826085cb190416ec4ff0cee1a4a16bc7e70f350b460c980dd036909a6247843d04d10ad63d0874c85671f9c3f242a381f60662150c4fb04c50a2627c8315031e069a13dc38504eb1dfc139c7e30eb909be3ee878084d311440bc82678efe1f8c3734263894a07da130c45104bb1e043ee86f3033508fe2b486908477036408542398c32187c29d421f8e9a361c3d08700843b1f8c37841f789d6143a0f9c6f90fce1d120f3c1891b16078e0cd81e18df21f9c377414189de127c22c413f8c8203f631480d3893e1992062c36306fd029e2498504814b13b41a6845681470bfc24c817a806f0eb46cb40078aea15cc24240058c9a1a4a001c00319ce001466e800704a633e41228ce103b609441a58cd4801300fc06840078012000c673800719e60004676800519ba33bc168820f066600dc38287070fbe1f843a087370e4e1c9419340978a9a1652004c00319ce001466e813f0011002e2dd86ce8013000c673800b19aa001466e8251006e000c673800719e60004676830719c200241398cd70016335407e8097000a3374018825104ea33ec38387090fc21f5c39386cd054a031405285f7076216cc67b80298a9a174a005c00719e60004676830719c2002413a81db0006339c0028cdd0696002c67c80a50b3e151412980290e121f5c3dd85cc8053000c673800519ba04fc0018ce7000a33740038cf3000233b41838ce103b6028a004c00719e60004676830719c2076c0018ce7000a33740e78cdf05ba081c0048cd704f633ec2b281f30e1e1f7c382802919aa028e1a58cf904a600da014c00519ba09440f08cee8013000c673800519ba337c103800119da001c67982dd060e33840e780d5009e0a240f885b90e1e1f7c3828009006d002e0ed83c48013076c0028cdd04a208ec0518cd48007001c679800119da001466e81cf001633f42a4860300120c1c670826104ba098c66b8cdf19f6013c16e856503ee1c3c38887df0fc21c1439582b70006087c0f24009800233b40058cfd0c06001466e800719e6073c0698ce10012337c133802919ae026c11f871b0fae1cb4053400981a633840008ced001633f4301800519ba001c67981cf05ba0ad439787c10e2a1c740a08cd704de33ec2d385650011050604d804f0b0a08fa069c00119da002c67e8603000a33740038cf3039e098412e826319ae337c67d82dd009e159415a8dd103ed002e005851703c633ec069814083c716840a0c68319f100a612e82690d5e3382005c00719e6000467680290016001c679800119da001466e81cf028233ec131826904de338466f8cd7060e013c04d823f0e361f5c389821f03e1))) (q (ReplayFast.packedGroup 6 0x11540be849f094a12a44df417d82fa19dc22a87810c8213fc34885d506220ed41a58011078a1edc2b9829b06761d2c3e587c9043e13ac28583f50c461ba2378c431038d1ba633086870aee16fc2ff421f878a004422a817d06961edc33b878106220ed42b9829b09fe087c19d87470fc61bc432089c70afe2db42c0c6210cc9087e3db89c116821c04275850b06761d243ee86e9043d15ce5ba877f168511561da834b00220f1467b87b108aa15cc2c086a916ee128c24d87328b031aa44e5457396ea128c24d857288ab00441e2845505360ed41a5817d09fe1aa44e58b7709d607dc2858581038e10cc08f81230a422d746db806f19d116061da8b7703860aac2c046f989f205540d34581876a2ddc1e28011069633dc0e189b1129d15fe271813b0a2511561e2801102fa0d2c1da87b119ee13fc5ba89c909d607dc2858455055626c44a643b5869605f400883c50d620ed424f84a915ee15fc17d86ad139115fe356857393922dbc2bf8b5a876b19dc35887810622137c3db8af7076a0cec3a387e30de2144c09a87570d5a272409d8b6e876b1edc33b878106220a6c4e4832f154605542b9813502761d5c5b7434b80220d2c25684a70d621ee21a5c17d152605f433b84ff00220f141a582fd07690d2e00887bb02fa1ac433b84ff078a160414d8aa703ee07043b8831506761d143f386f91b161aa427f834a954f1aa45bb458180221eec0be86b109fe0f145bd8b7509d607dc0e081c50a161dc43ea82ab129a0fd418a85810676364c213874b16c22d9c3e580bd01b21b5c08447bb80221ec65a286a916851ac63558afe82fb00441e2817d16b21ec424f84a509521ac44df47b1878a00440be8b590f6e00440be83c516b22d1c3bb8b3b16fa27345bc829b0f761ec419d47bb8d9a1d143a487e70fba1be43748c73166e362c55381c312a201a42b487bb02e92cee18b87410d461dfe27584fb0a161b344e484550faa253419d80690e9215a43ee8b6f0dd21d5c09a817488ab070c2198aa308aa2d6a10fc17500d201bc4a38433167505f60088b3f043e12b4253817c843f00441e28cd3043e0bc466b86a30efd335e6398b32843f004459f8cd3168e062c1e28cd716fa2de414d87cf154e13e418a8c730676087c59b4cd7878a004459f8cd3168e0c5c3a086cd0f9e07143ea82ab18e60cc46bc4b4796861a8c5a34cd380222d666718ce716fd19ee33d86790a751eee09a87ba967f00443bbc6a50eed2bde3568b428ebf1f743af444f887a04ec2898da5089d26fe5ac8b4116da271c3b0c06f05f615a2358c6b105f61a944e646b18ec21a9435847e586761efc0bd47bb8eae2dca3dbc2f105f631cc4df4701826a04ec3ab8b3e856b1c0415a833a8f630c4c3bfcc73166d1d863528b468e7333b419d46ed8dda0dfc3a787628def1d3c37b473396ba15fc5b846b1939a2d7c5b9857f80de15a6271813b02ea0dcc2894455892e01bc0aa817b0fde0a221dac2f106971ccc59a42638f622dda0bec7b716ed00461e2817d0e72270c3588b5109f613ac252850b07ea2d4c0088d930866109c5a580cf12920aac5a684e5017a0e74034829d021a334c369838d0fc6348c3b485fd077d00463588b5109f605f425284eb002219dc32086910c461a1c1a5866080230f145a98b490afe1ce44e1806f02fa1ac45a884a509d613ec2858b3916ae098c27184e5169e2d2c22086210862108c22a8949055600445a683c7053a176c3438ceb0cf615a4674426389f6098c25287bb0ce213dc2bf89c300de125c27584fb0a160fd40c5832105ee18ec0ac877f0dca1ba437587e70fba1f2c3c887e50daa1d843468ce107060e142fd85db038611945a68949097e108c08683b516951ac639c89c302fa0f1427984df09262d4c57b849f09522d3c5a4813b00de105c2bf80a70f3e1f743af86e90d612bde0be8b530d422d5c3208b048e731ce40be8a938c821ef62568b048e732d4c0be84ad078a2d5c39c8b5109f613ac131850b0f9e071454f894905560a7466c8b4900da15fc6398b3916ae1f3c54f832309f6098c0e28949095a13ac28583f503160cc45978ce515f605fc37c87570fce2d3c2458cdc8f7731cc597473f8c8a19a22bec623012905f61e28b550f76270c18087af16a213ac2be8b5319ae2d5c33b8a93153e1ef44a482ab0e7e0a74251817c8f7b13ec0e1850f08e60cbc34947bb95ee2a7c5aa8b3903160f143d78b5109f613ac2be84a70a1e142c0e283f512922d4c14e8dc7169a03643dd8b491b262d2c27287bd0da61f8c3788cf88f7701b43dd4dc7878a25245a9829d0556109c21185211696033c05e8d228e6719343994af795ee1f3c5a845438a020db421485429b8b2d3c361c4a10d850016280832d000936ae064802699f710f42274cf9817a067267bc2fd05f6272a67ac4e304d304ec1344cf380da0432676c21d0e8d339e3548b7c8b030f1417e87d50a421aa45ad85811af51eee3dd810b0ebe1f7436a4ce38d3e1a8c5bd4a93938605540c484f90346126454986e50dd61f9c3e586f90ec2069c18889c3093215f427584fb19c211cc34987d18fa22d5a670c9c309f6143c28581c707ea10cc2158b49169a01bc66fc363070533661fa84f91b26109c5a58b4d0bb603641ce87bd19b20f9266ec75b0da20e0c085810d06c20d8c06a80bd169a) (q (ReplayFast.packedGroup 6 0x50427787dc8fc7145428c814d06b51f862c880948f6f00444e1846902b22cbc31484ef0cd61edc5a446059476018428f89c30926137c4d8879f0ebe127c276842f084a2d245a683630c091f7e3dc837c8f6f127c32286290a2a199c1a2857706f9147e4e187b716a2124c28f47b78f6e01823eec5150faf01141ad451f9476018428f89c30fb226c43ce87691696016c00887d716921f7c08a87dd06c20dd41b18b4d07da130c1cd84d1077216fc31086868fbb1f744d847df8022018402d8a3b0fb2270c4d8879d0ed21f5c5a4851f0a0607245a587df06c20dd41b18b4d01d20fb4093839b01620eea3efc01100c228ec3ec89c313621f5c5a487dd8f3e1d7c24f8629012a15dc1be83450fb713bc28a47d7893e16441cb847f0c42199a28fca3b00c21f6402d80111386147c5a484970fad1f6624f84df0f511f5e030849f0fae1ea63d48b508faf016c00880610a3e2d2428181c90f96270c4d8879f0ebe13b424f86058c5214541a2837d0aee18123e5c36106c62d34074863d874e0fb2302c6210129147e1a683928787127c09a80b78c521462030ca3b13862d3c24784e30276018405b811f02460f0c5a5851f0a0a2d440e18433153e2d240aa834702ee15e61338cfa878702dc091811f00c228ec4e18b4f0276138c2478011086210bc2128b5116922d344d883630f3e1d7c2cf838302ee15dc0ac822f03f22cba05bc0611476270c5a7813b09c6123c00880b7169618f40448b49068e33ec3c187850b3a1854357837e816f02dc3e5418d83f20b9a05bc0611476270c5a7813b09c6123c00889b10f3a1e7c6d4875f0b3e11440bb860b08d20564597866b1692019e3dc838280c328ec4e18b4f0276138c247843d0ca221dc439805b07862d2c31e81230a3e14145a881c3086610ac54f8b4916a62d3427c818902aa0184033834706c60e743ca8cfb016e1df43c187851b8217b43a1870b0b3a18541f0860506fa1b3c2bc818c8a3f2d2c4e18b4f0276138c24780110f3a36a467d84510a3e0d1c3058b490fab12a42c883950eff11fc333463d9476270c09d84e3091e004431e8cfb0efa1e146d48dc10dee1e742828b5103862a7c0c481550bb306940cc80d50162176231ec345068e0e4c5a443c39476270c5a7813b09c6123c31e8431085e10945a881c916922d345a989b106c61e746d484510c161dfc0ac8b2f0c8a0f0a3bfc13b09c6123c4d8879d1b521144305879b09e610f4385863307871dfc278850105ca19dc33281b10d0e11b41e184d68c7b18f43e5cb51094a1f0e274850a8f83176c1f0463d9476270c5a7813b091e18f4058874f03162ce231ec01100b6140c0e480e70bb30aa409343938b220e4a28fc01103d208c42c882d98aa20d5a0f4c1eb03d237a20c6c5d90bb6175c28f863d0f1a0b6435e818d0df11ede24f87a88023004451d47b5807200f422b47b386a614523d5c5550aae198423f838e8f53139c28547a587720f842f687668f0313d43c047998f6e33da20fc33d083d078e27c81e2860f138c18346e18a8e1b823cbc5011b5d1e5621e8da68e9f13cc6d1468d851a1f52303c4f30c0d07c60e08a1e835313e40d441d183a207c215bc1d5056d0ae60ea82b883eb07440fa423d83a608f21a4c33d06910f8e27a83e288a310f4228444d887a11320d6c4f90359069627c81a4835713e40d543e789ee1a321f2c4f507cd0f8627a83e083cb13d41f241cf839e0792391c74f0e451ade3eb86b68d0b1f8434240538f96014a3b6c7cb0ed91c863e587208daf1f2c36b46db8fba1b6a098c7dd02611b063ee86c08f131f743ed45ab8fc616aa3b2c7e30ec91b1e3f186c68ed31f8c3b447438fce1e2239ec7e70e790e963a183a48f271d0c3e147918e861eca3acc7430eb11b2e3cc86ca8c7b1f0431e478f8fbe1e3a153c7df054d18f63ec863c8b571ed42d5451f8f52147a3c7c7a50a3d1e363d5851e897f1e5c25f478b8f2a12fa3c4c791097d1d963c984be88d71e3423546dd8f1e11aa36dc78b08d51b263c4846a874b1d941d241318dba04c2363c6db0261014e36480528d831b1c029400f8d82003a35bc6b7001d26fe0af81a789f2069a4d8c4930a0b13cc2824517893a13b428b473f89f2361a11fc4ff047d16ee27d85ba8c1312b439f41f789fe07da1abc33f06ad0d7619f835c888f111430440ab83b602aa099c447026507b60eb81ec8a2313ec288450f89f6143a286c4fb0a19142e27d850a88bb110422e44578882115a22dc44108b50ebe1a183ae86b30cfc1ac435b867e0d6a1f6c4fd07d9090e0ed824287df13f41f743eb89fa0faa1f8c4fd07e10fce27e83f28d3313fc34c469189fe1a4234ac4ff0d290afe0ee82be837714040dd41b58a0206d20dbc501036d06e628081b88d2713fc349469789fe1a5a380c4a30e01156e323855a815b076c05647d38946364a3e4c5011b211eee0758db08f7315dc04a41bd8a0206f23d8c18f06221be23c0c1a5097a0f8a2d0c36d08520e5a053c49309e605ec2d080a68eff1a845ab423f8c9608fa3b8c67700091d5e27e836d09091cce38e86fa85a31404168470189f613a4216850c8ae7190433444558eba1b9c0bb846902aa0e0c54f841b0fa50ed6305809484e709cc3b4434b82ca060a13ac27506f9038606e80e1004d087e1db817482fb0f14008834b076a) (ReplayFast.packedGroup 6 0x182c2bb873708a11f7638386fe8f970354083413393861804275873b16aa1264000894916a628ec4e0850b169e128c271813b169201ac2bd813308a91ebe10e85128f03139410e8769033212f41dd464986522a9a15ec649057a111a3bac46b0b3a0e0a3a7c57502ed1cde6d484548cab00e404646058dfa1dd43c04601800207322ecc4690cb605ea2dac49f0282188409a851502ee0d142d0c46906fd0fa63538b54870316d41f483ae83fb0db41f640df82b20be40bd407f86c60f8a01bc5550ccd000600083f50c02338403f8b4b0c0228ec27289c303862a7c0aa800107ea004443a887916a610341fd8b49169a128c044836d0b4216445aa8499006e13ac3028b4f08b217640bc82f9165e18bc28c872d02da07f40728058806f037c01b407f8c0200041fa84e90a22270c30081c3153e0554274800107ea00445a98655169a0e9c39b8b49092e1cec5aa857b0e9e016c089811700fe36c41ea83d308e20d842ab834507020d743b184590c2a05da3a7c00107ea1804274873b16aa181457b473b894a142a39bc7d30c0119565a98601000210043e98b488c0b270c24c860103862a7c0aa8a3b00020fd400884e30caa04ec2ec81768c032be45a8800100222d4c20b840516922d3404484a90b2216821c9c13b169e09d627683c280eb0d1c67d83b90eda1e0a006c4e104e900060008075001a10c45a5843316922d4c2158b4d1386125c1c98b550af618141b18a3b09ca180413ac34704ea33ea395c69b16ad181609a84eb19ba28ea300cb4f075b126c366427386fa09cc1dc439380ea0004150437786c61caa03acb510f5e01d206ec167004d01d65a8807501b90b5626983f281bb270c0068b5501ba1e7451d84df026708741d64125865e0b9206ec9b109b2136c5a7849f136213745a586210a2a2d4c1e386a10fba1a1a03acb55138604d439b8a3a80cf1b6c3f583e6801b003427580010a220036033800d169e270c5a88493026600040088d3f00ea2d5417c8b2f14761ea43cd879f1b82167c06e8a9f02aa049402d817681bb053443a887901b901d603380011a7e00345a789c316a2124c008887510f228ec3d4879f0b3e0b5466d817700ea05440aa8a9f05a21cb216ac9c316a20004099800d169e019c51d87a90f3e1d7c3cd8dc1092613cc008805b02e6049454f84ef093e18a43028b49194614541a282d50e160df431983038aee199a16acb490c52127c1bb87cb0fce3542033cb510f5e04d40068b4f02822d52006cb511386124c59d800d0266136c282879d1b521eda006cb5116aa003459d84db1386124c000801119b61414044879d0f3e2d246d4875f0b3e11440bb860b08d2019a006cb5516762d4426d843d1386124c27981330002004402d81730a0a34fc3cd879d1b52114467d83450a8e0e4c5a483750e16180400682d50586352a006c011040a1844181800d0e7504960c4874f034a02c406a812499cb0e9c1f54ce189d6144259dc9c3027628ea3c3c4bd07c504ce0008d4e814f059c0994001814e28ec4e1800116aa126467082f9165e2cec28381c3086210cc2158509153e2d2c5a48b53169a06242bd83630f0e1be437e875f06fa0d141a38b4f19c718bc28a4ce1814e28ec4e1800116aa126459d8507038610c4219842b0a122a7c5a58b4916a62d340c48155073a0d8c2bc8b4f08b205e43728dc10bda069c1f083110baa176c5ab8cd98cee1a5222cc13508b115e6272813b0d9e0d1c2bc4cd78d7a1e32053ca3b138600045aa849919ae029c0e184eb153e06240aa8cd905f22cbc3c386f90dfa167c0bb813519bb04ec5a7849b08b133660538a3b19ae2bdc0e18a9f0312270c271813b043d029e51d89c316a2137c3d4879d043a029c1d6c5131671029e4e1800116aa2d4405382f9165e28ec3d4879f0ebe072466b8499002221d443c813502762d3c277862f0a321174238849d068a2d241bf838506c61f2c32d8b4d1bb633f407483ed059a01d403f83ad0576009a053c9c314761ea43cf859f0ebe137c66b800116aa126400880a702ea11a409a813b169e18bc277845d19de0d14044837f1691335e51d800116aa2cec0e18a9f15ee19564e18155031213e402d8499002210f4271813b0bb21b3c17c8b2f168e2d243c386f90df617346d48cfb08a20dd432a86dc8f0f0c443c3872916ad334e3268692968f13ac59fc4a30a151e1e1918b388bb3062437286e71b8208742ec40dd81ba1e1a30bc55106b503760b5832d0c9a185c3cb80dd0e5917be2f783e09677000457c4aff84ce05da57bc9c1169d2a9e0fc82ee8c2f07f430b49c189ce126c28547d98af60e123dbc65908a11dfe18887288a3f19dc3484061873a0f82000c01100c200044e080010246047c28f80611476270c24987a90f3e1d7c2cf877f093e004409a83c309da18a422d83450fc22d246ed83850aee08c23d4c4df13610006030849f0f5228ec03087d90a3e270c24989b10f3e1d7c2cf80010eff1edc0bb4001938628ec03087d913621e7c3af84930a3e127c00881350786130c276862908b60d143028b491bb60dfc166836106c600045a6811307d9181604485910efe0e5a28fc0610022147c30289c196a2139c218843310ef1884439c49f012a1f9e28a85190b1a1f5a2f9c5f315f61f7633b8b568c0b0184302849f002218843f080950b1a)))) (q (q (ReplayFast.packedGroup 6 0x1e7c3d440e586e203941f641678322059c0db40a78322029a007c0b9001d1f0626886948e4f056439340dd82d203722f7c40d073a0d8c3e04075881a0e742f780749b9713a46e540938276123c0c480929baf10ac28849f3891a12544f94a1d82b2055450e4dd381ce06ea4c2c4f709ea2612387c4f50e1d374632b837c8eeb13d41b1877484d3138c0ac82689b9b062437c4dcb886214426e4c49900d6037a6e3c3631b7514c629885d29b8b0e745d3409382be024c4df472b86c61caa6dbc4750a1d36be0aa80930df1019e1b180668e5701ac395456d82be05644d6456b8ada15ac2424ce989b611425abc15902f12d561a38cfa8e4f055455a422384461c9a5a9c3b702ed2d3e16b8a3a969b0c040348174969703d46cd4b49894a31ca151c1550312123c09d84e30c0211443be87851b821bdc15181a48eb31d0c377400f817a02cc1a48759001d1b8e371805d001d2ce63ee83e495ff130c2854af98686135a3c8c791001d2a7e036810a9477136c2824949890606f22c4c5890b1e14ea11cc0d9047207922f9c5910cd117c606c81a487d3063c57c400187d2000425386cd16a60fa400081c5129228ec2f98b4b017a070454f84a7082a17c45a48aff16aa1a6c24a857b16ae2ce46e245e78bce178429d435b8aae0d6a59cc67709ca06241a38795026a2cbc37d875d06fa0e14234805b034e060c18884830d252cbe10e819c95ff17c41f484eb0be628ec0be88770be22d241f485f30002071451d817d12922d2c05e80cf03822a7c2538b4f068e15f43118c730b1a2ce45818b2f06ae0c7c1988d348be300041f484a709d6142c2f981c5147605f44a48b4b082a02f427281c1153e0624213808b169a0e7406c85f102a211a46d683e3026a2bfc3b945f1882a0e7406c81a50df61bfc3b48707077e17c40f245f380020fa451d81c1153e062427c81c51292129c27487d30a162d245a983f508462d341b180d90be62d5424a869b16ae19dc6d186330c9a36bc59745f380020fa451d817d03822a7c0e28949094e13a42858423169a03643e98b4906c60fd45a9818919d20f943bc85cd0be606a40d28b2f062205443228aa69b5f057c30281a50db61bfc25b870707c5368e34886930baa0c446d183e495f7062457d4da78312069a6d1c7790b9a06a26c9c34507ad36463778dc10bda1c0638081a49b0f37040d44d79813e032a1f5c36d07d5353e6c68d4b8cf61a1a69fc4bb077d348e0c4819a99fb0e743a14cf789060602675c0d903512d461b1806081e306f4076c0ed01e2009a1f4cb5116a633ac1f44cef85ae1412675cb5116a61a845ab8a93000133a62ea85db16ae339e33b8ce18c821a4266ec66d19b716fc34343a5874a003a651c58d0a7515762ae8de89677022c6d649c3882614123e8c16103091c0623483e28b5b0d143ea4581863e063c4df44bd8bb60f940f28469047312f40d2422b86221a4a099c5e90bc608e202bc5ad0ba5004602b822a80030044099800112922d4c2c0841b082a2d243808b4a8b03004409984eb0fa204cc00882a116aa13ac59d8b53138600044a48a3b169e04ec6518b4900d615ec13d8b4b0a22108c5a6836307061d743b18da90c2a1602651c133002213ac2834aff843a06621e1c47f07e500465a88b5307d200445a784ef138628ec000894916a22d4c20e87a90f3e1e742498621093e0f0c28a83450f022d2c28b8b4900d62bfa3c0c0bd0f0119ae33b864d06561a4a284c15905f21b3a1dac32d036d00465a88b5307d2270c5a88493147604ec26f800112922d4c20e87a90f3a36a467d834508a2182c3cf859f0ebe0ed44e180110faa19ac02d8b2f02b205da1dacb4900d614242bb83b4967704cc4e1849309322d441508b5484f70d1c270827b19f52bfe3af859f0b692be619186f895ef010c1ad47d18936143a395c15501b205dc357c59f0c0917661b180d90bb21812300caff08a117663af83828a130e141c1844b0d5d141e251850e88b3125c305845d068a0e142ec837e88ab11a40bd43938c9a0cb434c413382660fd4000894913862d4c30085070a120e4c5a5872b16aa12643e88b4f1476139405e845903421bd410e876d15ee2d342138b4900d615ec22a4af79b3e0d1467147d193861cac5aa849907262d2c000894909c228ec05e813b03421bcc1378cfb08a20d1c3058b4907262d2c0998601084e2d341ce89c3147604ec0008949017a13843958b550a0e0fd43e886770d0e16fc0d08879877e21d63b686f48fcf19dc19786928e570e4c09986010a12141c008872b169e05043108515008a1ede04a87378b2216341ad472b800225241c98b4b147602f427289c302761cac1da86f303410ed64e1848f04de0ed4228472b8c0228ec4e1813b091e00044a48393169602f45a9813307ea00442bb8591169201ac1a3878108a90e4e09986010a12141c5a983f5000225244e1842d08462d245a6806b092e0d8c1c98b550af60e0c3ae87631b52185451d8581169e18bc28a83c70d0e19dc39545818276138c3db8174872704cc30085090a0e21d443c8393169e188428a83c706a61a1c33d86430b010e4e4e1860114760e4c099842d1692108c5a6836309ea125c000894900d610f439b86330c8a2cbc0ac874e8e6f180451d84e313860e4c099842d169200044a4806b0a122d4c24b86650cd2) (q (ReplayFast.packedGroup 6 0x13ec1e280330396045c07c8039195e0ce46564039808600e46368c8f005700ac0384039848a0ce465d40338072325a004c03b006213fc28084c108de002402082c1058a0b0c28c8df119420cc417182cf192a325c64c80330086073c3828dcf03a2012c0278c6900aa3222021c53d0a9615242a28ccb19a2010c1af4041801200ec018847b09fe13ec23e85010392044c0208ca1021e0cc417681f904e20f140f68c9d193615641248ca6822713ec28081c9194213ec28081c908f613fc23e810f06620bb40fc8271078a169c01ccc9d048a326a004c03b00621324263847b09fe13ec28084c108de081408982c705960b0c01f84470392327c08a810f0662081c108821303b207fc100803907160e3428a814f003e00940048d8d07a1045666081148227081401884ff09f614040e48113193e0bf417d811d14361a94509411d88f611bc3118667059a154c02081ec822700ec1608112822b32c465f82151bea31c2089c4ff0a02328464b8c9f066208241718c98807700c423d84fb08fa14041888ca905de0bac0fc82c31476027c01d82fb0392327a04fc4fb08fa14042378cb7030100ee27f803b063a0c544f0403b89fe14044d28317135d00c6018811504be0454089809f006214ac01d84fb08fa140423782c703922c4c0e54115822600c427d8501023a045463c411d822613ec28081150226027c0188c91023a0cd4649411d8432166464541139bf2027e018811d013e32246508c9f04d60ce464e409f89f61404089809f022b04540e5409f82260474018809f1925044e08e80310226097e6488339191d044e27d8501054a32fc0e5811304bd0a9627d8501054a044c0e542a5854a097e27f8501066209f417182c1040e08a41e2411d806231bc08e84fb0a02072c08a833519210866125825f191900ee01d8219191632b4123827719550866128824b191e09dc65c403b98f2320463e824504ee31fa018c2190d9600c428084ff0076252c198847b08fa07e417682c10e1a08a24a5c4ff09f61404237833118e6252c34f86a51649252e27f84fb164e1aac59646cb8432027c018407180e2073a01dc031013e00ea2ccc4fb08fa140423782c70d9500ee018803b040a13fc27d850108de072c0e4833118e6252c10382110ade0b8c35d8087059a153c2cc494b88fa11bc1638225030500ee10284c909f611f428084c108de084c16482c70d0e15640e481ed0076060a3ccc18f0df11c3627d8501039602140e442258aa6089235dc4fb0a0205fc0e44225844a00ec0f6409f89f611f4280846f0392027c35d810e8d97072404f8182821f11ec27f847d0a02043a018c031190e0cd46424031806214ae08e8cbf054b0ce4661411d866e0cd465e4071809201c43864031996613ec23e850108de03e408e879900621b2c152847b08fa0b0c29546cb8f3213ec2808cc318e20854024894b199215240e781c90e1a05c4038c6cb00e1252e27d847d0a0211bc16582a48f3311ec27d847d0a0211bc0e48183058e0b0c658852b85d632a2131c52b0ba5086663d8219129613fc23e850108de327c19a8ca118d6098c1988c73055214841e2807d0f31252e4a58c9c8133091c04c421998f6252c64e8df9043203ec634822704c7329423d84ff09f611bc64f86690cba098a113c227055537e663d894b193a31ac6508c6f866a327a635c47b09fe11f4280833104be099464d824b192e0b04176494b8672327a10cc4ff09f62544352894a8423084410c8cad042a31b210cc219041e31aa108ccbd195e08446374df78c3a14ea660ccc3041e32c265bc1cb022e060a65acacb068e2b12654c4ff0a0233046548b11152b2a545694ca9998213fc2808aab1732082e1918b80840f081c65e8cad041232d2103c2071952083c65b42078416081c6574df5813e32826f9c75f19bd37c627d850103911d4e3a983e6998f32cc6504cc18a023304554c31d06360c5c5544cc189fe14046608b89062a2ada660c4ff0a020c4c18c8ac2996713ec28081ca947713fc2808a3b09fe14046598a9706462c7a659c4ff0a020c5418b8a9c9627044c0c1427d88f613fc23e8501066209f41764b11864a0c8455c4a95863e2f3a087c33104ca0bb204fc4fb0a0204740e5405589fa140404f810f00a91596027856494772c4454a831d162515962b281f48b4f13ec28081c9192d0a960c181c8842f1e6c07bc4891475015602a80f68427085c6638cbd042632ba111c4ad0cd1085e1118cc1042e32b2111c20f043632ca04cc0990b4e0a94111823c9bdf129c0e285ba9bdb0d8c1ff83e29bd723b447580269bcf127c27786210a292cf62ea83f294730e2c2a8803d06b9117e2288da505d100de2a6803685af117c234850505ae069a047c5590ba500e601c808e8e270b7433b8712928f251c51c80bd16792d3e2448b4e9b7b02f40864a558846142a4aeca55018602ec4ae4a55925a02fc52a4b2f965e1bea315c4ef0c5636f428a4de58dce08740cb4de39b4206722dcc0ad0b7202ac26b44b5833a28b408441a189ca030c0cf4197832e12d40d04de1896e0f824e2c6ff0e0e1bf427c8de0870b12642bd806b02f627141c24de181b20d8c36d84b707c511ae24c81788733134c0de40a5893a0292070c16701c105a6383846a81c303840b381bb037205a41cc4ddd8d261c4e38986949bb3) (ReplayFast.packedGroup 6 0x18062478600883f00b420f400d87f600321e1c3c30d2d34fe2ea85fe88cf119c1f34d278c42145a691c49f0c421aca67fc9710d5a265267cccf90d4a1ab44cb4cf992e61a844b74c8798161ab46274217880e33e410b41e581b2321c0f24cf9880e1e1a67bc5eb19791e3e3c7861099d7016c3ea4ca998421a8460e4c9f9952327c5f94ca9882e32a2665c069199533460168cd68a37127c28d4ccb85ee05ea3c3c5ed1b8203640d5c1ab035211a43c340e38852038a57cc44315f133261498108998f05fc1174cbf997e259420e8bf29987059401c4cc180f20d2a65fc419082e25ba65ec0eb084a0e9c1f74cbb853e0a4c59941fb883a101c5d3405983f601621e2c29305320f1222bc37f00b6060a1aac35508ad12f606c84bc99730e7c66b4cb781b208e611c846907c932ce2f58421874e10841f54cb180d6042a657c05b0695270e26e89c2995b0e74380c0d90e01327e20b8c9e995707fc02c4ca9880a2fb2143c5d5050d1f2e2ea85db0f96301a653c5db14c5114609d8450994b2f1c18f8b90994719ac5c54ca18a32117424e8dda993f0ffc6044593847e164c6c78686993b12c41f04c9b80de152264cc60b19b5325e18c831d14a132560af83190355197e18e865e992718bc2ef4c9183ee11cc16e4c8f89ca078a646cdc1051105b606a8d9a81c70db41f8407780ee05b40714c8b86c60fdc1bf4273873a09ca644c0b1033d07f60fe8c06807f00fc0a74c878ef217340d2412b82f6016c095463d884a18f2399c733061d3216676819c990302f41a38794928712c40ce478f8f1e1f32468c4e501860672346c2ad0619169e46881a887ab0e9c21283d485371a342d3829b128508260c7820898ff02ec0ce4783868e1e0c5a84c7d816204a25a8c3f716a131ee0fc864d06560bba63cc39d10ea0eea638c2ff1b5d0d4e1a9820e98df361c3a24c6d81b20e746c8819c90f302f443c838a98d30c645c2420b864a082a3c1c78318d131ae36c878498d31234270844c96ab0e744a34b4f9b062cb62ab83568a7708fc29d4b138c5a37da588c49509c20d1c226865b06f92c062068b00934b105405f89a5128d225e251889695530ff46cf427386c609ca1f1c3fd07c5295623c86908bbf126c2ef4a3b89460db4213839088a70d0422949f3881e04324d2c10912bb1b643b7494b8da2042a193c40f064d0e1620a83470709251e20a80bf0b8e0efa468cdc30211119627c84648b3319343484465873a03641fe8599034a11943b286fa912f109c28545938a9a164a440c39d0a7920d618e8319177120ce603839d07f60efa3f7c62d0c3a0cca3e5c4291b311e0e38387828f570e742f6874308ca01823d2c7a517920c745f147a5862a0c8c60d456b8a4e14b42ca455d8a4e14b42c943898ad6164a0f4c389070e07a2023c0470ab900f61ac83571bb600f42a882308a6b1b6c3c545318a5214d42e945258a4a14c21e0c0ad09ad0ef61de84b107811df611882290ade363a30bc3870c2d1cee06c83e28e1b283c1a389f888df11bc26b45558aaa155c22e40118462004404645538b7e154a365c05b0f951b1e06c8da288770fbc1f9836d08751aee03584588cbf0c6418a8b88876b2aa41da8ac28b4f1a3414983c48b330e7406c81a50fba0f8a14dc29b052a0f122a9c4b31a7d152618a81550f321fbc05142638682110c24241e983d208c204bc0970a9a098a071c0e303fe15221b7cd27089633fa0b1c47319ed01660b1805880630dbc018421183ba0764176418582ca08440c2454986de01621dac315076915161cb83910aa237a229ec43d09c21d92295c8351066009a286c32b0c9a059455344db8d9a11cc3f341b9837206ec2628db6899303ac0fec42903f9131e33b86931bba11cc31544c1862e0c4c528447d82d60ca40dd43f181d617ac1f8447b88561434238847507da134c0da443f89c22d521dac313062e2ada1c6c95d128d0e2e2728cf884f7122c13d42278a9a1eaa10cc49904310486090822687030c6c58840df8932037a1afc4df1a4504c621f8130860f10fc363421389fe084a171c4e914a90b4624c89f2854b1294581427d82d60ed2138c4eb0e7502a626b80a90701097e1ce87a4843318dc17c865e80e706fc0b0818505a201ca10ac39d1bd9084e2218341095a1904242421188e60bb2107c49b09ce145208ac64d022908261918cea840f0cfc1a0808709560e420f6c4db1bc603da04fc53b067e015404f86ad0d4223744728de705ca2a4c4648311102620f40f6832f10bd07b626d81d18276078a0c0c8a5029712b4639411d8316010208bc4ad08860d04322811582ca1212089cb4f034d044619f8de6821f05ac177409f8a76015448588d10d46243c45682e506220cfc6f388f711a2211c440829500e2225c549881d05e61ce42bf4075895a2c0a038c32b05c9015635486a711a1013e17f846a801b0d8c2728497068e04ec67d800d0efa17b403a40438b0e328a020c48f060d00ee25381f6807307e4176403384fe08ba018c1fb00b100ae01f83cf1bce053a004c031007600240b8809f058e0b2c0a58033198632c46638115008603e46508117022231c40158c92806700c4004809f05860b1c087803304221aec64f8c97041e3272019c50109fe0cc423e847b0062002404f82c305da07e4138827d021e052c16582c702e2))) (q (q (ReplayFast.packedGroup 6 0xb8c28587938c2e025235dca4d0316083c2ef813509ce226c44f82e9174209c41a98485878e1a1c33d864301f90c9e02989d306c20db45cd8497064d031637a876d0de61d7c02989d3149a0e5c5d085171736125c035840301890e5e27280bd155109ee14784eb051e2ebc5ca860b12aa0e5c5dd84a500a6274c2478a4d0276142c1fa848505f6025458585770b222e6c035827b1742108c5d38cdf0eba0874330c57f170912162528a4d00a6274c2428bbd0cc22e6c035856917091986252850b149a014c4e987d3084e2e845d3839d170a165627b84e3087a062c2bf86710eb1121602989d3149a19043308b850ad201ac0348b9b0b222c2a1cbc28f175e2e5402989d3091e293409d84e30c16255417f8b85031615fc2b4869f0de6016c0358bbd04de2e6c33b8cfb09461f4c34383450a162e842df8a3b07ea371443c428f851e2ebc4aa8bb50e3e0e5c5c244598cb22eea1cbca4d00a6274c09d84df09260e5c282417388b204d40ba81770cb605ca182cba10a2e2e6a147cbb512aa1c7c526805313a6137c24985050f3e167c3af879d043a2e143058a4d00a6274c0c58513071604d45d085170a3613b45cd86bb1775052625384eb0a1618846f38141029231d404a86430c2e15441e38d4a82b707141504053972a014c5de8485176a2c442ca8b9500a612145da81c106622acc3c98a4d12aa2e145de8671062e062c1fa81710d862ebc271869f1776188c5998cbb096a02ec06c819d174e1bbc37a821d0846109c6e0873d0dae1d1c0678b9b034e0c34147833b1a72056c1824595890a16545da4b11838a16da3c9cb9500a62ef43c986a517691c7e38f8419173501ce25680728f27129c300428f851e33ca040c0810305128631484a08e3f104c0fd8d9b17411ad6332861f0b2d04ce09a82e880a72e540998bb50d562eec09280528267014c059c1c10075014e0998bb500a626344aa405382662ed4253805307ea1802029ca4d172a2acc4c38133176a129c0c480530f862e8427280bd033a0ff43778ba71b8217ac0d480d515fe0fba029ca4d172a2e14559898702662ed40c48689113a226458880b9017602f40598ba1085a108c5cd8ba706c603643c38d830dde1bec37f871d0e0e0f9439d85a5097612c4187830d0a2608f4096871b0e3e1adc3c9805f02ba1ad40294b1196662e545c28ab3130e04cc5da84a716221b0c5d74b118cee0a4c526818909c6067425a86ef0de6087406c8dc10ebe09bc3a38ba705120cec17185eb084e11a45d08ce117362c445dd44b5949a2ccc65d80bb09690ff60c480bd07fa31b2634c7d3174126360e2803a826726345ca889b113e1aac5dd84ad026508ae33b822a95ef02140c1498d8c82262e2698bba931316f458947af867607cc04846998d4a2ef22dbc2a10d3e2eea1d7c5b7075d134e3558b94890b2e5435586a517762a4c5de44538d562eea1a7c4d3098a10bc1a787ae8327293426f81930322134c2678187098a140444d8543174e1a6428283f507f22e840cd86f304de2e5435586a517762ef42548d270c822ebc2428cfb08a60d143d7c0c907a51a665c28a4d072f1ebc3ce42e789520e5a0ecc1dd03b20b9a240c32f01ea1a6426884d507e612040de4439855a111a21bc4370a2e10e24a0c319062a2e1a14dc63702be0c7c24a80d9031e06b64e281ac85230a6c000829116360a5c4a04291851e0a444b74987862a31a208ac4ff02291ffe3ff8d4492d7093c6aa47ff9a92092c68247fd826a32ba300c4eb0a150c0e1b184f5092e10f409d84e30c0205dc30586e50dd61c2c2ce86330606337a392c43d0afe1bdc36e459589d61c92101c5970b2a19141014757819e13c405041eb8b1e07ac116474d88c6323437744cb8a86132c3ab4305860a377c15b407592d601d44c386ad131101d63fe874d131a2624354898b054201d40e347fd93121ff4354898a8ffb04944c6874d8d462622313c4a50ae504ce28f813316051116222848480eb01d43ff87fd0aab1904099851e82f3056417c81788a9b189c2a68094836f05ac0db874d03790f3e2aa845d0a320f3c24e8af686bb15441ae4c65870e0d5a625cc0918961a94628469d98ca36dc34e86a70d36306a15bc603056d15062a081ce9b9f0c740f14b5785e62d5a59fc433167d370e0e287248e07125c3814cad89ba104c4d84ca98bda37040c48cac98f313942ef820f026a0d1463c819688f710ac23d46e18c061b821d5c3ab07e531966548dc30d461ab46324dc398c21a94633469d9b6e307c34e8c169b6f1a7c35486ab18c532a66548c189b3f075c0ec8228999f0efc43a819e8b37070c2cd4cc5998a19646674949831e057c18f81ac8e5b1cb42ef472f815225220b9c49708d205cc1c144a189421cba6c8c63b05c11c062f68dc10e01363e27786770d0d1c363868a0099631064658447b81d211ec0e184c3098a0fb424081b48e6b03e465f8bf10836305a039c735032201ca6c3c13b1b5d360e0c78315035132de60a86a118212a7e5cc86a117291a5e32685eb06561a5a3d9c6a50cbf1ab462e46258bda370465b429985322a7a11cc0d91b8217b43c383110d2e175411c407b8c4a127c3d9403180f600c21dac65f076911ee0e1847a844f12a41134ce9891233a221fc48b087d16d627785b488bf138c22f49c5880627122bcc48f0af1) (ReplayFast.packedGroup 6 0xeb46e58baf17422e1421f8da50afd013e4c38a4d0312014c4e980b7176a13ac001804f177a2cfc5cd849718e22eec07fc6230549013e526805313a602dc5da800301fe2acc0aa8189063a069c37d86fd043a167c0278bbb04e210c45d084e5026503fe05b8bb50006070c2db40b7972a02dc5d786a5177a1aac09f8bba816f02dc08086e6816f293405b86f301fd02de02989d30926293426f800304de33a467d8345016e2e9c0b986cf02ee016c0c98b9b06da10a41c884a908b1064e52684df00a6274c2498cfb068a000c21f837917421ea42788425074e1e741e9821d016206940cc417389fa293426f805313a6124c67d83450006226c44f8155156603a40b98b9b087e2e842788425074e0fbc1f680e507a60f442b884770192031c2e8867b0c26135a0b9c00300a6274c0aa8ab301d2054424984291b32064c0de8b950d4a2ef434784cb0952114a05bcb950d3209bc674860b016e1e74080c21d149a03fe26f8132816f19dc52684df00a6274c44d889f0f520fe45d084f10d0e17442e787090d260c440e887e71565000e4aa800307ea02dc4e08bb50e3e106420981fb17362e841d3836d069a1274276839107a61ed46bc40b7816e2eba07dc4d3176902de02989d3091e03ea007c4e308a1000e0808bbb12aa293407f8ba1001e000c02989d3016e05cc5d7848f08be06960c58b8482e7003c0808bbb094a03fc27389c102af18a428c8515029a1e4a05bc4a500a6274c526813502762ebc27380b682032554526805313a604040358b9b02ae04d409d83cd175d055e4aa805313a604040358b9b0932293407f8ba1017a13940078003032e1bcc1378451175e2704213862f162104065ca805313a60bfc52680ff17421394007810102ea1b9c10e81338a262e12080c05313a6293409a813b19262eba07fcb95001e014c4e989550fa62e6c03580ff175e126c1718ba702022eec17f813301de05d2099c05313a62e6c1b1895500d6125c00786eb0b3a0dfc1a281078c5e083a081c4970c52031428a8135068a1bb2080c0ff175e003c3148aa881ff014c4e9800f0fa62e6c24b80fb8006293427184510f0a1bdc33040f38f820f0a077c13519250316314851a801f014c4e98a4d176a137c3d4879d043a25545c2818b033a02ec5994003949a014c4e989550c16003c5598155031203fc001806b173603145da84df0f521e6c3ce8dc1043a069407d80ef03322ebc09a849d09de1462062c95500a6274c001806b1736016c07f800f1566182c6348a4d0312014c4e980bd018a2ebc09d848f0f2a03bc1a286ef147632a45d340c5949a02f4272818900a6274c0aa820f0bbe0d1409a878105d21bec37a80c5034a1db45d380d507760e6c6cb400381fe29340078ab30312014c4e981550c1625540808baf00062e8427280bd01e6083c2ef8345026a1e0417486fb0eba1b9c37a80c5034a05dc3b68ba701aa125c1dd832717360e6c6ca40f392aa29340018ba1017a139407f800f1566062402989d3176a378c3d4400392aa003c55980ff02022ebc02989d302aa182c52685171736125c0018177026a177c0798bb50ebe3762001c955001e2acc07f8101175e182c28b8a4d0312014c4e981550dca167c6e0879f0be206943d48ba701aa2ed46d884230bbe0dc432a8002820329340c4805313a60554271813b091e05dc37286e70b3e370410e8da90f3e17c407782e919f61ea45d380b117420d145da83a709d2108c1e940ff949a003c559818900a6274c0aa860b12aa04040818baf0276123c0bb86e50dce370410e81a501fe03ba081c9550c160fd408389c117690406526818900a6274c0aa806b020604045cd81a50df608740778baf020e145c5da8ba10266177a077c4e302760662007c95500a6274c077800f00b601ac0348b0b17360fd40ab8b471769055e5cd83f503f60db44c5859105cd003e0078b94820b12a458140b98c82198a007c0ef07ea014c4e980b9175e123c526813b09c609ec06a8955113a22645c285130ad21bcc37a82ff0b3e09bc36b8bbb02ee33ec138815302ae151c5da8419001e0ce408240ef84f602e45d78b9501aa25545c28a4d09c6062c25a40b984f6035407780f50171041e20c8413060902e602989d3176a124c3058a4d12aa227444c8ba703f610dc3d4879b0f3e1e8c2f6875f0b3e1b641478135042a2e8428b84ed173601ac6f6836319be32c4083817502ee05cc1d183e5043614fc2af85830172054c0ab8790842b014c4e98a4d0f521e8c36c879d0ed21e6c2f680bd073a0e5c1f18215020e0d141b08b9b00b612741c8428f80a6274c52681fb0f521e7c2cf875f0f3a1da43cd85ed174e124c30580f317420e5c10a83451736127422d40f38c16014c4e9851709da146c5cd8bbb00d605ca077c60b041e177c09a834504f629344aa80ef032e031407a8ba681df182c107834504f6255444d889f051e03145d380ef01e61cb2147c60b12aa293405e8ba10a2e2e6c2ef813504f6014c4e98b850316066c2588b950d760a3c17f8bba851f255402989d300d603540ba86e50bda03d45d3840300fd09ee3058955051e09ec5548c6d17751bb6376817498db083c2ef804509ce126c5268b950d3e2ef46c7850b078e0d6c1fa8ba1084e02f4588cc79174d2aa64aa8b85041e177c022834509ce126c35d80c5174e)) (q (ReplayFast.packedGroup 6 0xe743a180928997347468682451a2d114e0c58497068e02f409d8794864f058419343038cee164a05bc61d016d003e00780530a8e1e3a0bec13b0abd055e31485de81271d9c1df40038002024c328800316b1024e22980930995040e15983e68127055c04984a500021a8c51f82a104e213ac3e781c307ea27244a685f316c21f4c1718b5b16ce0d8c035817d16660bcc0ac830302062dba0bec15700021a8c51f847d02f917ce049815700021a8c2758271147e05f41d885f30c42379c04a838710e517ce0ab80010d46024c3e789c9147e05f45b7847d16660bcc0ac8cf50af2182c3f08b5a88fb05ac322864888a7132c0ab845308fa2a8a2ecc0d90265114e229815708fa17cc0ab84f7012612944e48b6102aa13a43e982e30a162d6c5b383f50862125c1b1894d00d603642ec86050aee19a43198613938a1b6c25c85f08be7055c04984a50be600043518883110a25345b08a3f02921f4c171818916de2d6c5b3848b01b204cc0a58b328be7056c04944538762114c000815701261a8c4a684eb02b62cfc51f89c9085205f443b8b6e88a7114c0b880f90126071c150445382ae024c2f98613084e000407c83b10d46114a2f9c5f30c4a2d6a309c271012517ce07c83b1019e17cc05e86130c4b11f40ab46139392220c44283b102ae024c252800300020c740a4817d16de0d1c2be8c730b1a0cc41ab8d348be7055c00086a3147d157e24b868a8997000c5bf8b7b08fb1a8c000442989c604ec6e743eb81b2100c1b181550d5e1c0a001c00300010d7e24b806b0bb10cde31b84cb1929000e344815706be28fc344815706be19dc04984eb0006370c19b800503862ccc1d68428866f1a240ab835f066d000e344815707d60d7c049855f13920bfc0018aa3038e0eb46488b6f062211f2001c55f0d12055c1af8677000a000c4428883065e131c214455f81261a240ab835f0f9e0cde55183eb066e19ac027817316850cde04984eb0be6370c19b8aa3139207445b7849b0abd182627187308be7253433580931546013c0c486370e7e057c37d86fd043a167c1c58b610fa62d6c24a8dc9138a27245b384a705c516de27280bd03122cbc39f44cb82be27121f5cb7b06bf19dc04986a914820d7c55287cf000a272c59a82f30996126c1f58b7089971aa41af8aa50cee2904444888709962dc4315832f1bb9132e04987cf139619dc0028b3505e60faa1afc6a91482024c0d1835f0abe2dc4265831106321ca459a455f89d6142c0fb862f0a3a1b0c649814d0a2a071c1e3843306b5132e04984eb0d520d7c28583f503ee19dc0e889cb038a253c265866b1669132e0c480930e7e057c37d821d07162d8c3e982e316ba2da424589c506c603643198da286bf024c239849b094e0b745b889cb062207420abc09302ae0d7c1528831105e15521afca4302af15f41af809302ae2d9425284e902fa222c446858d0b0e19ec31186650d0e18fc6c64157812603fc5be83b10126055c1af895104e213ac0be815b085610cc4e68b6b16be003443b8b7286bf03fc049415780020ec404984a501f20a7c20a81570c8219a4138817d19ce164410ac5eb0869055e1d88093094a09c4275817d06be273410a815716e5085600084cb16be164410a8095166e182c29fc2f304d1132e09d806b087e31ac6de435f82fa222c44683b101f2033c05e800101261f3c0a48b73029615f41da858d0b220cc45af8357068e34d20e9c1890081069e0c4835f03c2069a069c37302ed024e049800101a61d045bc40d380021ddc049c0010a7e034c26586ab0d5a2dec1728641110a1a242aa81d3065631d404940d381a614fc358800081a714fc320855f01a62dbc35680008abf188443e887b0aa914fe29f8b770c82157c07e8b6c8abf14fc5bb86770abe0014598800116822a4c4e38a3d0b070bcc0ac85718afe0dcc367455f9542157c32082e51526188c18889c7147a034c0e88b6c8abf2ddc29fcb750d52000228ec62f1b1d05be00e802502de098a28dc15905e613f613d870289a7118c28241f3867607cc6c544cb91061ab443f44b582b21c0a23ec189091e361a23bc1591995117e0108025032a2be222dcc6f0675116606c86251295074627181d088a728fc4a68b6116ce114627283fc889701ac181443786e62d5a214cb7b13922d0c5b78a3f0a120dcc2bf43ef831236ba1f5c1590d9e1b9c10e857f16890f8e1fc87a88787137428242a787fe03da049c9c91666024c51f41d395460cbc5be409b83a6026c02482a68727195c1a6c34d017602fc53b4371858e32821a6c97d018624d21a4c3491a060914680434984a2091c6a14035889600d4370433d867a1ab461e433d84fa0a846214327810a1dea183c0d9031202ec1498109060b1b443698701043a250a173c1c303490a3e076879684fb1aa4620427b8f7e0cea10dc4a3084e2bfc1f541ab8ee61bec0d54215895219142f941fb80c61b8a0d6c27d09aa0e4a0d2c0e708f9024e18c82f301250666271813b062a078a0c9c645095a1ad43044173862a0bd415a85808267057c31d8325035904061b1840307c903ee19e854706921d443aa86df0c2214743018307054d02de33c82bc80a704ec67d404f809e04d4526805313a604ec5d781411776324c07d404f972a02dc5da84eb0006014c4e98a4d167e2e6c0278ab30386) (ReplayFast.packedGroup 6 0x6e4347890a84c70a9c48e86a3122d06e62818024820f0cbc6e94019803200b400e80258cc6245c3558906803300b400e8263054e006435484fb067e214c41284eb0cee117c00288a305e605642b8810711fd00662ae88e7122e0a9c427818b092a0064012882105fe1a3c47d814f09c604ec0dc844f0ad20334477837906f6200c2188d4084c700b400e8263122e0ba634f891a84c70074016826305471a8c48e42638d520072109c1c31b9506e62728347089d033617f806b043d02361ce805589ca21e200ec8d9005a237429985370a7214b4293801d013e1a6c27d88e5004313ac34c401d803a1fe401688dd0a6614dc29c852d0a4e039c010809f038606e2010c32f0425007601688dd04c6006400e80f911b2102415184ff00aa0a9c409849909d619dc22f8005112618dc0ac80210fa6157445e808d00d615ec63b877480432374409867709fe13ac22f800511260be40128537057e20f41a1844309ae061c07c84f50032008446080cd073a02f46948c8305d2341c0d88d2c85d313941848592854f13fc27586770f9e117a02ac8d9005a015446e42a391b200b446e82138d3623920f2c18b09be1ea405d8de2826703643388409054d045e3308d5f1ab2091c687402d826600b408b417d99de369a08bc5330a6e14e42968527013e2362016c13304c600b408b815b0ff1045e08b821310bd045e27d81171126068c06c894909d609c422f83f50cda19dc47282a711b100b60998263005a05f20c0c3210c760f9a0bec4a510be204c33c86b5107a224c464817d118206043fc81c30b7506060ac88d908121294138842d089622f20bec6b51192204c41e813b09c6062c1ce805d0ff20ba437a876d11b2251c000405d83860a82016c13304c60cfc0168de709d609c41fa8813119201743fc8b3f107a22f400688d880bb0cfc6f388c909c205541ce818f00ba079433686710baa3384472405d82aa1192016c1a3094a13ec099826309ea0cfc6f384eb04e200b446084310fa61fcc3fd807502aa125c1b1843d08be19dc40483e90dfa1b6c3198b04805b09c41fa84eb067e379c0c781a309f6194413184f500320094010801d02fa205c6f58155087a123c2f8845f10821bec37e866d09c60a8c09d8da90b3e1d94029872b02ee0e8c016805c82fb063c3e9818102aa17c437e859f02fa10a4295855f0276213a0bec27107ea13ac27d818f02aa17c437e859f01b2068c22f866d0cee0a9c42b86e302fa23a2153c5cd0fe21bfc38385db0646119c1f241818fa6036413883f509d6068c27d8821102a0d8c22f86771052176c59c820882670a9c0c084a502660f8c639880c87c704cc0c084fb07c6045c275845f0cee2294103c6a3009d04ce13182a707c6081c0c086ed09f6063c1fe84eb04e2056c22f83f50cee1c7c34580d911de14ac48d8429091604ca38fc4fb09d6117c33b82630d46215c404853d860e000a1fec18f07fa1a8c1ce84f50e7e1bec27d84eb08be19b433b853d0dc50ff6427852b02b6138c1fe88028ddb0b3c25284fb02de190441486a3104106060c086af8a6614dc29c852d0a4e027c48343e383020a9c1f188210426241a345c8031bde23ba1f1c181054e0f8c40e86a3036620a21f1c5330a6e14e429685270426027a193c1bf064d084e0e082a0840f060443284fb10d213ac22f86770d4621c20c0c3e303021ab443441818d160c540c786a50d5a081c295811302a2057c1098180840f098c1fa83ff080e239c10388028d170a9c1f1880b031e0c5419f868b1bce1a9440c882902260b940af832b10191a2e131840510410f8e35286ad024a246a153c5370a72149c299852d07c61a2c04f890707c61a2c15381590a6e14e429385330a5a027c352891b0ee2013a153c2a70a6e14e429385330a5a0f8c345809f0a570cfc6f388fa854f14dc29c85270a6614b413183e30d16027c35782cf0cf212a4295857f043a1e7448382a711cd14ae42386a50a56215a357c5370a72149c299852d07c61a2c04f87008d17129433c86b50dda1a2c3578701909e1aec02746af8a061a8c0d988570d761aba345c8fb0d4624040d9c64103661a2a376c4a50cf2140c0a881590d16013c32086a30d5d10a63e988e687c710a41f186ed09f613ac22f86770dc6066442b46ed8a6614dc29c852d0a4e027c19f8de711f6066442743c387f20f0a1f1c26308520cfc43886771bce13fc431882d08be15fc27584f1043a2194430879d07c510a635188690d461bb435a884f085223ea376c6a5108e10a437046e3867e379c48046e1867e1b82357c90f114a05ac35746e19bce23da295c019004a008400e852b065a0b9236fc06f19e11aee179857083670b940d982a08d6b0cfc314820e8d630edc57e46af8c8a1a2a131c8c50a6614dc29c852d0a4e23c4354809f0d4623cc27d88f5094a0a8433b864105ca13ac13181b308bd1a6633b845e8d1f0cfc083468b89f6129413146798c8a19a6280816b04c5198e29b85390a4e14cc296809e8cc31984128824b1ae1198668f82451a3119766868d17049a34c232ac31517cd0d7e0aa835e8c93030c05d897e8c4b030c0f6461d8236033a2f9c5f30cae19646bd8d6304a234ba2f9c5f30c3a19746b382511a6518766b582511a7517ce6bf865d1af903ee5168dbc80bb017407d45938e861bbc1c5409389ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2c84117828b0675110e22185068b3b316c34f866b18b90e0e04186190b3a0a7404183830cd223fc47e86a318be19dc19784db1bba070c03a829f17b60bcc189833b0e8e08741cc4669810616741c18ae703121cfc6e087450632198e179833b0cc30a5400146198d5228322cec083070615ac5d8458f8d46317a2b5c6a30cd6317a1ccc67709d618b434385d1000616ec2a743838d52020a1acc0f50732365a14ec083053a316c1a7c6ab18a90a7604181af8ad61aa462b407782d60d640738077069e1e5a041c1af0a9e304c608869b182a187430c8b9113d212645e3818b070601d420a858f17de020c58b806908ee0a7437586d71b79163e6e486e7043a0e2a1c1cbc70a9e0e0c21cc1c309b50e0e565858106a31bec10e85bb000506be6098c110d36305430e84eb0c3227a43e9830318261f4c5f7857b0cee13ac27d8b9109322f1c1a880751b9201ac20d86e50dd637042ce858106ee0e0c5658c0506c2108c1d38db10a2233340d784d686a32f1c33b8c1317220be431b81591192231c2188dcb0c02070c2398acb0a3e32942c085e90fde1bf43d085a31b1a10e416f408389460ec427584fb1192231c0fb81c7006319dc3f3832f1bba120c23f86950b1e06f40d780310f2e020c1a883948cbf17540b7461d982630443538c0e8c333044609869b0cd630521bbc49900d60dda2f8c6bf0ec50fee1fc83fb18a916ee0c588d0826704cc104455d81b20d8c2018da28aab065c0ddca2d0219059e0b380ed037508461088593152615aa11fc18b18fd08462ae818b09be140c2a782110aaa164c2b585f1024a0b9467381c906220a0c13685eb0b76160414086fb07ea08740ce80b10c3204a403a42118b2615ac27f864d09e219dc002845f016e188c3d080950f4e174411f82111a9d186620e8407188916ee3038aca8ad716ec2b546078d5a2b922ddc6ab0d5a316a2c9c5bb0b2517c619f8b908b771a9465b45b5818e36aa2c9c65f182915d605d81968ad730443538c128abb2f643568bc68aab282c35689e88a9f2fec2aa854f1861155661985550d5230d22aac6a3186e23b447582a58aaa0a922a7c6ad186513362668d750cba092c6b245398b022bec4f0442989c210a2068c4f5073a062c3388742803f13d44404015803e00540684537895a1614332424d881a0d1c1de4245848a0932293c4ef08b9095e19181d0849b149c126825712d50936685824d1a29032e00f8015019514ce3ce89b0878723446d083c28a5b063c399858082df05bc366428182aa124c0be41ad835a0a040dd434186822bea295c4e503cd022604487d48a4f09146b08d7304963492291cc85067513b639c8c7e844334841108d128783250455a8313158102ae05583c08997163c6c4424f899613b46ac824f1a1d13b612b824d1a31132e69b8d69049635da17eca2f05fa293a240c4811366132a266c65d049e095c6ab44cb85f60bc44ea41bd88f21cba054c0a9037912f62e883d681e305ac19480f0893b083c3eb85de88ab369421f437f892e1d7c2cf845506fd120624089b5136626ea240c481160e0be458e448185e626cc58644478c32111a1e9c4f107a511be0358dbc88cf15442a7851488cb137c303444b98ae07045734443967e071a1acc16b01ce06f21abc4ad0d65004e1ac801306ad0f2e2a88c6484ab133452a4253885e049a128c3cb0c390926236846e848b09141288255048e356a122c2491a22091468d42498492094c68443fd87fa300a214c48b0e310ff613e8c4287c706cc0e5436f86de34821a4c4cb069235741238d56869309441258d6e854f0d243ff4021852e00820bcc49902f101e624b82a680b301e402c4053891e014a03dc4ed00f50e3e24b85b486ab102425e4343852e26920f4c4f50f5500f60f4803c84170c74105434183c20e2a111c6430ade088a0bec4df02f9080610082ee848713b41aa40138a46004c121433f8d5a013a079c32f0bd603d407942d58bd6058419780f5090206f423f82d4854f100c39541b389d6144430084a7038d05be239851e813f10f42ba8508804302ec08440198366068c0b780191152027c45684fb0d3e008445c41b382de00640d9809f067e22b41a082a711710d0641b880f0a020d0c22184eb0d1e19dc00288ab09ae223c271813b030e0edc284433f8366027c00c88ad094e07040fb8019117205bc153c69f115106fe31b81590e1506ce42f816f0d5221a20b7c341037e0cfc5a4816e835306240d4416f867e06cc0df816f003222e435188b282df129427d8641054e05ba1bcc3250c761d4c57d41b3813e00644568019116606fc1a0801903661a8c45c4341803222a219fc019013e22b2184c4e9038636ca174c0871b59027e00c85030a6614dc29c852d0a4e027c45942a382762d5a0dfc019116d06e60af8112822b137c398410789560cfc1a0838f0722022c2b5407d8d52013a016c1bf02c2041a00ec1bf02c201f200cc1b90032007401682a3004a0c24221834109461aa41bc83e31042045417443e383321a7c434891b0c9a19a21bcc04f0d3e246c153882102b21c02184c6a9109d0a8e0dc801d05461aa447d42a380321274131c33f09de338a0dcc01d005a0094016801d0372098c41241b98032128c016801d037223fc247891710a615fc09d81990de621b42cf8b57114619a432682a28373) (q (ReplayFast.packedGroup 6 0x97421f417d891e0a8a042c15905e615e2018c66b006205f404284a7007618040e081c507ea0f040ef8b87156a255c0c58251174611441c58ba90dde1bcc37a8dc10ebe1db46d38469009e02f40be85eb04362e74126848b068e06ba128c60107ea0b8c29e8ba883bf05f404280310076070425381df04a209a457885b7187d09a630083f505c62bc4129cc4f060e2dea128c031007607140be899483bf0214018803b038205f41e084a709c609440ef82531b1616dc37d8bd7043a08fc001425389d6138c5608add031602f41c586f50eda000c2e38947049a0e7456b889715c1077e33b84ff09d6117c30083f50fa60c0c00181df03c306246c581e118fd077e05d867703ba0a7c4358ac1031608fc27686f505e21b5c3908a9b021a016c6ee82530f4216fc2e7825b0e12077c28f826d0461094e164877d04ca08b2128c085006200ec0e0817d078219dc27f84eb08be071425384e3127a25840c48d8b02be1bec37e86ff043a1c74383819d04a20d34001425189f2201430083f50cee10f40ee87d305c625dc4c1848b06c61b6c319851f0baa0ccc3f783e10ab612ec346409b852a0a7c4a7408d81361c142a0408582fa0cb40be8031011a000c12886ad15e206241e084e31b16057c0f386fb1b82044c09a821d0e8a0fd4468819d18fe02c41308c3f0cee13fc278845f132a19dc0ee891316523774042825284c30a341304253855207dc09382830a3d0946046817d0782000c01884e3176e2bb40c48d8b03ce1bec6e08135043a1d14468819d18fe30ec05889910cee0774485890918c20a5419d82f1164a0aa40428ddd03ee147c2f4827f0506094c6da41f788e6120c57b41dd8c5a17443d040ab882602f40f6408d806205f4271808d0d5a00c416a802d02fa000c643899517ca02ec203818b03d902363f3847f08e600b44c882d5189a0cbc6308409053e2edc484801902c2000c05d8be1011a062c11f84ed0dea0bc436b8b250212020406a80590f2d02365db831317c102060a38080806319ac0be808d09c6275450b89df006226b416684eb088627dc33b8d8b0df6087414e8dc10e8a173427c856d0626062c055833b090207740e3892303ee05bc23985eb0aba28120eec9f7091610f415481dd13fe030c4e541dd8cee0fe42188cf708e6281416e869106c6100413f86dd05b635b2055c295139500c60be808d13aa277c1898823104a0b3427f832f0cee13ac26d87e70d2a37740e1847308f2178c2f587ef0c021a1c12880ab0ab217444e58117086a00c4155408d811a05f439383c103a20cfa046c17d059a0cbc33b84eb05ba324434a84730c8e192c0e185e30bd6180400c83f503ba22845c3895717522c4c0c586870b7e36340468ba283bb0b3427586770276123c0be815905e609a45ab85710c161b9c45a8687043a36341c681dc8897013c2c18be4867f2ad435d8ac0859b112c0be82cd067e0c440e8856a867f1ca419f456b95da1ab4578444b8ee20cfe0be833e84cf138c367826700a50cfe1a8832d0b060b32196c33f176d043e326832d021d0d465f286ad17c1077627181dc859b284c3568a1683bb065c14e813b13bd053e0c4855c8047274417889b6802f077400b802303ae053c1664037806e13ac30f8686866717ac00c833284c30bc419d42178312138c0cd874d04c105f6549817d042e129409281c703ed085e092844b02fa01c41a886ad1356013c4908ce7063217ac10b8a0286a326a41a8858e88970494225439995d606645ef41af8bfa0df20bec12502f903a6074863c82fb03fc0d7807102fa15ac1cc82e482fb072427182e519ce0c440e8858f0d5a12240278d8b02be1bec0be821d07ea2774136828318fa0a722c7c2e506220744673867703921904271881d103627ec4e88d8b0df6087431187a113b617441368279053a000c19980b1088e0b04153456b93561ab44d443f988621f0a0d7c1af07f226ac35680ff13510fe60d780ff06a30b94673835114221224188832b0bd6013c501815f07f205f21a8c2e50d5a276c356832b13a20d446c541af85ca0c440e8844b04e210cc21583830cd606ba225c2e5062207441ccc44b06560e62225c2e506220744356832b157a160c558440f803e1bea1cccabf0b06013a1c1c15905e615e42b88aba835f013c557800d155903ee0ac82f306361f92059c5bb081e03ea041c0a318b630441cc80a3010606bc1c180b315c90e0e0d780a318b63044041838307331a7c62e43839822316c275866b1b86013c03a8bd902e60d3e1498002835f028c62d834f1821028e0518c130b1e028c04181af0706140c225803a8707304c1c18bb1094e1b340e280750c020fd46c586fb043a06241c5854f05c614f462343838ad6304a0d7c0a3035e304a051c6a901450a760c5819c8147028c041861d094e00ec0e081c500ea2b2c0c486010cd62e445e385810df6087414e838b0a9d0a7621682e317de0a6c60240a38d363052041c083053a0e0c62d80a30d3e317433b8005009e2f641898a0b18b60bfc47d88f90fce0cbc26d8ddd08e611e430086770d2a13ac27d83990c5a087434387470b721564128833b00060a2c08b422f99da065a051c0830706282c62d82ff053a13ac572818902aa1a7c62e859d009e18dc39f83190dfa37042cf85a30e8a028c170805b03de110c611830300de) (ReplayFast.packedGroup 6 0x11441c5804f189e1bbc3798165084e37043af826f18560a2421f848b068e11a409a845682a700c400486a304ce2654110800f0f9e2bc4253860107ea108c1294031844200c4004800f094e18043e7825104ce2fa46338af5133206640a98c4283330fd41108009006202f4228838b18a61bbc37986f5084e37043af876d185e0a242458347049a11a40d7415380620024110800f0f9e129c300826713322bd41fa842318a60c1c5bf400f8012066415482cf00120cfc3518be51222245450b8595062e19c40c5857f0dde1cf418785a900820c3430186f304de0acc271848f089e151c27b8611001e1f3431c86c507ce0adc2b181530e490cfe154816b0652099c01880090442138c21e8be918ce286c4cc818b0afe0104377860b06ba0cfc617435d89d6128c1ac87d30c02314c1fe83f5073a0b4c66e8054867f00c40048be90afe1bd436b829f00d6106c08680bb16fd099e11084eb1b86088400482a905ce06660cc86a304ce285c0e88af0833300240188be91436066457a42a980120aa4351844b142d0aa6004803117d20aa450d433586360c5c5c342db92ba0432169c4f519f90b361cd83d08553160c5df4267862e0c7456042518312062c5604241898a13544c48686844b0d1c69042218062002434e421b82760aa20bec0bd024104be18d83171705048622a8196822f13c46a74009843609c415084a5001200c42718b49009e05f419883b5025e056c3de857d04a211fc31986430c7e045c09082210ce2062c5a4804f0c4609c41fa84eb10ce21a40018293017608fc27686ef0dea0bc415986d715320f9c084858d0b22010c2ea80d51a9e0eac21a412184422afa08bc6230f4e15f40ad8b49009e09c449d895f1b1619c437d800303ce14b410e813504660a7400d80b10242089408b412f80620a8c0e3812f07f210ac0c586710b0627f450189ab081e14e20bec00904362d2402784eb04e2129401887cf00ba0904166812f0c46000c2c1881f104219c40c5831b0c7613dc1fa84e3087a0a4c05d823f09da1bbc37a82f105661d0c36b8665012a26e41f3839b021211fc321863f0b1a16442ea80d507e6353c21a412f863618ec27b843d13ba22bc458848f02fa0bcc29f81590dca1b9c2cf82670e2e0acc3858da90a8e0b7c6c88567025d0b36490858312bd09465a4804f02b61f3c579899704430784001421b801200c412884ad09c6188c0a587a7009e086c11086a506362bac0c48d8b0df63704001821d0e8a07840cd8261131e04d457b8b228443052c02786230f4e12b457983191b16000c6e081e10e8a079c4cb8261026a2bdc595421b84a21ef431f86430c66052c02786230f4e15f425684e3089210f416684f70d4a0c6c5ef89071206086c0c5867100e6000c11f80bb05261bbc276873d05661d0c178830d061e0f9c1cd8b2305a608cc2ea80810b221634021835d184e19ec2de8d8d019e30e41a38220859b1ef431f86430afa188c631891b12322f9c039818b0006265c05580bb188207b42788d4f0832162c616425184a20a8c352839914210a8e50c8af303322f9a128c4e304821a945088bdf0276062c33883170a261bbc379873d0b3e0c340be82ad0546013a120c4e3143204ec5f385130de6167c0be804f08fa31cc59584a90ec230b210dc98f120e240c03940098062094414f86a30012090410d41bb837608fa120c0030f7a18fc32186230f4e1f3c5a483b50afa09c41fa84eb09c602ec120818b047e148c37786f30dea370413786d7021a016c00d8135059a2adc144830708c62eac2118427174a32045cf42cd89c6079c178886f10e22a742c685911a9e2b6421f8ade84830b3456186fb0312087463f421b80121a8c5a4862304e20fd414f84e3000602ec10d89d7171204ec247844f0aaa0d1402d806900d62c3c3ea8b9e8437000c05d862309d6129414f84e3015e20a441389e1031608fc18986f509da1db41788665012a26f4321863f0b1a164433d8d4f13f21a1c50085bf049902be09d817d004f0dcc12e40098d5a1a8c10d86ad0d462f8c0c584ad121e243414f80f909c600243118c730f7a15f43d38bb908f211fc321863f0626000c05d823f09da1bbc37986f505e2370413786d7164e362c040858d00861644577867b1852106c010810d01aa016c02c87d100361e5c09a8143036210fc0138c3d0eae0ea412080ae84a300c435186ad04a10aa60c484e303361bcc2cf848f03c60cd457e425189c6188c154814b0f7a15f4321863f05b613ac0ad87cf1012201c4ac896304a20ed437d8dc1000608743a2829d04c219244a2858d1a9d0b6e3de814b17c6264c486890f177201cc1898aef0006362c0f38dc1026a1d140fb8261164d0aa6311821b16920aa44b189590b062492154c27107ea13ac25284e3089210f41fc805d086610ac1da82a903160b6c27c81991402275c3868a070a720e7437d87650ed219b466d83b885b726bc56f8383156d0aa64f081d11585086e5f18a150afe0aa4379859f02fa2ee4639847d0952086a16ac16105710b365618d8b17110ae619482eb05de0aec0ffc1ff051d0aa6577819917c50a8e322816b0b9509a62118ce4825f180c24784f709c610f400786110cde1f341f386c50b4a0ae4097878a84bb15d4001425192b2362c49f41b7865206da10dcbe3142a30a43b08b2683bf))) (q (q (ReplayFast.packedGroup 6 0x139c0e184311b860782166ca17096a30aa154c32f0e250a265d18ab508a22ea2143caf50d462bc2103c207177d09864e0862f0a3a0f1c10742538c620d4a0ccc313066a2fa2078c0090046020c0cc809909ce126c12983290a160b8c00c82430c5e324c1078145078e1e8426a81d901e1090e0a6824284a7066404c849b075a0fe41294199804602640cc8771053a0b9c130828704a30944144429d987e1a8c6214251817a026424d84e70a160fd41284289989e1a8c62942618936098c194816b06b20982143c02304f72654351899884cf008c6338c2f14360a7c20a846e84c3139c24d862f19261f8c0a681450a5218ac26a80f08333066404c83ad04a71b0c0e342518c5e31e20ccc09909ce370c0cc86a300460264128866b1926286c5f48c43026a0c54647425195e21a8c3358af48333008c335819918cd0786317820f19260534275851d08860d6a0ccc099004630fc5788a1709ca03bc6e7417b80d61552097c47f0e7e360c450895701aa036438483ab175101be0ac863b0ce21c5c39e82b305c20c3c03783e682570a2c19c812a8133002401180830d86008c34e80990012008c041812f09be15ac01283510d5a13bc3178315142e244c0f18281098e04d41fa832b00060f3428c832d03c230ac238899507fe0fc4643412f813200240118083121624246308a1315da2f8418a80911b821d14263832b0cc60cb204cc0230d3a0264004802301060cbc35680251226131a04cc0231212242c00480830d3a01c619784c680df07bc119828680c3139435840238046018427384a10046018409786290bbe053410784a5075a27040e383f90f2501860118b49004604bc004806102b601d40cc806f009e09c41fa84a50b6e153c1718c45060e2dba037ca9302b601d413883f5094a1a8c5d985b70a9e000c171830718910186011827107ea13ac15084a5025e002403881c7088603e41fc842b0a9e0664128804f1416308c622831902be362c179849706c61bec37e86ff1b8208742cf87070e8a05ec03080ff17b201bc62e8671053a0cec04c852c84a3062435180ff1766362c37d821d045f234400141f38fba2d420cccae501fe1a8c574407189b21394287850b0de2153a011c009025e008c03881990d861a94128419980e21ecc01140718c8203f454982e50622339c011860704221ab4505828107f617ac62240238046348c117807100471b840f982530d8607241308835066206640118d4c833305040a68de70c4609ec04a86a303321cda130caeb0d462bba129c1f3045f31543518c5883e704fc5498c5515c62eb45048d8b05e637043a282e506220cec14a8b6c83bf0c640f9402383be008a0ebc2ad1985054e195859903b20cca097c009025e054c1178b490f9e04941298289069e075c13081411bce0114310868f09d6099c13842618d46207a0ebc1411bce0114310868f04e21e4c0a081351bce09c41fa84eb1a4e0f241e382610006075c0ed80bb0cba1554179806b11290a263e7812504a61a3c2758271051205046f380450f9e0494310868f09d609c4154882704cd0aa60a08de7008a0494310827105521e4c0a08135059a09741798738855305046f38045024a188413882a906261e4c166c141026a09c41fa8d27173e000c03582b781761552154c1411bce0114092862104e22e2417987931bce0d140a0813504e20fd46938bd304ba01ac1bf86f285130a7c48c828884a71a3c275827104a60a243518800851305046f380450c42099e3c982619bce188403d848484a7050409a8963124a265c4ac831305e6198419d87470e9208742cf851316ae139424b897f1a4e25e2117c1250f9e2d2403a8271045e01d413886a314162f6402782f302b2062c18b825306761d1c3a4821d0b3e0e2c381854f085a308a129c34f00e908be62e8bb3141e2f7414f831305e605640c5833b0e8e1d2410e859f07161c0c2a7842d184908363f184670129054e0978009041a1a940a941ff82c2191419481ff05dd054e0a982531a46081a0a9c2610dc20c6c129815305e6050409a86a304f6000c1e280bb045e0cea130c6a3131d0836097800904c21b0c106813f04a1083609f8141026a2f8c4c98a15041a349c614806b092e099c6918bb884cf062c18982f316ae087c37286e70b3e12cc39e821d0e920c3c0cb833b048e2de2130c1250b263162097c05d025d054e36186a3142104be00481530d4a099c691812f0d46127c131827b1a46050409a862109de013c5ef89031646062c07e86430c7e000c1308747043a068461c807b1a9d09ee0a08de7008a188427780fd012a190c31f89030aa2353c39b42678d4a094e3518c5484430cf4620415380ba054c004812504421ecc36182518d5a050409a849f09be31cc5f385130de6167c0278a1909262d5a110cc5917c61b0c106cc3d09ca050409a8513043a1d1c379859f0dde1c5c6f380450c42127c50a8c7317722d5c18982f308c20cec0ba820d0f6e2c9a0efc2f305f62c220a9c00902a506be23f80e882a70c241d8812502a606660a081351a4e1b0c69180030332137c3568be7185a28640278513092210da0ccca1517c630a46318bb905e60c4c24b829504f62d5a0a9c21118b100c627181de801f0d141664009801200c43518be504ce2654110800f0f9e2bc4253860107ea09440a98c3f0682) (ReplayFast.packedGroup 6 0x2bcc18b8abe825f0c741918bca82570b241b841118012300460e8bf5001a302a028c13b09c608746448050819732d4563403f819600fa011c06b092e1d7c2cf8022801f10f4029800f097d03c61118192815f2fcc1a38bfe8153002405d80c312cd029e088814881331144605405189c610f46d4876500a60e6c6c9402792e601a458f40259816176c0f440238b42157a004c27b02fe0024354804f00a205c401180250436020c00480270346072431782130a3a13bc00186a902aa062424c82ff1b160c6405786fb0dfa0fbc149821d0b3e04d446883cf08ba30e44c783c70255009613d8027025e01440b88027001200940db84d5000a36da042c64f0401009600486ab0d520144013802304260cbc012804f12062f7c2638583010501f628080a880a309ec0bf80a700fa026410280850d86062427c80270012008c31b82f502be362c18c80f10df61bf435481d5043a168c1708083120a10f424684e30db6079c0ce856700a204b409e81d880fb002403e8027001202bc3548b23051a000a0ecc1f500061c4405a8684825f04bc004417f8cd6084a053c009004e029c097c6a915d5029e004869f025d01860b08329154e11cc04081d9014e01840bf40a782860aec053412f84f6021410b8221005a009c09780088443021400182170ee2002401186c30106138c10382930176009c00482210316148c189807c84431aa45ef4217804e00243548c6282ff33041474061865205840a3814305aa0184076828f08fe05fc6554213804e008c34e420785ea01f2097c6a9131d021600486a900121aac508802780121aa4004869f004e008c0428083043613ac0978dc3167e28644fa830700120214275812f1b86000c01380230106123421e818909f218dc6c5815f0df61bf436d821d06c623445018cf713f904be004869f025d0786123830e83bf183c66b416789c613942a7412f80121aa409781670cd602140d181b3004e01d4004848d087a062427c804f0c6e362c0af86fb0dfa1b6c10e81df045e25ea0efc7d3084625d41b1898082cf265c097c12f0cd604bc04281890346009c004802301060a8c5f384e3094e0c540018293017608fc13e86f50cb206cc36b821707ea1ff4086412f810a000c149804f015f002417a81de810b094427580af1b8600243548167031604bc27580af167e008c1818085004e020c07c850300122b544d5813b05fe099c2b480410062151c20f837b15b610c46c04167801202140f0412f84c2021600484eb015e166c23d8085025e19dc00281c31b9605bc2ea851107ea1aa401380230106138c2758009009e160c4fa8a0313fa0d8c1a387831932097a097c1c309d6166c01380230106002410982210d52286461680cd868e099a042c0af053619dc002800909d6166c0e18dcb004e008c04186a913ba013c5e8808517a902be2758009019a02bc0b380cd0cd6009c011812f03160a72097c0cd015e1f3c0978abe815f009c0048023010602bc166820700121dc4354893a840f081c17342cd815e0024354895e815f02bc335818b004e008c14ec08309c60024354804f05ea0c4c001827d852613b2103c58300f902be00480af0ee207863548abe815f0024013802301061aa405789dc819b03341668008819b002414e80270046020c271843d09d60024001829301760a6c0c5823f0dde1bcc37a859f0eda0b3c09d82ff00822d3436780cd02ea13b4305815100b60c443548207123624640f08b2b185a07e455384a306b207ac3e9864f0c02314433d827d07ea0b4c2a9868685370a6c00442cd8d521f3c579429d8d52265a14dc6a917cd098600486a915e5078650c80af815e013a0b9c173009d06c614d855d0c9a013a030c16100c1059e3548715127501861948166804f1b0c00486a904a20a746498135004e06c40f080608363126c0d8826105de265a130c29d192604d40048027036209f42728be70a261bd43b6818b05fe087c273849b0c5e14541a2806b072e0b3444b8c50804f126c1fc82610c5e145c616829d00120bfc6498135132e01ac0138174853b0024354800906120a740f0c26103c106c613081b086130024347881f00e20a72030c00909320bfc579827d03120182183c66b009d0bbe0e186cc85cf1aa449042cf825e2862166c25118590a7634f8a18851313c425e426789c6099a143c63f088d014e271805284f71aac00440238ca2008a0dfc499037d099e247844e84c7100c1af425d81b2169a052c0a50596145a128c69f0011081e2218ad8825f1aa4004409980fa002600480230132020a078c15f0b62362a04cc6c3040e03e4097809913820fd41d684e70046071c078862f1926083c09a834503620a743c086e70da6097444b825084bb008c13386a3142e0bcc16641b1875a0666273849b088213ec33b851d0c56174c02b85af03621a52078c099040e04bc07880231926098409a819900060974149821d0e8e0cec1798a170d46286a103c6c301320eb424d802304c6081c14381c304f620140384287825e02640118c9303c204d414e852b050d081e04c849b04c60eb44e08023086209ec40282e6825f02641d6849b01e2008c4518b87040e062c33b862b059e255c1778ba307161bbc6e0830703822ad414485eb025e147a183c8a311420b9c1d642ef84c20262173c071038d0b3e04c83ad1382)) (q (ReplayFast.packedGroup 6 0x19640e940fb97ee1a6c5fa409f86561c4a03cca7b151e289c52c8319009d0046008807909d212942878125038d01e62748011094a142c1fa82e30fa62d240018079013e002448f89e313ce27b44f889d9139e176c1b183090ce218ec1f387e90fda08743838c9d047d027e4cd89a30d46267a03cc0110006188c5a484e9094a142c1fa82e30fa603ec0048079013e0ce44b48973130a0d3c4a984970bb60d8c338832103cd027e004800309d2129428583f50fa60a5c05d809f17ee055c0bd409f8fa613a4252850b07ea2d24001809f02b202ec14b800905c618ec0ec806b048604340698c05178e1b442ed86710642040a0ecc63b00122fb45e085db031619c419083e70fd20874304819704ea2fba04fc29700122e2c5c0806b0376090c2718b9080f3002427484a50a160fd417187d3045e307c5f98c0900f2013c24b806b013e056431d84af0f721dd207dc1d5018a076416780fb03eb1a8c49b41d983aa29b40ec8a6314be294c52384f706c6125c33881e782b218ec1f387eb0fda1b6c3838de081f71a8c539851b14a103161178a6914de2a3c0f3804f0526125c07d409f801213a4252850b07ea0b8c3e98c1117e6302406286291a46125c035813501fa025402786330aee05643ba84b916a501e609d848f087a002460f8bf3181213dc035836300f2013c0ac863b0e9d01e600486450cca2f2c305811c80831964177401189d2004421182e30a220f8c23880f51b6100463e981f5001200440d981c707ea1b342398041123e27b44f789e313ce269c04f8363031219dc363404183ea002400881c7075a0a8c3e9813b00f207d40048011038e0eb415187d30082087c648831103a224e45648ac50cd60cb210fc263043e0ada020c009045e2fcc0208c08802307d4004801113da27bc04f86770012204400c82a983ba0aa204fc0090d3627c2008c1f5001200643e980110fee0ce44b8822f056e0e24004877112a618dc0ac896906c613d424b809e856f00240bac69b12e500460fa801100121f4c5fa806b183a106c0ba82a30487002415b417580d6106c271800904862f32008c1f5001200640088771076a05d41c182a306ee230c0384377883600241bb87630c2a37244488070870700241968b8f05f20e0a196c43d0836002427a836306ee1d6c3ae81bf043a18240c58b8082eb0024604832d008205d415143b580221dc40fa800900321f4c45d8b8b05f20e0c1c4c07105450e0e0ac800907060b9a008c1f500121f4c13180110712094a15bcc93000204d414b82b68713106c00483770d361d7410e8bcf031603bc1c1c0bb0001087e004821f04a71a6c606424380020a5c0dd421f883600241bb869b0eba0874304818b179d00463e981f504c601ac00484fb1812100c02082a30882126c0ba8301065a2c6c1298243192605ac0008389026a0b1c05d8011051615520bac00900d62f2c0c580091926000409a80bb02ea0dcc07740418276138c201806b093200245e58001031608fc020821f0de6196c6f94263801236e20fac7d303ea298c52f899b125e29ac534826308060ddc035869b0ec629b430a877101be291a0fac3a907061f4c1cb81b307ea071c0fa8a7104fa29f4514806b053e1a8c22c865f152107d617f83b50d5207d453d43b58d5229ba1c1c38300320ed4428807106fd0ed624d82bb0cee18ac354801910960aa21c1c3a9072e0e0c1da827d14b60a7c1c68a910ee2293c1e0c2f302b20c4c27e43b580d60aec3b886a914f62a0402784f506c610f40df86e501bd0e0e3e98382875326841ccc6a9133d0e5e49986a912690e36351827c85771aa415d438394de0e063548a7086ff09f43518a9086f71a7c3548a8e80f325c45fa8c0b00f22b42131ca5f133624bc5358a6314d2098c50f437183b229a21afc15901a50d76338830e8137026c149899481a7123c09d80d3032d055e09a813b02ae30521adc6ef01dd08ee204823a86b30d1c52f41bb817606ea1a9c8bf001220fa1a8cacb0012288a1a7c95b001224b219fc9390012249a19ecac50012288219cc965001224c2196c32d13d90cd6610825717990cb617c804e81df03bc0ce432380461bca077c19709c603ba131c57b04c500fe14b80bb1a7a00fc682431b86fa0d8c4f34319831e1762184c9d90642273a175c20b152a2e62105c20b05d508c64f882ef15a508a6107823104520e1c2b78dbe85df05540c484e302760edc36740ef81de020a175c38115550b9e09d8de50d9d003e007873085ab0b0c17542cf80120a5414f8928859b10243c341fb81ae07ea15dc0090d3e2a3a007c6f30dee09bc00742a38106299214ec4a918e50a6e0c5805484c30984422427d983a002454642138bd600640ed821284f7002435486ad1511091e123827b0d4e33fa13dc96d0d522642134c9eb05f22e4a133c6a5151d098600488cc84a3094467c896d0d46264a128ccf9131d091e4b789950d56263a117c933001225ba111c009133d08866208bff0d4a30e210dcc1700122a1a10bcce704da0b92109c2790e2508163548a4e84031a9c53541f587d6289a0f4c26908e20b8a0f3c93314de01ac4cf41d9994e29b20eac1d50982297418d8a4483ab294c5368321148d064e53c834714e505260a48a53064629b20bfc92f01b2298a0a4c31d062a2972097c149025e195460f4149959e) (ReplayFast.packedGroup 6 0x3032080c69b1796034460440f1806e001c03fc3fd0d362ffa03cc9c107ea03e400380010152324c3178135041e065c1a28322807301ac4f94037857600ce004837e805f29b434d8a68802318ac24e400789d200446e184a705c600640038033001200bc01b87f7054a25c201bc02f006600240038011094e0b8c00c80371816230c1524037805e00cc01c864100f2062401b802f00720044253803300120b8c00c87d311760a9203cc039005e00cc0048011094e0b8c00c84e90e2a216c1524039807200cc004800709d20044253850b07ea1c5403f8ad0807300bc01980070022129c17184e90e2a1f4c33b8009183a2b3c5f98c090c82053a017c0330012001c00884a705c613a438a8dc30fa600bc19f822f12d225cc4b8834f0bb619c41bc803912a500be0198009000e13a400884a705c61c540178c0d18162f1456488c3014e3014271814b171e010e57d80790df500be3e9801109d21c5425382e30a160fd40038033005e0024021807f83b20002021c01109d21c54003803300121f4c25382e30a160fd4017804310b62b4c55c85db0ce2029c1a884e30296082c555863b07ce1fa403cc21d047e000201cc3570c8a059416282ed007203c2021cbcd184204cc568402f8012307460f8acf11a6235c5f98c09179604bc0c4836301b219c4104878703561bf437f86d10dde1c74383835d061a040403f8233055a17542ee84b1074608fc0cd819d047a00bc096871b0d6e017c0ae86c1021607bc1458285066219140b282ec8067001c00884a705c613a46e187d302a201e40198a6b125e297c531864114a6063c01bc6770ab900ce03c80070022129c171801909d2370c01987f5054a24d2019c079000e004425382e3003200cc53e8843054900ce03c8151000e004425382e3003213a428583f50fa6010c14f81750c8200cc02d867719ce00dc2b98dd5054a085c6cf417581b213a43e984fb14e2214452d818f062a360c0d586ff0e3a1c1c080807f0cee175425d839b0aba0954187864b0c8e135c1198d8d0481010e0a880d900f2001c00884a705c60064274850b07ea1f4c13e884b14de2964320818f04721574368867d0cfe0a643138043146501e60a884e90022129c28583f505c6370c3e98079125e297c531817f14da0dc41b183e50ef217341048a5280f300442748dc3030613a40088715094e0b8c00381510a160fd43e9807902ea1f4c00884e90e2a129c171850b07ea001c0a88079053e052400c80d90d460b34548885514e629743ad86d1014e0d8c6c18109150a1bfc058848b0e0e1cec080839b0bea0df41a283d705121a0c2e7853680f30524547827d109629bc53d8a59014e03643c3818f0ce22a040d586d109161c7414c8079061a28cc32281d6830707d411741758d4629fa0a8c0070022129c171801909d21c545148a1f10560a9451386a31455001e0ba867703a6001c0c480090ca213a400884a70a160fd41718dc30fa61b0c0008083087a12340a88183067225a41a78363036219ac4a941b189f2057c31b8dbb0b01060e361808309c606240048297017607640778bc517da1bbc0dd8dc100da160458a850d171d05461178bf3181206c45e5400782ea19dc3288011094e13a43e983030e2a0cf40e9800905c62b241b184f5159e15ec24a885b1b8624e400c850b07ea13ec36181dd00022ae41a882970176062c21e84e301de06ec377805b00da2a5c3358aab0c6e1c2c0a8818305860b1c165855b045a045c662800683b303640c480bb060a00820bac21f03a613a40088dc3001205d410f81d309d2004438a84a705c607640c480090ca2142c1fa8001017603bc37a86d700420364129421f8022129c17181d3001230242748dc3045e1c540ec81890ca2142c1fa8001025e02ec3c3835a83a713a400884a70a160fd417187151b861f4c0e9892f143e297c5348a6302fe1a6c5368677043e291c326855d031e294a10fc363092a13e40af86370c2618120e9c4e90022129c17187151b861f4c1bd86770d5208bc5138a6f14f6074c027864d0aba063c52c41d3892a036419b403384721b4411d401180220fe4252803303a6268400489ee83a700cc00883f9094a121c2388dcb038610c44e087d303a6002404189a713c6276421e84f9043e19ac4e787bb02be160431b8dc713cd087e0e980330012079e4f8869b13d9074e0198399133500ce00883f9094a10c44e0803303ce0fe425284731b96070c00181d30012138c09d8ad1066a08ac0f141d387f2129423a8dcb038629ac52d8a2901220c546e0874503a62a4413e829506760bec1798a3518f6293a0e9c3f9094a01061c68a6a806700441fc84a508e6372c0e18431138200cc004808309c604ec02082dd0622074455c818b03361bcc2cf85090cd62aaa020cdcb0386076402081d283b30024569869b159d00ce0088dcb07f212942438473038610c44e087d300660a8c5298a1f14be10f40aa81d905ba0c443cc85cd043e33dc531421f89f20d8c36e86370cd6291a0eccdcb0386287c0aa84f90fa6297c52983f9090e052453687990c6a19c437e85cd0db61fc41b183e703b2298a019c3f9094a11cc27487d305fe087c1bd851f05ba0c443548a59060629bc2a48c9b0122016c5198dc10e8a0cec1458032843f372c0e181e98d52289a0f3c083150507662ea81e882f7)))) (q (q (ReplayFast.packedGroup 6 0x2d4a009c02304e20a84012811b09d6370c03f8075003e00240038b4900620cc410580010026010c0618d350196062446886ef1b822bec37c89ce808700244f280470a9d0096011801f00ea01fc0218009000e2d24018857d0662082c01280cf00020b640548d3501960d1c0c4833906822e2a021c2a1038e0024003896706a62b1c05381670012001c5a48bc300862e32059c5c7199d01fe00f807509d62cfc0048023000e2d242be83310416033c000859101520a441558d1e80eb008c00f807f00ba1f3c0048007169200c400080a9018a02cc48f8075069e040419c40b38f9e01745a480a9018a059c1388009086a03d44f48c1117de2f1c14b806b016503d627b8009087a035c09d848f0242065c5e08b8b0dde062c33883210c760564159870b0e860f9c1b0839b01ea2cf206bc00913da278c4ec85c7047e034643a824c818b00244b389e50a9e2fac5c6806b06bd01fe011801f09d6225c02e87cf04e20fd400480071692188c018800102ce02a403f80c5182201d46028bc70b8e0e7414d40c589ee002421e80c512d20d3c1ce818b0ce21d642dd40c5887a0024062813b091e065c37786f30dea167c137876d00a60d140688b8f02b211dc0698ceb16290346004839d128e03445e540c589ee00244f389d9073a062c3388759047d01fe004896717fe2fe45e18b8d0bb619c4190823f0c76040c37740318c5200c401b402780b616b401340378c5200da025c009155604cc5c5404780122e34563832503a10096004835100ea153c0128b90806f129400384e7041900c64e0820f070e025200fc023006e01740ad801f151e28ac4d18a6d1692075452e8a511486024417982950569007e01b802304e210ac02e815b09d62cfc003801f14c2266c50f8a5f06e2298c5a887790b9a0fa4529401f804600dc138842b00ba056c2758b3f000e2d240ea8031008e1a8c0278a6f14f62964338899f031e0bcc24b80910df636bc00f813502822a02023c6a3144d00e61ce836307ee1c2c3b383b880272cb40238013049d00de011827100fe001c01b893714da2154547829f00721f3c0538a2b150a012c5288c9714ba0cc42c08dc10e8a15f419d80cf00060f2c17880bf146e34d42c8819280972d240114039806e29b449b8a8f053e008c13889a31692294401c8a7f084e29cc1e08a5c807301fc1ce803714da268c011807f151e2d2452882f3126e0a7c13883f503aa000c19d80bf0b8e1d1c3b48947077a13841a28de7150900de0258839004600e40538a65054207c43e78a69125e09c403f8007169215f43de8a5302920cc40678003079618cc33880bf1a6a00dc1ac40398096008c03f8a530ce2266c534892f04e20fd45a48a4703aa000c31d80bf052e171c01b8a5f00d600e436986d50ed21d7c2cf824d071e299201bc5c7017e09c41fa8427006e298c1f3839d0fd21da44a383bd09c20d146f38a648097012c351822e8097012c351899f0f9e289c18e80231096029c54087cf04e201fc0038b490afa0cc40678003079602fc1498d1f1a6a0aac1a3859114dd012e011827100961a8c53d842702e2008c5a480c50005012e351884d1092008c13883f500fe2d2452c81d5009e000c338863b02b20bcc05f829306761d143a5871705661b5c17082df07ce042c086804b055e035c03480630d0a1c442b2410b817e3322066c4970be2322a03fc00714c229e4018c6a314e900be0c58078804701fc01780090046001c4b88c01184213ac59f8bf50062304c4e083ad0856070c13e8c0b15a217bc0c48773043a2344000403180122cfc5fa8dc313de300409d80311bae0442018c009038600c40c48ad080ff00bc0048007025a033404189c1085601fc097869b02163032097c00902163022066c4eb025a2cfc6e1802f0012001c09780cd17ee27c460f800d181a11ec569817b046104ce0c48030819b13ac59f8dc300121a6c4f68bf3001203345e5412f801201fa096c02f0012008c4b9869b045d042e4e083f50c5e000c0618c788203062c07dc34700f304ec0298da5034101063be822880670d8c12f402f805e0104548402f86f600ba011c0070046129c03c8033180229ac05e87cf0c022b44228818918160e2c21386f504fa2fd43b680f90d86304a07cc24d0b8e0002019c03300f3008c2538007057601e46018a6d11be238c3e7860115a60fd42288189181a0e2c21386f30dea307c5fb875f04de1db407886c3182903c62bd8495017a13941a3817d160210a412683bb027a04e41b283670c1e18342e08cb880f3008c3618023094e18041fa87cf0576001c34d802f17fe01e4567818907161bbc3798dc10ebe09bc041812f17e612340578da7085211a46e84079884e2b3c2288c08806f109c1b8402583120d02011c037004630845e6867113de001c6008a6b03160e2c37786f30dea1bdc13786d7004a2fd422980790545009653584e509ee27bc07882a313820fd4213802504f903c605e84e5087a014c25f82d3068a0ecc6058d9d0d9628ea011c03703ce03c4275803701f2001c00080cf017e03ec4e08c930c5e04ac1fa8135029a083c1a286170be60a2c011802f09ca065c37786f50eda0ef41dd85c7096e04045f9402380461b5401c40fb800202fc151843d09c200bc09d817d032e1bbc37a876d020203ec5f9410189d6225c0808c1f16aa) (q (ReplayFast.packedGroup 6 0x160465140278cd600c2012cbcb0b020c1a011cbc30b02009a00fc48d08920054009818903461944004800d000e00a4275844300060c0c00f80c30046171c01789e3081a0d1c2bd824d004a1dac215875f063500be0d1813b05de074417c83110e52012a00fc00913ca0bbc0e882f9003d00a600a84e30026068c004800d000e071c2758c910a0e000c18880a903a2279406b891e8027194400a8009000e004c04184e7025600a43618acf09ce0eb44e08651038e269c221811f02460cf4020857b152e148418086de80530eb400680070331004e0068013131a001c00a8009002600a45638449134e13ac2218ab90006032c017402988720032011c00913da02bc03c4013802a138c004800700262b3c563885d10b20cfc20a84eb1572000c11f86f30dea1d7c137876d01e2251c19e839d0045004e3e78015001200340038771000602a4009891f0052254a009c00d01e6000c0068037002a001c3b8867709d6138c00487e7065e11cc241847919b2180403e83f5030e234437a876d002627b45aa89e680272344379859f001204ec284804f171e0e740094037802a0024006800713ca1dc40018b8d015200a2019c009013225c2018cbc50b022e3a014c15905f20b9a013c66b1719008e44b8ac8803f1dfc5c64015803e00340038023002a0eb427582a10d9a00ec0b785070a22121c00185d507ea085421580270b8e00a4019803115061aa4151403394c61aa453e4031868e138401940298702297a013c4f9151a2a045378a7b133e10f41b1878316a205543298168802b007c006800709d619dc0018027038a2cfc07f801106060054534899b14d6299452f85c709321384206857b068e0094215827314c500962bd840d169e361200ac00d09d6009c59f80ff000e008c0e286770022000c00f8025002a10ac01485c70062175428f86330d5213e454189a114fa29c421e84e1091e05541a3803880631aa44d08a5b14fa29c40f98090805309f452c8a8114de29ec02782d1087a0d8c0d8401589d62cfc33b81a309f61804236847108e6147c16e828304da0fc40148015014206541d782488053049c02d80290d522a0c4d08a7d14e2293c0aa834705e60332014c27d133e152452c40278006008c0d1801f0366071c3618025004e0fd44978a6914a6291c53280bf052e171c0c7831f0b02169c37d817f0ed2109c1268a5e804f008c0d181c7000e033c0d98025001a2a4c27d84eb0cee117c00180290d0e0b2416580270bd6147c66c847f0c9600c4122826b07562c4c42586a910a100c6056827707e5009e33b84eb0d0e18b40018043152613ec21a8031099a09140138b3b0906147c13682dc80632a4c0d1867708be076c05682130e26095428f831109ae120c0c38b3b004e00f2014c0030086008c0d181c7000e06cc01286c3001a2a4c1fa84eb003e00a421385eb06062cb428f8cd908fe00dc155826504d60eac1f9808f073608b402d8031150609f449a834d09c20b6c4a34031808600c201bc00d0046068c0e38a930006010c00380cf004a1b0c01b801e80870a541498932806f00c4541834d044a29c2018c6a902e62962014c0230346071c00381b3004a003454983f5000613ac27d843500520a2c155808b0062095466c831104ca07ac2e985af030e00f41038935069a00da01ec45b06761d146e089bf12560364524403184da015c16e8557099500a60038023034606cc21a85310a4a1a0c0e380cf004a003454983f509f613ac33b845f000600c404b80290b12095428f8cd90b5e16cc2418311030e2cec1638349040e24d41a6809b006f097453e4031886a068c0e386c3152600c428f80370522009c6bd8d1d072635f201bc03d1b1100c60d181c700ae155c2ac8031059e1aa4541834d1282347468f836f004e09fc66340318be609f2013c2fd05e20bd451a40258cd60032011c023001a0a8426d80268047003401181c3143e03fc0124023801a001c27586770046189c673862300521a1a011c023004f287c012c1e91451008e00184eb003e003400381c10ee2008c535883b125e266c52382f902b229a40cc8a65004a298c44b838514bd0096270843d0b8e0a5c20a8159017e0be424c84f5073a0d0c4a387670ed61dbc3b481bf0b3e1c8c3e383df01be11ac23b825904b617fc03181370119008e00681c1000e033c0cc83970752000c149801f001a1dc40128023006203cc20a8026806329641e08a6e804b000c00f800d0ee213ac25188970c020fd40118025004f000c2e380bf001a1dc433b84eb000e13ec3f3832f08f2191c66c81bd0b72061c0c882bf0d52296c53e8a83062610f42708d191a560c2c049402585e6056414980bf04fa2964424884d150229ec31b8313087a138427a839d06761d143a387490e961c5c0df87690b3e1b5c16f8369077e037c08582af056217242e281fa804708140274011893618bc008401f801a03fc0038a7714c21aa453a401389ca030c059400d8046001c00f800909d609c40098c03004a10cc6e1842b183e2fdc4f88c0d001a00dc60a4025803e0024009802515a6062447080071806008c15084eb12e6071c05e84510716029c60686f5182a225c3b68c1f01f22fda012c007003e00240098c03004601744b980bd0f9e27c42728b490c4600c40ab8bcf173230540be818b02b2123c3ca8bf7004e) (ReplayFast.packedGroup 6 0xdc4f740178cee0774278800509fe117c31182e50d0e0c442e7801700961bbc6e085810f32273a021c251001e00de20e81e480671a840068005000200dc49c8ad3152610740f289a6801b0034009cbcb000a2ae426f86a10d4e2f3c5e682e515260c444ec81e303a204d40a08bc6801b0014000818b001a1b0c009803300322ffc60880c30b7612240f686ef07860fd42058dc118122fcc2c0836d0956021c1c8804f0a8a01141a540198d86000435080431526028c00c804c8087300c00c8c1480672b3c5638351003310443124013801a1b0c0c5800509be00042798007076213c4108843d0912004c045869d09fe19dc22f81dd006e00cc46b88d3183a33dc00c87131812013c18881b10b02057c1b082d706d60da41ed86fb034e0fd464f8765043a36a409e81390956021c1c886730cea06741a280b503be1132019c005002600dc003869d0cee077427884ff08be022c00686c3076208440c586a719ee00643898033172e0c440dc4037959e1a9c5684013801a001454980130dde37040a58a9f0b022b3c3508ad28027188c00686c30316137c0ce819b016204d43de857d0f4e190c0fb816300360ba42cb811f147215341ec400d800a137c0008007001a009434e8677009a16ec377821d1b821e7402b89b1002610443268acf0f621a4a012c4df000200941728311006e1bbc10e8dc10f3a010c6e689b1159e1044563404389be269c01c89e51b4e104426940378b7601fc4f2402589be003c03f86ef043a37043ce89b100461a842088c0280472b3c1f48c1e801b001400381c909be010c045869d0cee077402b8cf7001a0c4401286ef043a37043ce8dcd136200dc0114025800e1a7427883b10316001426f819b004a04d431780a50a3a149c1818c9f078e0a046a98d510cae2b4202bc0390d4e27ba021c4df0c46010c33b81dd19ee012c10e879d020a008e64f89b100461412025cce705ca09e410b8677000a001c0e4818b09be000403f819d102202c419982a705820a1a00bc6770c4602dc69180170a760252021c3b1000a137c000800f00fe08743ce89b107ea010c64f84a91a4e31cc10882eb03a200de01b8ace8087188c07583a707da11c423f8664801f015c4f84005801e2f2c00286c3001e2f1c244816109be0004025834f0176107414b85050f3a1e8c10e86d9032e043409a805b0036010a025c04b00871a9c5e6400f831600140b086c30a020004003800f005e19dc549808b0106091c05d80ab03da01341fa841d080e32fc0ee8107181212ac21085e106da179c3848444805f1b0c00080070d3a09442c986230f7a15f405d80ab0c7e190c0f6841d197e236446a8bff0b16045a007c005005a001c34e802f00cd00160028bcb0d421a9c5e781251799001603e84df0002001c007869d0cee0014009804d011a091c11f81e5083a1cd437980a50b3e010c041408d8116001c34e8677000a004c02681dd065e0032045c8d50d4e236a009c18b09be00042dd821d0a66137c208840b009e30745f9815905f200540098135079a3042026cc010d4e2ffa021c04f0a123072019c6a7080a302a007c00f00fa137c000800700fe08743ce89b10066049460f841d04a100ce0198411024a307a019c1251806307c20b840500662fda007c07d0d421a2424984df0002001c34e807f043a1e744d8800f197e09444e1840704422d2c625400f89be000400386890d3a01fc10e879d13620fd435086230926062c073800f04420f0c2058c4b17e636642a185e50986134434382270ba5003e26f8001000e1a2434e807f043a1e744d886230d42003c608849f014a327c0d78664801f13c426f8001000e1a2434e807f043a1e744d883f50de609bc37782b30e7a1a8446a88d911a6235c3388493031613cc21e813b023a014c00787430a8e0d142e885cf073616141e980b1018e032406e82b9153e0c8431d815900860d7418683e70d92034c11a8237056201342b18cd080ff062c26f85bb03363354012407d80ae27c401c86a7024a27ba03cc43d0276014c385837502ed00de2028411006d01d600486ad04cd00be350857d11ca00ba033c8d911aa01ca02ec3a7084a0f5407285b480af1a8401c403b891600ea02ac7a5062e2b3201dc15f0c7610f427b803b00cd012e45388a900e5011e3af87de80870abc0984041852e01ac20d81ba807b32f4603403b82be10f40c7848b06c61b6c29a86fd07ba252201cc22313d900de56385f7159100ce35c8c0c806317ac21d4029862a0a3417d87ae804f00a42c3858d0ac2009a017c32700e60074294852f0b2d009e01381528053193463d832b031a11d41628666804b00941084019813e1a5c00c40278c360af2012c18b0229008e24889e2802b0edc0bc40138d9e0dcc08a4011817610740f6400d99ee00643894007802a00240068007002613ac33b8003004a30045e680230316370c59f89ef00222fd407d8082804b03fc00640238006003400980150012001c60e8c0112e2007c5e685c7082a2b440c58055073a03cc605401f83120024600897100660e2c3778dc10d2e2f342c08b968027005400680070ca2004c0d1801f0106139c33b86c30886004200fc015002606243288009001a001c271801f094e13ac3008dc300060fd405480ef0dde1bd46e0876d004600942e3824d077e0e7401388971782))) (q (q (ReplayFast.packedGroup 6 0x8fc37782b3052e19c413086af02c22d2c60385db08121a6c0dd8c1900b6006c0a3814303fe003a006c0050016001c00180091792306c338821b003a17dc5668c070bb60de40068b9280170ec4003800300122f2460d867109ee086c00286c3181e138c21e818b0002232c46786af17e2002c4b682970e6a08fc0dd86ef0dea016c032806d00be1cf415987430dae2c64010809d002a2e4c03081f900aa072c3468184802b19c4190863b061a0d741f382af046e176c1d2400b8012001c0018bf11792306c33880050d86303c271800b159a015400a8b9306f200ec00c4015800e003634e814b0009002e0038003000a098435780730d3900160038003001227ac002800b159a003400a80178cd62e4a00ac003000e00245e48001063e16040e886fb181e087405285bb17f90036003800b000600245668005179200040068bfd0b761bbc6e0866b0b022e4a006c007000600244f58bf1092e002c5668155000a086c5e483b109e2005c4b68cf7180e0d8c200866b17260c7c2c081d10dfa303c3c4875f0b3e168c09f8c190af609a431b821902f20df401a82de801700140038003043600244f58bc90002068c006801517fa139406185bb0b8e1bd436b87210eda002c4b680e3106500560018009000e049460c832f13d62f240c582610d5e029460784e3027600545c9816b021e01dc0e681ac801b000c0048007000a049460c821b13d62f240c582610d5e2fc40068bfd09e2005c4b68cf7180e13d43b88b9302b218dc00f8071181d00160038003043600244f58bc90002306c338800517fa16ec37786f51b820acc36b87210eda0fa4566800d17e2002c4b680e70f961a6c60c829d001f06045c9400b8b8e030c2728297082a251c0848dbd04b60ef41ce839f0092036c03180690a96002c0e7400d801200040018007179216ec37a876d0b8e030c27289eb031603ec2068c0f077a18bc1a28de70a4e1f6c60c813508e600540068b92800b000c00380091792306c33884f7043627ac0c58005039207340738023014a10bc607843d09c6182408e86ef0de6182c3a1826f0d360e6c0298c19068a022400783d316322e4c08c82f7064201ba011c007000a0724004800318362fc434e84f7000e000c00489eb1792062c13086af0c46003c5c9863b02b2007c607807b01fa18fc3218116803f125c30486ef0de6167c1378078801f188c2808007036e05ac1948c7308fa133c26a808508e202540ee8202800b002400180071836086c4f58bc90316000400780a5181e182409d811d04ae1bcc37a860b159a09bc36b8b4b00a6301c1a2869b183200144b6803f01760a5c20482ab19d60432002c003000e00245e489eb04ae2b3400281a51725003e27880090006001c60d89eb1792062c000801712da003c566805507d2095c37d8c0f043a1c741ae869d0282348c09a82c70662065c1258d468033175401e40178012001c0018bf1092e086c5e4800101760a5c03580410e6a138c0868555181e1b5409a862f0ebe11740a083450fb23062007c0070006002460d821b034a2e4c34e8007000600245e4800101ce27ac31d83210ce2062c13086af000a303c0a08de7026a05341a280e1001e2ff406185c703421bbc37a82b30eda0f9c2fc83bc801f379c1a28141028a13bc3118007000627ac31d8bc9064219c413086af014a2fc424b800f180e176c200836307ce011c3f5400f997a109402e826d005604a2002c007000600245e4800101ce19c427b818b087a138c09d800517fa03ec0d08bf10dde1d0c169839b03f9001600480010006001c5e483210c76138c09d800f091e10f431181590ce213dc0c582610d5e13c40028bf109522d2c60385db07ce1fa43f587ed0eca014436d87ad07b61a042e885cf0b0a1ba2007c671031617ec1f387e9043a1c740f0819e800b0024247843d02b2039c31d84f10c46001c00182610d5e1e9c04a81b50aee13540ee86870b7e173c2c2866508e203a460385db08021c3c3e285fe8007001400480030d5a1aac03a8a931519000e00280090d5a1aac0018075133e2964546862305ca339c092813f06220cac2f58a27143a2a0453d818f0052044c51983ff017229ba006c16b06520b52002c005001e0032009c16108e611fc04080ed00b20a3a006c005133629a40068a6d002e287c1008155000a294c0c786770002004c4978297083a188c32082e519ce0c442ea879902261bfc53287ad09de127c374400d800a0032009c0050026003e534800f15260802009c0050032298426e899b0926294c53484110a0a1e6c6e086a114da19dc0098a1f0b021e64523831119a5004e002801314d100660028a690402001400b8a1f14d2003c33b899b14a620e41728ce703ba0c443cc8dc10f3633dc1998a63050e101416180f70282299200bc00514d2003c009c125040100462e185d70cea0e8411b85aa801f0014536800d8d4229a2002c013001a137c000818b001e02a40ce821d0f3a00145ff822f195a02ac01c86c318210016007818b001a001400080070d4e00cc00c8025003e010a007c18b001a001426f800107620044567822f017608fc377821d1b821e742c08465009e2fcc052821103da101c6048697005e008c00740118762062c0068001000e005c361802f04222a4c0088246802f00cc353800d0002001c0218017048e) (ReplayFast.packedGroup 4 0x1db40068bfd082a251c010839b073a03540188c06801b00240008003000e003c4b6821b001a002c33b82610d5e32cc603840903b20aa4566400f800a0034255800b000e000c0048bc9000200740438acd00222ff42dd86ef1b8216040078b928023000c0038009000a003400e8acd010e12ac3618c0f00162a4c60c848d0436138c21e8bc90316000446588cf085e33dc603800f172616040d886fb06c20dac1b4821d1b520e440ce819b068a030405a8139089a1af4307860d00221e32007c64d0656059416a834a801b000c0048007000a002c10d86c3181e138c5e4800104c21abc5f8800f17fa00344b682970e6a08fc0dd86ef0dea01b46e086d71632008406a850d17261604566832f0f92004c3f3400f818616ec2e380d0801b000c0038009000a002c0168acd152630645f886c3181e123421e8bc919ee301c1b181b1002d002e00380030436002400286c3181e138c21e8bc90316000460d84f70ce2002c5fe80c30b76171c37786f505a61d0c36b876d0f5a301c1cd824d17e212ac1b684c912da0a5c20a8dbd00420ef402d80d5068a0e541f985771a7d002e00380030012306c10d80050d86303c2718bc90002002c006896d047e1bbc6e085ed001e2b3402a8355035205b4603400f801200040018007000a1b0c60784e31792)) (q (ReplayFast.packedGroup 2 0xc10d800114ce00140048007000600045338a3d04360a5452b82610d5e26740058a25062a00a43d7827b14620bcc0138a4a8017000400380030012299c10d812504f5002600380030002299c10d86a315150016549827a800300240018007000a1b0c60784e31792000410d800b001e25b411f86f50dae) (ReplayFast.packedGroup 0 0x9000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26650 : (runProg 6 (evenMask 217) (s26650,get4 s26650 0) p26650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h64 h78 h87 h90 h92 h94 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u90 Z1552 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1558 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1563 90) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4034 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z980 87),Z5035,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2055,(R Z5765 u96 96),Z2055,Z2055⟩,(R u49 Z2895 49)⟩,⟨⟨Z181,(R Z4352 u86 86),Z181,Z181⟩,⟨(R u87 Z1193 87),(R (R Z5179 u78 78) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2239 107),Z6056,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R u94 Z3193 94) 126)⟩,⟨⟨Z360,Z4692,Z360,Z360⟩,⟨Z1433,(R (R Z5323 u86 86) u120 120),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3465⟩,⟨⟨(R Z614 u92 92),(R Z4885 u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1861,(R (R Z5653 u93 93) u96 96),Z1861,Z1861⟩,⟨Z2648,(R Z7754 u92 92),Z2648,Z2648⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1022,(R Z5064 u78 78),Z1022,Z1022⟩,⟨Z2076,(R Z5787 u96 96),Z2076,Z2076⟩,(R u126 Z2984 126)⟩,⟨⟨(R u65 Z225 65),Z4502,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1222 u23 23),(R Z5217 u86 86),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2272 107),(R Z6264 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3272 64)⟩,⟨⟨Z398,(R Z4747 u120 120),Z398,Z398⟩,⟨Z1585,(R Z5404 u120 120),Z1585,Z1585⟩,⟨(R u113 Z2506 113),Z6975,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3531⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4918 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u45 Z1904 45),(R Z5683 u120 120),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u49 Z2682 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4160 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1084 87),(R (R Z5099 u78 78) u86 86),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5834 u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z264,(R Z4560 u96 96),Z264,Z264⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z5265 u93 93),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u109 Z2313 109),Z6476,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3327⟩,⟨⟨(R Z484 u26 26),(R Z4789 u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5459 u86 86) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z7278,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3606⟩,⟨⟨Z810,(R (R Z4955 u86 86) u93 93),Z810,Z810⟩,⟨Z1969,(R (R Z5708 u93 93) u96 96),Z1969,Z1969⟩,Z2737,Z3823⟩⟩,⟨⟨⟨Z150,Z4224,Z150,Z150⟩,⟨(R u87 Z1177 87),(R (R Z5149 u78 78) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2213 43),(R Z5863 u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z331,(R Z4586 u96 96),Z331,Z331⟩,⟨Z1385,Z5295,Z1385,Z1385⟩,⟨(R u45 Z2334 45),Z6812,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3417⟩,⟨⟨(R u107 Z545 107),(R Z4856 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1784,(R (R Z5484 u86 86) u120 120),Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z7430,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3656⟩,⟨⟨(R Z904 u26 26),(R Z5011 u93 93),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2017,(R Z5744 u93 93),Z2017,Z2017⟩,Z2827,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4048,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z991,Z5042,Z991,Z991⟩,⟨Z2059,(R (R Z5770 u96 96) u120 120),Z2059,Z2059⟩,Z2942⟩,⟨⟨Z186,(R Z4360 u86 86),Z186,Z186⟩,⟨(R u87 Z1199 87),(R Z5184 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2243 43),(R Z6108 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3211⟩,⟨⟨(R Z377 u16 16),Z4698,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1479,Z5358,Z1479,Z1479⟩,⟨Z2479,Z6933,Z2479,Z2479⟩,Z3491⟩,⟨⟨(R u45 Z622 45),(R Z4890 u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1876,(R Z5662 u93 93),Z1876,Z1876⟩,Z2664,Z3718⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨(R Z1036 u92 92),(R Z5070 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2082,Z5810,Z2082,Z2082⟩,(R u90 Z2988 90)⟩,⟨⟨(R u65 Z233 65),(R (R Z4516 u93 93) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1233 87),(R Z5247 u93 93),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2276 107),Z6296,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3282 64)⟩,⟨⟨Z403,(R (R Z4753 u78 78) u86 86),Z403,Z403⟩,⟨(R u87 Z1615 87),(R Z5412 u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2510 113),(R Z6982 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3553⟩,⟨⟨(R Z748 u16 16),Z4932,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1925 109),Z5690,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2700 49),Z3771⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4173 u78 78) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,(R Z5131 u78 78),Z1099,Z1099⟩,⟨Z2155,Z5842,Z2155,Z2155⟩,(R u107 Z3041 107)⟩,⟨⟨Z286,(R Z4568 u96 96),Z286,Z286⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z5270 u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u109 Z2320 109),Z6624,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3345⟩,⟨⟨Z500,(R (R Z4803 u86 86) u96 96),Z500,Z500⟩,⟨Z1754,(R (R Z5464 u86 86) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z7320 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z4962 u86 86) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1982,(R (R Z5712 u93 93) u96 96),Z1982,Z1982⟩,Z2753,Z3829⟩⟩,⟨⟨⟨Z158,(R Z4240 u120 120),Z158,Z158⟩,⟨(R u87 Z1181 87),(R (R (R Z5153 u78 78) u96 96) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2223 43),(R Z5968 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z335,Z4620,Z335,Z335⟩,⟨(R Z1408 u92 92),Z5302,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2357 109),Z6824,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3434⟩,⟨⟨(R u107 Z556 107),(R Z4861 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u43 Z1801 43),(R Z5491 u86 86),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2602 113),Z7464,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩,⟨⟨(R u90 Z923 90),(R Z5015 u96 96),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2038,(R Z5751 u93 93),Z2038,Z2038⟩,(R u87 Z2831 87),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4082 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,(R Z5047 u120 120),Z1001,Z1001⟩,⟨Z2063,(R (R Z5775 u96 96) u120 120),Z2063,Z2063⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨Z192,(R Z4474 u96 96),Z192,Z192⟩,⟨Z1214,(R Z5191 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2247 43),(R Z6132 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z381,(R Z4709 u120 120),Z381,Z381⟩,⟨Z1572,(R (R Z5363 u93 93) u96 96),Z1572,Z1572⟩,⟨(R Z2485 u128 128),Z6942,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3500⟩,⟨⟨(R u109 Z657 109),Z4895,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1885,(R Z5666 u96 96),Z1885,Z1885⟩,Z2674,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4132 u78 78) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u92 92),(R Z5083 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2090,Z5823,Z2090,Z2090⟩,(R u90 Z2992 90)⟩,⟨⟨Z247,(R (R Z4539 u93 93) u120 120),Z247,Z247⟩,⟨Z1267,Z5253,Z1267,Z1267⟩,⟨(R u45 Z2299 45),Z6320,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3318⟩,⟨⟨Z429,(R Z4759 u78 78),Z429,Z429⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5449 u86 86),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2515 113),(R Z6997 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨Z753,(R Z4937 u86 86),Z753,Z753⟩,⟨Z1943,Z5695,Z1943,Z1943⟩,(R u113 Z2713 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4178 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R Z5137 u78 78),Z1107,Z1107⟩,⟨Z2178,(R Z5849 u120 120),Z2178,Z2178⟩,Z3052⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4572 u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1361,(R Z5274 u96 96),Z1361,Z1361⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3392⟩,⟨⟨Z512,(R Z4812 u86 86),Z512,Z512⟩,⟨Z1773,(R (R Z5468 u86 86) u96 96),Z1773,Z1773⟩,⟨(R u113 Z2551 113),(R Z7383 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4997,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1990,(R (R Z5721 u93 93) u120 120),Z1990,Z1990⟩,(R u126 Z2777 126),Z3847⟩⟩,⟨⟨⟨Z162,Z4252,Z162,Z162⟩,⟨(R u87 Z1185 87),(R Z5162 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2228 107),Z6000,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u87 Z343 87),(R Z4660 u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1418,(R Z5307 u120 120),Z1418,Z1418⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6843 u92 92),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3452⟩,⟨⟨Z565,(R Z4865 u96 96),Z565,Z565⟩,⟨(R u107 Z1828 107),(R Z5496 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),Z7570,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3680⟩,⟨⟨(R Z957 u23 23),(R Z5020 u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2047,(R Z5756 u96 96),Z2047,Z2047⟩,(R u64 Z2842 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,(R Z5053 u120 120),Z1006,Z1006⟩,⟨Z2067,(R Z5780 u96 96),Z2067,Z2067⟩,(R u126 Z2973 126)⟩,⟨⟨(R u1 Z200 1),(R Z4497 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1218,(R Z5204 u120 120),Z1218,Z1218⟩,⟨(R u43 Z2252 43),(R Z6240 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3263⟩,⟨⟨Z393,(R Z4718 u120 120),Z393,Z393⟩,⟨Z1578,(R Z5377 u96 96),Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z6963,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3519⟩,⟨⟨(R Z693 u16 16),Z4902,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1889,(R Z5671 u96 96),Z1889,Z1889⟩,Z2678,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4150 u78 78) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1063 u23 23),(R (R (R Z5091 u78 78) u86 86) u93 93),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z2100 u120 120),(R Z5828 u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u43 Z3016 43)⟩,⟨⟨Z258,(R Z4552 u93 93),Z258,Z258⟩,⟨(R Z1279 u26 26),(R (R Z5258 u93 93) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z2308 45),Z6404,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3322⟩,⟨⟨Z466,(R Z4774 u96 96),Z466,Z466⟩,⟨(R u64 Z1643 64),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2520 113),Z7014,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3585⟩,⟨⟨Z774,(R Z4948 u120 120),Z774,Z774⟩,⟨Z1964,Z5701,Z1964,Z1964⟩,(R u113 Z2720 113),Z3811⟩⟩,⟨⟨⟨Z139,(R Z4213 u96 96),Z139,Z139⟩,⟨(R Z1119 u30 30),(R (R (R Z5144 u78 78) u93 93) u120 120),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,(R u64 Z3065 64)⟩,⟨⟨Z309,(R (R Z4576 u96 96) u120 120),Z309,Z309⟩,⟨Z1367,Z5284,Z1367,Z1367⟩,⟨Z2329,Z6758,Z2329,Z2329⟩,Z3399⟩,⟨⟨(R u43 Z522 43),Z4848,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1779,(R Z5476 u86 86),Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z7415,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5002 u93 93) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1995,(R (R Z5739 u93 93) u120 120),Z1995,Z1995⟩,Z2793,Z3855⟩⟩,⟨⟨⟨Z175,(R (R Z4332 u86 86) u96 96),Z175,Z175⟩,⟨(R u87 Z1189 87),(R Z5171 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2233 107),Z6032,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z353,(R Z4678 u120 120),Z353,Z353⟩,⟨Z1423,(R (R Z5316 u86 86) u93 93),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6870,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3460⟩,⟨⟨(R Z588 u16 16),Z4875,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1850,(R Z5502 u86 86),Z1850,Z1850⟩,⟨Z2640,(R Z7644 u92 92),Z2640,Z2640⟩,Z3688⟩,⟨⟨(R u87 Z967 87),Z5028,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2051,(R Z5761 u96 96),Z2051,Z2051⟩,(R u64 Z2848 64),(R Z4012 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4036 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R Z5038 u120 120),Z986,Z986⟩,⟨Z2056,(R Z5767 u96 96),Z2056,Z2056⟩,(R u49 Z2902 49)⟩,⟨⟨Z183,(R (R Z4354 u86 86) u120 120),Z183,Z183⟩,⟨(R u87 Z1194 87),(R Z5180 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2240 107),(R Z6061 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R u94 Z3202 94) 126)⟩,⟨⟨Z366,(R Z4694 u120 120),Z366,Z366⟩,⟨(R Z1435 u26 26),(R Z5324 u86 86),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2435,(R Z6919 u16 16),Z2435,Z2435⟩,Z3467⟩,⟨⟨(R Z615 u92 92),Z4886,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1862,(R Z5658 u93 93),Z1862,Z1862⟩,⟨Z2650,Z7818,Z2650,Z2650⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R Z5067 u78 78),Z1028,Z1028⟩,⟨Z2077,(R Z5803 u120 120),Z2077,Z2077⟩,(R u126 (R u90 Z2985 90) 126)⟩,⟨⟨(R u65 Z226 65),Z4504,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1223 u23 23),(R (R Z5218 u86 86) u120 120),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2273 107),(R Z6269 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3273 64)⟩,⟨⟨Z399,Z4748,Z399,Z399⟩,⟨Z1588,(R Z5408 u120 120),Z1588,Z1588⟩,⟨(R u113 Z2507 113),Z6977,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3534⟩,⟨⟨Z724,(R Z4920 u78 78),Z724,Z724⟩,⟨(R u45 Z1905 45),Z5684,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u49 Z2688 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5101 u78 78) u86 86),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5836,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z267,(R Z4562 u96 96),Z267,Z267⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z5267 u93 93),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u109 Z2315 109),(R Z6540 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3328⟩,⟨⟨(R u90 Z488 90),(R Z4795 u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5460 u86 86) u93 93) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7294 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨Z812,(R (R Z4956 u86 86) u96 96),Z812,Z812⟩,⟨Z1972,(R (R Z5709 u93 93) u96 96),Z1972,Z1972⟩,Z2738,Z3825⟩⟩,⟨⟨⟨Z152,Z4232,Z152,Z152⟩,⟨(R u87 Z1178 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2214 43),(R Z5865 u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u87 Z332 87),(R Z4587 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1397,Z5298,Z1397,Z1397⟩,⟨(R u45 Z2336 45),(R Z6819 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3418⟩,⟨⟨(R u107 Z547 107),(R Z4858 u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u43 Z1789 43),(R Z5485 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),(R Z7448 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3660⟩,⟨⟨(R Z905 u26 26),(R Z5012 u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z2018,(R Z5746 u93 93),Z2018,Z2018⟩,(R u87 Z2828 87),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z994,(R Z5043 u120 120),Z994,Z994⟩,⟨Z2060,(R Z5771 u96 96),Z2060,Z2060⟩,Z2946⟩,⟨⟨Z187,(R Z4366 u86 86),Z187,Z187⟩,⟨Z1201,(R Z5186 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2244 43),Z6112,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z378 u16 16),Z4700,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1484,(R Z5359 u120 120),Z1484,Z1484⟩,⟨(R Z2482 u128 128),Z6934,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3493⟩,⟨⟨(R u45 Z628 45),Z4891,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1879,(R Z5663 u96 96),Z1879,Z1879⟩,Z2668,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u92 92),(R Z5072 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2084,(R Z5811 u120 120),Z2084,Z2084⟩,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z237 65),(R Z4532 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R Z5248 u96 96),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨(R u107 Z2277 107),Z6300,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z405,(R Z4756 u78 78),Z405,Z405⟩,⟨(R u87 Z1616 87),(R Z5414 u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2511 113),Z6984,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3555⟩,⟨⟨(R Z749 u16 16),(R Z4933 u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1930 109),Z5692,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2705,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4174 u78 78) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R Z5133 u78 78),Z1101,Z1101⟩,⟨Z2175,(R Z5843 u120 120),Z2175,Z2175⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4569 u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z5271 u96 96),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u109 Z2322 109),Z6648,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3357⟩,⟨⟨(R u90 Z501 90),(R Z4808 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1756,(R (R Z5465 u86 86) u96 96),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z7347 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z4963 u86 86),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1985,(R (R (R Z5713 u93 93) u96 96) u120 120),Z1985,Z1985⟩,(R Z2755 u62 62),Z3830⟩⟩,⟨⟨⟨Z159,Z4242,Z159,Z159⟩,⟨(R u87 Z1182 87),(R (R Z5154 u78 78) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2225 43),Z5972,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u87 Z336 87),Z4626,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1409 u92 92),(R Z5303 u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6826,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3436⟩,⟨⟨(R u107 Z557 107),(R Z4862 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u43 Z1802 43),(R Z5493 u86 86),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),Z7481,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3674⟩,⟨⟨(R u90 Z924 90),(R Z5016 u96 96),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2043,(R Z5753 u96 96),Z2043,Z2043⟩,(R u87 Z2833 87),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,Z5048,Z1002,Z1002⟩,⟨Z2064,(R Z5776 u96 96),Z2064,Z2064⟩,(R Z2970 u26 26)⟩,⟨⟨Z193,(R Z4476 u96 96),Z193,Z193⟩,⟨Z1215,(R Z5193 u86 86),Z1215,Z1215⟩,⟨(R u43 Z2249 43),Z6140,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3260 u128 128)⟩,⟨⟨Z384,(R Z4710 u120 120),Z384,Z384⟩,⟨Z1573,(R Z5372 u93 93),Z1573,Z1573⟩,⟨(R u49 Z2490 49),Z6952,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨(R u109 Z659 109),Z4897,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1886,(R Z5667 u96 96),Z1886,Z1886⟩,(R Z2675 u120 120),Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4142 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z5084 u78 78) u120 120),Z1042,Z1042⟩,⟨Z2093,(R Z5824 u120 120),Z2093,Z2093⟩,Z2999⟩,⟨⟨Z249,(R (R Z4540 u93 93) u120 120),Z249,Z249⟩,⟨(R Z1275 u26 26),(R Z5254 u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 Z2300 45),Z6332,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3319⟩,⟨⟨Z455,(R (R Z4764 u78 78) u120 120),Z455,Z455⟩,⟨Z1630,(R (R Z5450 u86 86) u120 120),Z1630,Z1630⟩,⟨(R u113 Z2516 113),(R Z6999 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨Z756,Z4940,Z756,Z756⟩,⟨Z1944,Z5697,Z1944,Z1944⟩,(R u113 Z2714 113),Z3800⟩⟩,⟨⟨⟨Z113,(R Z4180 u78 78),Z113,Z113⟩,⟨Z1108,(R (R (R Z5138 u78 78) u93 93) u96 96),Z1108,Z1108⟩,⟨Z2201,Z5851,Z2201,Z2201⟩,(R u64 Z3053 64)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4573 u96 96) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1362,(R Z5276 u96 96),Z1362,Z1362⟩,⟨(R u109 Z2326 109),Z6719,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3393⟩,⟨⟨(R u43 Z516 43),(R Z4839 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1774,(R (R (R Z5469 u86 86) u96 96) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R Z7386 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4998 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1991,(R Z5724 u93 93),Z1991,Z1991⟩,(R (R Z2783 u86 86) u120 120),Z3848⟩⟩,⟨⟨⟨Z172,(R (R Z4329 u86 86) u96 96),Z172,Z172⟩,⟨(R u87 Z1186 87),(R Z5164 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2229 107),Z6006,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3124 45)⟩,⟨⟨Z344,Z4664,Z344,Z344⟩,⟨Z1419,(R Z5309 u120 120),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6857,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3454⟩,⟨⟨Z573,(R Z4867 u96 96),Z573,Z573⟩,⟨Z1837,(R Z5498 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z7574,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3682⟩,⟨⟨(R Z958 u23 23),Z5023,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2048,(R (R Z5757 u96 96) u120 120),Z2048,Z2048⟩,Z2844,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1007,Z5055,Z1007,Z1007⟩,⟨Z2068,(R Z5782 u96 96),Z2068,Z2068⟩,(R u90 Z2976 90)⟩,⟨⟨(R u1 Z206 1),(R Z4498 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1219,Z5205,Z1219,Z1219⟩,⟨(R u107 Z2269 107),(R Z6244 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 Z3269 64)⟩,⟨⟨Z394,(R Z4720 u120 120),Z394,Z394⟩,⟨Z1579,(R (R Z5378 u96 96) u120 120),Z1579,Z1579⟩,⟨(R u49 Z2499 49),Z6967,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3521⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4911 u78 78) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1890,(R Z5676 u120 120),Z1890,Z1890⟩,(R Z2679 u120 120),Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4151 u78 78) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1064 u23 23),(R (R (R Z5092 u78 78) u86 86) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2101 u120 120),Z5829,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u43 Z3018 43)⟩,⟨⟨Z261,(R Z4554 u96 96),Z261,Z261⟩,⟨(R u90 Z1283 90),(R Z5259 u93 93),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 Z2309 45),(R Z6412 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3324⟩,⟨⟨Z472,(R Z4780 u120 120),Z472,Z472⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5455 u86 86) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2521 113),Z7029,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3587⟩,⟨⟨Z775,Z4949,Z775,Z775⟩,⟨Z1965,(R Z5702 u120 120),Z1965,Z1965⟩,(R u113 Z2726 113),Z3813⟩⟩,⟨⟨⟨Z141,(R Z4214 u96 96),Z141,Z141⟩,⟨(R Z1121 u30 30),(R (R Z5145 u78 78) u93 93),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2205,(R Z5857 u120 120),Z2205,Z2205⟩,Z3067⟩,⟨⟨(R Z326 u23 23),(R Z4578 u96 96),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1369,(R Z5288 u120 120),Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R Z6773 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3403⟩,⟨⟨(R u43 Z525 43),(R (R Z4849 u93 93) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1780,(R (R Z5477 u86 86) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2557 113),Z7419,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5007 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1997,(R Z5740 u93 93),Z1997,Z1997⟩,Z2795,Z3860⟩⟩,⟨⟨⟨Z177,(R Z4346 u86 86),Z177,Z177⟩,⟨(R u87 Z1190 87),(R (R Z5174 u78 78) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2236 107),(R Z6040 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z354,(R Z4680 u120 120),Z354,Z354⟩,⟨Z1430,(R (R Z5317 u86 86) u96 96),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6871,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3462⟩,⟨⟨(R Z590 u16 16),(R Z4879 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1853,(R (R Z5503 u86 86) u120 120),Z1853,Z1853⟩,⟨Z2645,(R Z7647 u92 92),Z2645,Z2645⟩,Z3690⟩,⟨⟨(R u87 Z968 87),Z5031,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2052,(R Z5762 u96 96),Z2052,Z2052⟩,(R u64 Z2849 64),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,Z5039,Z989,Z989⟩,⟨Z2057,(R Z5768 u96 96),Z2057,Z2057⟩,(R u49 Z2904 49)⟩,⟨⟨Z184,(R (R Z4356 u86 86) u120 120),Z184,Z184⟩,⟨(R u87 Z1196 87),(R Z5182 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2241 107),(R Z6064 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨(R Z374 u16 16),(R Z4695 u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1437 u26 26),(R Z5326 u86 86),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R Z2457 u16 16),(R Z6920 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3488⟩,⟨⟨(R Z616 u92 92),Z4888,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1863,(R (R Z5659 u93 93) u120 120),Z1863,Z1863⟩,⟨Z2652,Z7833,Z2652,Z2652⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4112,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R Z5068 u78 78),Z1031,Z1031⟩,⟨Z2079,Z5806,Z2079,Z2079⟩,Z2986⟩,⟨⟨(R u65 Z227 65),Z4512,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1224 u23 23),(R Z5219 u86 86),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2274 107),(R Z6276 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z401,Z4750,Z401,Z401⟩,⟨Z1591,Z5409,Z1591,Z1591⟩,⟨(R u113 Z2508 113),Z6978,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3545⟩,⟨⟨(R Z746 u16 16),(R Z4926 u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1913,Z5686,Z1913,Z1913⟩,(R u49 Z2693 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4170 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,(R (R Z5127 u78 78) u93 93),Z1096,Z1096⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5839 u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z270,(R Z4564 u96 96),Z270,Z270⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5268 u96 96),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u109 Z2317 109),(R Z6550 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3339⟩,⟨⟨(R u90 Z495 90),Z4798,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1731,(R (R Z5461 u86 86) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z7295 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩,⟨⟨Z821,(R Z4957 u86 86),Z821,Z821⟩,⟨Z1975,(R (R Z5710 u93 93) u96 96),Z1975,Z1975⟩,Z2744,Z3826⟩⟩,⟨⟨⟨Z154,Z4236,Z154,Z154⟩,⟨(R u87 Z1179 87),(R (R Z5151 u78 78) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2216 43),Z5867,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z333,(R Z4588 u96 96),Z333,Z333⟩,⟨Z1401,(R Z5299 u120 120),Z1401,Z1401⟩,⟨(R u45 Z2338 45),Z6821,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3432⟩,⟨⟨(R u107 Z548 107),(R Z4859 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u43 Z1792 43),(R Z5487 u86 86),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R Z7449 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3670⟩,⟨⟨(R Z907 u26 26),(R Z5013 u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2020,(R (R Z5747 u93 93) u120 120),Z2020,Z2020⟩,(R u87 Z2829 87),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4076,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z995,Z5044,Z995,Z995⟩,⟨Z2061,(R Z5773 u96 96),Z2061,Z2061⟩,Z2949⟩,⟨⟨Z189,(R Z4368 u86 86),Z189,Z189⟩,⟨Z1212,(R (R Z5187 u78 78) u120 120),Z1212,Z1212⟩,⟨(R u43 Z2245 43),Z6120,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3237⟩,⟨⟨(R Z379 u16 16),Z4706,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1489 u30 30),Z5360,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2483,(R Z6936 u92 92),Z2483,Z2483⟩,Z3495⟩,⟨⟨(R u45 Z631 45),Z4893,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1882,(R Z5664 u96 96),Z1882,Z1882⟩,Z2669,Z3721⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1039 u92 92),(R (R Z5073 u78 78) u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2086,(R Z5813 u120 120),Z2086,Z2086⟩,(R u126 (R u90 Z2990 90) 126)⟩,⟨⟨(R u65 Z239 65),(R Z4536 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5249,Z1254,Z1254⟩,⟨(R u107 Z2278 107),Z6304,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z4757 u78 78) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1617,Z5416,Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R Z6993 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3557⟩,⟨⟨Z750,Z4934,Z750,Z750⟩,⟨(R u109 Z1931 109),Z5693,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2708 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4175 u78 78) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,(R (R Z5134 u78 78) u120 120),Z1102,Z1102⟩,⟨Z2176,Z5844,Z2176,Z2176⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z295 u78 78),(R Z4570 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5272 u96 96),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u109 Z2323 109),Z6654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3375⟩,⟨⟨(R u90 Z505 90),(R (R Z4809 u86 86) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1768,(R (R Z5466 u86 86) u96 96),Z1768,Z1768⟩,⟨(R u113 Z2549 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z4965 u86 86),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1986,(R (R Z5714 u93 93) u96 96),Z1986,Z1986⟩,(R Z2756 u62 62),Z3842⟩⟩,⟨⟨⟨Z160,Z4244,Z160,Z160⟩,⟨(R u87 Z1183 87),(R (R Z5156 u78 78) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2226 107),Z5984,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3105⟩,⟨⟨(R u87 Z340 87),Z4628,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1410 u92 92),Z5304,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2360 109),Z6833,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3439⟩,⟨⟨(R u107 Z558 107),(R Z4863 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1815 107),(R Z5494 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z7506,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩,⟨⟨(R Z932 u86 86),(R (R Z5017 u96 96) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2044,(R Z5754 u96 96),Z2044,Z2044⟩,(R Z2834 u120 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z5050,Z1003,Z1003⟩,⟨Z2065,(R Z5778 u96 96),Z2065,Z2065⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z194,Z4478,Z194,Z194⟩,⟨Z1216,(R Z5197 u93 93),Z1216,Z1216⟩,⟨(R u43 Z2250 43),(R Z6172 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z387,(R Z4711 u120 120),Z387,Z387⟩,⟨Z1575,(R Z5375 u96 96),Z1575,Z1575⟩,⟨(R u49 Z2491 49),Z6959,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3503⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4898 u120 120),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1887,(R (R Z5668 u96 96) u120 120),Z1887,Z1887⟩,(R Z2676 u120 120),Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4144 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1050,(R Z5085 u78 78),Z1050,Z1050⟩,⟨(R Z2098 u120 120),Z5825,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u43 Z3005 43)⟩,⟨⟨Z255,(R Z4542 u93 93),Z255,Z255⟩,⟨(R Z1276 u26 26),Z5255,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 Z2301 45),Z6356,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3320⟩,⟨⟨Z459,(R Z4765 u78 78),Z459,Z459⟩,⟨(R u64 Z1632 64),(R Z5451 u86 86),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2517 113),Z7009,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3581⟩,⟨⟨Z772,(R Z4942 u96 96),Z772,Z772⟩,⟨Z1950,(R Z5698 u120 120),Z1950,Z1950⟩,(R u113 Z2718 113),Z3803⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4186 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,(R (R Z5140 u78 78) u93 93),Z1111,Z1111⟩,⟨Z2202,(R Z5853 u120 120),Z2202,Z2202⟩,Z3056⟩,⟨⟨Z300,(R (R Z4574 u96 96) u120 120),Z300,Z300⟩,⟨Z1364,(R Z5281 u120 120),Z1364,Z1364⟩,⟨(R u109 Z2327 109),Z6725,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3394⟩,⟨⟨(R u43 Z519 43),(R Z4845 u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1775,(R (R Z5470 u86 86) u96 96),Z1775,Z1775⟩,⟨(R u113 Z2553 113),Z7411,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4999,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1993,(R (R Z5728 u93 93) u120 120),Z1993,Z1993⟩,Z2787,Z3849⟩⟩,⟨⟨⟨Z173,(R (R Z4330 u86 86) u96 96),Z173,Z173⟩,⟨(R u87 Z1187 87),(R (R Z5168 u78 78) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2230 107),Z6008,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u87 Z346 87),Z4672,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1420,Z5311,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6863,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3455⟩,⟨⟨(R Z586 u16 16),(R Z4872 u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1841,(R (R Z5499 u86 86) u120 120),Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R Z7593 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3683⟩,⟨⟨(R Z959 u23 23),(R Z5025 u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2049,(R Z5758 u96 96),Z2049,Z2049⟩,(R u64 Z2845 64),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,(R Z5061 u78 78),Z1016,Z1016⟩,⟨Z2069,(R (R Z5783 u96 96) u120 120),Z2069,Z2069⟩,(R u126 (R u90 Z2979 90) 126)⟩,⟨⟨(R u1 Z207 1),(R Z4499 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1220,Z5207,Z1220,Z1220⟩,⟨(R u107 Z2270 107),(R Z6248 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z396,Z4728,Z396,Z396⟩,⟨Z1582,(R Z5379 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2503 49),(R Z6972 u92 92),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3522⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4916 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u45 Z1892 45),Z5677,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2680 u120 120),Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4152 u78 78) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1065 u23 23),(R (R Z5097 u78 78) u86 86),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5831,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3021⟩,⟨⟨Z262,(R Z4556 u96 96),Z262,Z262⟩,⟨(R u90 Z1284 90),(R Z5263 u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 Z2310 45),(R Z6456 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3325⟩,⟨⟨Z477,Z4781,Z477,Z477⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5456 u86 86) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R Z7176 u16 16),Z2522,Z2522⟩,Z3589⟩,⟨⟨Z776,Z4951,Z776,Z776⟩,⟨Z1966,(R Z5704 u120 120),Z1966,Z1966⟩,Z2731,Z3820⟩⟩,⟨⟨⟨Z146,(R Z4215 u96 96),Z146,Z146⟩,⟨(R u87 Z1175 87),(R (R Z5147 u78 78) u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2206,(R Z5859 u120 120),Z2206,Z2206⟩,(R u64 Z3070 64)⟩,⟨⟨Z328,(R Z4580 u96 96),Z328,Z328⟩,⟨Z1371,Z5289,Z1371,Z1371⟩,⟨(R u45 Z2331 45),Z6787,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3405⟩,⟨⟨(R u43 Z530 43),(R Z4851 u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1781,(R Z5478 u86 86),Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R Z7424 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5008 u93 93) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2012,(R Z5742 u93 93),Z2012,Z2012⟩,Z2801,Z3861⟩⟩,⟨⟨⟨Z178,(R Z4348 u86 86),Z178,Z178⟩,⟨(R u87 Z1191 87),(R Z5175 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2237 107),Z6044,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z356,Z4682,Z356,Z356⟩,⟨Z1431,(R Z5321 u86 86),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6872,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3463⟩,⟨⟨(R Z591 u16 16),Z4880,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1858,(R (R Z5505 u86 86) u120 120),Z1858,Z1858⟩,⟨Z2646,(R Z7650 u92 92),Z2646,Z2646⟩,Z3707⟩,⟨⟨Z970,(R Z5032 u120 120),Z970,Z970⟩,⟨Z2053,(R Z5763 u96 96),Z2053,Z2053⟩,(R u64 Z2851 64),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4046,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z990,Z5041,Z990,Z990⟩,⟨Z2058,(R Z5769 u96 96),Z2058,Z2058⟩,(R u113 Z2934 113)⟩,⟨⟨Z185,(R Z4358 u86 86),Z185,Z185⟩,⟨(R u87 Z1197 87),(R (R Z5183 u78 78) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2242,Z6072,Z2242,Z2242⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R Z375 u16 16),(R Z4696 u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1477,(R Z5353 u96 96),Z1477,Z1477⟩,⟨Z2476,(R (R Z6922 u16 16) u92 92),Z2476,Z2476⟩,Z3489⟩,⟨⟨Z618,Z4889,Z618,Z618⟩,⟨Z1875,(R Z5660 u93 93),Z1875,Z1875⟩,Z2663,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4118,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,(R (R Z5069 u78 78) u120 120),Z1034,Z1034⟩,⟨Z2080,(R Z5807 u120 120),Z2080,Z2080⟩,(R u90 Z2987 90)⟩,⟨⟨(R u65 Z232 65),(R (R Z4514 u93 93) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1226 u23 23),(R Z5221 u86 86),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2275 107),(R Z6280 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 Z3281 64)⟩,⟨⟨Z402,(R Z4751 u78 78),Z402,Z402⟩,⟨(R Z1594 u23 23),Z5411,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2509 113),Z6980,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3546⟩,⟨⟨(R Z747 u16 16),(R Z4927 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1918 109),(R Z5689 u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2694 49),Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4172 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R Z5128 u78 78) u96 96),Z1098,Z1098⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5840,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z277,(R Z4566 u96 96),Z277,Z277⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5269 u96 96),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u109 Z2319 109),(R Z6552 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3343⟩,⟨⟨(R u90 Z499 90),(R (R Z4802 u86 86) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1742,(R (R Z5463 u86 86) u93 93),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R Z7299 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z4961 u86 86),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1981,(R (R Z5711 u93 93) u96 96),Z1981,Z1981⟩,Z2750,Z3827⟩⟩,⟨⟨⟨Z156,(R Z4238 u120 120),Z156,Z156⟩,⟨(R u87 Z1180 87),(R (R Z5152 u78 78) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2222 43),(R Z5870 u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u87 Z334 87),(R Z4608 u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1407 u92 92),Z5300,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2356 109),Z6823,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3433⟩,⟨⟨(R u107 Z551 107),(R Z4860 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u43 Z1793 43),(R (R Z5490 u86 86) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2591 49),(R Z7451 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3671⟩,⟨⟨(R Z908 u26 26),(R Z5014 u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2021,(R (R Z5749 u93 93) u120 120),Z2021,Z2021⟩,Z2830,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4080 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1000,Z5046,Z1000,Z1000⟩,⟨Z2062,(R Z5774 u96 96),Z2062,Z2062⟩,Z2960⟩,⟨⟨Z191,(R Z4472 u93 93),Z191,Z191⟩,⟨Z1213,(R (R Z5189 u78 78) u120 120),Z1213,Z1213⟩,⟨(R u43 Z2246 43),Z6124,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3255⟩,⟨⟨Z380,Z4708,Z380,Z380⟩,⟨(R Z1490 u30 30),Z5362,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R Z2484 u128 128),Z6938,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3498⟩,⟨⟨(R u45 Z634 45),(R Z4894 u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1884,(R Z5665 u96 96),Z1884,Z1884⟩,Z2670,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4130 u78 78) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u92 92),(R Z5076 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2088,Z5815,Z2088,Z2088⟩,(R u126 (R u90 Z2991 90) 126)⟩,⟨⟨Z244,(R (R Z4537 u93 93) u120 120),Z244,Z244⟩,⟨Z1266,Z5251,Z1266,Z1266⟩,⟨(R u45 Z2298 45),(R Z6312 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3317⟩,⟨⟨(R u1 Z423 1),(R (R Z4758 u78 78) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u87 Z1618 87),(R (R Z5444 u86 86) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2514 113),(R Z6996 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3559⟩,⟨⟨Z752,Z4936,Z752,Z752⟩,⟨Z1939,(R Z5694 u120 120),Z1939,Z1939⟩,(R u113 Z2712 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4176 u78 78) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R Z5135 u78 78),Z1105,Z1105⟩,⟨Z2177,(R Z5847 u120 120),Z2177,Z2177⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4571 u96 96),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1360,(R (R Z5273 u96 96) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z6682,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3385⟩,⟨⟨(R Z507 u78 78),(R Z4810 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1770,(R (R Z5467 u86 86) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4992 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1988,(R (R Z5716 u93 93) u96 96),Z1988,Z1988⟩,(R u126 Z2768 126),Z3843⟩⟩,⟨⟨⟨Z161,Z4250,Z161,Z161⟩,⟨(R u87 Z1184 87),(R (R Z5161 u78 78) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2227 107),(R Z5992 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z341,(R Z4636 u120 120),Z341,Z341⟩,⟨(R Z1411 u92 92),Z5306,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6842 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3451⟩,⟨⟨Z559,(R (R Z4864 u96 96) u120 120),Z559,Z559⟩,⟨(R u107 Z1819 107),(R (R Z5495 u86 86) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R Z7568 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3679⟩,⟨⟨Z936,(R Z5018 u96 96),Z936,Z936⟩,⟨Z2046,(R Z5755 u96 96),Z2046,Z2046⟩,Z2841,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,(R Z5051 u120 120),Z1004,Z1004⟩,⟨Z2066,(R (R Z5779 u96 96) u120 120),Z2066,Z2066⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u1 Z195 1),Z4496,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1217,(R Z5198 u96 96),Z1217,Z1217⟩,⟨(R u43 Z2251 43),(R Z6236 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3262 u128 128)⟩,⟨⟨Z390,(R Z4712 u120 120),Z390,Z390⟩,⟨Z1576,(R Z5376 u96 96),Z1576,Z1576⟩,⟨(R u49 Z2495 49),(R Z6961 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3517⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4900 u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1888,(R Z5669 u96 96),Z1888,Z1888⟩,(R Z2677 u120 120),Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4148 u78 78) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,(R Z5087 u78 78),Z1051,Z1051⟩,⟨(R Z2099 u120 120),Z5827,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u43 Z3009 43)⟩,⟨⟨Z256,(R Z4544 u93 93),Z256,Z256⟩,⟨(R Z1278 u26 26),Z5257,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 Z2306 45),(R Z6364 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3321⟩,⟨⟨Z463,(R Z4767 u78 78),Z463,Z463⟩,⟨(R u64 Z1634 64),(R Z5453 u86 86),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2518 113),Z7012,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3582⟩,⟨⟨Z773,Z4947,Z773,Z773⟩,⟨Z1962,Z5699,Z1962,Z1962⟩,(R u113 Z2719 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4188 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z5143 u78 78) u93 93),Z1114,Z1114⟩,⟨Z2203,Z5854,Z2203,Z2203⟩,(R u64 Z3063 64)⟩,⟨⟨Z304,(R (R Z4575 u96 96) u120 120),Z304,Z304⟩,⟨Z1365,Z5282,Z1365,Z1365⟩,⟨(R u109 Z2328 109),Z6742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3395⟩,⟨⟨(R u43 Z521 43),Z4846,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1778,(R (R Z5472 u86 86) u96 96),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z7413 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5001,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1994,(R Z5729 u93 93),Z1994,Z1994⟩,Z2790,Z3854⟩⟩,⟨⟨⟨Z174,(R (R Z4331 u86 86) u96 96),Z174,Z174⟩,⟨(R u87 Z1188 87),(R Z5169 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2232 107),Z6009,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z348,Z4676,Z348,Z348⟩,⟨Z1421,(R Z5315 u86 86),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6869,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3458⟩,⟨⟨(R Z587 u16 16),Z4873,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1847,(R Z5500 u86 86),Z1847,Z1847⟩,⟨Z2628,Z7608,Z2628,Z2628⟩,Z3684⟩,⟨⟨(R Z962 u23 23),Z5026,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2050,(R Z5760 u96 96),Z2050,Z2050⟩,Z2847,(R Z4010 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4106 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z5063 u78 78) u96 96),Z1019,Z1019⟩,⟨Z2075,(R (R Z5785 u96 96) u120 120),Z2075,Z2075⟩,(R u126 Z2983 126)⟩,⟨⟨(R u65 Z221 65),(R Z4500 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1221,(R (R Z5212 u86 86) u96 96),Z1221,Z1221⟩,⟨(R u107 Z2271 107),(R (R Z6256 u16 16) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z397,(R Z4741 u96 96),Z397,Z397⟩,⟨Z1584,(R Z5381 u96 96),Z1584,Z1584⟩,⟨(R u49 Z2505 49),Z6974,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3525⟩,⟨⟨(R Z696 u30 30),(R (R Z4917 u78 78) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u45 Z1899 45),Z5679,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2681,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4158 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z5098 u78 78) u86 86) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5832 u120 120),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z263,(R Z4558 u96 96),Z263,Z263⟩,⟨(R Z1306 u93 93),(R (R Z5264 u93 93) u120 120),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 Z2312 45),Z6464,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3326⟩,⟨⟨(R Z483 u26 26),Z4783,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5458 u86 86) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7182 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨Z808,(R Z4954 u86 86),Z808,Z808⟩,⟨Z1967,Z5706,Z1967,Z1967⟩,Z2734,Z3821⟩⟩,⟨⟨⟨Z148,(R Z4216 u96 96),Z148,Z148⟩,⟨(R u87 Z1176 87),(R (R Z5148 u78 78) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2212 43),Z5861,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3076⟩,⟨⟨Z330,(R Z4585 u96 96),Z330,Z330⟩,⟨Z1383,Z5291,Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z6800,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3412⟩,⟨⟨(R u43 Z531 43),(R (R Z4855 u93 93) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1782,(R Z5480 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z7426,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩,⟨⟨Z883,(R Z5009 u93 93),Z883,Z883⟩,⟨Z2015,(R (R Z5743 u93 93) u120 120),Z2015,Z2015⟩,(R Z2809 u23 23),Z3866⟩⟩,⟨⟨⟨Z179,(R Z4350 u86 86),Z179,Z179⟩,⟨(R u87 Z1192 87),(R Z5177 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2238 107),Z6052,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z357,Z4684,Z357,Z357⟩,⟨Z1432,(R Z5322 u86 86),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6905,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3464⟩,⟨⟨Z602,Z4882,Z602,Z602⟩,⟨Z1859,(R Z5507 u86 86),Z1859,Z1859⟩,⟨Z2647,Z7680,Z2647,Z2647⟩,Z3708⟩,⟨⟨(R u87 Z979 87),Z5033,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2054,(R (R Z5764 u96 96) u120 120),Z2054,Z2054⟩,Z2863,Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26650 ok26650)
