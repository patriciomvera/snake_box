import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s31288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 57349) (lf 57349)) (node (lf 33538393350181) (lf 1008889885857775640) (lf 33538393350181) (lf 33538393350181)) (node (lf 4362592317) (lf 109963377180726) (lf 4362592317) (lf 4362592317)) (node (lf 16443547845) (lf 7674584206371291693076) (lf 16443547845) (lf 16443547845))) (node (node (lf 113811198697607) (lf 3342691) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702697) (lf 8264979101420431556638) (lf 11879702697) (lf 11879702697)) (node (lf 128107132035271) (lf 1144037459110920268) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143362735) (lf 9002839860469435924516) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 972878684850667656) (lf 92363473453096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135801968418983) (lf 11677319212) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 950373881993625642) (lf 1744981) (lf 1744981)) (node (lf 141303956054201) (lf 8781451913285289263146) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 26940786663461) (lf 15033172035) (lf 26940786663461) (lf 26940786663461)) (node (lf 1126004372998013082) (lf 9150404811357684154414) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 765686707470549000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 9445588747533616136242) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 756691602306826270) (lf 25841409253391) (lf 25841409253391)) (node (lf 141300197744817) (lf 105565599039546) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 9445534687845413175316) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 133053390676114) (lf 9371900839435329765406) (lf 133053390676114) (lf 133053390676114)) (node (lf 7181279307) (lf 139653010145376) (lf 7181279307) (lf 7181279307)) (node (lf 64329148440629) (lf 8560226089090658467876) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 999886538786652302) (lf 878301994572759086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 31339772715033) (lf 12214255660) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 950360688390766642) (lf 581655) (lf 581655)) (node (lf 17114816755) (lf 8707718980185845383210) (lf 17114816755) (lf 17114816755))) (node (node (lf 31339370061833) (lf 6420223625954293252120) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356211759) (lf 1144009971320061998) (lf 35738356211759) (lf 35738356211759)) (node (lf 778271) (lf 9445561702846107680776) (lf 778271) (lf 778271)) (node (lf 3391763) (lf 1153025966801928252) (lf 3391763) (lf 3391763)))) (node (node (node (lf 40133852209157) (lf 3457357) (lf 40133852209157) (lf 40133852209157)) (node (lf 131403519221927) (lf 1008893184392396830) (lf 131403519221927) (lf 131403519221927)) (node (lf 97926681115941660810297348) (lf 9150593969139103825978) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 6494019616045590200356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 116558434312338) (lf 3441023) (lf 116558434312338) (lf 116558434312338)) (node (lf 64325255864357) (lf 837761893560385576) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 801722103908155412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798647) (lf 792724797909237798) (lf 7986798647) (lf 7986798647))) (node (node (lf 29140078370853) (lf 954870335600754742) (lf 29140078370853) (lf 29140078370853)) (node (lf 101717107875993) (lf 113254932774956) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023575) (lf 129757338239036) (lf 2023575) (lf 2023575)) (node (lf 115457138711704186634747998) (lf 7010591507102250238000) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128104984289445) (lf 1143997876691894296) (lf 128104984289445) (lf 128104984289445)) (node (lf 96111964126363120197550110) (lf 864793387331960884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 876647) (lf 9002947931467330224136) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 1099008059235991612) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900812294652502150) (lf 3539287) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8781442908838841073806) (lf 86866519293982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8486430125394151096454) (lf 136352327729216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 7674638258362913259556) (lf 16846250155) (lf 16846250155))) (node (node (lf 13745439023113) (lf 1008913529116033048) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855654) (lf 105564391079976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535523156041) (lf 1071979317867429924) (lf 44535523156041) (lf 44535523156041)) (node (lf 113643749955258445950943320) (lf 1153012772662378534) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88859811084653856798556166) (lf 109964249628744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064487979) (lf 1144050653250650156) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 6272631650169745866760) (lf 14564368537) (lf 14564368537)) (node (lf 70927023611969) (lf 8707800048277673082928) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 90068884532267570048622626) (lf 6863008534118911098904) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 105015911243935) (lf 1117009263874179124) (lf 105015911243935) (lf 105015911243935)) (node (lf 7315726437) (lf 792711603769704462) (lf 7315726437) (lf 7315726437)) (lf 3178801)))) (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 113259898847256) (lf 1433647) (lf 1433647)) (node (lf 4362592305) (lf 8265096208204882935862) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 6494019607249497178132) (lf 1892455) (lf 1892455))) (node (node (lf 1450127) (lf 3309929) (lf 1450127) (lf 1450127)) (node (lf 1466419) (lf 7379562407478526738462) (lf 1466419) (lf 1466419)) (node (lf 128107668906181) (lf 116562057658446) (lf 128107668906181) (lf 128107668906181)) (node (lf 1076488969238724782) (lf 936838887815741476) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302683) (lf 1008913530189774888) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925158) (lf 105557411659820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 1071972721200316458) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812229816) (lf 8707691958588081111082) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 31339370061863) (lf 16644595832) (lf 31339370061863) (lf 31339370061863)) (node (lf 33539064504365) (lf 7822257252446690033710) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056403) (lf 8707628889501600137224) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 1044936275599523896) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810447) (lf 8264898036627138740254) (lf 61026049810447) (lf 61026049810447)) (node (lf 140750441922744) (lf 109963645616186) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282128667113555558440) (lf 855765297222090772) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 136350046027806) (lf 31339638579221) (lf 31339638579221)) (node (lf 59928820162629) (lf 950352988990685192) (lf 59928820162629) (lf 59928820162629)) (node (lf 13724918087124272316468) (lf 8707908128071660404772) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 8191210140077751713934) (lf 1144021519413788718) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953542169) (lf 927843783054671916) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827033) (lf 116010825252920) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 8707746001783609655338) (lf 16846250171) (lf 16846250171))) (node (node (lf 97318121824421) (lf 756688305382555672) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823350956079) (lf 116559910174766) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826975) (lf 1044909887320457224) (lf 1826975) (lf 1826975)) (node (lf 3375385) (lf 1071964470836232252) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152082650513412) (lf 3457359) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015105904807) (lf 783713200071098398) (lf 105015105904807) (lf 105015105904807)) (node (lf 1026937276696404162) (lf 9372062984415078187066) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 7010528450110397169700) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 3244417) (lf 3691241495) (lf 3691241495)) (node (lf 64325524299797) (lf 11274715176) (lf 64325524299797) (lf 64325524299797)) (node (lf 100949364644899552838074382) (lf 950356289404665892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114783987) (lf 6789203551122010554406) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274378863047984037892) (lf 878307492936286266) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 136902151184553) (lf 136347495530540) (lf 136902151184553) (lf 136902151184553)) (node (lf 5973385289) (lf 140752454680636) (lf 5973385289) (lf 5973385289)) (node (lf 115457101795695841518534718) (lf 9445561724836340236336) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101716705222793) (lf 7600842268271616311320) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691405487) (lf 1008911876090232884) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892581) (lf 8781316789903305113614) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 8560226103384309628990) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9961448981879698046982) (lf 3490139) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450033) (lf 10603626526) (lf 1450033) (lf 1450033)) (node (lf 40136939708425) (lf 113263120072776) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 9002803831672416895012) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759285257) (lf 107212987269150) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091763) (lf 1008898681950797864) (lf 105015777091763) (lf 105015777091763)) (node (lf 1513254010252525640) (lf 1004403883113906214) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 113643749955258445145505848) (lf 6789194546121779052586) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 96218610196615) (lf 113262784528460) (lf 96218610196615) (lf 96218610196615)) (node (lf 94905178124558541550665754) (lf 900815587817979950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 7231862342004387381256) (lf 16711885001) (lf 16711885001)) (node (lf 17249067233) (lf 828760191998033970) (lf 17249067233) (lf 17249067233))) (node (node (lf 129205167055019) (lf 9371765728147973521432) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551833775) (lf 1144037459110920244) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315693637) (lf 936826793187835918) (lf 7315693637) (lf 7315693637)) (lf 3195187)))) (node (node (node (node (lf 1204359) (lf 3195197) (lf 1204359) (lf 1204359)) (node (lf 61026184060971) (lf 9150539907251877609496) (lf 61026184060971) (lf 61026184060971)) (node (lf 4362575921) (lf 9150593966940080570422) (lf 4362575921) (lf 4362575921)) (node (lf 6912794663) (lf 8781415872393642328084) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027202703) (lf 3195245) (lf 14027202703) (lf 14027202703)) (node (lf 92487031319406406334308386) (lf 9150449838557864919070) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8560262142083443769540) (lf 9372062995410194464846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990771) (lf 1098968476816998436) (lf 1990771) (lf 1990771))) (node (node (lf 12550660251) (lf 107214866432044) (lf 12550660251) (lf 12550660251)) (node (lf 1515577) (lf 123151745187884) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109380) (lf 1004403883784994864) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056315) (lf 855777391849996330) (lf 2056315) (lf 2056315))) (node (node (lf 57728185999399) (lf 6862900447727854010392) (lf 57728185999399) (lf 57728185999399)) (node (lf 1423172670715281452) (lf 9371783754641110941742) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056347) (lf 8707655911099364409352) (lf 2056347) (lf 2056347)) (node (lf 3178761) (lf 1153022668267028536) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 86864908615710) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 565315) (lf 1144016568389828666) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 1153002877057728532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46730922074117) (lf 3506553) (lf 46730922074117) (lf 46730922074117)) (node (lf 64325524299827) (lf 837761893560320040) (lf 64325524299827) (lf 64325524299827)) (node (lf 12249124504285802504266) (lf 1004417075240370184) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16712114405) (lf 9003074047650059616292) (lf 16712114405) (lf 16712114405))) (node (node (lf 6510092313) (lf 109964249595956) (lf 6510092313) (lf 6510092313)) (node (lf 35737953443865) (lf 1144016568389681196) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 1071979319209607224) (lf 1728711) (lf 1728711)) (node (lf 17248985325) (lf 9445777894319919530026) (lf 17248985325) (lf 17248985325))) (node (node (lf 101716705222823) (lf 783709901133545496) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823216705591) (lf 136351119769646) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441489) (lf 7674701293364533772296) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522841) (lf 1071971067906097212) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10268778631) (lf 3424597) (lf 10268778631) (lf 10268778631)) (node (lf 131404458746027) (lf 7379481342685233922078) (lf 131404458746027) (lf 131404458746027)) (node (lf 6912811079) (lf 1116998268757835840) (lf 6912811079) (lf 6912811079)) (node (lf 109412288176133265261412394) (lf 8707628904894762926116) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12282175639) (lf 878297595049787416) (lf 12282175639) (lf 12282175639)) (node (lf 93091568007182266614972436) (lf 8264961092519480180776) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131405532717199) (lf 116009483075620) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372063017957968363702) (lf 8781478932684030279718) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15302197413) (lf 107215269232704) (lf 15302197413) (lf 15302197413)) (node (lf 1116998273120780456) (lf 1144027563506122796) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120967257) (lf 1153049062116687976) (lf 8120967257) (lf 8120967257)) (node (lf 9445881521099734106334) (lf 1044931877553012784) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6789194545579406164104) (lf 864774695634239512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691372703) (lf 13422362676) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 7674584203072756809742) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 9445777908613570691140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10671480967) (lf 3408225) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605737) (lf 7084369466302363254814) (lf 35737416605737) (lf 35737416605737)) (node (lf 57729259970569) (lf 9150593976835685220424) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438094895) (lf 7674647265562168016932) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 101715094462601) (lf 878307491057238046) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 123156577386536) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206729) (lf 950357389318963242) (lf 15101206729) (lf 15101206729)) (node (lf 141303956299961) (lf 8560081977201117233194) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 100617059360903) (lf 13826023502) (lf 100617059360903) (lf 100617059360903)) (node (lf 138001528610995) (lf 1116988373152989230) (lf 138001528610995) (lf 138001528610995)) (node (lf 778333) (lf 9445471630853560107016) (lf 778333) (lf 778333)) (node (lf 141304358772929) (lf 882803388063383602) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15704998059) (lf 9150422813661565763608) (lf 15704998059) (lf 15704998059)) (node (lf 9371810785588751548590) (lf 7084387493895012302902) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6778560549) (lf 1152999578522845198) (lf 6778560549) (lf 6778560549)) (lf 3391797)))) (node (node (node (node (lf 2483101701) (lf 3244351) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994319) (lf 136349643374616) (lf 34637904994319) (lf 34637904994319)) (node (lf 8657575985) (lf 7379562422871689527354) (lf 8657575985) (lf 8657575985)) (node (lf 15638257831) (lf 801722101559345172) (lf 15638257831) (lf 15638257831))) (node (node (lf 14027202697) (lf 3211631) (lf 14027202697) (lf 14027202697)) (node (lf 133603213631667) (lf 113260301500446) (lf 133603213631667) (lf 133603213631667)) (node (lf 8560262142083443769480) (lf 136353669906516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577880243) (lf 9445588739837034741796) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563215) (lf 123158389325868) (lf 2080563215) (lf 2080563215)) (node (lf 66524279136309) (lf 837769590141796396) (lf 66524279136309) (lf 66524279136309)) (node (lf 729159) (lf 1044957720908464176) (lf 729159) (lf 729159)) (node (lf 2089211) (lf 1062942977796046890) (lf 2089211) (lf 2089211))) (node (node (lf 57727649128485) (lf 8264852997332330070040) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356244535) (lf 109962840309806) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 828737102253850632) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 936853181466918972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510351) (lf 900806791724892190) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663171) (lf 116560715481146) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 747687702123823140) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182981059645083369476) (lf 3416479) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 6862972514117985091624) (lf 33538930286629) (lf 33538930286629)) (node (lf 61028331806791) (lf 116008006680590) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 6567806593440074252326) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 123158389325876) (lf 319523) (lf 319523)) (node (lf 94300641436780481642561560) (lf 1008916274136809516) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2023647) (lf 127558314950716) (lf 2023647) (lf 2023647)) (node (lf 16779215084) (lf 6789203556619568693296) (lf 16779215084) (lf 16779215084))) (node (node (lf 128105521160359) (lf 927825091356885016) (lf 128105521160359) (lf 128105521160359)) (node (lf 34638307647519) (lf 864791188308672564) (lf 34638307647519) (lf 34638307647519)) (node (lf 1153045214564909264) (lf 8707745983091911983112) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244321) (lf 1071984262045827132) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11342651529) (lf 3359063) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 819741997224329246) (lf 131403384938639) (lf 131403384938639)) (node (lf 15503794375) (lf 9150539929242110165056) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 6789194542823244169252) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 878307490654584856) (lf 12282224791) (lf 12282224791)) (node (lf 31339772796967) (lf 8264979106917989695528) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125297806) (lf 1004417077119418404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926621122665) (lf 936839987327369254) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 1116998273120665752) (lf 1117015860944044076) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8120901657) (lf 7674485120582419595272) (lf 8120901657) (lf 8120901657)) (node (lf 9408965512754617893054) (lf 1153018270220517424) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8560118009301034107016) (lf 1008889885857579032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140200686117023) (lf 139646433067060) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 747675607495917582) (lf 1925315) (lf 1925315)) (node (lf 3260715) (lf 9445795929609149972560) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13892837519) (lf 3162467) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381430828) (lf 9150404802561591132190) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 99135164195684672269221896) (lf 13825065036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773485231) (lf 828752495416639524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 828746454143238280) (lf 13087522846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 819750793317302316) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 122606955495466) (lf 1745107) (lf 1745107)) (node (lf 136905641238713) (lf 9445525692740786323498) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1035923583082487942) (lf 14227767331) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 138001260109995) (lf 7379517380278345973806) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007699) (lf 8560036922513145774088) (lf 1007699) (lf 1007699)) (node (lf 141303956119745) (lf 1071954575231516722) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 59926672416811) (lf 7822320290746845429784) (lf 59926672416811) (lf 59926672416811)) (node (lf 9371806279240076607646) (lf 9371783759039157452854) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15638241445) (lf 6567779561946705330196) (lf 15638241445) (lf 15638241445)) (lf 3359031))))) (node (node (node (node (node (lf 90117) (lf 3211577) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 10201169944) (lf 59926672416805) (lf 59926672416805)) (node (lf 35738356228145) (lf 1008906378532192310) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198828687) (lf 3178857) (lf 113811198828687) (lf 113811198828687)) (node (lf 12953460911) (lf 102265185058846) (lf 12953460911) (lf 12953460911)) (node (lf 128106595147913) (lf 16643981388) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773255855) (lf 9445561718239270469668) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878684850651272) (lf 107213658423336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015642742935) (lf 1144009971319816236) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 1004417077522071594) (lf 64327135043605) (lf 64327135043605)) (node (lf 136904835801273) (lf 828755793951522858) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31338833174565) (lf 15033983072) (lf 31338833174565) (lf 31338833174565)) (node (lf 1126002723126591642) (lf 9371765740242601426990) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056415) (lf 7231889363602151653384) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 9445831941913494585394) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 6862945487022662680606) (lf 61026049810471) (lf 61026049810471)) (node (lf 141300197695665) (lf 9150449853951027707962) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500509225) (lf 828743699323617300) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10134659219) (lf 3309941) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620322962) (lf 123155906297886) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5167996939) (lf 9372063005305799114848) (lf 5167996939) (lf 5167996939)) (node (lf 66528306045013) (lf 8707800041680603316260) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 999903581552459926) (lf 878304193596047406) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 66524279136297) (lf 1144014369366392876) (lf 66524279136297) (lf 66524279136297)) (node (lf 974871) (lf 122607492366386) (lf 974871) (lf 974871)) (node (lf 17114816747) (lf 8781505956480817807402) (lf 17114816747) (lf 17114816747))) (node (node (lf 57728186064937) (lf 756688303771942936) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356211743) (lf 113261375242286) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843423) (lf 855758700152324104) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 936856480001851452) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015240155279) (lf 10603560990) (lf 105015240155279) (lf 105015240155279)) (node (lf 125908377215173) (lf 9371954898024021098554) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150634525732254580904) (lf 6567806592340562624548) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 64325255864341) (lf 900812289283096616) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 1004393987374891044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114800375) (lf 8560081975002093977638) (lf 17114800375) (lf 17114800375))) (node (node (lf 55528894308389) (lf 1008913531129298998) (lf 55528894308389) (lf 55528894308389)) (node (lf 136901614297257) (lf 116553870311468) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798002143725928598) (lf 130856849883196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 115457138711704186634616894) (lf 8560118009296671146032) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168319113) (lf 783709901536215064) (lf 101716168319113) (lf 101716168319113)) (node (lf 96114251527134608856891438) (lf 1008908577555300404) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 942183) (lf 9445669789237164769288) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 1153051255569743932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 927828389891833886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1646665) (lf 139650862661696) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 8560081973902582349860) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677910025) (lf 13087473688) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407855638) (lf 9150449844055423057960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750412365) (lf 1099000915631702052) (lf 53331750412365) (lf 53331750412365)) (node (lf 113643749955258445950943288) (lf 8781505954281794551846) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88859811120682653817520134) (lf 927851487487967304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576115755) (lf 819750793317351470) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 6493992579054663139336) (lf 15101272265) (lf 15101272265)) (node (lf 70926620958785) (lf 8707908134668730171440) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 90068884478223274941366282) (lf 7822239225953552613400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140200551866543) (lf 1144030862041055284) (lf 140200551866543) (lf 140200551866543)) (node (lf 7852597349) (lf 828740400788733966) (lf 7852597349) (lf 7852597349)) (lf 3211569)))) (node (node (node (node (lf 548875) (lf 3440955) (lf 548875) (lf 548875)) (node (lf 26941189349415) (lf 9150512885654113337368) (lf 26941189349415) (lf 26941189349415)) (node (lf 35738222010417) (lf 116560447045686) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 6567806583544469602324) (lf 7449944167) (lf 7449944167))) (node (node (lf 1712271) (lf 3342697) (lf 1712271) (lf 1712271)) (node (lf 32439284441139) (lf 864777994974527518) (lf 32439284441139) (lf 32439284441139)) (node (lf 128106595131529) (lf 123159127523406) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144045712696787118) (lf 1044925280483246116) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1269907) (lf 1144021519011135528) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925142) (lf 109955995041836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974708232082422267924) (lf 1098994318964588586) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9187586568371679461560) (lf 8781478934883053535274) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26940786663433) (lf 17047249022) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738221977645) (lf 8264979110216524578862) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728667) (lf 792708305234821128) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 1062950674377441336) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585063) (lf 92369580261406) (lf 61027123585063) (lf 61027123585063)) (node (lf 140750441922736) (lf 9371846811632964010042) (lf 140750441922736) (lf 140750441922736)) (node (lf 108807751456828358694338600) (lf 936830091722719252) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 139648580960286) (lf 64325255864371) (lf 64325255864371)) (node (lf 100344827939109294114947140) (lf 1004399483054063624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13724904574675183108148) (lf 8781695104366632828964) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 4362330137) (lf 107214597963828) (lf 4362330137) (lf 4362330137)) (node (lf 66524816023605) (lf 1008908577555300396) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777863) (lf 122607895019576) (lf 1777863) (lf 1777863)) (node (lf 17249034485) (lf 8560226092389193351210) (lf 17249034485) (lf 17249034485))) (node (node (lf 101716168335525) (lf 7600815246673852039192) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823350956063) (lf 9371900848231422787630) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1062924286098374664) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1153029265336860732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605869319544422404) (lf 3244369) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 6715398556030482104350) (lf 96218744414351) (lf 96218744414351)) (node (lf 125358554259650) (lf 109964048269376) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449976939) (lf 7231889378995314442276) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893331) (lf 878288798956634136) (lf 10268893331) (lf 10268893331)) (node (lf 64324987297813) (lf 1116985074618105896) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858300615) (lf 1004399484933111844) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880247) (lf 801731997163995174) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414891845003001860) (lf 1008913531397734458) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 136902151184537) (lf 139646433067052) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901717) (lf 1071979319612260414) (lf 8120901717) (lf 8120901717)) (node (lf 141304358985967) (lf 855780690384879664) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128105521225897) (lf 95667712540696) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691405471) (lf 12885426228) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925349) (lf 6272631653468280750094) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 9445777905315035807806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9961593105863866925062) (lf 3539291) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 1116979577059967006) (lf 26941189365801) (lf 26941189365801)) (node (lf 57729259986953) (lf 8265096218100487585864) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906717924) (lf 9445525689442251440164) (lf 15906717924) (lf 15906717924))) (node (node (lf 3825410057) (lf 107212987334686) (lf 3825410057) (lf 3825410057)) (node (lf 101717107957927) (lf 11274911784) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573321) (lf 122606687060006) (lf 123709085573321) (lf 123709085573321)) (node (lf 113643749955257345633878072) (lf 792726996932493354) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 127005338443943) (lf 116561319460940) (lf 127005338443943) (lf 127005338443943)) (node (lf 94905178124558541550600218) (lf 95662612316206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 7674584199774221926408) (lf 14564270233) (lf 14564270233)) (node (lf 17249067201) (lf 7674674294856513683506) (lf 17249067201) (lf 17249067201))) (node (node (lf 12483674283) (lf 7822257240352062128152) (lf 12483674283) (lf 12483674283)) (node (lf 140200551833759) (lf 16643981364) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693605) (lf 1044913185855340558) (lf 7315693605) (lf 7315693605)) (lf 3227955)))) (node (node (node (node (lf 1597575) (lf 3244349) (lf 1597575) (lf 1597575)) (node (lf 34637904994343) (lf 9371900836136794882072) (lf 34637904994343) (lf 34637904994343)) (node (lf 8657575997) (lf 9371954895824997842998) (lf 8657575997) (lf 8657575997)) (node (lf 16040927463) (lf 6567833605142233874452) (lf 16040927463) (lf 16040927463))) (node (node (lf 1450121) (lf 3244397) (lf 1450121) (lf 1450121)) (node (lf 92487031301390908245950482) (lf 9371810767442782191646) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7969930299079227113608) (lf 123159530176596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852679219) (lf 1153011673150750756) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269909) (lf 109964249595948) (lf 1269909) (lf 1269909)) (node (lf 35737953558581) (lf 426028) (lf 35737953558581) (lf 35737953558581)) (node (lf 972894631594852500) (lf 116010288382000) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523833459) (lf 882798990016872490) (lf 8523833459) (lf 8523833459))) (node (node (lf 57727112241161) (lf 7379409281792660979736) (lf 57727112241161) (lf 57727112241161)) (node (lf 1423171021246464044) (lf 105564793733166) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1126021966727823514) (lf 9445525674049088651272) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3211529) (lf 7674728341350577111096) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943849737030778894) (lf 819741997224263710) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 581699) (lf 113262180548666) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 6272640672762163413028) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 864783491727196200) (lf 29140480991253) (lf 29140480991253)) (node (lf 12249124504285601153092) (lf 1044957718224109576) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16712114389) (lf 9445795905419894161444) (lf 16712114389) (lf 16712114389))) (node (node (lf 158333969612824) (lf 13086851124) (lf 158333969612824) (lf 158333969612824)) (node (lf 66524816023593) (lf 12885426220) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023635) (lf 122608297689148) (lf 2023635) (lf 2023635)) (node (lf 140754267570412) (lf 8781713122063677227050) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 97318121824393) (lf 83566373732376) (lf 97318121824393) (lf 97318121824393)) (node (lf 34638576082975) (lf 139649654702126) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709958062288) (lf 9445588724443871952904) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359007) (lf 1098992666072973372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342520455) (lf 3473749) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971407) (lf 8264925058224903012382) (lf 131403384971407) (lf 131403384971407)) (node (lf 4899528711) (lf 113262583201856) (lf 4899528711) (lf 4899528711)) (node (lf 16040960235) (lf 9002776810074652622884) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 107212584681496) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025198314593222676) (lf 100066832859176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131405532684431) (lf 122606552842276) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 9445561719338782097446) (lf 2039929) (lf 2039929))) (node (node (lf 15302197413) (lf 954870336271843392) (lf 15302197413) (lf 15302197413)) (node (lf 1116998273120780440) (lf 1008922871206674476) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510288921) (lf 1153049062921994344) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099733975230) (lf 1062946276330930224) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8560118009301034123428) (lf 900803493190074392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140200686117047) (lf 1117002666804314164) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 8560027918612425900046) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 9003074065242245660740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 11215908654132681343016) (lf 7822239229252087496734) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 57729796874249) (lf 136352864600136) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538450182190) (lf 8707664933691781955620) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 101715094446217) (lf 900827138461597726) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 136350717116456) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159329751240) (lf 950360687853895722) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905775456441) (lf 8707655929791062081578) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005875364007) (lf 1117005965339246627) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911211163) (lf 1144009971319865390) (lf 105015911211163) (lf 105015911211163)) (node (lf 761939) (lf 6494001586253917896712) (lf 761939) (lf 761939)) (node (lf 17249018081) (lf 936846584397135922) (lf 17249018081) (lf 17249018081))) (node (node (lf 128655344124075) (lf 9371783742546483036184) (lf 128655344124075) (lf 128655344124075)) (node (lf 9371810785588751548574) (lf 7822257256844736544822) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15906709733) (lf 8781505941087655018510) (lf 15906709733) (lf 15906709733)) (lf 3424565)))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 61027123601455) (lf 139648178307096) (lf 61027123601455) (lf 61027123601455)) (node (lf 96718788228421268288241712) (lf 864793388137316410) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911015) (lf 7010564470111323176980) (lf 16040911015) (lf 16040911015))) (node (node (lf 114361021612168) (lf 3285391) (lf 114361021612168) (lf 114361021612168)) (node (lf 102266796662930) (lf 9150512888952648220702) (lf 102266796662930) (lf 102266796662930)) (node (lf 8560262142083443753096) (lf 139652204838996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846315699) (lf 7674728330355460833316) (lf 16846315699) (lf 16846315699))) (node (node (lf 4228112399) (lf 1597484) (lf 4228112399) (lf 4228112399)) (node (lf 35737953558569) (lf 100060658843692) (lf 35737953558569) (lf 35737953558569)) (node (lf 974937) (lf 1062965522348212272) (lf 974937) (lf 974937)) (node (lf 2056435) (lf 1071950177185005610) (lf 2056435) (lf 2056435))) (node (node (lf 31338833158153) (lf 86871619387416) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356244527) (lf 9371846805035894243374) (lf 35738356244527) (lf 35738356244527)) (node (lf 794719) (lf 7231952413996934955016) (lf 794719) (lf 794719)) (node (lf 3162383) (lf 1044939574134423612) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221931) (lf 86866519228446) (lf 131403519221931) (lf 131403519221931)) (node (lf 1613893) (lf 9150539925943575281722) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 7674593222366639472676) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268876947) (lf 3359103) (lf 10268876947) (lf 10268876947)) (node (lf 33538930286613) (lf 7084333443002902364200) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523106831) (lf 122605076447246) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523817079) (lf 765703200144965670) (lf 8523817079) (lf 8523817079))) (node (node (lf 352291) (lf 1597492) (lf 352291) (lf 352291)) (node (lf 106115288719529) (lf 13422362668) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826967) (lf 129749620514876) (lf 1826967) (lf 1826967)) (node (lf 17181868268) (lf 801737494722134064) (lf 17181868268) (lf 17181868268))) (node (node (lf 128104447402121) (lf 1008889885857513496) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216672815) (lf 1008906378532012084) (lf 69823216672815) (lf 69823216672815)) (node (lf 843877) (lf 8560226073697495678984) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 1099005860212703292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490135177) (lf 3408215) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 837756396002246686) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512007) (lf 123158187999296) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 792723698397610020) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 900827138058944536) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930791) (lf 102265856147496) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125265038) (lf 1044957720103157796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926621122617) (lf 1044926379994873894) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 30239724216359) (lf 13087801408) (lf 30239724216359) (lf 30239724216359)) (node (lf 1531963) (lf 1144037459110920236) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 6272559592575707807752) (lf 15101272277) (lf 15101272277)) (node (lf 2105473) (lf 8707718983484380266544) (lf 2105473) (lf 2105473))) (node (node (lf 1400875) (lf 10200973336) (lf 1400875) (lf 1400875)) (node (lf 105015911309487) (lf 13825065012) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990851) (lf 765690006005432334) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 9445795942803289505896) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13892968591) (lf 3195235) (lf 13892968591) (lf 13892968591)) (node (lf 1369129474381430824) (lf 9371765731446508404766) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 99135754527527676485877768) (lf 14227767372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131407411798191) (lf 7674674287159932289060) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 972861642219094152) (lf 1116999920575774750) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841255) (lf 837765192095219756) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 950363986388828202) (lf 1728707) (lf 1728707)) (node (lf 136905641107641) (lf 6789203553321033809962) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1035927981128999046) (lf 14227767363) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 855786745484361882) (lf 7600878309163263246382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007691) (lf 9445480638052814864392) (lf 1007691) (lf 1007691)) (node (lf 1157564758855778496) (lf 1098976173398392882) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 33538124898341) (lf 8265042148516679974936) (lf 33538124898341) (lf 33538124898341)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 6789140490831622602772) (lf 16443613413) (lf 16443613413)) (lf 3408183))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 155653) (lf 155653)) (node (lf 59927477755949) (lf 1116976278525280280) (lf 59927477755949) (lf 59927477755949)) (node (lf 4362592313) (lf 12214435894) (lf 4362592313) (lf 4362592313)) (node (lf 15369543845) (lf 9445471637450629873684) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310790) (lf 3211625) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12953460905) (lf 9150422816960100646942) (lf 12953460905) (lf 12953460905)) (node (lf 128107132035269) (lf 17046683724) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696983758) (lf 855774093315112996) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1269787) (lf 878301994170105896) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 100059182432300) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 1044951123436044330) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445854497302812360920) (lf 7231952432688632627242) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 22542605918217) (lf 1117015865977405536) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738222026805) (lf 7084387489496965791790) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826971) (lf 7674611221371986198536) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 855785088431390776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743823) (lf 7084306415907579953182) (lf 34637770743823) (lf 34637770743823)) (node (lf 106115624272048) (lf 9371810782835944980538) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282196222757368004680) (lf 7674674278363839266836) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 9150593953745941037086) (lf 33538930286643) (lf 33538930286643)) (node (lf 15772278987) (lf 139654620758136) (lf 15772278987) (lf 15772278987)) (node (lf 66528305913909) (lf 9002947946860493013028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 999903581552459918) (lf 1008913530592428078) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 66524279136281) (lf 864793387331960876) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038938879508502) (lf 1004407182454145074) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816699) (lf 7674728333653995716650) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727649128457) (lf 6715371531134182948888) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823350956087) (lf 9371873826633658515502) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827023) (lf 882780298319200264) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 1044942872669356092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061028098481635332) (lf 3408207) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458762415) (lf 1116979577059901470) (lf 131404458762415) (lf 131404458762415)) (node (lf 116561655931074) (lf 136351925076026) (lf 116561655931074) (lf 116561655931074)) (node (lf 1117020816129196200) (lf 6789167521225479897124) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (node (lf 33538661720085) (lf 927833887449972776) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465358) (lf 950352990869733412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130791) (lf 9002803832771928522790) (lf 16712130791) (lf 16712130791))) (node (node (lf 88253503491431971867082756) (lf 13087719478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 136901614297241) (lf 123151745384492) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 134155384815676) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186097745982) (lf 8707691961886615994416) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128105521160357) (lf 6862972505321892069400) (lf 128105521160357) (lf 128105521160357)) (node (lf 96114251527134608856825886) (lf 12482723892) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 942187) (lf 8707908112678497615880) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 1153052355081388092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 954849988058710046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535120453701) (lf 1008916274136842312) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 8707655926492527198244) (lf 1941613) (lf 1941613))) (node (node (lf 1677893641) (lf 1116999920173121560) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407757334) (lf 8265042157312772997160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750412361) (lf 950352991003951142) (lf 53331750412361) (lf 53331750412361)) (node (lf 113643749955258445950812216) (lf 8560226090190170095654) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88859811120685952352403462) (lf 1008916280780783688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 94902964506261946789871642) (lf 837765192095268910) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711950553) (lf 6789140484234552836104) (lf 16711950553) (lf 16711950553)) (node (lf 1729453183866962016) (lf 9003074054247129382960) (lf 1729453183866962016) (lf 1729453183866962016))) (node (node (lf 90068884532266470469812234) (lf 100065759117336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200551866527) (lf 15033172020) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258181) (lf 8781478919489890746382) (lf 7047258181) (lf 7047258181)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3473723) (lf 548883) (lf 548883)) (node (lf 34637904994347) (lf 8265096191712208519192) (lf 34637904994347) (lf 34637904994347)) (node (lf 4362575929) (lf 9371900852629469298742) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 6789167512429386874900) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879440521) (lf 3539307) (lf 11879440521) (lf 11879440521)) (node (lf 63225878454323) (lf 7822284265248361283614) (lf 63225878454323) (lf 63225878454323)) (node (lf 128107668971721) (lf 136353267253326) (lf 128107668971721) (lf 128107668971721)) (node (lf 1144045712428351662) (lf 1062939679261163556) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1532059) (lf 13086654508) (lf 1532059) (lf 1532059)) (node (lf 9076626847213796245654) (lf 5100699692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 1153037514493132842) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445854497302006923448) (lf 9002839863767970807850) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727649128487) (lf 711652306961285144) (lf 57727649128487) (lf 57727649128487)) (node (lf 11658630518499585720364) (lf 102266258800686) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2056395) (lf 7674638242969750470664) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1071957873766400056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 9371702681051725103134) (lf 61026049777679) (lf 61026049777679)) (node (lf 1153027620231119024) (lf 1008908577555447866) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13282196222757367775272) (lf 1062930883168141332) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 9372062969021915398174) (lf 33538661834789) (lf 33538661834789)) (node (lf 12249052440094493458500) (lf 1004403881100640264) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16712114419) (lf 9445777891021384646692) (lf 16712114419) (lf 16712114419))) (node (node (lf 6509813785) (lf 107214866432052) (lf 6509813785) (lf 6509813785)) (node (lf 66524279119913) (lf 12482723884) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023641) (lf 1004407182856798264) (lf 2023641) (lf 2023641)) (node (lf 17249034477) (lf 8707800044979138199594) (lf 17249034477) (lf 17249034477))) (node (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (node (lf 34638576148527) (lf 123156980039726) (lf 34638576148527) (lf 34638576148527)) (node (lf 8657838161) (lf 1071931485487333384) (lf 8657838161) (lf 8657838161)) (node (lf 3424537) (lf 1044949469739221052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205152083657170950) (lf 3375445) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384971431) (lf 6862972508620426952734) (lf 131403384971431) (lf 131403384971431)) (node (lf 1630279) (lf 9150485886046581620800) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 7674611236765148987428) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671562903) (lf 878294296514854936) (lf 10671562903) (lf 10671562903)) (node (lf 93089501971846011145191444) (lf 1144006672784982056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131405666967755) (lf 1004400584444756004) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114783975) (lf 828753594928267302) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274414894044026257412) (lf 13087752250) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 136901614182553) (lf 1008919572671741996) (lf 136901614182553) (lf 136901614182553)) (node (lf 5973385241) (lf 1071979320820219984) (lf 5973385241) (lf 5973385241)) (node (lf 141304358953151) (lf 882802288551755824) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 128104984289417) (lf 819738698689445912) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200686117051) (lf 1116998268757737524) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990885) (lf 6493992582353198022670) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 8707800059272789360708) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9961593105864873598986) (lf 3318163) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622125) (lf 1144001175226843166) (lf 35737416622125) (lf 35737416622125)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 6789203550022498926628) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252196339615170568) (lf 878301993499017246) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957911) (lf 113260972589096) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448521) (lf 950356289807319082) (lf 14027448521) (lf 14027448521)) (node (lf 136905775554793) (lf 7010555475006696325162) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100616656707719) (lf 123158389325900) (lf 100616656707719) (lf 100616656707719)) (node (lf 94905178124557991190806554) (lf 954858784151732270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711884953) (lf 8560027915313891016712) (lf 16711884953) (lf 16711884953)) (node (lf 141304358969569) (lf 9002839868166017318962) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 128655344124075) (lf 8264979098121896673304) (lf 128655344124075) (lf 128655344124075)) (node (lf 140200551768223) (lf 17046683700) (lf 140200551768223) (lf 140200551768223)) (node (lf 7852564549) (lf 1062927584633257998) (lf 7852564549) (lf 7852564549)) (lf 3277107)))) (node (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 123155503644696) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362543153) (lf 136351656640566) (lf 4362543153) (lf 4362543153)) (node (lf 16577798375) (lf 792714902304587796) (lf 16577798375) (lf 16577798375))) (node (node (lf 1712265) (lf 3309933) (lf 1712265) (lf 1712265)) (node (lf 92487031319405306755432466) (lf 109961766567966) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8560226109437932765320) (lf 9150593983432754987092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577896691) (lf 8560145024297365651492) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261716) (lf 13086851116) (lf 1261716) (lf 1261716)) (node (lf 31339772813353) (lf 136347495333932) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098997070630109332) (lf 122607358148656) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523833403) (lf 936842186350624810) (lf 8523833403) (lf 8523833403))) (node (node (lf 31339370061861) (lf 711652309108768792) (lf 31339370061861) (lf 31339370061861)) (node (lf 1423172670715232300) (lf 9150449847353957941294) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 6510321749) (lf 801715504489578504) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 8707908139066776682552) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510375) (lf 837756396002181150) (lf 97318524510375) (lf 97318524510375)) (node (lf 1614019) (lf 9150512904345811009594) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 6494001601647080685604) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987412517) (lf 11274649640) (lf 64324987412517) (lf 64324987412517)) (node (lf 12249124504285802504260) (lf 950352989393338382) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16443547861) (lf 9445831934216913190948) (lf 16443547861) (lf 16443547861))) (node (node (lf 158336117096472) (lf 113262784528436) (lf 158336117096472) (lf 158336117096472)) (node (lf 66524816023577) (lf 109956263641132) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728663) (lf 116012436029500) (lf 1728663) (lf 1728663)) (node (lf 17181917428) (lf 9003074050948594499626) (lf 17181917428) (lf 17181917428))) (node (node (lf 128104984289447) (lf 837753097467297816) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216705583) (lf 9372062977818008420398) (lf 69823216705583) (lf 69823216705583)) (node (lf 140752589668568) (lf 7674728314962298044424) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490079) (lf 1153035862406725692) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490004103) (lf 3490133) (lf 13490004103) (lf 13490004103)) (node (lf 105015105872015) (lf 95668115193886) (lf 105015105872015) (lf 105015105872015)) (node (lf 98531217785703672605851654) (lf 9150512907644345892928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 9445498667844487168036) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 9150404808059149271080) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297862) (lf 1004407181514620964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926621139061) (lf 855775192826740774) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 15302197413) (lf 1008913531800387648) (lf 15302197413) (lf 15302197413)) (node (lf 1116994424628641944) (lf 14227767340) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8120901705) (lf 6051171642093026263048) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099197104318) (lf 1071953475719888944) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8560081976655523119240) (lf 83567984410648) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691307167) (lf 1144024264971190324) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892547) (lf 8707601871202370748430) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 8707908152260916215888) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13892706439) (lf 3490145) (lf 13892706439) (lf 13892706439)) (node (lf 11215908654132681343016) (lf 8264961087021922041886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 57730333745161) (lf 139651399532616) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503516619794991923246) (lf 9002812838871671652388) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 119309428007061) (lf 107212987531294) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505339063) (lf 139649252048936) (lf 135802505339063) (lf 135802505339063)) (node (lf 696403) (lf 1004403883382341674) (lf 696403) (lf 696403)) (node (lf 141303956283625) (lf 8781442906086034505770) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 819750800968704134) (lf 1117005965339246659) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 138001528610987) (lf 6863008546213539004462) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 747672308961034248) (lf 761931) (lf 761931)) (node (lf 17249018049) (lf 1044932977064640562) (lf 17249018049) (lf 17249018049))) (node (node (lf 26941055131685) (lf 105563317338136) (lf 26941055131685) (lf 26941055131685)) (node (lf 9371810785588751483038) (lf 8264979114614571089974) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443580645) (lf 6272631656766815633428) (lf 16443580645) (lf 16443580645)) (lf 3506485)))) (node (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 9372062965723380514840) (lf 61026184060943) (lf 61026184060943)) (node (lf 106115691389105) (lf 7822284280641524072506) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781927) (lf 7674647256766074994708) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (node (lf 133053390700723) (lf 116558836432926) (lf 133053390700723) (lf 133053390700723)) (node (lf 1663051) (lf 9372062998708729348180) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 8560172045895129923620) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 139651063988268) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953558553) (lf 927841584031383596) (lf 35737953558553) (lf 35737953558553)) (node (lf 729111) (lf 1062972119417978928) (lf 729111) (lf 729111)) (node (lf 2056427) (lf 1098971775351881770) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999397) (lf 9150296712871999160344) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356244511) (lf 1008901980485681198) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 7674674271766769500168) (lf 778319) (lf 778319)) (node (lf 3244303) (lf 1062953972912341052) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 105015240155303) (lf 927828389891768350) (lf 105015240155303) (lf 105015240155303)) (node (lf 46734412161093) (lf 9371900854828492554298) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117020816129425608) (lf 8560036937906308562980) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14295408787) (lf 3383707) (lf 14295408787) (lf 14295408787)) (node (lf 64325524332597) (lf 95668786282536) (lf 64325524332597) (lf 64325524332597)) (node (lf 61028331806735) (lf 1071979316391034894) (lf 61028331806735) (lf 61028331806735)) (node (lf 8121147447) (lf 6567833615037838524454) (lf 8121147447) (lf 8121147447))) (node (node (lf 417827) (lf 139651063988276) (lf 417827) (lf 417827)) (node (lf 106115288719513) (lf 1117002666804314156) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 129756532932668) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 8707664940288851722288) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222821) (lf 10200907800) (lf 101716705222821) (lf 101716705222821)) (node (lf 69823216672799) (lf 12214255668) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 8707800026287440527368) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 1153049056546455612) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490266249) (lf 3424599) (lf 13490266249) (lf 13490266249)) (node (lf 7010555477762724118670) (lf 864777994169122846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15503843527) (lf 9150593972437638709312) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 7010555471708161441828) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 107212584878104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 9371783751342576058408) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092016033906830) (lf 1062965521542905892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077753) (lf 1062940778772791334) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88858040197222780681601030) (lf 1116999922857476160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638710399027) (lf 16643981356) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 7674512142180183867400) (lf 14564368585) (lf 14564368585)) (node (lf 70927023808609) (lf 7674728336952530599984) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 32438747504683) (lf 1116976278525083672) (lf 32438747504683) (lf 32438747504683)) (node (lf 105015911309471) (lf 1008922871206674484) (lf 105015911309471) (lf 105015911309471)) (node (lf 1089999768121016514) (lf 8707628892800135020558) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3326251))) (node (node (node (lf 96217938911367) (lf 3228003) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381414440) (lf 7084387480700872769566) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 99135754527527676485861384) (lf 15033172044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773452495) (lf 8560118002699601379364) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972878684850667668) (lf 1144021518340046878) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642841239) (lf 95662612267052) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990867) (lf 1004407181917274154) (lf 1990867) (lf 1990867)) (node (lf 141303956185305) (lf 801734196187250730) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1035927981531652230) (lf 14228676692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1126004372998078634) (lf 8264961095818015064110) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 614427) (lf 6494019600652427411464) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 1153019369732145202) (lf 3162371) (lf 3162371))) (node (node (lf 59926403964965) (lf 109961363914776) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738356260921) (lf 9150449851752004452406) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906676933) (lf 738671706776043540) (lf 15906676933) (lf 15906676933)) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 59927477723173) (lf 8265069170114444247064) (lf 59927477723173) (lf 59927477723173)) (node (lf 70922862583865) (lf 113261912113206) (lf 70922862583865) (lf 70922862583865)) (node (lf 9003074085041038983332) (lf 6494001592850987663380) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171593) (lf 3228009) (lf 1171593) (lf 1171593)) (node (lf 105564995961000) (lf 9371783745845017919518) (lf 105564995961000) (lf 105564995961000)) (node (lf 114912455598217) (lf 8265096221399022469198) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712696983726) (lf 882795691481989156) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3959676955) (lf 878304193193394216) (lf 3959676955) (lf 3959676955)) (node (lf 7010591510958326464662) (lf 102258474123308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 1062965521945559082) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445854497302812360888) (lf 8560118005998136262698) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738222026797) (lf 837765193303277614) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728715) (lf 8560054936911655288840) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 936849882932019256) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585067) (lf 7600815249972386922526) (lf 61027123585067) (lf 61027123585067)) (node (lf 1153027620231119024) (lf 8265042167208377647162) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13282196222757368004648) (lf 9002839851673342902292) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 9371954882630858309662) (lf 31339638579237) (lf 31339638579237)) (node (lf 128656686538946) (lf 1004392885984198664) (lf 128656686538946) (lf 128656686538946)) (node (lf 64328208916533) (lf 9445669804630327558180) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 999903581552427150) (lf 13087653934) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35737953542185) (lf 102259682132012) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777875) (lf 1099000916571226162) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 8560172049193664806954) (lf 16846315707) (lf 16846315707))) (node (node (lf 57728185999369) (lf 7084306412609045069848) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356146207) (lf 8265096203806836424750) (lf 35738356146207) (lf 35738356146207)) (node (lf 2089183) (lf 936823494652952584) (lf 2089183) (lf 2089183)) (node (lf 3293461) (lf 1062957271447273532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205143286557491204) (lf 3440975) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221903) (lf 1144001175226777630) (lf 131403519221903) (lf 131403519221903)) (node (lf 125357748953282) (lf 139650460008506) (lf 125357748953282) (lf 125357748953282)) (node (lf 1117020815994978472) (lf 765702100633337892) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3691192343) (lf 3539327) (lf 3691192343) (lf 3691192343)) (node (lf 64325524299813) (lf 1008898681950601256) (lf 64325524299813) (lf 64325524299813)) (node (lf 100949364644900102929432590) (lf 1004396186398179364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130743) (lf 9445525690541763067942) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274414894044227608610) (lf 1144021519950659638) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288604825) (lf 622636) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288981) (lf 140751649374268) (lf 6510288981) (lf 6510288981)) (node (lf 115457138711701987074490430) (lf 8781478938181588418608) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447385737) (lf 783709903146827800) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691405495) (lf 954868679756480564) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 9445777875628221857800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 1153055653616320572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 43433863667727) (lf 3440987) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 1008893184392462366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259987013) (lf 13422395464) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639370194860933164) (lf 8781442902787499622436) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 3825410069) (lf 1144021517937393688) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 109962437656616) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750395977) (lf 1004399485067329574) (lf 53331750395977) (lf 53331750395977)) (node (lf 113643491687329514818043960) (lf 6567833617236861780010) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 100617059377319) (lf 13423370312) (lf 100617059377319) (lf 100617059377319)) (node (lf 94905178124558541550665770) (lf 864786790262145070) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272217) (lf 738665109706276872) (lf 15101272217) (lf 15101272217)) (node (lf 17249067257) (lf 9445795912016963928112) (lf 17249067257) (lf 17249067257))) (node (node (lf 90068884532267569981440010) (lf 9150404799263056248856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 105015642808479) (lf 1117015860944044084) (lf 105015642808479) (lf 105015642808479)) (node (lf 7047258149) (lf 882783596854083598) (lf 7047258149) (lf 7047258149)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 116558433779736) (lf 26941189349391) (lf 26941189349391)) (node (lf 70922862567481) (lf 123157516910646) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449927719) (lf 765693304540315668) (lf 7449927719) (lf 7449927719))) (node (node (lf 14026924169) (lf 3178861) (lf 14026924169) (lf 14026924169)) (node (lf 92484965266054652776169490) (lf 105563719991326) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 128107668906121) (lf 139651802185806) (lf 128107668906121) (lf 128107668906121)) (node (lf 9372022478413690945710) (lf 1071946878650122276) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671579283) (lf 107214597963820) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651826838) (lf 113254932578348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 801737496265637936) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854496202495295672) (lf 9445561721537805353002) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31338833174537) (lf 6715326495137909162008) (lf 31338833174537) (lf 31338833174537)) (node (lf 11658630518499585720364) (lf 9150422825756193669166) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1663131) (lf 8560081958509419560968) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1098979471933276216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585039) (lf 783713199668428830) (lf 61027123585039) (lf 61027123585039)) (node (lf 140750441873584) (lf 12482871354) (lf 140750441873584) (lf 140750441873584)) (node (lf 13282196222757233557544) (lf 1098959680723976212) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 46730922074131) (lf 3473785) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538661834773) (lf 92362466754600) (lf 33538661834773) (lf 33538661834773)) (node (lf 12249124497688531386436) (lf 950373879711924232) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16443662549) (lf 8781713118765142343716) (lf 16443662549) (lf 16443662549))) (node (node (lf 6510092319) (lf 107215269134388) (lf 6510092319) (lf 6510092319)) (node (lf 66524279119897) (lf 1116994970222805036) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777815) (lf 1044957721445335096) (lf 1777815) (lf 1777815)) (node (lf 16846332141) (lf 8707908131370195288106) (lf 16846332141) (lf 16846332141))) (node (node (lf 128104447402149) (lf 9150341748868272947224) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638576148511) (lf 9371954891426951331886) (lf 34638576148511) (lf 34638576148511)) (node (lf 106390194929471084095537232) (lf 1152996279987961864) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490073) (lf 1062963868517138492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152083657170948) (lf 3391829) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015105904783) (lf 7084333437505344225310) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302198343) (lf 12885524544) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 8560054952304818077732) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893319) (lf 107212584615960) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337364) (lf 7084369471799921393704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858300559) (lf 1004403882979688484) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783927) (lf 8560118003799113007142) (lf 17114783927) (lf 17114783927))) (node (node (lf 1376421) (lf 900827140743299136) (lf 1376421) (lf 1376421)) (node (lf 864792845495894168) (lf 13825065004) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288969) (lf 1153044114113036368) (lf 6510288969) (lf 6510288969)) (node (lf 141304358887615) (lf 936845484885508144) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128105521160329) (lf 837753097467363352) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115691372719) (lf 109956263641140) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876163) (lf 738668408241160206) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 8707908145663846449220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9961593105864873598982) (lf 3375457) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35737416622121) (lf 6863008537417445982238) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324303) (lf 801730897652367396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101715094462613) (lf 878304192522305566) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669491) (lf 116559507521576) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206735) (lf 1004399485335765034) (lf 15101206735) (lf 15101206735)) (node (lf 136905775554745) (lf 7674638261661448142890) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 127004935774343) (lf 1597516) (lf 127004935774343) (lf 127004935774343)) (node (lf 105015911276715) (lf 11677368366) (lf 105015911276715) (lf 105015911276715)) (node (lf 9150593986187708924056) (lf 8707601867903835865096) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141304358969537) (lf 855781789896507442) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15704899755) (lf 102264782405656) (lf 15704899755) (lf 15704899755)) (node (lf 7084410014100092207262) (lf 1144050653250650164) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7852564517) (lf 1071934784022216718) (lf 7852564517) (lf 7852564517)) (lf 3375413)))) (node (node (node (node (lf 13020315782) (lf 3211583) (lf 13020315782) (lf 13020315782)) (node (lf 61026184060967) (lf 9150593950447406153752) (lf 61026184060967) (lf 61026184060967)) (node (lf 8657575993) (lf 139650191573046) (lf 8657575993) (lf 8657575993)) (node (lf 15638257863) (lf 6789203541226405904404) (lf 15638257863) (lf 15638257863))) (node (node (lf 1712305) (lf 3342701) (lf 1712305) (lf 1712305)) (node (lf 102816619585683) (lf 10603823134) (lf 102816619585683) (lf 102816619585683)) (node (lf 8560262138234951729288) (lf 9371954912317672259668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443662515) (lf 8707718976887310499876) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 113262784528428) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 139646432870444) (lf 31339772813337) (lf 31339772813337)) (node (lf 778329) (lf 1044951123838697520) (lf 778329) (lf 778329)) (node (lf 8255266875) (lf 1044928579018129450) (lf 8255266875) (lf 8255266875))) (node (node (lf 26940786647049) (lf 7822131139562495524888) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564735) (lf 9371810776238875213870) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 7674647250169005228040) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 9445777902016500924472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 11208417415) (lf 11208417415)) (node (lf 105015240155307) (lf 864777994169057310) (lf 105015240155307) (lf 105015240155307)) (node (lf 1630403) (lf 8265096210403906191418) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 6789149506826970382372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182981044251920580612) (lf 3219847) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 64324987412501) (lf 783718697629237288) (lf 64324987412501) (lf 64324987412501)) (node (lf 1695823) (lf 1004403881503293454) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498644) (lf 6494019617145101828134) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 303139) (lf 116561319460916) (lf 303139) (lf 303139)) (node (lf 94298575369917379513745432) (lf 927851479636181036) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827015) (lf 122609505796156) (lf 1827015) (lf 1827015)) (node (lf 17181917420) (lf 9445795908718429044778) (lf 17181917420) (lf 17181917420))) (node (node (lf 101716168335497) (lf 83567984345112) (lf 101716168335497) (lf 101716168335497)) (node (lf 69823216705567) (lf 837769590141796404) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589668560) (lf 8560172030501967134728) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522847) (lf 1062977062656868412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187370119) (lf 3539285) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458746023) (lf 9371729702649489375262) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893181639) (lf 116561118134336) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 6567833613938326896676) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546503) (lf 878304192119652376) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930803) (lf 7379535391378320605224) (lf 34638441930803) (lf 34638441930803)) (node (lf 8191291231262545068174) (lf 950373881590972452) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440393833) (lf 882796790993616934) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1867941) (lf 12885426211) (lf 1867941) (lf 1867941)) (node (lf 9150449853405433495704) (lf 15033172012) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973286937) (lf 639585917903945736) (lf 5973286937) (lf 5973286937)) (node (lf 9445881518900173848766) (lf 1098975073886765104) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8560118009301034123400) (lf 954846689523826712) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117039) (lf 622644) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990891) (lf 9445471634152094990350) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 9445777915210640457808) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11745353871) (lf 3514795) (lf 11745353871) (lf 11745353871)) (node (lf 1369121227842879528) (lf 100066161770526) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 99135754527527676485877828) (lf 9372062992111659581512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773485263) (lf 9445534696641506197540) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119309428007049) (lf 1008913529518686238) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107859607) (lf 9372062974519473537064) (lf 101717107859607) (lf 101717107859607)) (node (lf 679955) (lf 116009885728810) (lf 679955) (lf 679955)) (node (lf 141303956283577) (lf 9002803834970951778346) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1035927981531660455) (lf 1008922877850550356) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102816351084699) (lf 7084369475098456277038) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 7674593206973476683784) (lf 1007709) (lf 1007709)) (node (lf 17248821441) (lf 1062947375842558002) (lf 17248821441) (lf 17248821441))) (node (node (lf 33538393350187) (lf 9150449835259330035736) (lf 33538393350187) (lf 33538393350187)) (node (lf 9371810785588483047582) (lf 102266795671606) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241477) (lf 6493992585651732906004) (lf 15638241477) (lf 15638241477)) (lf 3522869)))) (node (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 34637770743847) (lf 6420223629252828135454) (lf 34637770743847) (lf 34637770743847)) (node (lf 141300197744825) (lf 8265006138411358617658) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 9002812830075578630164) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 133053122240658) (lf 9150539910550412492830) (lf 133053122240658) (lf 133053122240658)) (node (lf 5302231115) (lf 136354475212896) (lf 5302231115) (lf 5302231115)) (node (lf 66528306159701) (lf 8707745998485074772004) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 105014032031887) (lf 107214061076526) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524816023607) (lf 1008906378532012076) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 1153044111965552688) (lf 974919) (lf 974919)) (node (lf 2056379) (lf 1153014971685634090) (lf 2056379) (lf 2056379))) (node (node (lf 57727112224777) (lf 9371657641756916432920) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823350956091) (lf 11677564974) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 8707691939896383438856) (lf 1040479) (lf 1040479)) (node (lf 3293455) (lf 1071961172301299772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852209159) (lf 3440973) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318524477583) (lf 954849988058644510) (lf 97318524477583) (lf 97318524477583)) (node (lf 97926681079912863791333380) (lf 123157785346106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425576) (lf 9445480653445977653284) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14295441557) (lf 3408255) (lf 14295441557) (lf 14295441557)) (node (lf 31339638464533) (lf 9371729708147047514152) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 950352989795991572) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523800631) (lf 6789194543922755797030) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 136902151184567) (lf 1144024264971190316) (lf 136902151184567) (lf 136902151184567)) (node (lf 1630359) (lf 129749620613180) (lf 1630359) (lf 1630359)) (node (lf 70927023726655) (lf 828759092486406192) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 97318121808009) (lf 1116976278525018136) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823216607263) (lf 1116992771199516724) (lf 69823216607263) (lf 69823216607263)) (node (lf 942181) (lf 8781587002582412951560) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 1071986461069115452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261243017) (lf 3490135) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715651750) (lf 900806791724957726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893165191) (lf 9371954901322555981888) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 7231916400593078714404) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 954870333587488792) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 7600923341861002149928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1712209) (lf 1062972118612672548) (lf 1712209) (lf 1712209)) (node (lf 70926621024313) (lf 1071947978161750054) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 88859811120685952419553314) (lf 1144021520621748288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638710399019) (lf 17046683692) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885013) (lf 6125057697579801018376) (lf 16711885013) (lf 16711885013)) (node (lf 70927023808577) (lf 8707746005082144538672) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 90067113590792198824411146) (lf 1143997876691959832) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200551866551) (lf 14227767348) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 8781415869095107444750) (lf 1876069) (lf 1876069)) (lf 3457327))) (node (node (node (lf 113810124955783) (lf 3309923) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751783081) (lf 7822257243650597011486) (lf 106114751783081) (lf 106114751783081)) (node (lf 128106595147973) (lf 1117015860944044108) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452463) (lf 8707691955289546227748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7969822186296669536392) (lf 878297596123529256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 100617327796375) (lf 1008901980485435436) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 950367284923760682) (lf 1728659) (lf 1728659)) (node (lf 141303956185273) (lf 8707664936990316838954) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1384489) (lf 15033172003) (lf 1384489) (lf 1384489)) (node (lf 1126004372998078618) (lf 100067235512366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007643) (lf 6789167505832317108232) (lf 1007643) (lf 1007643)) (node (lf 3187075) (lf 8707718984583891894322) (lf 3187075) (lf 3187075))) (node (node (lf 59927477723179) (lf 9150485864056349065240) (lf 59927477723179) (lf 59927477723179)) (node (lf 35738356260913) (lf 9371810780636921724982) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906676901) (lf 7010501419716539875348) (lf 15906676901) (lf 15906676901)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p31288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35dc6c6828d1ad6134c14d829f0d2e3704856828d1ad617bc1ad813720e636141b78db11b4e0ffc16390a9028d41ce3e987c703c2077c2e0800902c1134e3e98d8d051a35ac09b8015014a357400e84d321560a742e686910d2e37042f782cb02961f0444d88a1051a35ac16585ef20e542ae1468d6b215642b61008da6a1570d6c1468d6b1aba007409b81e11b0a0dbc6d88da7203e0ffc854814489a70a346b580a51aba00743e987c71aee363409b85bd0b82057c0b0800900523564269835b144236141b78db11b4e407c10083ff029642a63df88a51583204c1c64a21826e07d40ef44d38c920a346b580a51aba029c0548d8d19620a742e685d30d321a5c6e082cb09a6075455b8ac103e236143278dbf04b636c41d781231441423e0f98d8489a70a346b582cb0c9232bc658908f03e636143278dbf0d12134c2a187030c7a403c2ae8db50a062db2847c28d1ad604dc32481f11b0a193c0fa8dbf03be096c8478db0a14f0a346b5813705aa0bac6bb818102bd4296008829aa1470bb4053829ea14317dc1a8835905da0bbc07a909fa01e150c30b8642a13b15742a1509b8bea190284cc03902f5425e30f8542a12b0a346b58da7203e0ab41638d971b820bac849c6971fbd1c3e34b829c8e0f1c1c296870e8017078c00585c6910f1f944528886a123186c01a8ff2a11f0d7c6d3508d82761f1c3e981610012078a845c5d70539422683d81d6a10f36fc12d8d58a10b22f445350838e3e0e0a840c64f1b7d41fe1e98686a0fb175c343477d8efa003a83dc5f902ad40d63099034a0ef082445180291b6241dc0b047818d2e3702146c781051a2c4a83cc1390412057c0b082dd005236c41278d58a0ef183c1288dbe9147082409c82db02be057430780291b7e094c6ac47b18cc2164a3c7d05f04f51e263c787b08d571aac05c8789114541ce83986aaa0eb095c6d850738a02140c2258db4a0e310d4225503b8072150a81ac74f0d0d224633382751022224258ac03502f1204645b87e287231a346df428d829e0e441ad828d1b3a20446cb90391b820b0c838428da0723704146903b1b2d0a360e28dbb0bc606ac6bb860d02fe40d41c88b15051a0a2c0ab85ff0c0a36f46da843120e6361480d864d02be171c3e488b710f541ce7f1839106b607c281dc39106b640ec838cd5d014a055c2e682a0a0df35746e0906d814a4112835c3611b4d419e45a87c6a06b04e46bb814f035636740ab86032069418e2ff815087230e440a750538c0605521c8c3911b2e055c3018dc10562369a3c1c7830f951e0658a8d8d02ae17fc3c08dbc90230aac8294391962a363481d8d5d1fc6055c2e685ff1fbe36f48338781072208240f790628f0308146d3439182fe09d43f1878110220e446d350698c9a0782833d03b1aba055c2e68fdf0c06370458a8d8d1b4e0af41ff8d9d05d236c2832c6550cae164a831cd851b1a406c10682fb1b61418634d8738a0bf1f1c45a87e0a0bb10e42c9503ba076055a3bfc7d30efe1f8413b505b8f92416645b87d4a0af17440f7502d843e40b46c247858f0a1fb282ac10d06fd40b6104822b2059414e81c8dc0a0a30704825504f886a1814223504d8e9e1dea3d3c65903e11e263c487a6a09717e40a85043916a1f4a58acb151b7a40de2ff8156a0671f2445b87e8962b410c6ce81570bf2180c6dd8dc1206e36148198dc10dba19948258da703fe2c543ba873aa097369c20681ff161140de7f1814f2086367481b81ef046e09fc6d8840517954126008845b018215ac24c50478aba1452415c8a51055411634b82a0a08706f40a750418c0a054a1b9c3730b2540fe45287bea07b198c0f8503b8c0637041648da6a073180c0ab5037829e055c0de86031b3a40d66e09033857a369a818c0a5054140be3c1887d0b8d40b66df902b8cbe07ba814c29d0b9a055a813c55b0b65409609d8029044205823d9c8bd0f65408e2fb863ca0430ba41a9501f9ad6369c1628d5c934b0ccc18f8335134922be085810d054120e6013860d02c11e3632c81f28f1722ac45688208c8f191c54a447b915e22c43c5878d10721ebc23d852101d94076457889f1071406e6bb8d8d0416361280cc5a30ac613c42d9501780e2404a323ca2b0c462aa2322c6470b92191280ac18d030235b2809c10902413ff62d28ffca02304e409b813b1c65403e244847f0a851ca633081ee8e4f0e0c39487270bb9126e3068162892b126c2958494a01b10d428786010895402e3028156a0131d343bd50078cba196c2c940ff8ad603fa802c10b002d400e2b58100a00321c4317c8b9109d18b631785bb0c593ffe24f84ac9ffb115c26d4ffb8e4a1d527fcc71f0e711a3632f81f28d171a342e8868a9fef0d142b6810086fb1ed443b88c4820707ac0f7810d0cc2198c2c940f9820614bc07c437b86fa16441bd4ff58c9a199a7f9c25902f93fc62fa863c9fdf17442e4866a9fdb04440914feb86260e647f3c28b05c5317602f8496954b0a2c1c282ce9523156419286e493ef03ec07e805906a115c62b88a9118ba04b44fb45719fce2a940958a168a2f13d428b85710a113fa6084812297fb3fac7f48bfd062e2f327f5c9f713ce0c4c4ee4fe986520c745df4fe7826204bc4ce4fe59aba039c6ce4fe38b96055a7f0c13b044e0d7c0f04fdf814a0a7a7eec1370291) (ReplayFast.packedGroup 6 0xb1c0bf8dbb1b821be42f990cea1a70a346b581fb026e3f840ef8dbf00c6091c6ac50b3871e0bac6bb82e91b6240b451b8da701520b541ad800b051a35ac09b86590f4a07bc40c8089047622946ac8dbf0f9642ca51bca371b7943462e08164a19f1adc31f86450a1a185c2494a37871e02a417482ed001628dc6d350cd821a1c7c1c04a37851a35ac1038db1196202247f68d590802046c51b47a581123564200839382360f0205ac5f501690e3e1468d6b072636f41c78781840e369a1c7c3930f4a43241468d6b071e00746ae90611fbd0e3e3d2838f0f02369a1c7c28d1ad61e948648dc10bde02a41ad8137029a1efc4528813219a36141b78da71b6210041c750cd8f7622d43e983931b7a0a346b580a906b6002c09b81e58c9a0794865c06301123562863d0430f750e4e05490c7021a0e4a864c697053d431e3d290c58d360a7a416c86d1059430e11c81ee8f030a346b582c70f020a7a860d0670f75427e2eb829ea11f10740d8823d050d403e2e6844b8bae19aa1c8c28d1ad6179c09b8390872732bc6588593022a195c7ef85cd0cd50e460a68149212a086a1bbc7bf114a204c1c9421b830e35da05cc1b102f502d60e586f9213d02a685f800b051a35ac05a83fb1b4e086c6dd81cb01520bb4177833f01723704163837681731a5c82288af01710dde1468d6b026e32bc65885ef072a204c45287bf029a0084322900f1b6902a61468d6b053a0a6c3488697013a02a40528dc11aba407c2f7801d08961aaa10dc00b016a108c6e190bf051a086c14e829b0d2e02946e08d5d203e1b641bb421b851a35ac2f3800b016a369c20e8db1217e0b541758d770c1a061c1c887bb116a086a1c8c28d1ad604dc0a3908f0291086e1468d6b026e1f1c3e9815f1fe608241c840b5a17e0a346b58137016a0b5417482eb1b6235dc10d908f218236ec2f3860d030e05243dd88b50f8e057c104821f072308ac1c88d84a18302d417782ed001632bc65881cb2182370434b90450df217d4052909f8d6e0d642b0909f0a25430610d828d1ad60b1c6d3508f851a35ac00e8d5d014a41146d382c71b81086e05a82eb1aee0ba46d882ef05da0b5485f800b051a35ac09b8caf19621e9415090450b9a176c6e085ef043605340a38021030e36d46dd900f088d086e2eb828d1ad604dc3dd88b50f8e086c6dd860d030e057c104821f211d086e3e0889b11420a346b585ef0d22174c2e681cb043519ce39f86728f4b02a405cc0a5022902d685f800b051a35ac09b829d053617342ed8697013a02946e08d5d0bde0074165814d0f7a1f0445b889b110a1e9405c80b50a02140c06f8db506a60d3c22486d302fe072c0d884631b7635dc306862aa17f0a346b590b51b0a42f60fd8da6a16b369c1468d6b040e42d285dc1fb040e361485ac7a71b7942ce30790a5805205927f9c21f06be07840ef85c100120592225ccaf1962190c2258d848c8707c481e87b08897140c6da828d1ad604dc2f7801d029a1efc4528893089617f47fa8dbc8897140c6da8501002a112a269c45b002d0dde348828d1ad604dc2f7801d029a1f0444d88a10d51086e31f86d30d51002e6c6828d1ad6002c0c08d7702fe0bac0cc8dbb0c3205ec01b8039002232bc658829f0b9a1a642a1870306aa15ac321400b9b1a134c175800b06b6086c10483771b0a42948598ff31b4d42ce1468d6b0ba6186c30c8dbf1b76179c85a50a586b600d48528d5886ef3634269800b0436082485e421b86b60bac1468d6b06ee42cc0ba817d0372186c6dd8dbf0bce42d46c2836f1b4e36c4100821b217542d61468d6b026e07d4108864f03c21f5c45287bf029200747ef8d5ca1670bac008829e9443018c510437786b60bac65885d302fa00dc01a8d59214a36141b78377212a36c4094821902362922852c28d1ad604dc10781f500c6077c3eb88a50f7e42d2005c4d305d6002c85985d3214a05f2859c2eb053941d62e885d702fa21e600882a28017134c1758879214a002a43cc4d305d6174c14e400b9b1a134c17590b7051a35ac09b8cb102f606e46dd85e7217e36140fa829d05361a4434b80a9014e02946e08d5d003a0b2c0a287bb0f7a22d445b87d310f21f8c0058dbf04ae09646d881291ab2018c5108275073a0e6452c400b8c9e182c0054ff3851a35ac0fa82eb21661eec45a87d320ea018c6ac8ff304aa36fc6d88fe18c9e3f8285fcd8d09a60bac85b90bd851a35ac1248db11b4e080485dd0b307fe42e63de881104e941d61468d6b040204dc0f18a210c9e0d7c83a8dbea16f082485b817d002200d41518d590bae083c84750b78412174430d81f31b7e08446c244d39b1a35dc26982092036085c1098dbf1b62197c1b781f289a7363426988b50f7642d66d390b3851a35ac09b8201214e370434b90a3216636f42f581470292407c0108fdf014a36d4300850f01823fdc35b50b38d2e428c1468d6b026e32bc65885fb216205140a4901f0be2179c7ef8db51b760bbc21a850f201e1122858c5fb051a35ac010801d1b6a357421a850f0895429e09b85ef058e051a269cd771b1a429c26950af9b7a36fc855c64b0ccd429e40a87d30f8e0a346b5813705aa429c174815d0c1217043078db1001200a46df8d5920e6078c6c2865f04a607cc1ad8da707fe0f0c39e8686a0e70a348568d6a89a7)) (q (ReplayFast.packedGroup 6 0xbfe10682090006367405a8d8d0806077c837828d1ad606540fa82fe841b000c6ce80b51b1a100c0ef906f051a35ac0ca83931b0a07d410682fe8727077c0f542ffa1720dba16dc8110f79077e0018d9d051a35ac05a8d8d06b6077c6d884031b4e0ae410090a905fd02a616d860f01510dc630c90dc86df000c6ce828d1ad602d46c6819510050bfe0018d9d051a35ac05a8d8d032a0ae47f941df86b60dbc0018d9d051a35ac6d382b9016a36346c281f5081606548548ff2816b02d485f81df1b4d07961229081051a35ac09b82090486078c0318d5883bf000c1b880b520de3fcc3df88a5102636742068394816b0dc417f80031b3a0a346b5813706b60dbc6c28da7057207ec7f987bb116a1f4c05a81e51b7902d617f836f1b0a0a346b58da703f60d6c0018d9d05720dc47f987bb116a1f4c09b80b52196077a1b8c2ff000636741468d6b030606746bb90a11b7502d617f837106de36140448d59045202d43298dbe816b082411482211b7e35dc30d86870cd61d3c05a42ff851a35ac17f83930412369c10381fb1b7a3614337c65903dd0e4e1c982ff06b636c40018d9d051a35ac6d3820703f636f46c2865903de08d40058d770f960b6c1e0c8a510321e9217fc0031b3a0a346b58b0305fd0e36104823521a6361217fc3930cde0f041fd835b1b62000c6ce828d1ad632c40868da7071a204c45287bf1006060c0ce8d771b760bfc80f8d590252046c518466f87820e4c43d817f07f60d6c33788030f7e22945608da68cdf000c6ce828d0cde35aa43dc87b000636741468d6b0cde2aba43dc0031b3a0a346b58caf1962060c0ce8d771b7618640bd8011007200dc14f85cd0d32190431f88798ad2150a401cff31b4d19be15f82c115fe35721e0c28d1ad636c40018d9d080a2c0c58443939b62000c6ce906f072605fc6d383fd21763fcc3dd88b50f8e0f04592835f216636121e0d06f02fe42ec7f987bf114a204c3378d8506be0f02337c27f03d50e4e4018db1000636741468d6b026e19bc0c1819d165e35dc6dd8d85203e356411280631b4e0ff485d835f136a077c19087d5116e205c1c943018d320c0443c817a8cdf36c43378d851b4e42ec1af8ab08cdf000c6ce90b3207a200c8378003051a35ac3e488b710f6268c7f280a520da0a846e085d70d221a6c34c85ef03da24041468d6b026e32c411a8239047635dc6df84d90c1e2b143ac85c70cde2b32401d06f1b62369c85d88031566361486d8b2f8006367414690cf1ad52ace85d80031b3a0ff41468d6b026e32bc658835f1562060c0ce8d771b76186480f8d59044a018c0ef87d5116e205c55982d507252ace5588b1902f60c8c0088039006e2cbc151856d0d32150a401cab31b4e42ec0018d9d1b620ff406f906f02fe09fc7f987bb0f7a22d445b87c70fa6200c19b90c705aa0b6c6c28d7706be3f8457d8dbf044a186c6ac90dd806a05f2559cda72176000c6ce8db107fa41bc592835f1b0a2acc0bf90db9fe61eec45a87c7218d2ace0018d9d07fa42ec592835f1b0a0a346b58ab3219f060c8678d76a1770a3485d8d6aa1b317cc86bc619036a18fa867c23503d5431e0018d9d2167002c0f5506f800636741468d6b057e0b0483750a185f618640da823d02ed1aa636d86a88723193c1c8508d9b7e3564816c64f0452018c0f1501f847e18640da8b149fe70a346b581371fe5228e0148221026e407c0b085bb0b82051c86388a2a03f04dc3e387c9116a22dc3dd87d5028e16f44514ff3828e429c0a285eb1b8242c46de4b038572369a57fd0931b8128de052829a9363184c34348a380c608840f143c180063674206828d1ad60ae41c643918446183c846438f8ad218ec3854377807205e2054c137030608ac0af400b851a35ac11a82371aee36c40c188a280070ddc658838f05d202a4176800b00063fb42118dc3067a0fec6d382eb1aee36c416a835b205a0e446c289b121a61f5445b881707820f0c08d873f1ab2091c6df49b1936228bc09685b715fd0e461c782eb1aee0ba46d8902d06ee32c405482ed0016000c7f684231b860bbc1bc8753146e046c6ac823921862c0c32f8390946f28bc523823b07231cfc6df43778016000c2118da701520a346b5820703f636f46c2865906f219ac05ac5fb0e69000e6d3838f05d635dc1748db101520a6417782ed05aa002c1468d6b026e000c6ae901f003a28dc6c280b506ee081c8168dbd0cb207bc11d82391b7e3564307866b005217cc0b28dbb0f8e061c45a87bb02950dde146901f1b4e0d6c1bb8390816b0a346b58caf196217bc2f380b487230a346b58d5d003a407c09b8caf19620e4251bc28d1ad6357400e901f1b4e04dc6578cb103f63fcc45a87bb072305341c885ef016b36ec05a8dc0800728dc6d3828d1ad642cc6da90d71b0a07ec6588caf001602a451b90b31b6a435c6c2838f05d635dc1748db1205a369c16a835b051a35ac09b8ff3116a1eec00190cf072217bc6dd8dc103964282001c28d1ad604dc00181df0faa22dc40b87a4a1af17f486ac6590cd5433e6d3828d1ad604dc6578cb1029a05241c882c702fe36ec6e090a18df24282859ca371b4e0e3c1758d7705d236c4054829905aa0a346b58137087617c401090b31b0a07ec86787bb116a3fce3e387d31fe5433e6d3828d1ad604dc0a681490722) (ReplayFast.packedGroup 6 0x370415a85ef0d26002c1ad83631b0a08e411a823b1ab235dc6df802905ba183c0b287c70f9222d445b87bb0fd20a4c00290b50299002e0018d97000e3704349828d1ad617bc15a81df1b62082409b8caf1962002c6c280a91aee090411f801d1b7e356403181e70fae22943df87eb10fa0a4414a82d505ae00140068d9d029a171c0fe86090c1636f405c8dbb21b200e401b86f30e06150a054c00b1b0a000c6cb80071b821a4c1468d6b056a077c6d88209026e0b7414887ed11361f343ec80a91ab2091c6df864f0c1e0792054c063005243440f3400b8006365c0038dc10d260a346b582b503be36c41048137047208d411d8d591aee36fc16e80290c1e0a448198164800f0a346b580a9000e177c2f58dbd21aa02a400381df1b6208240018d97051a35ac6c283630016356411f8d77016a0b743eb88a5028502d60ef8db10006365c1b182090169050e2df85bb026e1f2c3f5815f02860a42005c1df1b62000c6cb8d8506c6093c6df828d1ad602a400385e71b7617ac6de8209026e0194031826703ce43643eb87d50df21bd445288b71b3a370c3e588170e7e002a127c0a9000e16ec0ef8db10412000c6cb828d1ad604dc11d8241048e36146bb8d5906c60b74014806302ca416c0f340a983be36c410480031b2e0a346b581370b8200746bb82dd015236fc11d82471b0a35641b1802902ca1f2445b87d5016b434c6d340a98006365c0ef8db1041a08241468d6b026e00746bb85c10006365c0ef8db105ba193c6c282391ab200a40b287c9116e1fa42e280b50521007611a824121023612003c1df1b62000c6cb80070c1202a416e82d71aee367412081b11b7e182c6dd85f5003902a630481df1b6208240018d97051a35ac09b824f1b7e08ec12082471b0a35dc6ac83630c1a00a40318dbb03ce17d43eb88a50f9605740bf81830151093e2e1860903be36c410480031b2e0a346b581370c1e182c6bb8dbb046a08fc0da85f51b0a35641b1806303ce1f5c45287eb05220a9c054cd9d003b1be431f400783be36c410480031b2e0a346b58137049e36f40548dbf000e220440d87d10fba00746c28239046a35646bb802905ba0592054c1df1b6208240018d97051a35ac09b823b0482091c6c28d771ab2007416e80290fae1e0c0b24007849e36f40ef8db10412000c6cb828d1ad6001c45b87bd0faa1fa400e8d85015208361ae8da681530a346b587810006365c0ef8db1046a35dc16e828d1ad602d409b828f000a053200ec13706c607f4834400b83be36c410480031b2e0b5c00584071b0a0d8c1e1400783be36c41048899000e19cc6e140078f92077c6d8828d1ad6001c6dd85f50dea00746ce80a921ae35da00ec6f50bea093c6de81df1b6208240018d97051a35ac09b81cb0c7e18646bb82dd02ca00040148d59047236140fe820d1b4d001e442828d1ad604dc1c68da706de001c010801d0b8e36d46ae86910c02143c35b438d851a35ac36986f70c4e06746ce436f83be36c40018d97051a35ac09b82ad041a07ec6c28239046a35646bb802905ba061c24d90c10295093e85881df1b6208240018d97051a35ac09b8da706ba08340fd8d85047208d46ac8d7700520b740b283c10f9508360018d97051a35ac15681df1b620d741048137029a1eec45a87c70fa607841c68d851aee08e416e90a51ab107960b2800903cd077e1468d6b03be361485e81e483bf077c1468d6b046e09246c681811aed07960ef828d1ad604dc10688a50fae07946c681811aee095c12a908c841b077c0bf82090006365c1468d6b026e1efc3e5887d041a0dbc11e8243048a35dc6ac8dbf0306061c014864f0c1e36746dd8165083a0b5412783911b81093e09b82b50d26093c0a643918df20d421b7c20d0fd61efc0ef828d1ad604dc6c68195030236746bb825704aa36fc6ac902d0fba206c44b90af0006365c1468d6b026e0e446e082b50d260534002836e87230a346b58137216242540a6420d8fd6077c0018d97051a35ac09b85bf028608346ae809f06df41ac14a420d851a35ac2f78dc10be240346da41df8006365c1468d6b026e08346bb823d0492095c12a8d8d1b0a36fc6ac81f5205a1f5c45287bf03bd08361068da685ff04dc3df87cb029200040ae420d841a36140018d97051a35ac15681fb041a36141468d6b1006228c3dd8d59116a096c1c88dbe849f001c2e3420d8006365c1468d6b046e09446c68dbf0c1e41e43e388b50f7642b40018d97051a35ac0efc803016b0ab46d34003851a35ac09b80031b3a02d46c6819503be41bc17f836f0f7622d43e383951aee0e4c1068db10806361412790771ab1100e1068db107260e546bb81df20de0bfc1b787bb116a000c6ce828d1ad602d46c681950722228c8434393800636741468d6b016a36340ca839503a20e4c80d81df20de2ada1cac1df20de0bfc1b787c1113622843dd88b50fa602d46c680031b3a0a346b58137041a36c417d90b7080641d41ca81f31ab23614031902d03c636fc2de85c50c3605f40bb801103b20a8c81a86971b861aa46e04403841a36c40ef906f05fe0dbc3dd88b50fa60a346b581370492095c12a908d1b090e5601a837103b205d217fc0b520e63632106c0031b3a02d46c6840303be41bc1468d6b032a04dc106820905fe36143d38dbd0bd6080c13a82db028d))) (q (q (ReplayFast.packedGroup 6 0x22f4403481b90362272433c81b111520be40d882e8f3f21b43cf479790da1e5a402c89b10091df645a877c902b22d440a479b916a1e6a328c88d0ca1171e43f85c68b0321ac2c0486590ce1602430c8690b01217e43285808a4b2184292485d90ba149242dc85f0a491e8642d852481431e8405050b78c1a058e09c8162a1471a5c851505b8212033409147478b3e1d1a548c6bd15210dde2d38376a04f15b4813502d8ad6416a1b7c34506dd093e27c824e912f169c44b48a18b462282180c61d0601404e09d902c8d5316a43544ffb8b52404a6b5c5a71ff5112621a8448815713fc05545b78b4616da2d9c5a30b65144e27c8512894f10e42534445886a1112223c435088d135e2d284d68b73168c2dc4461886e118226cc5a509b113562d284d489b7169426d44dd8b4a13723acc5a70eb11d462d387508eab169c3aa428d851a35aa7fbc0d11fed049e2d48126824316a409041238b52048a3a9c5a70ea51d5e2d387569b831c646e04d8d87a6363285ac0170b7a032c07d45b58b46158c2da50b38eb621d2094c5a902513fa62d48fe8a16311642a150af8b521aa4043801701a6404a856c45709da1262854c0110181429603b811107c204962d48124a1432acc37250998b4e03641f58fe8888713e435a844286ef1b341bb5097822a425605e8016a11b150407e50878b4a115c2a1508581fa03e42a0803d0e16188423e508185860b2c73c50798906150a1cac44f1ffe11e41ca883ca0ef0f0423b507599621b9a839c495092617d430b863e90c7160441988bd10c541be29f849890630c8c35e86e48017002c3744455906211523c5c78b083541ae147841aa0d31c7438d85dc906f22b441b505b819a016c07d504789c22d1281ac6e9114e22ee45e859f11761d0a819c7150b3e0ec435f8742a04f1b1c1a2870c8fd316a422b84ed0fd1406e35e86e8828716a41f581428a0f13d428350178b4616d27f9c6530d913fb63118b3a8a2b157c28a47878d861c22007c00f10da1e1a0b2c5a702c93f9e0d38d709fcb03ec06883509fc314fc07d485590ee21527aac5a30ace16d2421c8bd1085370e1dd8d9c8a2b13e428a45118a5e15043844443888614426e0c5a70ece1b0c3a945158d6614526dfc26f160136d62d48fec9b631fe44374d9d82b60b923efc89f0fbd365e65886e486131a7439a4307860e15041844d8d8d9e1efa6bbc0bf01a2158407e47bf8b4e1dac3df43918b520e426aec073013505961ef81649ab3016c8014cb18c5e22a23bcc779022932be0288016965f0cac592c6a50dc9023e2d4810902421aa404785bd01f52c260838afe960713e48234aff85c60da43fd8809917220223fcc8bd0ff12b3621e8f708f4b04242d480cd0ace3fa480985b5083e1e9408a4ac58cf21b22560d0850ff11de63bc80f8956717144534ab1889e216645e88590a491b2636486cd0bb92abe3298a218bf619aa411c8251045268e4618849913e2122480c6bd06323f9a451c3cd085522863bb85b4913316a41f28fec912f1da42da4881878e10923c0c1090f0121f602885bc90f71c6c39a48758b4615942da48518d8e1c22427c5a907963fb23dbc8250f6d20d61638e7690330b8c3fec8ad0ff91eb645687ac902f1c7c39a48138a4a1ea445e8858851f0a3c45d48118b4e0f643a985910245200e2d383d91fd1200639187210bb91fb61148f548fd7169c39283e50eb11fa603c84d68fbb13e428a47d989f214423ebc87710e91f56329800c8527169c14947d38c261f362f986408f970a2c7be47c78cf219fc2ee47bf8e321d4a3dac56d01f91ebe18b82e28f4b040401685bc8f0316a41e880d902451de6028900486df15b41b746a981ae405a348c8251001100e2d18565080519ce43785c5917a22ea2e1c59f0d7e0e943a145c1817e04522dfc59f0d7e0ef43a145bd8176005a287c5a30525126e22b8498880f0a2c16744038ef216d21e1c47d0783213c1cac8b910690e362b6834b07190e4e456885087230f7406c8fec85271594149438d819a03f21bbc6130ea10dbe06880fc85ff1ab435885dc85bb21dc3da42938ee616d2148c87510ee22c2147c8bd103909e62d19026829300840a4424f8aba144a11cc24d2055083602481e58f8e22d43c841e18c3e18742a141df8cbe1a1a0b2c72502871b3c3a940b98c3e4262054c0a905f202d62a1861f06ed02a60bb83510d8a425a003c02f02f1000e1468d6b000e36348568002801722c4002c8770f5d000e0038d8d03be36c4204800b000e36340ef8db10412000c6cb828d1ad604dc0028d59015235dc12c824b1b7e361432781e10faa22dc3f1827881530b740c082730fca22940a182fe800b001c6c681df1b6208240018d97051a35ac09b80051aee0b740c0802904e6417c0ae4005816a36740548dc30172229484a80048173001c6c682090fca09e200ec5f30c7d001600580071b1a000c6cb828d1ad604dc3df87eb100606646dd8619000a1bfc401817f003902d60038d8d0412000c6cb828d1ad60a9c0ca827305b6200a054c00b000e36340ef8db104120a346b580a90fc222d43e98815144236141268dbf0e7e046c1e240059b8217bc349814d000a0a52054c0071b1a082413c401d8bea18fa006c5f30cd5002e0ef8db1000608346cb400783be36c410480031b2e0a346b58137000e) (ReplayFast.packedGroup 6 0x107c87151978b3212c4867850897b315dc877489189be0d1c060810b09fe00542d28f8307aa0f5c104841d083e0e5c19d915f146e02b41a4817f0a56117422b84cb202e164c38890690bbe44f40ea81590492224439785fd17b2465c41a9195181d465e8bb8be497b331c45f2918313ae151c5ec86bf0d7a2fba5ecc59511762f548638bd898e320d48ca8acd16ae30fc649828b07121a947bd4acd988232545ac8c7118fe0a2c1c48acca32b462c8c9ca19232304b4554518d955a04b450e518b8eba303650d812d1555224620e841f072e0c441fd873b0d3a45ec8c5918d0aa246046068dbf0eba311c4488b5e981b1544606875d1935303635e86e5114e1fe42e282e10e8630328c6d18d231f29e409689e6a31b3de4622889185160e244484f79948a04b44df48919cde3bf479d8f791eee07d43278890a317303c5ab8c3f07120a2c7378f3b04063dda8bdcbe5230646242a8917aa31327748c2c12d14d5460e8bf8beaa27b17d489e51738eba45b27c1c41d083e0d1c19d915f06920304008801522e61c6c38e871907f2461481b8fef230504ee09d81f502913ad60fd82011df120d675a8f83106a3df27c1c2b1056a3a4a75aceb51f063f1a606cc0d051630f245dc8bb0b5d461e60a90ed1431460e2ee85c90be6460a8c2c73b0d6e172430185f5230705f485781d4a2e70d1c060833b22be45ca8c0c9e5025a29da8bfcbe50eba2fb28bec12d13b545ce27f841f22e545ee8bb86bd22da275e4eb9179825a29928bbc9cd22eb04b452c51738216438c8b8c5a90b4e0fe28b7d14d0dca229c2e2916d142640cc4f1516d8b2a43ba8b5ca0d181245a60638900a2cf164c8b2c4ef094d457e1a3810d018202948af841f0792338a8b1c54b22c31a942cc90eea2bf0d1c06080a5021a457638f837ea2b7166435286bd21dd456621e8506a2af04b45094a9f942232540968a9ea14342843a1515593c604b453951538d761af46065151825a29ea8a7c6e505230a442d7514d8d761af44f44d458d761af46094d278d323f7a691c37f0e520dea671c71f070619bc39b4ccd999a351466982b51a4533366718d27058e3332671c2b1055a338a8a5c6b70e653e0e1568f82a293048c06980c090ab1a4446347f590aa1fd28a3c3b1120145162c88114903340cc35f83b11032230282cd0590fc5450e02f834101a2400a894c10d225122ee45d886ea28318640be513f879e109a428c33f10a144f62f9873aa2771c541da8742a2730aa41b45137a2621dac38c87370bf6169c08683cd1ad61efc329853320ba1b2289ac4670dcd44ce21e8fa28c731aec37246358c6a18e42ee4ff3a2621c643b587370bf61efc7f98754a2631dac38c8734a25f17ec35b512d8ca617723c3c76f0f0d44ae13f8426a2531c941bf51278c761c3233ec82f0f8919de33e86770bb944962fe8446a2471af418c86e688c311842a151218a0a433c25a511f86321b9288ec7250eb1446e30b8ff0a233115c26a511781a2040288ac05b01f1444e3a8852d0a8203ea888c60108912276227889ca18f16542a384e7087a431a887c075002d443603e8016a217401408a5109869a441e02c80f8a20b1aa42de51038ece1c64880c6c30ea143fe02c81008c6f18dc2ee46058c0a41c287ec0cd1ff543ee2a08100a1f3033408050f7819e42d2047c0cd011d43d633f867905fd43ce329866aa1e30fac09144ad887612b21e1c43d0b320f0c28350ef9b2e1422876c0c7062e03b2875c59f018e1afc42d88c50e8143a603f8ffaa1cf1a7428247e78d9e0fac3ac400f801e1f9a872c10d0e3e438e39b87350b2617ec32b866aa1c314f438650df8af61d0286ec5bf15662a4223ec789118d0f0623e83c10a09436e80384d1094d406e192901aa1af115c26b50d3a0d21cd2446c0db111940068008504a1a301742b4863b2159268e4d184c0a19f21044294dbf8b2a1a946df50cb82b20752863c5070c5e21c42d750bf8d5242fa83bc59920ed218638a8861116141de21e90770a0d430643088c4a17f022c85ecffb2177034c00b50b9824204441f850ab8a5e3fea840c601088d32c6658850485b73f7416d827ca02b179c7ee4dc3821a04526dfc5af20021422552c0d3015522f638c87548b8f003c2e348b98e2a1d0a452c769114922de3678752916b17dc22348ad82ce0c3a3d1c69d15211df63be87a29157197c0f848a58d9e228e38c8752913f1c643a8489d893e1302018c0310a85226e2fd85fd0e0a14f4248488d81aa005a255c4ab0982210c41d447b8aae11ea445c6bf1b8521fe1898aa490ef0b24840486d84e236fa435c76b114505262f881489073178485548258316405214ac1931071057609c815c827b04f414a4161827205820afc13902bd078e09d81e283cf04ec0f3443f886210fa220c4310881142e27a850a828f04dc0a3414d826e0532261c59d0985142627a85088a0b13d428245af8b3616ba3a1c59f0e8504762d0811c8e8b167c3a247418b3e1d023a4c59f0e9113262ce84c8898f167426344c18b3a1302262c59d0989052e09b814a828b04dc0a2480f904a203a3fbc8250fed218643b886090b721dc42d4795914a1e52414c8b710511ef645b87bc9083227c420485d915a2172434c8ad11551fce45687f290bf22e442f40a19172028241ec8b910791fc645c87f0900f)) (q (ReplayFast.packedGroup 6 0xd2419d831106da145c2b7847d0d022f943528ba7192e0eb481988550d210db619d915f015a0d1c188855112ea25cc459840722de45442a886bb025a0db2203cbf90d76101a459c5510d7a45b4459852492eb27644eb917712ea273c0968a5a92eb1aec2ca85510e2a40cc1d888bb117e230426f862f10d2141c374843b0c4211b4534812d13a6017424a49738aa20c4435291530a4a22cc4f1836c916722cc8bd89ea916740cc1d888c122fe1ff44cb80c9228d14968ab8aa088fb02b42b7847d192e1a945f4447d8d0202b428b8d45140e1c5429288c1118a21a43fe82dd0dd218841d8869114ce11f40648107007a0b9408e815900ca09740ea87a99fc607c2348c6a522d51a0660486a5177515be28b8d45140e1b9445385c50ade1c54292456f98262fa456683af154d14963a19033076e0db228bcd45140e2fd44f68c3717862a0462186a517b2437227bc551140d11a627a8469109a215c31788590f1222a4076846b0dcd119e621812d150d0db652c8a7514e60db453d4407976e2fd45f98bf906db1a948b940a180f6026a020d18f1821003e7c183d507ae082420e841f072e0d1c19d915f015a0d2418883fb0d0215bc45085450ac6003c0208c150d7e3292020c467182a31c40208aad17de312464e8c9118ee168414584f5080d01066398c9917d613d42cf84f7153630d44ba8973020e0a2c38a82e30ff61ffc3fe8bd51012028400282dd10b6230435386a106da43b408e845108a61d2432780630082171a27bc59f089e149434882e305163112233ca1113ba28744f389f1141627fc27a859f18e20a2c203c44f080e0b8a007ca13001e283c4f28a1b09ea27f42cf89db13de266c50480c9089e2404203c6910a49003e0568a13146e05fc203800f181500fe3a38ab30dd1003e64d8c6d17be167c063897b153a30e44bc8c89020e0a2c4808715089e1fec3ff885b1012001416e84f71a1e0db4076811d04f6018c01f8041001d101e0568a1321d6031c23384070a2e1a945f64517818e2f545f68901188d11a627a85170a1611a407687a90f122164459913488d311a42388c3c97ab13d43fd87ff0c5e001428b850b01da11a442d440797aa30ac35289010ff61fc42038b3e88cf16dc056859f018e13d48c38467114e1fe442c844f17b6240461944678b3e031c27a907717b630cc35289010dce1fec3ff862f10b6119c285507789be113c8c086e720ee1a945eb5187818e2f4461486a512021fec31789fb18cd46062cf84f5089e1e84292885d0c5e1e2446080ed08e2142c28386d90aee1d0a875c4f5182e167c5de8c0114ee301c352844f018a1e84292885b0c5e1e24458850b01da11c43734c3d90b2229c3734a138d7a1eae35d8c168adf1a047c183d507ae107420f8397068e457c056834906760c443d5856f21d646048c38a1322a9278e09689e29427461c8c58c3d22fe284c4cb9033019223043fe8900a2ff031c096890115421ff44609032987b461c61e917f13d5461e2a886a5233d45fe8c5855122fe23043a187110e6a04b434e919f14fd45fe2a888690dca1a948bdc12d14fd43ae8c78c3b18893de63a386730b5d30ee638828b231a1afc38a8c3b05c531c606480c7133930ee3fe88c1232a1d0a2b7cc9f015a0c442b7869d1876303c5668715187d30ee5038d45181e2b342cf8c93142a2a8c61f8c8b09ea031c08389010ffe1ff416e885b11822f7608e84bf0e912b365538c43019224043fd87f1080e2d6a503c54b0ab228324fdc5990a1118d624684810a8515be51b80ad0e761cd48cc80c1002a028c607856f1fde41a42fe8c7100ba27ec0ea456f8e3a1c6c2c18589227a18d4834856f0c2f185c30a854293f71cec33281b902d641a42fe8c71092a137c5668a07141a2804352854b13f52b362ac8c9318fa322c35289fb893e465a3d5c7ab17c9277e86582e48f570d1c7c18681083e0cec1a480ad072e0f5c1ea831122f61a7439d87350e221c748cc87ab083a460c4eb85470b2a45dc8c486bd0cd644f40ea82550136137c45d89d993be204e0968a6c8f57457c3d383d7083a06dc0438fef0d0a0982340cf83083e0d248cc868110261eac39d87350e221634188833b068e02b48af839707aa0d2451b841f07ae10744fd803d08fa45dc3d381b7012a01ec5668261089a19b44eb84f50a8e460c5f690eb13b511f65f38a6717d22f745dd89d922fe3514064854b0e8611f407649fb80ba27ea566d19b09ad27ee41a9195181e111463847ab868e107c34088131f060f541eb80ad06920cec188869d0f5645ea409c0950b6d1eae34e8681007a0d1c060810b09fe16947c183d507ae107c19d915f146e02b41a48311012a01ec02e900d21c616dc2c684d7089a27ec4098acd231e3de461d87ab230d30ee3f8862f080e30ec8cec5950a11101e1c48406959b2b34607481393f64674409914d142a467e8c5916c902727ec27a919f181e351465090ed018e167c409519fa31645b48c0c6bd230146765078c93025a2a724fdd19f233a15442ac855513f5467e2a3854d0a9227ea8ceca110aa632528cdc25b09a91a061a4841f23323e0c03d8680a33340dc39b873b0e36224630186b68d03107404d83470182042c27f80150b4a3e0c20e841f11221a0426682570b26075489e906891230d1c060889109ba163408585a509fe) (ReplayFast.packedGroup 6 0x1aec45c4a0d8b2e16ba4f9c59709ce16ba4f8c109131d01fe03f801693d317542ec868893c3172c34449a393462f941a3917c934700144cfc55b11411d063728ab30e81263e354909692f3195c25349758aba1262435c5d10c79204e338844f093e268c3a44801a0d21cda3dfcd7d01ca38223c4c5a70e32438a3c2d0370be60752389d005212d1b2636487568d2301cc00b46119fd20a6c2b7c0d7002d149608584f780a6005a25cc80108cf1d4c562875488cb01e422ad0af013510ce02e809a801f219c3e24005868e001400789da85a31c5445d400f800a25e40078be4827b451439a4041879604441bf402b82220492007c349001e001401589cf230900ae002802b17e645e2015c005001e0cec233802b0d3a001400780410eba04b44e7913114d9010635e802b0d3a16542a98005001e44c43c4812d139e04f4020811511d61c542c788bb0a4a401426f845f00ea135a020cdc3139e296a015c4f7000a003c01580410ed604b409ecdc3139e29b41d88a5a80831154348402b88aa0d2416884f7008202bc0028979001e0d241889183018e1af42ca84f50aa6166c54888a7115222c43fc85c510b218bc3eb82e505c614142d7861100561194096813d139e29b209ec43320661d1c3a184b90e2604f222ac4f7018e1af402080af0b2a13d42a9859b000a0c441cb856f0f7e1d7454888a7115222c43fc85c510b218bc3eb82e505c640cc3a38743086614142d78611005612e43898465027b11543c2813c8f7f00140078789939e204a2b7c41d083e0104002800f06920f6438c886b07ae04b40728a5b11d6292408a873723321e9c8028a3100a607746be8d8104023582292ca6109c6298a27bc005001e0cec233c9cf22e901062a985950a12215c3c4884d0ff20c440968819000a003c1a4833b139e2ab45368a5901da1dac16886bd007a46641cb841d13da0b9431090ca800b15bc00285250622010419d800f068e25e427b84670f7e1d6c34847bf8d4a165405985090c5e22a440c8a9122da1ae409687bf12e915be002852500821a941a3897909ee003c19d831117aa15bc3ad876b13de267c4f089e9139e0edc4c7456f8d22119e5ea841d083e0e5c002852500821a941a3897909ee003c19d831108ce15bc8a689e113d61b944cf88a713e61ecc3fc85c50e8e1d0c336857f0e22273c39b83f913221e9c064811d05ca01940ac826093d71d7450d499fa29a1a9437288a70ff217144599033139e267a4f0d14d13d227843ae8715214115be1a4841f0add277e2eb86b693b30e247be499d87123dca233c397025a119c1ec812d14ee1a942ca80b30a1221343fc80c712022a0a233c6a5016620642ca8509109a1fe44ba80c71202273c2334975939e29ea40cc6bb22e514961a389790082001400783490676206420f84f70a4a15be898871912e914962b789cf0a4915be8a9875d083e0c446e189cf022a164439a869d0dca4554453856f0ff2265c45989ea90330104002800f06920d1c19d8dc3139e0b448aa85250eba15bc4cb89eb0fff0324203456f8eba04b40638a7f080f40cc42a914685a31dac2034041869201041a3800f12f2273c54f429b821e034c0914041801e370c0028979001e0d241a3833b00820cec007811502160a6c2c88349068e279c4f889cf133a0ebc1458285137e0e2479d8f6f083e1cdc8cc87a71cde07d477e404185a2273c02042d1939e04544ec80b305a23864096850b85162a12168c12d150a0e24522400592f2003c1a48347067600146088a17192a02cc6e18c4105160454085829b16b20e2470c400592f20cec0028977068e28340078dc3186e206408a810b0536005c5a98053071238640728d94800b003c6e186a517d202cc5f9833b12f20d1c27b89df001e0d2408a859102160a6c16887370f4e001458f8389233237f470781f5050a3852002c0b30516001470542d186221d6c3b5856e800b0c4435e80b30d4a031c1458cc108d238640bf835f120228743fd87ff0ff2384c3f8862f000a229c16889fb0a1643b489185e7003204ec604c67d087d277e1a3897909ee0d2419d831115022fd42d080c50d7a0a142348c27185a01742cc89fb13da43bc42686210eb61fe42159199072e277a5f9c00f139d2a960878aa497df3bf40fa8f3a97d30d1c4bc8a1497b30ebc06488b3020e1ffc16e811c97ab003c6e14bc381a6213a5ddc62900922b363cb88889563127c2624aad818e031452c4aa181ae42ea54dc077024929ce27785b6943b06f420e8dff1c520ab470d49f98a9615544fc48118ee22042505c3d500ee049a408d0170a5a14bc4084a078b3a2ac24f6c54b20ea1422459c0c91165278e08589dd894e164a4ecc10b0535275e3bb85b693a7019c6f049cf821204524bcc00f06921ddc4bc497b8b3210f48904979822a164439a89758e6e25ce2fd844b88961ada459c3af12011fd628487f5059d206661b828b18111a5639b873b0e361ada23ec1f50406080478c436d83f607f47a9400f868e003c23e836d0eee1a46142842a8d032dbc5e281dd162511f6084914886db0a141b64407a2621c643df87370d2a44ba1b6c00f068e457c1a4833b062210ac3ad876b06da101c8c4918f08fa145e4f8812d150911f68c683b11875101e5f38c111882328c1458c7110310db61a3800f08561dac3ad915f015a)))) (q (q (q (ReplayFast.packedGroup 6 0x32748e551cd8b4a25a28e5c983086a325c2ed85cf0d6e1ce48a280ad131247262a8897d12de24ec6df90c709be457c4b351c78d760b428e2c07b0d0e13528e1c68709b91a5637d91c3086a325c2e78c9d0d2946ee07a91baa3871bec2ed85cf193a1cec8e08a5b0d6d4706471812d130546fe2ec85cf228a19ac39b4d8f8b221cda6bcc50d0a85209654f8d8f104a38f40cb8d78a37b10d421b856b092d1bbe27d84370ddd1bee3ba84351c2613ec00a84370026045c8de842f067e0d2c06e80c1022a16142c887350ddf1bec3778542a37b1dd421a8e13002a045c64e87370b06164438f8719022a03041a5919f08520a0c1fc51bb89f610dc19e80ef0da2150a8dcc3cf085533d64a58985127224241968015002624648d083890282391c73c8e6f06c607741aa8cf51d0946de68e842aa36b1c7c39b51b3869210ba4b4c43909f6258e086871f0b2525864b084e309ce258a4b0c96909ca258264bc561192d46c638c85a7235f10e427d81090b25457e21a843700b615ac249513389c244ca6c7ca9f1b1e398c0c28ec2a0b315b41a586c720b20f1c06890271fee41b418681bb22bd467e2b684fb086e1b1c0688542a33704b447250dd86961ed282cc33f0e1134c608985929a2b0dfc67ccd1d070533d61e7892499df151c2d74ce980c2024c0e9436782ce0f6c187436586ce15fc1b246378c6618da665c567112d32de6658d31042e084410e8ce919ea416465b4ccb999632dc107821519ea43746744ccba12233a41058cf504a7197c12946738ce640ca663cccb19de33e41008cc699df07dc8cf4ccb9a2a332c0fd8cee9a3b19bc1e487a699bf466c66f8201040e347266fcccb040a337a8d6c5fd20e146ae1fa8167061945fe8bf88f09a07336468181fb1a6d32f608d8cbca3532ecc5d691a78eba2ec262ac67118a9465e0338671197946568ca9196852b095c0eb413982720a528d2c1690075468e0078626a34307c42ec8016a33f07d46694d1fa33e10442098d1ea33f345420c8d48a337350468a820319a5465e69984051a554656200840d1a59463e098898c9a5f34bc4c68131148134be095812f1375336e30c8176838f17e40e38152999f06ec66d4cad994e333c656819f1a5d46363cb87c2a31719048c4c5d10cd5461e12e861b0d09461601791818c3605ea8bfc12d11b1448630c817a951b2a342089120951b345420a8d2a95132a3421e8a88a2d7169c2d4916b22fe455c8a9d153152545fe8b585a70b5229c45ff8ce7876e2fc23ddc7bb2086404a66dc6190c9b00bc0bd41e38c9a078a661c61b02ed32ce01a817499570efc61246698c9619a2653cca7034e066c66d4ca79966067465342e185c2330c6738d110306066c6554cc385c205fc6658ccf03120684661917b194d339e0bf8181032a065c674917b195932ae0bf82e119ce45ec655517d805e05d28bdc02f22f318640bc51778b4a169c57a9175957a19c45765173804a01228b5c5a922d645be1d583a5073e29ba8b5c5a70b5245ac5fc839d14f545ae2d385a907320e8c543515f82f2004c2ee5157877a0ec453e5059849641628aac02721d5454e1d78c24a2a3186c0bc514d847a0c328a4c7e304ed451e3058628a26b00a411690eaa25f138c45d5121881a344250fcab9157e0edc50f50ed81d60112875c60f02c13b9e0318ee6a1bb16942d3865f0c361a3a865c7950fc9430e0b090a18c5241de43387d0a0eb186c58a50598b4a16a401a808485c30b846978d110332333a68cc56d0e19148e15d82bf1d210b861708d19033a332a170c1950346336a16fc2e10a460b7a7f9c5690ada01827f6c24b03dd3e0e0fa8f3d80323f72798c65921853b9e327821104ee41640f14eb180523ac2129c25303dd3ac6306821504ee417c0b04e738092397641787989c2f397470b82c51cd9397615782ad1bf5394e1ea8a9a8e8b19c43a24e43889e13942614e2985061092712c5410ea21d4c30d8257060605f217ec2fd1c4a39ec1598f6a9c37386c63384e518f10bf617e8e1d057e39c217ec2a705523802053c0a705fa0a7a70dc4e309ce31a2709c55f0d661f624bdc54912f5382e2f985fb0e0938262a784e50b5d37fe06c83d1024d35ce46188c510921f5c26085190b5d357e05f8d458ac2144c3ee8601088e016c687d0f701f5122e2fb848b088d30366068ca08e831aec3a04cc18ed61c646608736847708ec0f74cc19fe632762ec85cf0cd5325e05f8512992b118c31e4c918bfa180439d4c7788da319a54fca9f033206340d28d5e953f2a7c0cf81871ae52a7e54f8d6298e331c478b8e8b03ea3d42638cc7103ee08047274c719cc607ec7784c49956a3fb45ae4c3d8112025c26b4c3b9e6207ec7564c37830e063472d4c358e321cda615c9ad025a28aa609ceed1cba07ec7a54bf397e6304c74b82051d09304e10082031f392fce72e8f5b040e3d2a5f4c98312ce139c4b74bd5a27a18fa58fc00506a92b164d1835485a7215c3fb82d2950b07745424aad9ca63ac40fc8e68953f064c71a4a8584d6390253fc1bf029d142e535850b14f129b65f38c41051630423fdc10711660ebc3fd4a6394c629b479e81f51ce529b60fc81fd1cad298e77f8ee70406390a3fdc7fb10120d9252dc55b202d287630a86d09347268c534893b14392926401852f0fb128764f880049173) (ReplayFast.packedGroup 6 0x16bc439886910de17143698d8d15561aec0588a830e2a44ec3a18a55072e0a0c21283110676191c37440b19b1a2aac35d85590da629a419786e91a96191a057c507016202bc027885d0a0a1284251845308a21a8c34f85c68017329c00584b1025a03145f28c3f181e101c4598ca10ff244c445387a2896328544fe89db13de27942cb855109ce22cc6d885ae8017329c65e810d0e3e44dc6068dc30d7602b4258812d18de2f9467a8c9309f202f400582851fc20dfc1c183c919c6040c5d6841f196e34427f0cfdf2192241e2e685d7120d12c64fe89db1fc213e42584cbd997a0c941978bbc997b276c18c89e4994f363465391fd0d2a303435d91fb0ab204b46378be5187e33d41db871519261d0c460871310d21ba43108623197a2bc28fecc0d23f604b41978be4a3f71aec50a89fd13de165c2a884e7076e0b42653cd8d0da60f1c6e1810d0e3e0e041bf80ad052e030427c8ca7181a1aec6a5800b18de04b44fe400b8aaa12c409680c515e2010c311800b01d9352e19d8285110112c62aa8a1523f2165c27384b10b5d32f619d828500a605b40eb44b190e221cc41e886909621b94332869d0e71329e1e38311110208ec142828301260224322814f0206329c8bb8cbd1a953f8650d8fe1141d47e624e849f0b261694504516fa1ee04025fcc3a3073a2fe253dd16f14f62a1a7bfc3e911493bfe67a831917f5228e3b488a29de716cc29584da9bbb030408a4dd59cca0db477943639bda37540fd8ddc86bf0d7c7908f7f06c23e721afc35f1e320d7477f435f86c60d7c7bb51f79e121b7479a51f5886e13ec2a149e389fe278a658c54b1961462600e85f3231147ce120823d0eb143de29790f6a3e301cc0b891eaa3df13842738c8693ef14b42a086cf13ed2ab655691ef040607d479a51ef9eca07f477b42d385a627ea8f6c0cb01553d7e7a68e5f040e3d7a846c52d21194696067803aa22b01cc22d91a49fcb15ac02d8fe522293f46482856b00b642d27e5d03703b1054683181510c061cca74cc43d0c463f426d9cdb31f96067c74c4fe18d7633d27a4c52b1fc13d067a0840d082a3d627a0cf4908223e42202cf41081a101420a8f4a9e8347b47a084111f0947b620484011e7d47ae22d803a920b016c48291bc94f70e7453d51e98932124c2fb9070a3cf158435a405f8ad603ec07e805f06a12c962a58b248dd715ac64b80bf090e03ea1b4d09d0e2a0e141458119917e20241b4404f89ea166442f404d8d76210c08c857880030134000804e8dc71b8c28d86ea996332c437551e598ea305c64d86bd19e9478e068805906820402456c3e90d9e03441a088ac80af033c02b80fa8d6b325c8f086b5088d33d62aa8599087a1a9467a51e1817e1f726dac3e11b69277e2e589dea3bf01ec8eec4ed21ad476e2d0849f089e11dc419884310b2046608c84c289d7158c27585b2a3b315640599160a3af03641f38fe88af3167c2e288590af241628eac4ef0b6614ac29784d70b1e04828e8c59922b1035e06b80a3002d29ee1cc839f14f53ac60c68eb09033154440c47fb85161fea6dfc5511b7d0f0e2a483c2913717cc44d5157874a455a7c1c0d30241148e0cb8f8285870b0c291436d83ea0db280dc559203542763af909c97d3169c5f44cef8b2a33ba878c6130039389601b8e248477197c11d49f98ab227e20a4c0d921e104de09b8148a37f033442751bb8ab6144a86dc5671141110e2ae8442a13b1c541cf90598d761d0a7ecc4db08be005a6cbc4f9213933d66cb850499d3436c2c944ab893e12aa64ec49f1c852fa627d84370ada1b0c2a14a9b82122a6a481c1091ca50bf626e84f2849f41643c485db002a173c64e91d502ae0a8412782fd237e1cec217873701820a1438c86b3092233d44c48be912063ed47ec8ea7040e246a481c75d13150bf612785db20b200548ea82a10b9e055c64e87890eea475c2488be912061a548dd810902260bf44754491886a10dc2ea85cf0aba1242481c4250eea173c0ab9059193a1e242ea80130c7a1a5447c878107aa05f40e98ce91205093e2e791d502ae41642ec8c9d0f1210e421b85d5012a025c045842f084a1dd43b591d7049e13b426e863d0d0e07641e78902849f10d421c84fb09e6157412787d902261cac2c98cdf0b5247428ebc5db002a173c06086b7228a1ce28eac7770b6e025c21751bb8842022409288f8a0b3043438f8c9d0e6e41642ec8283084207bc1c05059821a17642ed8015084a22041e4829f03de0e0a3c4c4350bb6173c64b87890e3e327439c87370eea1ada3c4c435192e17642ed84fb0baa173c8dd86b70ada1dd48df842f08520a0c82c811301261e2408080cd07f146ee2ec85cf23764514483c66b0e7124162ea85cf0c7d240e00985d502f6173c0ab85db002a0a842ec81f1104a2ad4481890523aa241a8e9c0590c8146ee8e991bb1275474e64e873aa377173c48d81570bb600541508695199a44c42ec81f1086a325c2ea87752376474c1418e29079e0f5464e88ef11da47561458a62a3a717640f8894d12fa262449381dd07121a9478e51d18d2a23a28e7c55f0fb1472e2ad87d8a38b10e42ec84370baa13bc8e284d6a38310d421b85d50b9e158c27884918922124c02e863e8f0f0d2c361876f1a311bee1a5856d0f0d1a5634a877723821a543bb875b0df6)) (q (ReplayFast.packedGroup 6 0x31c5e18407187132de34e8781181602f42b7481989221a742a885970f02042428086a5177a44c435e8ddd17da0a6c5e180d3072e2f147fd871500f222ec2718bda8adf15442cb8781128a44c460b86bb0dc20e5c1e58bf70e2a22ec271856e8dc3035c7f444918aa21e0436986e1197a273c40c86bd0dca22c43eb8a0d09be138c3548cb709221c4a65bc97d1912035c62ec0791ff520663c089450fff27c460546e18aa2165c3c081090a02273c05685090c5e22a465e8ddd0dca206414d86bd07b2305a2b7c781128a301c03c856f1ff511364a280168017002c62d87ff089a317434e8cb70016316c3ff844d0dc231762a88597189603b4418d1e718ad11363ff800b18b62a3c22686d319aa002c62d8a8f0ffe113462b856b0da6450c5e5805b1fca02b46df84df09c647a422b8c52889b2fec2268c4b10621a7462e8cb78962315a62ecbfb089a21c662586bd1dfe2f2a418c5510b2e32da226c56b089a1a748f08c570dc31a945e5444d81921af42a8844d017e2f2c18c86e5114e1fe44598dc3184111362b585510b2e166c62b844d141a137c2718c5300b6115c8f4444d89ea15ac35e886f10e221cc42c862f10d2113428288310dc210ec62e4cd5817e450c7f24cb789ce16bc43988690d7a1b94653c31917953176570862118b91ffe005877998b62a3c09689f48ce71af42a887ff18da0c648b044a18d7a447a14cc6bb088503b6273843d200216ba005c6d3001603b419e80d11b1a35dc2508aa315562a742cb8a6905322a0c38a867309ce356454a46738d4a1aec2a880d1067a1b4c2d78dbf117621cc056839710d2423407c80fd084a0c3c370856b0366191a250c33d1aee363436984a11942324c35d854b05322f9461f86a5020e0edc38a8743117e2304404862f10d227ec59282bb2271128634a833d1aee363406886d30b2e154414c8779015a12846ac87ff194e326c61c867318d9329e2a885970d4a431c2848c2918ea2e6442686bb0b8a44ea3ffcbdf218e2f42339c3b70d761c54221c4e7117503b622188f9154629dc2a886bd14d20c643398a8301da283426f84e709c62a5454c856b00b61a7c22b80bf23d11a7e02d856b00ae42d2076c6bd10de21cc2e28869206603b43724673821a370c2e080ad22c62a72221c6950ce6303c5f286bd01920c642218c3f1166101c3fc8ca1114e2c9464980bf0d3d19ce34a86d30ce61dac89887190e6e17ec34f80bf08951a7e38c876b0e6e44c42fd81150cd6042c3298caf222519ce34f8551196e0c441a38673015a02ec05f80f501e6329c3ff8c171936456c5f647ff8aa2165c35d8cd522c2302c3ff8c3899ab2f145de8017075e1c5422d88bb09be47a2339cd450da6335467086730f5933868f28bec8ce715442cb86bb0f46139c67a85af178a19cc5de4cd58ad6015c7e84cb78ef202b405f86a3194f329c63a90c71935329e3d190c70f5b302c61c87ff17bd1e8e6008c290ffe2f42351cd5900b643da34fc6d3021a1c7c6e185c101763f841c1837f1a3a0f2439c89df03dd171e18c916285330cf46bb810d0e3e0f1c1c0837f053238a433781ef0e72172c35b44b18ac24782221c10d1b86170414bc0ad22c6324a058c6a50a11002e00580b1133623e455185590b2e0a5c6c68aab0d7629a419791d9153a13e4221855d0e26036c22d805523e229542588a830e2a44ec1da88c1117621a426f86e90c421262258ca5514d23634555810d0e3e0f1c6a58a4302ae0e0451581412056040c67085a5094719c454c44a1879e38a214bc0b11336002c53b80c7052e2a0c5348407181a44c4660869d072e2a44229cac1120111461eb8cc0852f29dc19286bd021a1c7c6e18a4314d2476414b8a9c8867116c8f440ed8d3a44c455540b1816210cc50a89e50aa21af422889ef08a630343b591310d3a03b437288a70ff222cc4ed40ed86220c8c076842e88a7032420389da88a302c421989e50d7a002c086871f1b8602b44de8cbd13b6458c14b8a0e886702c400580c5025a303c35e832508a230fc08383af08a632848988cc10d3a0f5c5488bad114e1ecc3fc811d05ca0194033815b19162bc427682850865114e2038be488a302c4005812d181e0c9435e810d0e3e370c5ab8be523b2324c14bc4f9088602f40ab8fe107060dfc1e48d1d0206338c2108cde816316840058d8d01620a5c2ac80c50d2a04b46068c3f0d76041c1db87150e8622fc46088c510d20b7408e806508a2013c649855d0e262f9406d8055065e47c43748bad0c42019c8568c8a88a3127424f91dd19150a5e0588d8d0016285450d89ef0b2e154435d8107076e1c543a188bb117e230426f84e3101221a4504845713b6114414b83cf139626f41c481dd06d5114647186e9164a1884507855d0e26015424c429786220cb421280ed850a26b2058cd8d00160f1c086871f07020dfc14b80ed0d2a04b46068ddd212e352c02a8be509f2110c06d8b5702ae2bc48f8814101622eb2076c71f021a0f1c1bf82970702363400588e313b6286c6ee90971a9613e402a80db137a053c4d691f10282272c058c103077e3352005c00b13362a8c54a85590b2e139c2d7886f10e221cc2e2883d10d21eb40588a77018e0c94548901b0d3a44c4555903315061c7c6e18739015a19940768471096902c6005899b0ab22a8c2cb8a9509ce) (ReplayFast.packedGroup 6 0x130600087950f7112ce1bb85dc8957127442f404d90ca48444ac84b3009902be2d08107218101360579019009a1c643b4889714b616dc296854509be1d4433689fd1412283c24f844f0b3210f426084ab108a199431790e70e650136057901913fa282450d8555093e138422783ab009a40644fe8555109a21045078599087a27ea420c833114e207435d901913fa113c270855509f2156c13c89db06561b94374869d0c42188c8e587dd135a10ec8278479088e00f42e5884113de1c7c7ca484186560eac35d84e1020e1c541c283691026106c4f289cb04d2059c0ea4507815a4562259c0af09de16cc295852714e61da480c922113f227f45078a1b0b3210f435d83ab204227bc086871f1b8626f422291f9015a141c42688530b8a21043a384b30cda199426d873900f6022481c89cb04da3d7a810d01913fa4884507843d0b3229cc3b48a1b13f2427445f862f13f7141435289da92b3219490880af13e9255e1c087278cc6129a31ec83708ed15ce2e4868889a710dc26940af825640644ab857312ae2f2c057810d0e3e168c4b486d31b86318c35d91d918ae13e413c91e10b263e5404a80970b9617442eb86630e4e18f41c08fdf05f640848df882515c102be0958c21015e255e1978bca815f02bc2b9c7190ed229cc80b8a5b0b6e14b426f87510cda2f2c62b89fb18a512b60e58358815f406406285590b42255c4ac8c4b18c602bc35d8715076e315c82c855b04f222fc46088c509be13bc41e886918a61b9424f844f0d3a216c3ec8573095902be21e859909ea041c06285590b421aec05752258d9e1d42911c88d0d9e4722910c4ef04f1487e0fa8e92a43b1af418f86e4a43717cc31e4bf5873a2fd290ccbad04da2d5a907d20f002d485e0b481d4a42b01cc0b482810f4e0982909c4ed1ff9430638a90c121394846906800aa41f22340b6805300ea117c01d49fb893e15648ec86a50166147c4fd84c118bf21244294c4398be307c1d58c4298bf0e741db8c5e97eb0e8c5fa520d82562852905cf8f058a3a0270bce171cf23da41598e2290cb219486d9112a41307840bd52078baa176c36891f4a403185c31e51ff83a20dc40ec51c38baa10dc2ec84392385479664b8561017e170435a843500ae4012365c54b21dd0c1e18783070d960a82432d1e510ca444a74cc005050a4812432c8650eee335604b85b690cb1b4c43288a10eee48142b180050892283c4fe89ad0c8a3a62432d205000a0c4436990190eee480422491ff19aa481a42ec85d10c9335635d86d30c8a1564904920b1d323352905cc3918da188c81a52099592476457752078da6191457a8c751d32326a224cc91089102be38a83b720b222fc460862f015d48163bb842ea06b1aec38a83b72069480e1bb8bd4a403370c8008b1ea3ff363458f51fd8b96174431f50018e3e04341e390011bb947ee27680a0a3ef1c740f851e5933e444a8f0d039209e472a243c487088d477638f838306fe347420f8736a393116c6cb51c784023aca8dfc2fb0e26014c0e844b58ed61cda257c4af0aea12d28b3c07302d209828adc76b1869447e0ec81d10c323fc2889c3fb001542f65599058a05b121445a501b878e3f7a800c0a506fd3f4608687250701133e2678592917314bc29688b906193e562d1811322cd367e7ca8e7f033e367a06ac307061e03541504eff8c0241c26d8c6cf0ead352e29485929a8b152c2aa8c6a9a23127c27186711ae61d1a671c45b093132de2718a0c971732dc1db83bf171532de62183b3175d32c678f8ef9040239525e1c45f09b929268a287369203188c2cc843d196122e60b680168103020400b4831879a35aa3d5c5510b2e1a9407645c783ba3c7a248c1411d250f768fb8f2e85230edc45c400b80160a442e38c5b12b644142a8859720b6033436987ab0b5e21cc43483dd17f61af45e5805f06322c9441843dd87ba12423d5c4e7205a312a2e3c7ab0d7a273c05680bf12022f942e38c92920302fc05691c922091eae0668803237e1e0482d8397181e25145fb8c170b2e154435d87151176139c6008673a20a40b2148c00b0522316c4ad87ab18961aa433980ad218e2f0a339c00b052227d462d87ab189619cc5fd85510b2e139c2d780c710de1fe44ad8bcb0c22370c1cb8901184112462488c208f57002c1488c5b13ea256c3d58bfb0d7a0c9452486a9179647645e1d09518ad292619286bd0aa2256c5e591d918ae2c0c34e8a9111621f5c50684e318a61aa44c7c07921791eae005829118b619ce06c859707223fa47fd8c2100f212442b7c4e318a512462a8839707d6471c63142918f02124465b82910d3a19cc2b785a90f56263c21a88e3127625a44a68a49018e101c4c5498f8ce615bc148869d13e21eae8988bc285231e04339856f0d7a15440848291197a1b9445887d7141a139c4b3898e852315442cb82908adf273c33985510b2e1e044a28c0b180202f42738cbd0b5e21cc434856f0d3a1b8437283d90f550a465078c6d1522139c14846738f0214044e780ad218e19cc6004cd5a3b22f42248c781092232de4c18a15181e031c4e78be5196e1a748988ca10dc2101c1e58c3e996f2f943c08c0f018e260c54888a70ff21b841cb83cb1033240461f449189221a7440c89cf196e44c45e1855d0fb210d44f84bc38212283c5ef8ddd1936))) (q (q (ReplayFast.packedGroup 6 0x204a772c54b22d90f062a483c0872b13841ca4dbb8abe1dd435988509b3b14ac8704d9b867e44fa6aec0bf0a29354e00a80c09aa340e481b87389a2f040c1c0488b8642222a688cabb00ce2b7a574cae918951f762af87dc816315440584ce787662fc2670c4fb20b9329e8028592990f3f0478e81f91ead31ae06883410d69317e2e785db0d6d0d9e1a0836689431a9425040b18b2a02c233dc25d04c605cc33d85dc98670f8c2334c31879e0cec8954c278d9e0f4c3ab4bf99b763a840c28ee497eb0a046ae4ba782e246921b5c36b117d2e5e067801686fb0df408e4b758b2e34424eac52d21f5218605489d5015221821b5c80906d52ba62728c5293ab002c62748618b5621821b4c0190bd6052a0f4c37724363fc439940a9825e01340548ae90da6045c1b481e918f90da657480a916ea2e5c097804d13aa31f46428c2f0ace041c1b491e318092e5e0978ae9199627e25bac12f009a2f5a5a9c56723c507a62b391e303d12ba6097812b009a280a546c16d007527ee0528fe09357272c13689bc8af30e8c2bc49a98aee42f4592481b82060e0a3e8c81b0fa102a6054812f009a2baa3d6c04d15d102a60978b5313f6118c36986451356188c4d48117151a01343d6814f16ea1dec2d1856703d225a42d980d1216a025c0808d17104a05c40544b759aa2354c8724b53935604bc19989fb0c4615540268b53206a30ba5a9c12f009a32124eac39d0756013461849ab935204bc0268ccb025e31f24d4c9ab0b5604ac4ea804d1351275609589fb08c61b4c4d586450b56188c199804d06b2053c4ea89b7028239f24fdc9fb203216ac0268c66951b370c079887d01262a344b449fb825e27e60268c7c93a70eac5fc48a3912e14b445149cd831645524d6c27115e126ae097804d025628024d0d095160525964d080671355256602a80db23e122e66489070915b0bc43a94479889e138423c489d806a05ea438c0c907723672432c5fd0bf61f62430c04d189d215e1d98b968fef30a42728c32805b00b400b47ad84e22d1a3d1c01902951ad68d5830a8af30e9c5ba42d3887a0b4c283c4e11139141608685c089d73d541a9448798ce188c57544538ace16ca14bc551229d02be18f832b066a2732026c04d052e159c2d980af192e02fc3ee84350c02121c68740af90ca114c0578c5688a702bc02682970ace2194369811709d6332c22986b503d21eb464d41e99996159c2d985a3021a370c38f896901763f8443e808b216a0e0c1bf90f702020fdc1a8816903d200ec2988f9489d7013414b856723c6013414b845323ce02bc36985670b6619145ef8aef18da188c5aa814f012e09c40a08e6288a7406414b43df877a339a057c0af10ca114c2828865015e114c1ef84ea88a702bc02682970ace219422991e317960cb45704453815e013414b85670b66219422986bb09de141c0568dc30f45141e2a5850689d7219414b80af08a613ac2bc87a38d76166427a85a11796314c6108b25093e041c430457990ca02bc22986bb0a96370c0568507a2c22f2a229c45310ca02bc63142d398be0b4a057c0af063e0cac5de804d052e159c05783330656478c56440af809a0a5c2b385b30fee13c427788570f461a941d586bb0b32152c27a8bd1177a2f6c064849f089e02bc2bc8bc5109a141c6e147a3809a0a5c22985670b6613c43fb87a290af013414b84530ace16cc27887f70a0233823d1c5990a9614046708a1321de1b9405688a91b8618bc3d18819887a0b4a3fbc453009a0a5c2b385b309be13c427791e30fee1a942a58bd117da2f6c564843d0d76113c3118477203a1ba23fbc04d052e114c2b385b309e2478c2cc854b0fee1aec87786e5015a229c4548dc30b8a18bc84e82d3087a30a23fbcc7512022bd2282c87117f5114e14b8ccb00990f7e6538bfa85a7152c2cc8504852f0a5c5f2804d08a6219436987f7120a0b4c1a886a285a70134369886508a61fdc7f280ad120a26b4195805b0ad61c6406886cf1032152c2cc86a50a1218bc45486e305a630fc08683df216a44741c091f120550b4e2cc850910ae208c1ce838505a6106c0cc8af09033013422986d310ca1fdc45c8fe48fef26b4195804d08a6450c8f287f7015a02ec40c854b1159206602d856b10a625dc64390b516a6134c87b838b23d2445404b808b174e48644e947f7809a26b4229914323ca0cac02d856b1b8603ec6498bf501861fdc35e8b25114e1fe440c47f78ad6016c8a18057128642d2229cbe50fee26b419589f9009a114c45cc0bf19251fde4d6832b009a114c05f8d45015a1fdc64988ada2c21af460747f7809a01644d6832b08a602fc2228d45017602b445691e3068227ec2cc86a50a12215c31787f711521b8c4ac896511722ce4144838b059d256621e8d9b08e6260c4ac8f9293f725dc6358ba7074e2d4c1c5826d08362074421920f190e47bc24f844f00ce130a229cbe5009a370c4d6832b23ce114c4208c9313f31a94578890118dd114e1958bf51926303c35e80c919ea2c942298c26935b219462d4959a41e13ca14bc29717c9214e22b84ed23d10a5e005832b009a47944298ca10d760a5c02d856b00ae260c85a485f88b642d2429c04d23ca0cac65086bb10a631ac5929163114e02b42e28dc3213a309a429c04d23ca328435d832b19ea324a420c341220d) (ReplayFast.packedGroup 6 0x25147aa8ccb0a1e1d6c60b8c15131e29dc084905b019a3fec22683f100fb01f42de8114889b416c1cb80cd02120f045fd832b1b6a370c2e08b7f015a02ec605844d24061b2c87488a70aee301c2e28744931f0f045fd850f182a3d543ad80a88dab04ac53b465d93ca0f040988bfa896b197425343c1896a27944088a77078204b460743c1902229dc25a89e50b56100c80c8c15180215643bb8a5b14e616dc6028c0b1d32301c26f8599009a10f427a8ad30c46010c8ed86d50781204640889450c2120461ea8b7f07962fdc4088c0f128a263c0f58b21177a42fc0ee83890b5a3c524c7c6a9128a204460783cb07aa0f6460b8c0517ee1c545bf83971426263c6034a138b2e138c8b04811980a2514084918d20320f545bf83971022305c4a2923317ee1c542018c15142630044098e27180d48ce08483cb231912d64a284b521c229da25acc05096a25141a592318ada45bc0288caf0b7a032c3da44b5896a303c7aa84030eb6013460a522f8eb63d5225ac12d13ca04bc8f28bfb0b563054602800b0eba305c38c913112e612d256ec12f17f528b61da86710e2a1d22511c56909310efe1df83b3076a28b21dfca23077e2b72916c75d15e148ae088872507ca0e020e6c5370a5614fc2988617039a120c32050779e2e3b6c1108dea9c7741dc71d819317f141de09f819f17f105860b090770c4d3c963af86bb0e8d361679284711b0948a62388e9a807f0ea4338875f0d7600fa913c3e51b811b2e19586bb0ebe1a9436550e9819e43a2532c6a5065e1b2a52fca5f087a299207ec0fb039203f2908c8f1009a2542537ca6915060a2c53b4a4b87da416a2bcc579242229bc1cd8a4aa4230e641d08a4c8063033c018520f890e320a2bcc39d0af1482e2f787a296ef2e1452783af16ed2e5e0658b968947128c55552038d762c92267c11f099d05960b281ed0d1a1d4243cc6410c7e1b1c43c51f9811204821b6d1f908fa0db477551f99cb63a340fc8e46a3e3157c30a4d159a2a370a8f7cf911d26060c7704fbb87960f4415146dba3de1b7c36d8fbaa3df3f1c36e8fbca3c3066c0c78e389bf71c6490148779bf621dc9054e6d858e39b28ecc2b119f10ad615a82ab058239ba15ace79056a3da28eac0a51fbe0f1c15051d19e62108c39d51bfa03a17d437d51af837244828d5d1ab1d4617a474d51ab8be217ac7e6519d867e1b1c185518d8dc204528bdc0d1061540068008dc2a2db0cf444051638eea10a268ac10d0eea1c7c8da88170d5a3f7c68a42e584160b9208cc28b023240ca674c8bf1182231c40487fd10460d9467482dea2c319c424f8d730e8933a6105841a912f04242d188970ed2149c296852f19d23fea8acc4c510dd453e06c8fe88c2b1cd438387090c2a41a2147c28f206544fe7e18e9303fa3c7a3fdc3890ff544ae188842ea23b17cc383510181b2048a85cc1ef079207c23abc6c30ead10fe254846f087d16e62b385b8a11b12f464744e9897a13a231ac6350c8941e629782f71ce9323e6298c8b0ec2323a80dd01b21193dee24790789ceb02e40bd80370a85387e85c83f68b9b39d42e68f7b058e0ab470f4e75a20239d474882b71cdd39d615782c91ce944066fc8dfd0562380a7bdc5cd1c320ad471745cd85960b141598f7a85eb0bd437981cf06a2073c17a86f30c2a0f5c50e85cd0c7d43ee17c8ccea1cf03cc08a448d8e0612343224f8f80363e3c02447db80d61e7c3ed4ec78bce052a73bc18302952bfe35f80c9020e0e2438a828b15fd01c60678071024133a638c8ce90ea138860c281971d8d38168738e211c0a0abc73b4e21858a0ab471050e79d2638c41598f7ca1c736bc2388faaa197195439a44a5894a1372846cc61193e1d84652501ba036318c3ae8c5aa0371d7c3b18ca09fc3432c0004f8fa31a04da495c92b221a2d8a7b6cac90c462f42740c5e10c1a11cc3144cf999f239d47bd82b91ed933e667c8e91054e3e3a67cc2a5055a3a024cec28b1339029e3ad834b085210bc2b680a72262205c38487070d8a275489e805b1fc1029e3ad834b085215b43568cf9014e03f480d906c99f3439c397875b069610a467c90fb0ba217643298657211a0d2c2b6805b020214d429d80cf194d42363979101069610bc21486b11fc240742998539211a044c8714fe18ada0d2c320827f039a43e47f050fba1ce3fbc87d4cf9821a33e287dd0e70e5e0bfc87d91158b5246ba87dc69511f1439e3ad834b085e1cdc8da871921ce03340448ffaa1cf1d6c1a5842921ce10ba877c3890516050473750e785063f867f083f8a1c344144e744c59086171426246e58ab20cd437250df8aca16e2860c56d0e1142f6014821502c1417601781ad00c140d672c8e7d031a38da3bec109024907860f084608cc31c643b48734815f0fec0578bfc83db19840f640b78efa02da810c6bf0ec222ea438c6bd064621c2562cac506a53b163678758898b131c262851f21bd389e03c91d49c470cf46ac4e07858a0b1c1568e071d8a424c75e4dfb9c46389c1638dfaa03b0d2c68c4fe1869615b40688ff706de1b1c813885120da07348bd830c8cc7198c0f74d178e3e345a58fc3d9198129ee58f835293a7274c53d489b8ad2226a7cac547233935162a88d449f2715248e840578ad6015a7c1c10f1f053d7e33181f288d3155c234481389c2)) (q (ReplayFast.packedGroup 6 0xf0e5ae8559126222943c08d8d09d62ad4188875b0b6e137c49986a50786291c51c86bb0c46010c23d86e6878713ac55a85a1167e188c02183c31695168606285a10d4a0c4435d8469167524ce3ad8a5b16a924c64528d8d0eb616d458148a589d60d645ae8b330ec61d6c7aa8b5689d713ac499893506760d0c5998931114a27943af914f148d27968a78a44926313ac499893506760d041a18b331262229409589c092632ccc3af8930926b24d49178932926b24d4859893287471afc06483a3070a1c544c7c28b161124d6499875b14b629ea499cb57126613ac3ad87190ea61b3c6e089e516661d8c1a9905b126924ce4f28b3312660d344c789bc93cb13ac1a48cc1160513ae3ad89e509d60d1c4968add16072d745ab875d16bd2b764de8b1f15a72d5c53bc12d148513ae53b89e50eb613ac59989e506822d743af89bd166604ac5af83eb148526fe49589be94ef27945998b570ec62d724f2c34d137a0d2428789e4944702cc22649e59666263e0988b56928b25142729046928b2ce42718b34926f04c44e04935825e2912499c93316c21d8c5ad49338ebe1d845ac4931825626fa496ca5b000924ae0958a44917700942388049159a18b2422c22100524094034879f0f9d1ffe5c98bad0ec61d845d8910317651f6e36e8473034e18b20f3c063045212f43ed81e68f6b09048a8474590ce18aa355c1870c1a00a48614693848205e2312c5a30b4e1dea281c5f7088e2c0c83841618c1a058215bc5e30db2189204fc503003e027c34982b70d55131602c84c48dd71aa400b436781a20d9a33ec5690d8e0d0c893457b8be2110433e81368aeb425428a444d889a3e4a263c6c70ada409c84d8708898b15b4263407d80fa0c2687091b106121ffa1f0d15919dd0c2618489cf07c224c488243e187c21cf42b589cf019a16a46ac805b220a46f42ed892f23ea1e041a58a1c87c315d418483e109be1bac8af90e087c31d842ba8309139e02ec0668ffb00ca416c2bd8cef10de131433883e1123e19cc5b4457b939e02fc49b910487c31d84677886f0b8a475c1f0892b221a40cc49645758cba2f6a184c9cf0cba0c2449a9104898f0d340804309939e02ec0668ffb00ca416c1cb85750f6a1d843728309098e24bc8868b66898f416c1ea80a716e10c262ba87b50af61d6c272844f139e02b40668ffb00ca19c43a284c70e22211431783091f291ed63da87ff9176273a3a2c57b0aea139422789cf015a03347fd806520b60e5c3b086e50ce2131c42288490c5e230c7ca87490d3a1ae435f8745179a1e045df47458eb6029c8608345177115ee2ba87b5139e02fc0668ffb00ca416c1cb8be30ec21b945e380a717c115d63da84e5139e02fc05d80cd1ff6019482d83970af6382467785770aea2f8c49b8e43221a21245b688c30e8915ee3da89cf019a3fec032905b072e21bc42185c51c8615ec3ff8745117724f488247ffa0b603347fd89cf01761ed43ff806510de210c72185750af613942a7839716de475c886892b204224f23ffc06510de210c721857b09ca17142a783970ffe22ec1ea892f221922ee2ba857b16ce2dcc3c088bb0d7e2d8a3ffc74517d91ed68d890e08dd7138c5e746e58eba154427286e51c86210c424886f118616bc2bb90588dcb154435d857b0aea22ea36ad1ed2116278a03ec07d17c919760668c5c80fb01f46658bec811f04242e0407d8cba01f48f38937011d197603e8453019a1bac5ef407da032143c5f5807d0daa22fc317808f12661974498407d97b6416c7aa875b0a1e2fac37288c31092114c26f80cd1ff60194084893b17a2113c263867100fa2dba372c6bb072e41643a387150ce22f141f08b6e811f114c2b3808e8dab43a466585a921b6273c05d801712d224f4497909d125919760848f93015a0452267c055002d113642688430a0d10ee31d8a22878343d48814243848619746658c0f01fa1b5453b40fd81fa090c36183c10cba251488289f684870f045fd8243181e10ec1218c0f089a2ef2121cc1707822fec0978a77048630121c7c76107522dd2121c3c117f61d8407e86b90a823fec7f4807900ee0e5c6038b7516fd03f61e08bfb099e303c3ff86e514ee2ef42678c0f07822fec07e8c150ec625143398d5f180a30043d58c0a81fb1b9453b83c117f6251432e80cd1ff603f41c7824315a60d3488287b4848709bc03b8b7e81fb03347fd905b0782090c14380cd0ada251488280fc871f0e3c32e8d5d181615b43728a77019a3fec2678c0f128a19cc0478079180a386c840898e871f19746ae8c0b0ada1b9453b80cd1ff6133c60783c117f625141c78ad30ce6023c03c8077180a386c222886d050e263e600843d1eb90e3e32e8d5d18161b9453b80cd099e303c1a6838f21821ed4600875b015a431c602465d899e197460747ff82622792372c4cf181e1b561e08adc899f0f045fd8bbd089a10ee4f286d5177a10ec44b8c168877143c60a844d13ca168c1e08bfb128a1cf43af86bb0ffe2fdc38f8dc3015a1b841cb83e116fe10ec82c8f250aee19c45328c07181613e413c84cf1542387a21dc50f182a1aec1e08bfb0ebe11344f28329117e230441e88690dca480c34e8c0b23963fe413c843b0cca137c2578c048fff143c60a83c117f61d7c22689e50652251484e88c110d2480c3ff444d8782) (q (ReplayFast.packedGroup 6 0x127c2718597015e2ac426186710a32147c1688afa871f00fc221838f16b62c8c48e8b4b0aa203643c087e91ff63174599886f00ca2d444218c9d167e04c433989c0871f105c01f86bb11462cac58c8b2723ae03643c08afb18ba2ccc1c78b289147228c1cb83b51fd22a6c06c8af8914700fc5ab80af0e2a416446287d70aa21fa458d891501b21e047fd8c5d166601945a086e502622cd433989b68fd302bc50684e309ce1fa458e8917166e1e043398b33026226e23f4c6a918ba0364069890f002d110e35e803f015e105c48d8443114610e448c91151222244c48a87e90aa21c441d88597225e245a451c2d51145246e16a891d1147438445144438aaa105c35e803f0886438401f86bd082e155448d8443815e246488a8911122a1c441d885970885246e16a88a3882e1aa4084803f015e04543898ddd0dc2028c7fd807707e20fec234c00b168d105e35481090b521c7c4b48dc3214a005c0f4c4ff014a206a01fc0af007e07a423484170a1e225c4518b5d12361aa48708b47162632f467a871316a924ae46188490a0d228e35f86bd16c111a601f8b2086671acc39a41e99486143c2d5833282871c640f4403f807e2d7c3b48719028636345998469015e02a452144699146426423448a388d236346658b330a1e26fa234c50f16c100fe01f8469137a228c0958b3305061ddc8dc4333815e0cca1cac5990729228e8eb8a4288d3475c521850f21b611a22c8c1831e8511a6057886116b90cce5ae804d168d00fe23488a3007e2ccc86d89bc807f2c043699019082e15544de8b5308a62ad462484ef066600fc5a7446988d2143c560892b07f62b040578861148511a65608b0116661ddc06f850f14b640045ae8a5b08d21aec0578a31147e28d41979203156644ea234c6bb14b6143c20b859f0b5602bc062804d0b2202b45868469168516460578115233216440858735208a2b767028b0c88d31a94197846895832b0458083910a1e105c1d48b2d16ba1c5435d8e27169e204c5a34ac18f022cca42ac8550f5f031c14587ae9147143c5ae46e7819a048c090863580ee0fc22b9c0cd1b69105e80c8b3a87db0fb454d429b848e09143be40af853602bc3ad85b5167502be0578b5f082e1d7c599875b0536405c297852d0a4e16dc52d8f5508c6105c36985a316aa3a64224863518921b9a20bc41716b90f0e329857321e502be14d80af16661c643ad9017226214b439b8aaf113d02be38c829b082e168c1e1875b07f63d5480b90190a4e14b445190e5113e225c5608f7f048a19fc12b80af16061ccc90d90f315ba17fc0e94b0387863fc456e903903a52b761e18c4908323d0a560c3ef202e14b42978a730a4e296c2d184b50b262b0434485cb0bae194c8a54ac18ba6186c457830c882f42cc14d41e1a076078218cc4171e7d0a6e14d8ac116ae0c641e180a716661d8448e923095a741b41864937879e001a167c7f1059d0a6e14d8b5687771fe47f5429b85362ccc18c8761126d0c1e1dd83b115f50a6e14d82d506320f0c3ad842f08522b045ab89bd060e2c4c18b8ad3165a0fe414589cf146e16b404b8f6a95a70b5468a4307937a0f54569429b84862b74521831907861d6c1e880d9108e0a6c2168127060e407c581919d208a1c1a5b3c2a106152b7656e8b5695830c645814847878e10a218ccb57108e2d9c5ae8b33226e2cb458f8a4308a22c046c682430e320f0c3ad91310e6e2c4c387878d17b20c641458ac096cf2ccc0538b1f16b3290c56ec12d1379211e5ab85a707861d6c3b18b5d0d863704881884714860fac9138add21822c2609889bc95bb2cb4590891b0ec62d741e1875b0e1e2c4c14583131a42042480382ff0262184c68c89bc908f04bc5ab463d908e1b6431e4ac188a23bec10782211e723b2414286cc926b004c00a80dd23e924ce76781991d7d21b68f08d74909f3b046f082211dd50e5621e83948cf32c4449a89b289d713fc27c858b1bb90f0e1e1884f09d62ad43ad8dc10e32440c499834b068a054453d8679050e2ccc4368b1316022c840ad8e351c0e3b0233cc3c312661d6c427856d22061c64361867f0cf22b0438287d50e652b0648d82fe94f7095c66149338eb60f0c427850f0e3224cc19f81431a5e2cca499c75b09d60f0c427834f22061c6489886b1126527961788cc2926b04b45184933a1e61cda427c75b109e21d41e1484f909e2ccc5ab876116bd24c6079900d092d22960988b32909f0f0c1a589bd15a60f0c1a5890316be26f41e1833f16421d6c275884f0785222e21a8e1310e3354c4e7484f818e1afc19f8ab51602246c589815b0776222c42787fd165a23043548611139e07ac38a828b02ea107451b8eb90e92084475e484f8e3e0f2c088838106fe213c015842b214647421e1c931160622944388621078613ac55a875b08a2330458f86cd083a312449a89bd00b611ec4124871878613ac438835081df03d4077854290e324c44388b568d9b05dc66186cd113d21c64988b0322621a74275893307862c7c5808ab516ba15441218a43162621c45609122926b24c456949339262114458149318eb60f0c2758f5506a91b9e55a89bd168e010c21e85a1812a36da1e1c8a5067a26f4589875b114a36341e180ad022a164439b8735160617ec52d844a878722946c683c3160511ee83190530e75) (ReplayFast.packedGroup 6 0x10d44b389891316113c2aa875f073e427435d88c111862314434884912de127c27088130986249c03291d71ff6090c061921d10b61a7427a91cb12f9229644585ab12b6019c47c898913161d7c026896e9117256c8d88ccb11c604ac47c4811826223923dccf1f1eb207e47e146ef80ee43f231ac12f11e9157e81c91ca89cb1e0440840ed8a8e03b21f0c78105ce250a06ec69511ed019e1f0806701ba093c1ad85db002a173c19f83490546251c4858155127a43bc48e40dd922e169c00a80131b1a44c412791b101ba1bba1f0c067114a257c45283e1129e245c46c8971086a2544709910312a624bc3368a2287c3245c2b486c30b4e370488191b113d20fa449a4067914a019c4ad430f8c6a3fa2033c0670d2a23e448189268467166445140678e7a245c28789710bb2175410486710d1e222c47080670b52247c0328233067e03643dc830f0abe15a43ad88df11b613941f042338ce20ed41ad85db002a0a8c46a86bf145a230c3ef88cf0bb20d6c10481f304663c040ad82d9051623344d18f0a923f17641ad820903e6176c00a8dff054623544678f010516234a033c5d50bb20824347835b03e6245c4b88013119602140338ddf119f0774467488b8e7a17542ec82090d1e0d6c4b88671076a245c009888b010a247c2ec820903e61754009817d07f237cc77182211e45247e33885d906b608240f9833f123e039c6f28f0b0442083c768842d1e8d247e338888b0bb20d6c10481f3123e38446e481dd00ce23a248fcdbb1aa5246e67c891b1cda0ad248dccf9057a0ad248bc8a50f4a256a452c8a5122b143c4c148a5914a243e09788f8914b46c445288e30b520fec1ad919f11ff033482d86358c6a3fea455c0cd17d1229628781311305228e21a8e1312ed21561f58dc09087043467041118e3e04422afc55f0d8e47d241ec10d07e5144e2b08512822316a40888ce09067168c4b4481981163fea216c5d500260a0c40c430f8baa004c36380d907a2475c187842d10330a140bc47e9886a325a3dcc6c70b5203648fa47a586961e223d0c4df22be25823a1c6591fd91b961ce8c468b3f08fc58a45638bea21e228fc6c70d9e1dea23bc2c124150c86801856b20dd04ce0e1905281af147c06b83d107aa0f640998b8306422ebc06386bd0ab2389c4508ba50ac6156c2ce8b9b175611dc5d0413381ae0f540998bac8aa71c4c002447789c2113c27a8599087a1e8441e8ffe826704cc3ad85b514b6389c2cf851f07a20f5428788a10a8a16dc26f824317622e8c5d48b99173e031c35f84f5089e10f43d088590c5e20cc40c86d908ed04ce1e583d5171a147c1e883d5072e090c0998b6e8a3f147c1ea89ca81af147c1ea80d7138623441e589c50dca0f441ec87a5139e03f451b90bf138e267423284e31391035e37283cb07aa0f642a987b901ae2dcc5b290330f4a23145b587d70e86283206bc3d907aa0f2c37283d1062e1fa44948b910516273c06b86a901fa28dc3898389000a3da23f4c3d507961b943dc83970d7e04cc49186a90f4a273c06b8713015a00145c4842f0b2a29943ba8b8e8f731d6c37283d507b21ee421787e910aa210c8d3485587aa0f645da88438692035a3f4c75d17651ee637287a5850a035a3a1c4df09c6249c2328ba28dcb0f44121451f819a147c1a590dd0f12441228fc0cd07a20f541ec83970a3e2e0c5c089211ff6317433987a500ca2dec5bc86e516f9147e28f834701ad147e3c49105220e035a190cbb50a1e2eba0bacd67031638e206bc0d707aa0e3c2e788ff02a60f541e58923002a176c7dd90ef123d035e870851f0d7e0b541ea86a902ea04241e5838f0b52035c4e28ab90642273c0f59097029e2d946ee84eb015a28dc5c38b89215e028c2cc91f9104a2a7c3a1906500191d0e1b68a63056227b45568b8f0dea1be421740d7939e04240a782d507aa0f2c1c78a3701ae07ac5b78389051639bc77e81f523f23cea28fc3cb07aa0f641c782d5157e2e444e78b73146e0e241458141029e39ba28ccd23213e07ba20bc5a900ee42947298a0b0506105c2c5852f0a8239d42e8861b03e2098a20bc077214a0a0c12e88ab04c90e3e58f80fc860f07448a081d885cf0ec4099c6bf10aa40ca07ecb5f071e03f43a18307007e02bc35f83b1206623043fe8133123243843f44133815e045c20b830905ce04cc48a90e1136d0b9e48b90e1137104ce2cb828b206623143eb88c3109223043fe83b10d7e138c24f8cb71ae6147428c8feb05c60b9c2618133062a44d43c187b886130c244d94417815e40cc46287d711821ff41d886bf0aa61ebc5878cb716190c1e20b803f165624445988b27165243844da851f072e2a6c183451f8d7e02bc5ba851f15f51d0e07e84170d52317403c80d30efa0e5c42187431222005a421cc5d01a61aa448e80168e873174066803f015e1afc81988c10ffa1d0c3f4c9bb0f5e2c423a1c7430b2e2d1a3a1cc5d01a6033429f80790d521d0c46780168e8702bc81988c50fae154c2d784df09ae110e21c801681fb110c07e451f92062292221c03f16be2d5c06c8ffb00ca1e045998c5d23ae1aa401f80af08862d2448a8afd168215d43388b4307c225143398131136d110e06c8fe9072e3fec0328c5d23ae105c5a780af09c6110c421884910de230c506851b16ea1d0c38a8afa8887)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221633685890a661d44654819b15e91e8e13a8ce5036a34140bf81b30947182c313412381d60cda048c66d0b0e14c40488123025233dc13a8ce5094634140ce860b0f4622140d9840d157522160ce86278bce246c27c86268f47128c682860b033a179c48d827519ca13e433887a30366189e65480191d8e1f1443386270c521b7423184711a16444467f47a3833a2bb2251c12904ea339430c81b5000e32a40cd9174881f04a467b827519ca103c25187a30c3206d40038ca903362aec3388ade8f471d6c18885330a4e341438686df18aa2e52251c66d0b0e14c4048c4dd01221352091c66d123609d467283110b0e14c42998527024633ec2108d0d0946137480f8d050e1a179c0ce86df0c16189c579888503661ef43d18ca88947048c67d84211a1a09d467283110b1614cc29a85270946048406b901f0ce2341438686df1919128e39e812909462952091c1290b16162429a83970702048c54183b514a904a61418cf704ea339411e8cfb07fa162c29a823f025232d4492c11b151d0da667d83fd062214cc29a8cf106160d7416b8bf0867314d4293809302010c1e654801919da065448d8311027e076419c8d0706d2080c3e183070f2e008c022433984ea339430c8019123613e48d685f319fe17c40a587c10f8620143cb833900021b4c64a4307832a0c4409f81450f821ef440287e3066e09cc16a8209060d248e2318471088a33fa490cd05062214cc2938d0b0e161b745654309826204bc1848a3084eb09d448dc2b919ed09d613a82d919e213f416a891a84eb33dc49087c1100a060c27c84ff081a09d419b8cbf01be030213ac40d04e924860c184f9124213e42f885eb19fe46b468349219cee051c0108cff235a247e3e88cf6923713fc14f402d89f613fc01647d1840e07ec68346758a4e352a274c4a909d1183e30791350fa219d248cc1e50089245e25e91350f9e1e7c035437586ea402243bc5c90b961a1a425c4f90b250b0e1f7922507e90b062e682bd05d20d4215ec877057a0b0c6fe82c11c5d0ad642582b519f1212e8ec891a857b21dc16182b9057a380a1bac6c70d860fda1b9c37506e51ed60d987b489d310fc237882b109613a2485c677220524262388dbc888311c4220490597ca050457848e78a8241e2472c725186521c62bc8b768bdb0ebc57f45e9804221c204fc5ed013d0e8e18983a28af700842bd41658d9e059221fc5e9087d237e36191be81db165c07641e383f2078a23bc19b08ed08ce2cb823291bb095c4f248d7a386019a468d1c500cd233e1258b150ba23fb22a5c4e123b512862a584a0919b014c5fa43df87560f7a465d17102fa00dc81d48a58c3206ec49b8cce91471b1430c8d1890e317c460481368f6b00bc3da4833a35a25d4892481384b241d20f1c20f00c6078a2c8c1411aca39f40c98e368323204c2c89035031206447314813902624cc0ca819d1d85204e71b8e35034638f22c8c181030e16423f5c5eb1e791fa63888af284eb039c19b415f84ea417c0af43cb879601e401547a5869615b487c47a1a45e2182042c04d12d9019e3d28067010a1b4c3d083fb111621823d0c7a100cd1e9641987e88f431a544ad41118a5a227a033c067129a044447c468f8ce20ea43a344c38fd6150444c43db902623c21b3c13111e103761a390fe810b22943d28067129602143d08986810b1e94042895510e20372042c73d0f4a21c447b8067129626244b885d90baa004c1d58367114625a4042850109850d9e4a18939062600542ed829f021a0fec39e85cf1232055c1c5871f12d20dfc1c18d2b199a0fdc11b86f71a3d02161b38925010a1a3c8cb43678d8e0f6c8cf8367068a34b4484832712712296287898890e3019c4c487a50a1e04444a548438262235a3d2c7e90222262447c812f12b604b43d288e290330f2471448138262232a401c33f078e458a3f4c06712991e8639285a710851e26097895c8987043400a8ddc80cf130c34a80668dd3176c2e786b72261143678a8eef040239321ecc777114216dc297881880cf23e41ec91b109861e04033850d06aa1ba2388d22d15e91ba612784c28a1b130c286843510e21f6488a872f06b600542e78013050a093c8d089a302ae03f41c4836c8a1b130c033835b0dd21434002824e8a1b0a1429788030bb23fa41ea81f3002a176c3c082a30b9e44548a2824f0a1a03f44d1866b02ae298c55682b106d91ba63c08355049d0f661ad80150bb6130c3c082a30b52019c21a85cf192e416c06683d90f12481c00280f502aa1adc2e688128987019c26186e92382260a374c7e90e2215444ad8763098625c443086e90f4232dc4b747a190de171484e813110211ba62a88763086a325c02d87a1237a1884409832b114a21cc43486e30dd21a9435e8940914b2834677896a902701f447547e98e22256c3b184c300ce25c4098812f0fd2232c40891d70e2a0e7c4688a1311b9204646591b111cd1fa62b591e312091cae80b872b2229130e4ad80670986204c45289850fd22042452c813086a325c4ad84c3130625c4033888b0aa2229465b813111b9229643785c5213a04c4473812f2362232a445c88b1311204e261895b0e22204c445c7631305204e261871112ce260c4be896f0f5624ea388c0671311155609888e28987256c44588a5222a1c4403389710b3a) (ReplayFast.packedGroup 6 0x13ee27d89a7134a26ba27dc4fb159e0c9457144fb863a269456a41e5808a07948aa44b98bce067c7ee44a3975a2e4c3b18bb0881f15a4249440b80ce1a2425c868483c707e4107877f03c50ffe1b680ae87fb1c8439187c70d91035639087250d9e0354613861b02f2004406d8b6687670af481882b486e30ebc1d98b6284ef09dc6ba407180e2005a1aec6451f110cde0688e22862f2b441458ad8860f0a2c4f3427784ee3b6a16bccaf01f50a8611082291dbd09de0cf8e3883434734033418980b20a040ec416389de02820afc28b1ed103a610e8276818333440ca8d288123063413a404b85e20954659402d835a001a010ccf70b16162427e84ff01220e041c1829f05aa0bec17483c719ca012c6768cf3081606240108cc5206e341c10280c1038e00b46828cb50c1a08540af40c1809633b4679840b09f213fc6548133018232fc07482bb13a104ce29a85270201024667b804b19da13f427f85330a6a0a84678816319f60ffc1ae8133012233cc18582a505ae2eda048cca9004233140258ced09f20b1c6828337034a024456b80051831058e27e84ff0542058c6788cf7004233142998535026632a40d08cf3061a0a941fe82b1835e412a0d0c021198a40dc68382d5009633b416382f11a0a33940d285e10122009c30690a1216d058e27e84ff054233c467b8021198a13e40d082a5055e0ac40b18cf3197e0c5c68541a189fa13fc1508cf1026632a40108cc5034233cc1b882c7838a412a0d0c13319520084662804b19da0684163904b060d0b1e67b804b19da04cc0108cc5206e341c10283fd035e339416c82c687fb32a40108cc506e334140488bd1066f13e429885270c0a125a099c04b19da33dc0108cc5206e341c10281c7005a341465a8337026633cc20581a306e206b4672860d042a0b640af4371809633b468281a300423314829892082670084662858902661ce219bc021198a0a940b181c319e50c5e060834d11210c1e682803d004233142988527208233fc24b847115850b1e1528b0482c7008466282b120a6342a025c021198a40e41638021198a14cc2938d0b060e05fc0d481bd038233946798d050e16178c36e900b1a0a183465480270a62149c67f8497003611c431588831112419c3cb816300960c5c5e943078042053c66242c7804229fc66242758c1a42f20a2c5e7030e05120ddc27d026200020a2c60d0c5104a610b89cc8247184c0dd4021804204a429380970b65024627c8922804309d46548019012200842f7869d0252162427c8cf70e720b1c8d6814b19fe1f0c04b80890f2e340465a846f22e50246183817f028a048c094809119e6162429986ff0ef60a1c8f98ce5030a024c65443079a0a067c6548275812604a20a3c2f122f90516010869d0b121cd2091c0210d3a04a40488cf30b12108c39a402182520084091809119e6342c0a28d0509f217ec27e86b70da646b467f8089012632d4654819f1175008648f8020828b13f427c85f50df21ada010cd0b0252024467980af1a1a108c37b8d070bd613f427c86b70bea180401f8d05028a33fc0108d050252024467980af1a1a108c59985310a4e2ad47ee81c903621f0c654849719ca1e5c2388027167204c40254145812233cc2c5817f033e0d648738ca8825333b40948d05033233dc10084f9012233cc55a800508222cca094ccf7040202bc686809119e613f427c86ff025233940c08ab5039e00146548b3300320ffc67d81451a12085c4e687c90f7a3f7485385df0d6e342a0a2c74f007e1dea094ccf704020244679858b0b1206e455a81971952333c17882eb19f60e0467882ad06ba2c1a048c27519ca246c67b809119da102c1008195025205143e087bd100a1f8c1398209028e32d410c8cfb16662ad44528ca901d60c1a0ddc4fd09f617cc89641478c3233dc676840b06e22c5416a81bb066e03ac6544145812233b40ca8cf70402246c0a28147024617ac6834129812233b40ca891b19ee080468285e7028e1ef43f1840b04f9048e27c8021235a33fa048c0910b0e14c461e409184ea33940488d090c3604a42c4812306d31cdc3298688824709d467280911a121ed4654819b0032186c0948cf71236162c2c484fd09fe1a2c344874f0ca633ec1c087d107fa05143e088050ed60da415182d50245024613a8ce50f46024480f859f1a0a18240ce808d0c4d02463d1840f012219b40948cf704ea33942c38531196a137439f8d050c32001c654819b09451cfe29885870cda137465a87a3081e02440948cf7033a128e2068d10881f103c048866d0252246c13a8ce50b161624299842119f61d641c0811b196a407c682819d050a045c1df8ab6881f0244336812904ea339418885870a6214d42938d0d09461cfc67d840f0fce06d480f88a5196a13746548101033603ac4b247e78a4e3434251840f062214cc682870d033a1b7c1428af28947128c13a8ce5036a2212251c66d0b1214cc3a88d0d0622149c682870d0dbe3292048c0910f46249c654819b15ea249c654819b0f4619b4094827519ca16242518d0519b61f9c51544a3924e32a40cd84a2924f02443d188850cda04a467b827519ca1624299800722fa1864682819d15ea1d643f38421081a2892442c66d025209d467283110b1214cc2938d0d0ea2221400386191a0a1c340ce86df15ed)) (q (ReplayFast.packedGroup 6 0x3ac04c8dae86d30a0c90289bf1eb10b9680b85b5125a12344e342d9854603fc16c82e506d228546508c3f04860dae1738be486d30f3c19f842885cb2eb43d18f1f187e07745ab42d985b20b94141842b079e27e450b8ca3188230441738be685cb26645408aa705ca29d46188a2914ce124452042e585ce299a16ccaa3193e01346408c2d173a1aec083836b16890a8e151866122b617ec8798110854703fc898915b0bf60b6415190f322050a8e898869d22b633046c68451132e280463f8b9d18060a8c3c68f1e85b3456c22885c68547031c1cb832515221af47c888a7083a1fe41728f5881ff3d5415182d90e22351c6a483690ada2a8c6218fa107e603448cf86c7127a409c1a285430d5a1ac430b82ff20d21cdc83288af18d60c343208171090616f407f43699546218464f42a399960a8c2b68317a2061b0c38c87371c1643ca151c2d90e32351c6a487370e6a17ec807866b21e64194912810b05463df41b4886114d90b6616c83770696436c3908429085e0fe413f823d0bbe11ec7be91ef062d0dde4e2899486d3299c5408a75053a1f2a16cd0db1a8e330438c84511b1a26544e286c311be440c37d86ad0ada1e1c1a5870f06ee3e447be88cb1dc20b644a1890b06d1271686d8c7d132f013464f4995a1b62a8a2e3ca53150229043c685c6932726544cb843d132515962da8a5b202e11142b28fab13fe281421e8a10938716d452d9017088a15947d58c4d18a210f462c46e5938a270c3728c62938f191c7de49c5951e2aac1cf8a8293870eac1db8c20938304ac50c49bf933e00142da9017080616dc2468fbd0c8e483c0268af3034a06640c68daf1d26417477047b19ebe1ec2388c3f50e223e824ddca89151526e67fc873923ee0db24d8c5fd1361228e0c58e3e85c3076490d836c816b0b8405a44c79146131a4dbce8d054e3dda4d9cc4b087a313a4d8d0650cd5124623d8490935f314c3388b92934f2dbc3388bda934b05b40ea499d9b163d3c2378f4c8c7b019c03c88d68a0f1b747a842d385a618f4283451d8a3a229a4c7c3a9073e29323c5c31f0f1648723ecc769155513f62ad87d909fa413c2fb81d482331c5408c497d88fa3f62288c52f0a210cc61fd833089d3006c27444418bca110220bc3d5082d239e29a88e692ef064c7404975933e3a62088c769022112e600c84b8887f006c21f48df8ede237a1d7c3af131d0eb61d68ce892e31acc8f8496f821a345a498c0f5126125ae21a86a282330ec408c49698d8627da20bd1d7082d211603188448d57179c3554967807a38ea4b2c0b314c902a61fd80a89257134c24c460f897a08b4307455fa016157a347c67112561a3a16bc0cd05ad119e21b843912650ff61fe846692c33e3478182291bc5257606d816d061914462a0851103721c120adc243175a056c578469189ae019a03fc0670d2100c606685a900fe00c400b49538c5a2b3400049518d8e45ea403c0b50619033e06780510201146e52f8a608063146c01843e787ce4402384c70921361c3228ec7f9100e14723f6c5fd092911866f087ed1dd5032e00880cb08c11fbe2e989508f8f1a0c03387c68a3b0b7c10583648a37162c09043bb851621fc3fa87ef0a3a146c1dd47f78fee30fa4a8c5d70d11253e21e8a948273419c09c494d83023a22429c56b00b6214a4a3c4e718d9251664d8c890ce22ea24a0c58d0b1e0dfa39fc58d0e690df60838715076e0df2390c0d1067a15b47fb86c706de1dd480e870920da1cfc390493d868a1b1c860493b80b6474a385c7751b3513ee13684fa8c0717e4301870a926f19bc26a49299252326a164c2bb059218e2499c4dd00cd24a63b08c568bdf016c2f7430584aa2c52181c72706e50786181830503c1249e6d78e93033e3ef2491c2ff0e7524866128c1f0eba308a3e8c1f51e391f266fb82c91cd1143628687d103f61f223e8c7d11d11247e1a391068867016c2b590b523ca10ca48dd037117740e439d4883804a220c444879b0f2e01a4096804684eb063410a878f04e922de00c88a5804e18345dd48919b1607ec6be488590e20acc5f748719c2a07d470748519e3608746ed4805803622ea3f3c88704f51f4628681f71cc11f2678a81f51e9d135665884d5243e3d6226aceb503ee39aa23ec43708721354033436d86da11f43e481f7040a39423e4ce6503fe390223ec36d08fa081c6ea47c18f4e47dc39b47b5838610ba3d1c78d03da1cda3bfc77f1cf23c0c0fa8f3e8eff1dfc77482011c891dfe0fd81f71cb11abe38d86af0e691d664a28b4d1682139c59b47499c6638d40fb8e388c9f193c75d81f51d81193e10081fb1d6d079e32781e68e231c445c58a53076a2a9a3a0c2151d751cfe452830c8e4315b442880d106de41b48ce471197162a0237bc6751141039e37b80e501ce35fa37bcd5b01d638321b5c71503ba0ed41b5913a8d93194c4d8462b93be07c2313c619000e189a088c111202d189e0688ff720061912304c5d320f90dee1bd90c50701035606a88b6877f0efc50f45f595e6330438845ef8ad642b21bec4d509ae19b4032837d0e91177e14e870f0d3243022cfc5770e8115e638c87670e6d13ee1388abc862f0c5c56343b98af221c427d83ad077229f227dcce714e10cc627d89a50661161e7868f0f0db23c1a198c3310636279a27ec4472395) (ReplayFast.packedGroup 6 0x6640cb8da882eb05d40cb81811ae906ee76b860f1bcd06563a8861d02f9052621b89328133026400040ab88e202aa09dc46308de22d47d340e98c32018204cc14d07fd018689e880080ab09ec3f2879521d9011e0758de2804703cc885400f84ae102a000c0990002008c049800e804740dc7ac800f1d2602540438df10046118c02e80470faa3ef40cc806109aa2ad2023c05d010e37c47da8e931eb23f147fe84bd008e3ef40cc8aec808f11f402a8e931eb2351c6a48483091e03a40ca81811f223b8487d91af111a150a011c00f010e37c404a8fb51d263d648928fab008e1f547de819908da018478f84d5041e008a030c66f047208243558ee0808f021c6f88e931eb2351c6a48fc500c23ef40cc804721ca1e9a030c47d1d263d64074817f032a06047c88ee1005e333c00b8061200a0bac07991ec81d317cc7e280871be24354023cf591e3e1354773402382761ef48a4400fa06e003c6d78e93003203a47da80231f7a249c23985e7011237c401280490f261e643de882910ce052c0238fab0bfa43cc14d404788e61104314862d0c161a947e28aaf1f8d008e0748fb51b5e3a4c00c800f1a8e35242f990f3001a43547e2847d0cae419478f810b022638c40728089002e37c426c8023097a08a40318e1b00d6118c3ce8795008d03a604b800fa06e003a055c01b0bca02468b98acd228d003e6a38d49001e05240488495086a46b42fe88330a7e116422d84d3200a42544d0906501561a5c2ee409182923ef46d78e930032003c7da84731eb2065c2f388a51dc244947d5809101d237c43a184d48293003c2f981c9029217cc7da866b21e6195c88c81ba8393003c7498daf1a8e352445a8fab01d2135433787a7021a1c7c2c980a10e4d03a62f88fb503923d640cb80190b56244c3ac846505b604bc51c400f9b5e3d6474981970032022c6f8800f1f7a179c04885fd224a118c8b990f305461e62048ce930bce36bc0128f59032e00647d590e322e63e3c3c8879909aa419c4338091228e3b8411c8fc4801f3a4c7ac85f3205a19ac8798fab0cb23f142f88f1f09aa1eec29140018002024c00740d385f2150a007c001001e0b647e180951f6a071c7de80e900ba41040698aea81d3413c7d584a918ed003e7ac80011f86351c6a48e930406003c0bf8195033206047c88fbd1dc2122c0178ccf21f63eac17582f7012a3ed42548f7b00c203cc56e400f9f863d6474982030002026404a8ab51f6a017459d84e7168d0006000800f01d20b660bf814e81d341446d78fc301d2025c0f1c495086a18142ae8ce30e2503a604b80891f6a37c401280e8801f00046d780991eb2003c0bf81a520963ef2007c00f0f7205368da87c081d3413c0e48fab003639cc21f400f9b5e3f0c00780e91f6a053424a86050aba126c0ddcb4709c62d3a074cfc31f7a17847ac81bb08c6022c6f88eb103c63b8478f82391f8a451c44380e883773ef482790e31675053682781c91f5612a459a400f858e10bc7a08b32800336bc7e180991d26003c7ac814d0032080c0cb87eb0f861e5c23185eb037600020a6cdaf001e0532155c0eb0001053604c8e931eb2065c7e182030fd61f0c3cb87bd0fc605347ac8203032e1fac3e187970bd6006404c808b1be2009402281bb82620b6a0a6cf591f6a07240dd400f9d2636bc7e18d471a92003c0fe8f1f029a0614155414d9f863a4c00781fd1e3e36bc0a6846303fa3c7c11d8fc50032351c6a480891be20094024879120ce44d4155cee1046a040a0a6c14d0476137c0e4847d05563eac22384450b9607bc57388cd0e250aae0e48fc30952319a007c00f029b025c7da400f9d2636bc6a484df029a3eac007817f124e06140cd88b50bee122423f8ee11f2247a430c88e71b2e1bcc31f400f8bd636bc00c87eb0f861f143cb8867055617242fb86011f7a3f1c23989770c521f6c0248ee10c163e440118fc5001e1a4a155cdaf088e118c0248025011237c20a6ce930bd636bc00c8d471a9211bc254843f0bd220b40bf8927030a066c44a87c31dc23e44334814d0c323f14473824119b605e417580390ac620d2151c8670537451c7e241c988e611bc7de88b51f550526335865909a904d63798e748133026407fcd471a924392069c4a91f55026604c810901a6405c2db852f01160482069c09902120aac06980670d52052409a80ff21760c3a07fcfb50212052403383ed18b631f464584e118de03fc04492191eb103fe1f681171ff643f422a853f01fe024c21d828682930f9c0a482d8826b034c04c8067217d03fe23180ff02fe01746d7813501d60a8a09ac4c10269034e04c86a918ba01e429f80d30886135c4c190be828b0a6c26e400f82fe072c0e481bd03623ef46d78e931dc2179c79e800f02890b666458ca10d163f143388bac85572c7c15584e5187e32841b58a1485570b643c0838d0f4a0d2c51b807d1f2210bc7be82a705563a4c7e381bf20a50b960058c9e85b331f48898c9e81ff0cc41ab8f90813303fc04c82d906d20ddc09582e486ef21844e1436994b616d42248fab152e253c54e42e590c2159216ccaa3142a04ac62d42a386a63e4204cc2d90a1e0b6415180ff01320da42da90170ab611147d58a7312ea1a2c3228fc51f7a2514907804d087a31ca04cc5b5202e156c2228fab13ae0b947c892051326))) (q (q (ReplayFast.packedGroup 6 0x150429e88650cd641943898525007500ce001805f0292087c217833b010e075400286af143a0184045847d015e3fbc3898cc7243600cc8e4421f841609848d4405f8292000c03084432036022c04385a706d61c6444f81d503a21e14912852d0a8214f490084930e6a0d4c806805e82eb0f5c12f414980060a14140821f0ffd0236356887a800702341508003157a082c04581750445000e150808d02920fec10482610116021c27285f704e61f943c1817500063b640948fb08bef05d47a744e582ea1432241ccd11a2607d401042f58bf64472150c08d02920a0c55e821f81120a820bac5ad15e102360468175012a021c17a820b04c2120a046c1490506023424184e4811b0a8410f808d083a18c22f8c9eb143112a617f8614891f432c33541498292159488185da82930524221808702e9110e10582610ffd0bd67a7894d1db108fe2218ec1186e3d420bac23f02ea3b020e6c2ff21a5052604482a10ffe018413385e9095232ec6ec8cb91b9e183c0c181871aae378c6f582f50be607340a48645003a406c247861705f203c41ab4149997232ec381854301e205222f4c56502c2176e5708af10ec62bca2b2cae115e21d8457a44a98952089e04982268953018424880930952159425e84e48acb159464744e5812e13922b2c1611bf513960498564892317cc909918a891317e40adc15b19b5051e3f48461039210ac2178249028d118630c8bd4849b186c12681de8423084423041c98392396c6c5819f1ea1030612b842a816b02d40608d12889320146f4415b8c3245e401c815a885b1b3c36643698b5a17c2179c2170f1e04a20e7c1cf085d091e1238d6685673cec1598e5a848f04dc6d2420b8416213a11fc1750892396a117cc85189e1d8463e4161a20609146e0415b806e21e20a4c2f3069d03561e980d481d31a5c45781148133176c21c87c702910186030809920a2000407481bd050a0da481c870681d3053c030c099012e058403080990506056c0308161013200041418089085a024c142822f015e1cec39b86b30d620534074858d20e211ec2f5852309b2125470d847318dd08be0008099186a46a407487e902e708bc20e85de82c3026404b800106d21b4c030809902c20a1c0bf81b5036206cc21d870721020224057814d09ca17dc29188050bd5056e30d815a82c300041b480610132090411e8235047e11f43ab91b50e761cdc35986b10b1a3bfc40084d90c3205cc123824302c23ebc23d91ab1f461224049849082c3386c3fb861118b62f9455183a31941056e61a87370cb61a1a030c099012602640308285012e000405785e902c20534232847b0b5a056c578833f0c6118067818f8b03fa39e22f4c099050601822b2c6011b4d058604c8097013246d439b871d03e230d403080010112024c1418285015e46a423d84650bd617a42d6818515e1018604c809701320184143817f000215941b486d30112024c057814d02c211ea111ced91e2a088c7d845658132018414385650c66022461a87370e3a235c49140618132025c03046318c6221b476646318c6206148f08e788c63359c0c18d988acb0da400044a99dbe3a3c0c28dac80c302641408099000205342548061048f30d439d901b0d663bfc049849480c305342548001013230d439b871d203616343188061048e435c3424061800230d480d863108fa0182254c001013202bc232847b012617ac2d684a90bee420439d44a988de319457284a90ac910ee6ce843a8c3b1b6c5fe460f9b9e06146ec46019d12061476c42779d1e07f478d422f84ee3ee46f5822f1f3512464478893208640fc24886011c8e3c5c0cf81368c03180425c8e8f2026373a300cfb9202637aa248c4911b5912262448ff51e3517de23f8fa6844308847d284731b490886236846f1b51058623285230bee139411081608bef17842f38e8c8a47148c7db422188ca139483b85e90442179c6c08473116d17c67d68e89033e369a2f5cd671b5607f46c042a9854e39bc1548dfc854f0a9c15f8e188bd3391c71c82211b9d11ee23d8fae8bbf177c7458d67034e39e22efc5df033606746d445df9f12067c6cc45c79f723c5c1148dea8acb061474645639e223a140fe8f9c84ef09dc0cf8dad1aae08bc6d142779d1e373c1178e84844f089c13b4533a0ae05da0f6cd6b03da1d52232c4651db9148e74581fd1e2d089e11381870326359a272cded0983373c0fe8dda8937179c0cf91a3097112466c090131aad122e36382f10e1908ae6c08dad0452355a113ce8b1b52061476d421f8456089c76f821f1e3508ae7888f9f04463b52113c22b044e3aea244c64b0cce20e42f58e8a890716b45d642a185423b7c75d82291bb10a8624182a1044637ba241cf1b045a376a23fce8703fa3c4a23dcf1503fa3a22232ce3903fa3aea0b0c02902c1116661b8160889306146c54295835a06ac14a42b385663852221c4430302063474544439c72066476d442789ce3e8a205caa11ff50fa68b58d3284170fa46ed820b1bb10a5614a842687ff096c21543e9841e1d021d7c47122e50e364ad898b0ec2260a1bbc5b50c890dae29985890ea10da661a901a866303241d742f987d236c216dcdfb2035026648d80988547192c30741358c321c0c09a421190a208441078dee8537080c7db41c98392359c0d28e8a8393) (ReplayFast.packedGroup 6 0xc06e8007012e024c150800f006e418c1438229049a00e43f48173235100e6030800301ba001c0078287012e024c150803720c600e48138dff067e091a01ccfef02ed00de30c85f322f2336c32090d900720a1c207833f12e246b2007c007012e0a84049806101ba418c0018241047a0a0c45e85e9001e0da46508c5b08162a8c1d58f9b1b46067c742400f80c2001c1418003048208f445e901b011a025c150809301ba18642f98641092241a42ee81750cae003c0b88ff709d6329a007c569017209fc20784f92359001e06e8003001e00dc1158037001e018406e90630006194c30d8689000e05e400980b5039203042ed81b30be90306329861b044e23746e040b58ca617cc0e7403780c2003c33780dd20c6000c46b816b04221ffc55e91a9006e07248be833f085d00de30c85f322f2336c3208037067e1b1c2b480b4801f018406e90630182169c00184510e323894007836b05f2440c44f85db05b614b40e4802f2411003e38c8451000601843298257001e37043a9913d0bb61b3c8c281c8818302bc03080dd20c6000c12d80c103a6406c3f481470392098c01783cf0529074e00180dd015e096c060806120c6074c2b281c91fde00bc1398ff302f6122c13141d380c246dc00180dd015e096c060870b0486105c030906304c60f240e981c9056700bc14acfef02f5074e57a8adb14562b2435f871522560cc2060c00304ae074c001861b00c2194c342825704720374057825b20c602340608565039200bc04a91811fe60a843638e0b0cf5096e03090630c3217cc32084610ad2023412d84670bba41a432c86570906331c13f8171194d09fe30c8e750dda432a12dc5f30c32194c0e7868483a710ac80d41cf8b4a186c87887d303a6239c0e7424d850608aa123c5df0a4908ae216889e8453186c32982410d0e363466141d389da15a415084a8839f00743e981230de61c0c84341b38c3629ec12b907e81bb000c06e81b5012e074c14080610cde0a143ff85c70362258436f82a103663fbc0e7901b0b4e0dac45e871921ca102c16141cf8b8e08ac150817f00c20bd46ce843b044e111c25281cf041611220e7c1cf1f51074e06e828100060184329861b03a61a1a0e7cde704523c4a0e6cd8103ea359a0dbce8705663d3209bd03f1056091c09b84b91d0e049e00d844081bb049c0e7836b08ce169c001806122061c6444f88bd0a5a14f405780dd04b605a412481cd037206ac0db824d0bfa17ec24b873f09ba13cc105850c84b7128c3378210839b03740308003024e073c23380af0e32489445e910306d6169c0b48249039a09363358657194d07362ff913d0bf6073206ec0610006049c0e7889f0a5a1c64712883108a22c7c06e878d04222eb452a812d1395003e30d8683001d073e03081cf024d07360c4861d0efd049e0308003024e235c0b5866f04221ffc8d991a882d7194c30d88770c121772093c00300c205a4057812708ce40dc0b586590cae19546638483194d05ae030800302d6049c0e6901b08ce059c17f8511102e0c3c3d383f304c50736001812708ce05a42a9842e824f000c12b842b071a000c0b580610ca61a1412b824d039a10ac80d90d1011a02bc663848302ce0bfc31b85110e7e44941138e130622049c4b1825b0832318c6108a8f179617b4121425b9bc23d2c7a689d3023626ea113c2ff0e0d07360d785ff02d6194c14a81cd2035082e70d8c6f18fa138464540538216164a001c00300a6074e03081cf8e322abc39a405380c2089c105825b08b2014c1ff827f010e073a029c2270416096c03083ff010e014c22c8061044e082c12d81d3069a123c1a183ff038608241c686d308861154275827321ca0fcc12e448f812a0184113825b04160ffa0e9c25b0416089c0e9806088b3082c02991b3044d096e1058053044e46cc03080030ca6014c12d822684ff2ecc5d687611725096e046825a83a740dc0e9420b80060184329820b08b107361c681cc84b70e3431b420b8502089a029c25b2036089c13f87b500a5073e337820a80a7406c113825b039e074c13f800300c2001487985cf00a61c4a0e7c27f04b6406c0e7822684ff096c113800300c209fc1ffd03703a909fe32986c90c261a148fd921a84b7000c113901b04fe018411fc65308b1089e03090630a82123c11384e5000601841ff823f085e10ac1a5825b0d1601e429245f79f5a369c2388fa287ff0ffc3644541891e089c0018061206e1594329823f0d92184c03d8684891f123c2b284e5044e0184217842b0696347410580d70a4b30ac578448f8a82089c2928060844f01840018653091e15040309063044e15922a0c0610faa000a272c061000643c43f484e50a4b418c11f44e5a036194c247c28308b33fbc34341379d1604dc7d2444399d6334c69c8cbb0052179c22c4319821220f2159c1f51e250a8621b84390d21000e001806104e71e9c111c6590cd617ec40b421f88320c620bacd431a6e423465d41499116256a019d03700c1000e030903700c2000c0a480332366110c04381d503a21e1402fc6f9091e0182019c0030292087c04381d50116017c019842f134600140ba8c2710621c6444f86af0a5a14f414e87350286124c80680af0566143444285ad1c723a3c10b8bac843f000c02f8149006610bc002836b0b4e0184233889f0a5a)) (q (ReplayFast.packedGroup 6 0x1cf407e807b05920474599918f007d056651d80ed147101ee03d82c9023a2ccc01f859507be23a46e180ad14621b2c522815907be0b2403d8dc3023a1cf4474871f172e02ec056810d007e02bc43e8017045628ec1ca807f218e420c1bf8a39049247aa03dc3df023a2ccc0ed807b059200fc2a380af148a42744608869052228c20edc2c907be28d203dc2c9023a2ccc39e803f026201ec51a8911136a23fc882836e80f70474599803f02620b2439e807b01fa263203dc2c907be23a4518807b146605661a2923080f704745998385073e1c54164873d015e0b542e186bf06260a2c08c83f3117e230446188c7075a15f440487fd1092208c51783651fd60b7c20d81db0a420564134825d04be019403d866d099228f2164c11d166604bc01f42918d762cba08ec11d07762cea08ec11d066e0b444de40b18d76151c38a8107076e0a4445f88c1101218bc43480b1164a0b2489c42d1879e04743c08a42823b0b4416e886f04861cf407e8a430b8a1ecc35f803f0a8e13d42cd80af01920ef42df88590e8e15fc336811d00ca12fc9098b4e85a30b74439886904860b441dd80af05f22cf42508b0a85bb00fc1be812d05a2151c01f80af14862d1c1e582dc86fb0eec4de803f0a8e14040578b3b10a62d1c16eccb7169d0b46121803f0a8e165427a873d0b3602bc35f837d165a40cc1d888c505a20b7407e8a4286fb00fc2a38595015e0df42d7886f0b8a40cc596437d877600fc2ca84f50b3602bc26f8b3b165a2d3c8198457117e0e3c38a86bf06f90b7616e80c9020e047425d885a86fb032408384ab06f908a603c822887bf1cf407e438f871e290a1ddc3bb015e00fc05690c7168d0eee1dd8b5d007e151c2ca80af168e139c21e80ed0b5e1a744398837139e290c1e789bd0ada0d2c84243cf825a00fa1ddc3fb007e16ac0578468807f00fc5ab43b59c4e01dc033840a872b1c7c4fd422b87ee08aa1c6c4350eea32444b84369840a07e478b8f1d0dba3c0a198c7b903ee081479b432fa27e0cbc75981ff1ca90cbe0fd82071e6d0786403914303c1086e4b38bf904360a32196c1ff1b950c8e7ab8e9103d61f4218dc1eb06d90aee19b8a5084e709cc50c42a58d8e03442638ad3127901fe03d807e853b1c3c43d829c844f385c11382bb054a37e212ac25515450c462c485830c2e41a2187c8030e410be64018d1485ef04341c042f59da635ec0cd8e3e85b70b6c196831514f10b6e52c832314d507ce3d881f2849b15a41264183830635c216bcead1f2e066c6e341018a5614fc08042d38b2e165463d42b980162a5a14ac00b185d077e26b84d908ba077a13fc29504fe388445142a7879a1dc4215429584fe35c40c08d7a84ff364c7108e6a84fb002c57542738016280a12dcf6d17d50266033807b013109663118c2884ab2aac3ae8aa88133173c04c42538ad61912087c5d50bb21a1c23e40cb85ae03342d4810f154a048414e80790ba61a64065424d8d8a42c2125c5ab2305091e3e084d4845f36ec2f8422b8a320dea015c3e5098600ac91541758a5205d20b9c4e102e5037619780dc835f06bc2444135837204d2114c2a108a9014e27f8052844f0ae415340ab834a02aa06dc0db151908861a28950843f14ec4734211812a021c150840a83db0e141dd40cb89fe032a0c9c1931149079e8af843283b3189c66d41d38c9e1d220e7c08300ce44320e6cc470eba3112001c0031eb105ae3ad800282cb05941f7816a818309c406041b78d761a3a0bcc12f02f102d61cf80b4832b04bc5554179826226420bac527020505ce21e8549089e0b4a0b5c68d03d905262a4839480bf447c02f414783c20982025c9d3009504de8c3826282470eac4c740dd8ab21aec4b286a50b3d030618d841a816b0edc1da8a4e811b172c435406180ee102a025c04b22a62ffa025c3df009500ae129802a80bf472c0ec81d1090a1864811404ba2ae29c201cc0ad0d9500ce85585b2801f3f3c74e81fd1e4d001e01281e680030004001c00701120304001800f000e00e401a91790066204c030822b20c607242b240398006001c007881304aa00cc05a8061001e418c0198003000e204c01c82f90aca07242f980771fee017c10f87788073018400790630006001c12a8033006a227489085c90baa07241fe85648067000c003800f085e012c215400f800e021c046800f203600e40018007006a1c6401980dd2122065206ec6cf115900ce001808d001e406c38c85a7000e00e40308033006a07648ff8619244a194c344812309a20524653400f800e022c01c80610cde00cc0bf8003006a0fec21781b9067600140be85010c3e20cc24a80dd0a1a003c2d68c6e81bb04dc3f2827d1cb626742bd8f4c81a708842fb408d811a03060438006811b000c01c8007006a02341a1817d1fde0182046c0610066076404687d52205023601c8007006647fc33e81d9085e0184364806105ea001c045847d043e316c6258971125246b411789b3084d00e6001800704aa096401c8087011a02d645e901a811b0234001800700f6019c125803500c206e40d5808b0e2602bc8d6850d092a082a046c003000e095412c8757007201847e5807700f6059c12a863b011610141218c5b18c62a3c57483bd1f3100e612a842a806f0bdc069400f801e31c423881b6801f07346c5400780c2) (q (ReplayFast.packedGroup 6 0x6262d5913705f2460a0b7c013069a48c20acc13113b501d622f80752349020e02d8059029e096c3228c70801f00fc0928159001e0d1c19e814f02c2020c14184510496091c0b787a703e247944ef89b8810701f40ac800f067a0d1c0a78161024a07ac041816f031216ac04b81e723ca07420c4c42b07f20c24898416f802604940ac800f007e0d1c0a7808308461cc425891ad231231c412d856b00b6217c24b4083807e456c125808282c3370c086871f13f64772007c013007e056403e812523ca06240eb81610ed606840078285123e016421285bd22de019c099852902da05bc08183f905c2078681c8ff8801f04940ac91e50312075c0b081a1001e07ac0f789df1ff1003e009803f029e04940ac91e50312075c0b081a10c8a096c222807d06da003c21083390126025c044851b01f2275487b916f017616f4294852b12de46940f0830b198625f470d8bc506e23f220f0d06d20c240c20b0c03f0b5610bc14281e1236a456c3d1824b02c1078633781d083af004c35141d1a06e00fc322825b03a2460c4b9913083a330ec7de41a1834206243b5872d00260ce4049809701123fbc07c916f022614a4295867520ca129c34384da8343004c01f81890cde40dc0ac8fef172e356490d8c7104b60164170418982b2062440c828323ca00fc0d0814f06da18ac4dc41a180260a0c48f80590b7a05a40334189802600fc714828302b240dc68e8fef172e356490d8c710312096a0acc01300fa1dd41a5830f05f210a4217828305920fe20a2c013246103061c3828f018104965f2850f21b601f453487a117d5043e00985670b66025468740998ec602a2033c1d720f6074200ac3890231004e2e7806702ae004c00a81a1234200fc08785d9049e19ac041c36d08460cba033c067013205140418435192e45fa033c145010610d464b81a1021e019c8d8812512922364497895f05ce24fc06c8c5c824b46c4481863c813305140418435192e06840878099236208cc4c388e1129624e41f089548133051404c88f70d2a255204cc1450132043c0929210828b05640a2812b03c2260c119c083086a156c39591ca83c3020c033922111ed05660418435192e238a0a2c3fb010610d464b8099021e019c0a281e1046604c48d881090c7a31741f3881111a6030c20388d4828b020c21a8c970342210a04cc099131104964cf8082810b1b747b240838342019c21c85d9002a10dc2e78013010600fc12791a10cd600140a98c3d06d9020e0d0808302b2043c033812510a605147aa808504660b4c0418159021e026447d88f111de23f447a88f31a8a1c541cf8298828b0264468877a824b020c0ac810f11a2238c042823306cd020e0ac810f0132019c21c8015086e173c00981a10212389c03c863d09ba04944818083007e4684879904d04fd020e0338439086e020c0a24161a3320cba0acc16102b2043c8d8808511f208ce04c88610f1107860f0886107b5078604c919b11f5021604c8985010a23da0b0c09918be19820acc0990dd1043e08789830eb629cc033410f8eb602642ec85cf13121d743358c3513150266087895b02b20cc44c180991156243a04cc0990c7a243c48a4099821e0cc403385a50872005421b91df013201fc26e82a10cda137c0ac80df233e07840b08233130e250c47b83a305a108ce198837d04660c5c3b0812f066e23b42a786bf074a3de21bec3310c6a25b219bc06711e6197446d43338666104420a8f8a86673d4c2068f4482b3043c198895b0aaa260a087c5d90b9e00fc335810f0eb60ccc21590b902b10cce0338439086e30f2087c067087210dc61e85d90b9e19ac01f833303de09fc3b788d70116043a199c013002a0ccc8d085d90b9e19ac0ac803e8667240c03385a510320f241a5833f08561c0437889348663019c27788d10eda437a18bc12f11f90b762a789f285a306844a54291840e39aa13fc3310f723be40ff8f6684bf104c0b541e1802a073c87e4161927224bc09788ea82b3055c1b640fd983a306421e8c1a81db046c42240af815e29345c883ab170902be05783a7195502be54383a914f901ee1ce839b14ad00c6066905b06de3fdc1a280bb206200c40f0830c80e30c4c14583850d4a128428e878a807f00fc0388b5901fa01c401f8b1f16122cca038c03f05a22ccc097825f01da02ec03d810900e101ee01f82d1166604bc03d8a47015e291405fc56d0ece0c5a057c0af007e03b405f8b55015a0a446df84df0d4a0b44599812f03ce0562076c0ed1b8600fc1688b33025e0a4403d80af0d3a12c45aa86a5139e291c52289690e3215b41b791091b82440c3b387330e0a2ad40a883ef0cfe29ec705893b02c209fa076d1e516aa00fc1688b33025e097c4e780ed0d3e28e2076c9cf007e0b44599812f015e03b451d42d180f60b741688b5e85bb1a5412f42d1a2b6479489885fb0592112a148c07b007e16ac58b829116660b741688291166601ec58b913122b60c268f2897285bf169c91142d180f600fc2d58b1705222ccc16882dd963e19e2168c07b162e0a44599890d0593237c3c386fb0ede15e438c91030d5a194c2594291861200fa12fc07b123a46c4474425d8e4a04342d3912907060f8c08141db8e321d9c199411d8d66384c08485a909f226c47fc407b8e7a03f401f8a77137a01ec8f28b5480f7) (ReplayFast.packedGroup 6 0x3a241018f4e8027004c01842b380260b7a154c0130d3d0a8600986ea8537004c4f8429980260c42040c0130101032e00980ca80c3004c030427f8026102a13ec0131245096600984f6844b004c870421f8026443a0ecc013099d074e0098aa0839b004c2ba41a1802626820cec01311c906460098672830f004c446417580261b820b6c01321ed054e00987128267004c85f40f58026441206ac013078103160098676816f004c8344067802621f2027c0132009005e009801680870f6480c8403133e168c2d5800f00ce16740218a9518da31d44fe8c7318ce013406284f50a9a1aec2cc849f0eb6405c29390e518520edc38a81070b02013c42e87b7117e2f72021c0670b3a0f644cf84030b46003c05b8ca51432320c5548c990aae166424f843d09ea22843bb89750a4e2bcc8728043188a11e438a810710c502de2d187771142149c8729019080625d432289d709be267c01f80970f82053c123836d18e2199431184870db225ec57740678026019c05b8175153102de20180b700ce31e44cf8c89087a32340078a09203211142d5804d0eb616dc4ba864515da010c31185a0816f40642d58c6918e6319c7138a73152a1d6c026406789de275a007c00f068e0164142891f00ce02dc06a816900210356009800f068e0a14217876b084a0164099891f220a0fe48b7871f021a14a4067c9fb103502de0078347050a016448f806702da004600985bc801f003c1a58144801f003c0088af2801f003c86d8013019e004405b90e11451033e00880b70da600fc86d87ad0fd205ac89b838915b102de3698011007e16ac05b87e9226e05ac1c48ada816f0fec13e408583ee0f72011cf63010a3d1200fc0130ace16cc06780952169004605b801f069615b4008828302fe275406a8775014e008a06ac60302a5007e00780f505b2007c3ad80b700220a0c0bf803f21b600041c48187067a03544238160830f00fc3ad800107120a0c0c3866f02c204346e183952105061e01f875b00020e240bf9137198237ec3668bf7083a068207ac01f0eb600fc07a8001001e0e2461a81838eb646d40b0c1cd187d03d6917801e81e703cc75481fb1e5d03ce10381ff1c9d007e00980f3016e0044141817f0112025c0a780f5084610844ea80f923ca079c05d90f70b7a45bc322852b003e00ec0b0830b2062411434d890682c305dc2e485d30d6e04fe1d9812481eb16e400040f382fe053c008809703ce004c008808901ea03cc05b817f007e096c0a08389081604fc323801f083a108c6d9811b1bad007e00880b70506007c19c8cad084225ba09fc259188903d60bf86450022025c0f340f380220a0c0bf803f01e603d40a78eac81eb04fc1038c3b0cde3f6a079c0b700220a0c0bf803f0846053c07981fb040e03d40cd8d9f0cde3c1a07acdc50cde361a079c0130022108405b84230c2205fc0a78cad012e0c8419c8089050635b473e8e951ba63a8408d82db222e158422281031d3a393c2378225057502de0498010804705fc0c181d9003f0b5c00f819d033e368200fcfe71d0500460bf81910696007c8fe8011067a05840f8401f82fe053c0098191003e0144011409d816e3a2c14d8f50803f007c01f81c9013a02de05b8201040e3d8a05bcea9040a398a04ec03f003e00444128191067a05fc299824917e6105c467834b013a096c3238141023637340d28d54813b004c0c88825067a05fc05c803f003e1a7c49889b8803f00440c8833d02c21e9a008c19106960cf40bf803f029e331c0e89189003e02e405b81c9013a403c7f7800f043e05dc0bd814108a2004466486d1053e150c72b80f5055e37da05bc33d02fe0aca04ecc71034a06640e4808383ee358200fc03f02fe06440a7834b03a2462463881d3031a05fc0c8814f007e074c80881d106960cf406f8c71104a061c61b805b01e6020c0438e41224a37dc13f8dcd1cbe0abc00f85fb0052018c2188e5721921a5c04e86b70a0202da0c8c17f029e0642147c74f10ed0646212817f051e074485c85cb0ba2051431f8191049205dc1e3818e851f003c2178731084a0ad415e900f23a909fe3e48e5a831f0c6c01f40b5816a215c549418385ea09fc0c7818284ff36840c28e82849f335c66c8592849b0ae4554424b8026093417f42338ebe0e14195906b213900ce04480970065089e11382a883a30db401f41a1862a16420becea31d4a1cc47534035802605f401a840a824b004c0928a6913e2004c0ac8be5024a29a44e780ad02e62fb45ef840b2032389c03b8bd117ae2f6c4d3844c82eb42fc4eb412582b205d409289da82eb068400789db02e62fb40ac8be508062fac35d8559133e40645ef8bd117ae13d4026843d0eb629cc5ed897504b6152a0b9c15917ca05cc44b8a6882e707445f5817502e621820baccc102b22f943b885b517a2267c5ef8bd7087a07445f583cd07ae0f4c3408ccb202e11145628cbd02ea3c120e8c15905262f920b9c75b02b22f9480c8a5b14e604445e88bd717be2f6c3368172834304ac5e541898b9227820acc189179605640c48bcb00fa04bc5344189801e276c0e8801303421d6c01f8903021206240f58aa1217e246c5eb8c5d23f22f6c271850c83af004c30841a193b606840e8c12d14d106860098b1f17da240c308923316de0e5c5e28aa117ae1c5462e8a1317b5))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2af838b029205a402f81d509fa0d4c88d80da82930d64323835c82871aec19a8a972032050c54a40e189c210f42cc84f502923ffc41d883f140e0e4c0708f928283218480c8f55019605044cd8a95151e2a5c55583350d76050e67a81248283296c54e80cb826616da060c043002700fc060816b002630fc1c481248027004c065811d818e1c7c086881721060bdc1e390931b8503060098c7d07f6002c64f82f90182032e63e801307f61d6c3ba82e4818f1f0411191b4818330fc05fc03f024a0e2400040b383f207d47ce90371d09004e009803e81530e14092404d8ada03441a2836f23c60132030c0f5019501366ac82a4802704940098aa318b6483462d838b02d6004c551804d0152327c0b7834515e224140a783271cf101360268aa300270184009404d98b6483463e8c5b0166327c12f804c816704941218c5b002605bc57889ad071605040598c3f0e3e370c0a789fb018102ce62d83a3017e3282009cc5b002602861c581248027049462d8013018e2a8a009c013024a0e440504013824a02cc5518c5b175a30fc1cd92190026028464f909904663282064c1eb1dd5031e0b580a90026327a059cc5b024a004c64f80b30eb602a2059cc5b024a30fc90c8bad0736004c64f82331942045c0b28c5b02562854059828718b630fc5d681dd00b2049400980a1193e0d048a18d77065635fc0a18c6f1e0e161c23891111e0902ce08b80b302ca1d6c4308767193d02ce08b8c5b187e2eb41cd81dd24323bb41f78719025604940098a15193e02a4195875b1dd20d04578890502a22a12050c013193e316c90c8bad0716090c35e83a1014230fc0ee828b04661fec1b28ca11546202c2d387190ffa1ebc0f68a148143316c5d682430742004c64f832b24320e2c0b5841b104221a42508c9309f2028455185a9011e25bc1a983e50ef63e42050c24318b60e2c0b58013193e0cac90c8bad0742106c41088690942324c27c881d0ff21af408b80c901660b8c650828904b9004e0508013016632842d38dc10ece05141f740b39546090c62d873d07ee0e8c16b8c3e81432eb462d80c719420ea405080138166004a063cdc110aa0e5c05040b398b60b6450a812b07222a8a009cc5b2432004c0958a1501a20d142628af1050e24140a783271cb1028612180a1044a2852050cc5b01be031c0598c93023a316c5d6838b187e0774145836510161ff47f586bf03b63282009caa318b630fc06c88551942475c5d6921903ba07ac0108013142a0ca462e8c8b0d1619c47858ef506860a1a009c6c70b5202842b6893d0d5a004a0a2c817236a17ec879836b21c902ce5d683a1142a0ca405981090b5225fc4c08145187e0e1414581eb007e48640ee802106ca202c404880f0fe61ff440f887f22d21ebc20d869d0d4e1a8435c86bf0d821d6c3b28ca1113e1c64464866d0e66164c8178665093a1c5c32841459b86140408485a90e3e07a46ee4067a12619bc84140158eea1d9c631812504d2045c3ad810701760b6412180151842043438f8067045605144fd8d5102de1bfc841915d15c208dc1248824820f370c1b78c210486005601f8107002909a611280cd81422a3c0668777154503360508a8f0eb616ac3ba824c8143007c2d387190142416c066889907d607b606681090d52317407a86d5002d028600f876719961d6c5518aa923ca2a740508a831b8605cc0568a971b7e1eac0c8c4df03ce2a52050c01f19962a8c8f28a9d0b2a1d9c55485510eb605cc19583850d4a028405681ed0fea14246df8ee504860a2431784df0d7222a4371862100ce0044824864706822572050c38515520cac551855107f6165435281911082016412183990d7a01c43c5829714aa09a426f80a103ce082a0c8caa90d4a28ac7f28a9512022a5a065c1910195007e00f82251555007e1fd873d003e1dec0b783fb0eb61cf400f877b04de1bbc01c812514560c9c056803f029e09c41c58141052a0b343f8881f08360e9412183451cf10a5614480c114de034428f83450442453472c40c1821a420c8ae82371cb500e639e83fb1b860dbc3728a830486442401f80c11455007e13786ef024a479454e873d07f600e41cb86e5074a04341218115015a007c086875b1552457419592030d4a00fc14488a907160b3a00fc345003d00e63b9875b15520cac90188a70b8a427482c8a830aee00e46e1426f852a09bc16cc345028909be14a8125044a29541d4875b15521aec195826f021a370c2e080ad153a26a4365426f865629541d4873d07f62a0c1fa838504663e14137834114550a56112873d07f60fdc52a875b052a0b5e0868dc30e3e0e048ae866f21263fe214ac243024a0c4c35f8a8314de44ec1c283ac842704ac54a41c5804207140fb81f519a1071668981fb199104e6398862b03a1049e0de81c5038606ac1fd8347069200144d1833b201640a4280855f12361d6c20f82d9024e075c09c8a6d0a160b5c09683068273090c1458294824f3cec7b78f711b2a3b2c7ba8127042604e441342d9868e0d2400289a31236107c2af838905ae0e243ad855f07f60a5216bcc4103ae145a168c04314e60f0c08842c99f161b747db42bd83fe3bb2011c023057a07fc64385071e7d0af677b8ee90dba3bc215dc2730576002c8c88c9e85772a5c0968c7c857305ac7e140319f5e) (ReplayFast.packedGroup 6 0x48601d8016823311b42398d8303f635a208bc601022e39141038f08822f07ec0ff8e7e821f043c6648cdd040a3342087c10f0402081c68d410f9a7a080c6894107820e3d82082c10f022e04146b14117840608146b3410f9b2235bc1008daa820f081c7304105840e362a07fc027041a04a207ac4cd096903662d6801281af004c2b78c4e819f02b40678a8e815b004c09680ac81a305e454040cf933604c4551405b80b615b427684570bde124c37f896a8187030c0678f5b03ee3c82067c2050579030e7ce8f1103f23d2a060c131007102fe01f8127085d02c60b58d4680cb17942388192807300fc056899b0072286c44b8039143602b44cd802b0072286c00980ad13362c7c4fa80a113de02c44e589ab03ba0e6c84c824302e60c4c1458365101a20243ef881f08361d8c50c91030cda08c4032827e816300e450d80ad07da266a050c03f015a266c01c8a1b163e02844fa40ad8072286c0b980b1048602b44fa803f226e11443b589ef139607743fd8a190a1e02fa056c0b1048600e450d81730e320fec189812f00261da433087370bf602b41a980c1139606744f7829d070a057a060c0ad0072286c38c812f00261da439b86610bf608240608110816300e450d8d8d13ea02c450c80c313963dfc009876310c1030e01c8a1b1b1a02c450c80c30eb62182061c2090072286c0588d8d13ea1c6491287350e6e17ec09780130183296c35b8a730fdd02c601c8a1b1b1a27d4056c50f015100e639e8067007227d405680a9133502b605689ef214a0e4408485a90e3e370c27580ce815b00e44fa80ad0ec2042405881210186036412186bf206623043fe8feb024902c650180ad007227d43b0839f0e2a01e45048a1300ee272a056ca03007227d41ad873d139e02b40ba80c107e202c42cc80d114321b2c09240d18a1e004a060c013139e02b4501803913ea09fc0e780bd141e04942cc86cb0a1e286201cc73d007e03042d580d113de03d450c85f10072090c81983b1117e230440487fd024a0e2420388b305160d94061899b03ba035c7f440398e7a03042d580d101ea1e0401c899a81eb1dd405fc0bf13dd034639e82f9018216ac1fd85f104e500e639e80d113ea03042f880c100720492068ca1907f61d7c43040b18e7a007c507812501621cf400f80f501a200e44cd40f58e7a1d8411789f481a31cf400f8781021203644fa83e71fd21aa41c889ab072e07344f78233143102c639e80e08073007c01c812d025e27d201cc01f01a200e4058812d13dd02c608b85ab003e303401f8389022e16ac00f812d141e02c48c98775000100e61fd801f1b7616ac01c40d187f616ac00f90011b7600e60968272803f003c033810f003e03444308c61002a00e2068c067021e007c13480390015007e00f80678b56038200fc067003e02a6097801281333d5400040679eaa000401c810f0026002c0338817236a02a409281430656034404c8aaa81a315440a1869d0d7604bc31c8a971162165c3eb829705ba0642054c067102e46d40a1812f1551019e03380a91889019e03380a9185d019e2cb8067011e273c0ac80ad070a311c3658c3880cf04bc0548a828017313c0058c60809b0e2c1c48c208073019c0098159021e0134068824300723084145803f053a276201cc01300ce01340688039025e23fc5414039802605640878067009a03441218107070a0a2c08c812f020a1b9c37283f31f0228dc01c40d18ada24f406890270d620a6439b404d80ce004c6ae810f009a03fc05681490272326c6428107218e03441a290270d8e0c341108c7501ea18ec82583f5007e08f4123413981fe004c0878067009a04e409780f5150504e603380ff029202b4009810f009a35740ac839f070a04bc07a8a9d152e431c54a813907e629bc7c04139868a19f451583271f21041e09788ff155503fe009810f00ce01344e7819500ce273c009810f009a04bc01c404d9aba0b4c0ac8c63009a273c0838a8e809b357462b8c6302b202b40a4804d0d3a40dc41a404d8a8e3084284884d0b8a40cc026824280cf004c0ac810f021a205c8da871f01fe318c16c8067151e041c4fd813881ff004c0ac803f071603fa0a1c39100cd043e087814304be318a0a4ca3720da24f20a1c75b002600fc053816b028605641c4818302c225cc40b4143807e14140ac814187120582087c75b001e406c087810d102e0b646e190930273031c8414067821a15cc03389ce821f004c0078761184205ac5e58389007d0386060801300be03843ad887501962aa4547875f155503863ad80e118c63d540958a1a81c31d6c7aa8875202e406452d8a730a8a043c63089f5189e312c6298c570d760382087c75f1381017e009850f00bd037610f897c80bf004c060805f18c203745548c83203231cc0878c9923ca2702087c599087a04ac50c8453021e137c27780ad191a3e4c8678ffe81bb320c80c8c731c4e0a6c01f8133191a049464c8445071644ca02fc861028209a402f8e27076a0a6c092813918c6315c4d780dd13e904e61da803f006604244e78e272032168c09284eb05360a841c58103014a420c0a186a502720c8c81b8c86827340e409c4143993631b463d8ba9036e322202fc86104d240644cd87d9152a2a3c54b83350d76050c54e922102a609e40928a990d1e29540398097012a)) (q (ReplayFast.packedGroup 6 0x3f408481130a2646ec067415f81ba09e42d5850f0d6e1cd4330875b00bd037606e820a81fb07ec1278e9b021a044c4578e011ce20d8404f80fd082605f20aac5a30b4a13cc10581571a05050614087310cae403c00780930112025c09c91fd0dfe1bf40a4849323d2140c27c81a1037a044c69889590a760a7c01d82b5028208f48b5919507d2349467e83611781052629b805309a503a600d843f1cba43b2063c1e10f51015620a8054817b00142154087812600fc0e381d1029a26e437a8013007e071c0498cdf021e07440818095010e40647f8808d0c32184c0f882651de60c0a042c1c302a901d610c811b0812293a036c07302e20982021c0c7008501062788446806b48a4146400980da0024037400582ca063c002803501d2240c0af8729008100d60a78035001e078403a4035800a05942128fe3217100160428165000a10940c783d107aa003c0e880352112053a01ac1d1006a17240ab40858422063a011c1d1207241ec011400582ca003c0e88005021a01d40a7400582ca003c0e8841f022a044c0a78005067601d405e837a8047008c0a48369010a0b220a4cc87040a07dc79a40e983f2076c34b8165007e1cc466f810f115e03a4052906d212647541bc916d11020bb400b818303be052422f8d7881d303a40ed41f982ca07d600781d083b7003c0ed41ed8e5a164a0efc8af022a02946ee41dd8e4a47da0edc165137200fa0dec0bd0fb905b612c89a481f705b407d40d181a229f20d9c63b0ef5069e0b286ff095906760988012832b065470e82c51ce1065615782ad1c0102de05b812483230e5c76283b88307255c2c9417b9996007a083c1ad0c9900c60188107040a0804751408181022f0c00b41798ed230d20bbc3e31fa105d617482eb04cd058638f91f682a317ac0ce820703f636220a0d15d046e420a09fc277030504f62f285e30bc23f4a093c1bd0396181a063c00f22b502de1138e168163197c32981d0815b04ac01c401d82d63f1a007c0ad012e022400e803f084605e4141841d198208fc26c80b105a2000406390cd0efa003c1429037016e0cfc8c48127027312548d6883308b6054a093c20b03da04940a08fd6816f05e47f7817706aa04e409380b70ad2082a09cc00d0df2432a05bc177024e082c24c889b125614dc05b8052824f086c29240e782c20e248c140d99ada07ec6c340b1812602b681b803f015a044c07380b10856347466381c509aa05e42c98719007e025402180d90a19039e0588127003a039c4d180ad022640dc01f842b000234740418cc7038a13548328fef0cd617cc2fd85fd18e22b2441281a5033e06cc18282f102ee390472f8dcd1cd2399c104801b08e2018c30582b71106004a093d037024d039e81b80e7024f1ddc0a840e7815a044c00e9037007e003c27580b10856000468e8389007e331c83284d5001e039c7f781790cd6164c2f985fb0bfa1c640b0833f0692473c854817b104a2b6a073c03f198e4392058c0ad003a107c0ba818e810704e41008082815b02b46e187a6815b02c42fd80ad206e00fc3988087012a04544eb850d02f243cc08584d903b2082a058c9cf031e04f2056c0ad001e00e2056c03f206e028605880ad01420394041c0831ac502c605880e701ca21c2073c89103ea3602058cdfd01ca359a056c20103f61efa050cdf703ee37d200ed037003a028468e803f198e0714217872d031e04242c98133045225e200ec0a1003a108440b900f1fde1cd405b85ff027d0286212816508510076398842f0bf619ac2e880ad022a042c2c78731085234742fd803f21e61a743328283050a024c04b8089001e0b440a7800109b200743e69125041602c40fd80e7014102c60be8dd11d420a3473d8e9b0dbe069c402401d8ba200742ae8569235a47f424a401d89a624ac8f48127003902b605687310852347401f872f022640e48068a210cae419437b86750a6202c401081fb0126025c61e84930416335a056c7310bf6161408a900d0cd6169429b85390b4e168c2d485290ba20a140498097001e124c10587091a9e02b412a418f83b6003c3ad83fb0eea0aea0b2c775031e076c142800f03ba0a0c21084230126025c04481650cc61ca411d81eb03de19bc0ef91fd1ff20b5c6e181132002403433a884b20e632b410591771a99059621090cd0eb6108c21081dd03b602240c8819502ca403c09f4165807e0fec0b241958322022421081db03ba1d6c01f83fb0e6205960b28195023609320c8c089032107b6056864683d337146d481ff1b0d0776142814e83b71dc402141cf9d42081c7ea41218a6a14c427f8120839b14ac297803a82cb05942b1419586c613041038194836f11ec0db81ff040e39320dbcf2d03f63a8a0cecd6103fe35ba0cac32d06c50646210877c831f108466041518086054421583d705a2063a0c1cf331f7e07ec75741798cae288439f41738cc60dcc0f5416f81d600e2079c0f30a4505a605982011c9105960b281ff03f63a5a0b2ce49040e3c820afc78d031d0566393897903a10326136838703ba0322094c1c5206e04a206ac7190ece035439a40b383ee02ca093c38d1c25019600d806480eb049c01f405180a201d20a8c2a7008505261778d26809f014402780110229050e0278592827322446b14129804204a40fb81ff1a3504a668981f91a79) (ReplayFast.packedGroup 6 0x8c6f68f5300523efc10e8abc807b008c6f6802f1ea600a47df821d03162af201bc02f1a7a35040ad81af0b9607bc0e8402f805e008c01b8059007a015604d8e8d00b236ac00c80231bda00940bf81d11ea600a47df821d1a7a350402a8f8b03723b7417980730262039400980e11c5a13bc0ac80ec807b00bc01b805903a23d4c0118ded03aa485c1248f9d002e3e0c05e803c80b300a47df80231bda016404a825900723ebc0a08f83097a00140678ef301fa314a01bc02f1d1a00a47df8f53004637b401b8fb70332016c7d784bd15da484c26d8ae70a562bac27385b30025016e74685e71ea606640148fbf0c16008c6f68d3b1a7e137c04a8dab004a00640558fa715d612bc41d809108c611d423590811f82016c02280e310b21b5c4dc849a80b706643c987bd1372405201bc02f1d1a008c6f68f5300523efc10e8d3d1a82017402f8dab004a006403280551f161234037864508c613c4240805b05723b74002803706a101be37f8875057101967df80231bda3ebc25e8aed242604ec573405f812a05040028ae102aa021a02ec02f03a23a347a980231bda06040cb8edd1b56092466780951f3a475c0378140805f3d4c0178edd0082062c0c68dab038e3eda020c0231bda00a47df913520ce1f847a9821d04f6053c0958065058e0cca017c0291f7e3d4c0118ded05623edc020817f034a068c6d58f8b012a3ebc0a084bd000a00bc82e921318a609c401f402f805e008c6f68d3d1a8209a407b80f1023648241788f9c808300a41588fb7004637b47a98fbf008201746d580ab209e3e9a02ec095035a3ebc573904108da3e9a020c02905623edc7df8f53004637b4909804120822bb47d384bd01563ebc04a8daa8083118c0148fb7004637b47a98fbf043a01740d581671b563e2c1218041063e0c947f0827a8083254c316831d0fcd00a60148edd00be0ac47db805f00523b7430d8f53004637b40208095020e00b40a091d704ae03fa020c0291dba08e40118ded1e32018c7a9820f1b5600940d2804104ae3e74204811b00d21e6c3f0827a80833d4c02f80291dba08e478c8dab0046026c0a48ded0d1606240af8fa700820ae4002874f1f3a1df403a415f9ea6017c0148edd04723c646d5802301360524345861b0d121c8c0d28ded004a018c107801b08e201243c8879b00d2046c7ce874f02520ae20a4c1a5004637b40128063041e12dc276806b209e1e747d3879500360eba02fc0291dba08e40e8402980be3d4c014818b030236ac058c1c71d1900a602f8f53004637b40148dab038e074405881f1205602548528251028203fe7ce806f800a00f620489248053017c30980231bda00a469e8d41007a026c8168fa7003601bc8b9804508c603ac0728f8b1c5a0b1c0e880b1205603d4076868502c60ae400286ff02bd03b60ee8d3080df017c01186131bda3d4c10a80290f221e6c40a907b03a202c40f8902b06b609447ce840902360f14037873d096e1a1202fc0231bda3d4c7db80ff1e32063430681d101da3e7402f809500cb01946d5405f9ea6008c6f6814104ea1d6c0aa874f00bd03fe7a980231bda3edc32f80ff1b5602540a082750eb60554204805f1f3a40ac1f181f081ff00f4011809b01ea197c69e8d4112c607c2011c08b004501ce0c58027042e079202dc18b01fd008e0a48023203209e42224023829202240a0800500b61dec38c873921023bfc80681e7007e054c14d8dc30ae201cc15981eb06a6008a02dc141000a3ebc02d801302aa312c2738c4e80b705040028faf0026055402d415f8c261dec7f8874b0e7105260a08faf02924064002875b00260554005805b81ae01e402d80ce82ab04bc0988269007105267d38141000a3ebc0a48013041601e40678269025e313c4d991e5128d05260a0875b0b561da402f41418b6e0ae209ccfbf02fe3ebc7db84730c16179c0c986291dba22240d8879705563e2a095c1c3066501967db806520163e9a094c735155e05e2085c005085d03f60958a98816f17ec059c06d0cd502860b48c1280db03f4089810d02160424010800f0ca619642eb80970116005c81b88af0142098c90a806d07e603541a880b681431964329803f001e008407e8109021604340898097012a022c00b9037014216142c586550ba2172c05983f507de0b0c88180db0e620b0409240b38252036c1dc8c1302d202cc7884129825204e460940a181423d2401c4139877206440c38879015e0efc05a8401039104a627d8b9304d62b8207ec021007e19642e5809701fa41940ab8cc681fb008404b803f0cb204a2010c0210ca616ac08880e0813f022404981cc804300fc01085cb02ae19640f3809f0216044c0ec80fd014200e207ec0210b96055c04f810b0226076409c85d7115e03f40e580b681fb195c01085cb02ae027c085811303b204e432a8149001e196414391fd0282145445c840e813f00fc32b80210b96055c0f384eb0caa052400786590cea045483285a7198e024c09c8493201a1cd40d98141050d008681b86530caa195c2e5803f0cb2055402980dd224a175c010816b1f6a3e8c69a873120ca34c47d988af1c56027c7b940218caa195c2e58659007e055402986530bae057c07e802120ca34c44578195024903f600785cb0bae1954329803f0cae19640aa805302be449433281fb049e))) (q (q (ReplayFast.packedGroup 6 0x1a01ec0610079002e76c8f8721d603ac48c4001801602c4000403d80ea005409f8097000e07f400a803102a23c54044803c80eb00c400a8d671d0e3a3c030807500f3025c0db4075800e13a403a40778062002400a4061806200540308009812e002203ac0891b9d011614081ee806301140188444808b01d400a807700564204805873902c2025c45a804480ef406414d91e5012101d62fe80b2802b00540058000802b005405985fb014d01862f980b2802b00c403a8015209e41ec00440318016018200ac02b020a00c400a8473116a027203ac0750016026200ac105000e00544ce40758266008a030c5b50001017e6ba8dad1b4e0a8c6ab405580be0184096805480bb017438c8738807b3c4c2748dda802b00c4101846f1d0d002e3ad8003004605ec0098155002a002a011c0910b56006407040218bfa0084335401d803e0242004c49501a600aa001c03f0b521aa408480b502a609fc0eb81330542084403c8077011213fc08a8173014a420c001800920f6181424a802b01a6008c092400382120a84052908309fe084409981d30b5200fc81b8021235a02dc057803713c6032c001913d024a1c6c14c825f007a00743818074801313fc2d481590012074205ac27f011201e415085a90e32014c4f18fe302b102c686f8376815f07440ac81ec815b337c0e8810f020502ae81c873881531e9c0f889df0e71029e33080668147024c0e84005800a034204ac0050321024600280ce811f001406b400b800a002a043c0050169021600280ae810700145e5407d800a0c6203ac005124101ce00283b880e3001435a406f800a0dd2035c0050a3d01a6002862480cb00144304063800a0a1a030c0051791017e00289d080bb00143bd405b800a0fd202cc0050ae101560028a5c809b00141f7404b800a3182022c151036e11cc0794037808a12540154033800a012c1f980c280570154026802b006e30a454a805b18e601641218399006600e4665808f1496097c6368d45173201c403e4033806e00ac6148055152a01341f68b990066067202dc037009a0a4c00980c100aa2a5402c802b0ada018202cc04d00aa426454a4055806e01540bd80ac809b013463a402b809a31d402c802b1529016601b80a9006e013463a8ccb007200ac10940338066032401f4055815200da026c037009a05ec01c873d006e04c4070404d80261cf400f80c0808b143463884730106034a021c56d01f501063b380408053001435686970ef60f8c4a0400f805205ac3ad800f024901068818719186a1cd42fd86ad018900de0028c4a805300fc0148125000a01340b54029800a1d6c80d8817236a1ac40594023800a0132007c03f000a169c0a2804c800b0014021811d001d000e49b80030052008c74940298082471a001c00300823d9a011c203000d003e0078037001e07d43d3804503e9003e0b2891b001e008c0b28a488047059401f800f22b61cec39b8d8f0b12160c2c6871d03e20cbc011827d0d66029c6ee80a30496025c0db8029041500761c4816b003a3a4c41a82cb206238c2022c005029901061028290807b02dc15a4037829e001405f402f9f5a3cac0fd8ea0805b00b479481fb1d3d00b610381ff1c9500a622e8c3c8047039c0b540198e321da409481108013047c1b981f2800f00a40118ded0126025c6d58faf004a001c8288fb708e640e48058157029e3f0409e8fa7024e05fc0d482c900363e2c8768edd0f3218343a24007804637b401480931b5600947468019000e3e2c0cd90ed0f261ef423b8fc1001200bc4db82bf005a1a5c71681011fbe029406d8016805f002401480071f16024c6d58e8d0032008c6f68025033643b43c987bd0f22419c763814b1f6e16ec0da8edd226a40947df823b1e3100b601480931b56001c0b78f8a801300dc01480071f16024c6d58e8d0032025c7d780231bda00940cd90ed0f221e6c10480091e32018c0358069097a046c7df82451f39002601480071f16024c6d58e8d0032008c6f68025033643b43c89067047608d47df91351db9001e0148e8d012e3ebc0118ded005a00f41048041000e3b740178f19047608dc7df8f9d097a44d408d87cf0f3e0022017c029012636ac0168041000e3b74104802f004637b401280971f5e018c0228f9d048a245c7df404580c60064012811b00d21e743c1879502ba011416a80df069d001e01480231bda024c6d580971f5e08d484782411e323e747df811b097a001c1af81750172136c54d8a26808300a4016802f012e3ebc0498dab004637b469e8d41030a067c76e8fb7046a423c12086191e323efc003835b06be05d418081351cea094c1ab403d9d1a00b401bc02f050e00a2017c02902ca335415c402d8052024c6d58019004637b401280971f5e05fc14081cb027206c48158fb71dba3c643068473041a4092014c023005a00a4017803700aa0752017c02d02fe00a40208edc805300b401e81ab021600b401e81ab005e008c6f68f5300523efc10e8333172500f601b8dab005a05fc01780231bda3d4c0148fbf1d1a074400c803d1f6e02ac2f38fa70122118c22385cb03dd00f601b802d0046015201bc059005b00bc0118ded1ea600a47df821d006e3edc55e8199031a06940d18e8d1dba36ac7c5802d0b92021201bcf53006e3b7401e8dab00b60604058405b805e) (ReplayFast.packedGroup 5 0x648b289630061001e00180230e5a40dc004806d0cd617f42f980370002071466385fb201e000c003818901ea0a3c0a18d3112c6028402880f900e6100417585cd0105001e0458001000e04541548f490b1e0bf2003c00918e207146638003022634c400880bb015e132c2768051001a00c40038041014201bc02680ef02da00561d9825a801b433401382fb1fbd002e1c4838700a9002600581610012024c000800d029a1ce404b9039002a1bd43598eff00490056044800b012600540f5823502420a0481e81f102c2003439c9039012e0534000800900d247f40298143004a027c4959080802b025c0058161001a1ce481c80090006024c0008dc3201a009401e81e720320242006c093012e002c3d381610cde08dc82a82350cb23cc411d810d0242370c052801712fa277429d85370075002e00480970126002c036800d016600842ff802a8017024c04b8009036e002c00d8014805700040178495005636140fd80348037011c015904f0036000200acf2b1faa07fc7d6400ba0a206da004c03909be00240058659047605840f781f1046a08dc6e19055014a005c06e809f0b65002e0058009007200ac00a85f30bfa024c000802d008a11bc74e81fb1e4d011606c8000805b0464000401581660022005d037001300e40158015005a413c005904b01260022016c02b014600040a8846f08e603cc45a802c801707040df8009800200240f4800b08de07fc7934015818e00e40158093011208ec00081610e72420400a803d82c21cdc37a8645011a011201cc4df012600e4036803c8073137c04980470002022480c800f009200e40f384571ffa135c11d858d0b1e054439c811502de403408b81a7092901260a6832e808f41440f1403d8cd600343f64039824a0e2c0474007812a001a018c00700b60282013c10d0705006e6c281ff0035009624a802b039e006c1038034803724247e64015802a11cc2368d69040e36e200ac00b040e3a747558d6d09d2374a005cdc508de3f3a004c47308da36e40ff8d82800f001c0438084800f048c03d808480030054018800120a20022000c031002a002c0008009048206d40314001802a002c11d80770faa01e400a800b047601dc3ea81510062001c23f801b08ca009c237843f105e1e6426f804902fe0002005c031002a002400a8089012e00f4000817f050206d4337800700be00f400a809700020a040f786490cde06d40bf80890062009400581bb1f45002e00d80070112025c0e581b500723b646f48027045a002a01cc46f09d200ac02381e70071009600a8089012e00c47d48fb11bde0094000817f0502072c3378f8d01d2)) (q (ReplayFast.packedGroup 3 0x7c0098065025e0354025400180da19ac2fd903700060014000804f0045001600484d50e6a003c38c8066800340dc004806d0cd617f42f9803700023fbc001875b000e003400b817701aa005402c80650016001200ac06d206e3fbc006872d00120714663801500a6050c698805709e61a0c040401581aa05dc0459037001201b433585f318e2071466385fb201e163c4bc80f509960454276826300221d348b380ef0029005e03690371fde002433585fd0be600dc003800d00060072006c08b001207146639019003216c427780af026e1a140a3807c800f40dc004806d0cd617f42f98037000207146638003000e) (q (ReplayFast.packedGroup 2 0x40e40a7805d00d60d0c03840078002002400281d1228a02aa002c0050006008a002c00102c21ce439b800902f6013c8f28005022640e400880bb015a043c66f807f0b26190c04d8727099601445d3802904920a7c82a400582c2370c02180a8800301b433585fb00021e9c40b866f0eb6000c011817b019a) (ReplayFast.packedGroup 1 0x3f0002002400281d111760024000800503a2078400390390e721c6438d903100ce07440018033030e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31288 : (runProg 6 (evenMask 217) (s31288,get4 s31288 0) p31288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h72 h78 h81 h90 h94 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1106,(R Z5031 u102 102),Z1106,Z1106⟩,⟨(R u16 Z1628 16),(R (R Z5676 u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2556 113),Z7196,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z345,Z3774,Z345,Z345⟩,⟨(R u72 Z1233 72),Z5263,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1869,(R Z5831 u102 102),Z1869,Z1869⟩,⟨Z2832,Z7451,Z2832,Z2832⟩⟩,⟨⟨(R Z616 u80 80),(R Z4263 u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1401,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1401,Z1401⟩,⟨Z2155,Z6426,Z2155,Z2155⟩,⟨Z3097,Z7585,Z3097,Z3097⟩⟩,⟨⟨Z990,(R (R Z4695 u56 56) u120 120),Z990,Z990⟩,⟨(R Z1516 u94 94),Z5529,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),(R Z6809 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,Z7711,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R Z5195 u90 90),Z1160,Z1160⟩,⟨Z1660,(R (R Z5713 u56 56) u120 120),Z1660,Z1660⟩,⟨Z2628,Z7247,Z2628,Z2628⟩⟩,⟨⟨Z429,Z3847,Z429,Z429⟩,⟨(R (R Z1305 u81 81) u90 90),Z5302,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u45 Z1898 45),(R (R Z5865 u56 56) u120 120),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2956,Z7474,Z2956,Z2956⟩⟩,⟨⟨(R Z772 u80 80),Z4376,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1421,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1421,Z1421⟩,⟨(R u43 Z2223 43),Z6494,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3143 109),Z7608,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1006,Z4938,Z1006,Z1006⟩,⟨Z1577,(R Z5565 u102 102),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6847,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3403,(R Z7775 u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z156,Z3675,Z156,Z156⟩,⟨Z1181,(R Z5217 u86 86),Z1181,Z1181⟩,⟨Z1755,Z5744,Z1755,Z1755⟩,⟨(R Z2677 u120 120),Z7411,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3883,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1322,(R Z5341 u90 90),Z1322,Z1322⟩,⟨Z2017,Z6191,Z2017,Z2017⟩,⟨(R u43 Z3019 43),(R Z7503 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z894,Z4492,Z894,Z894⟩,⟨Z1447,(R (R Z5481 u86 86) u102 102),Z1447,Z1447⟩,⟨(R u107 Z2240 107),(R Z6588 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3232,Z7644,Z3232,Z3232⟩⟩,⟨⟨Z1028,(R Z4965 u86 86),Z1028,Z1028⟩,⟨Z1593,(R Z5598 u90 90),Z1593,Z1593⟩,⟨(R u49 Z2495 49),Z6872,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3493,(R Z7792 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3724,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1197,(R (R Z5239 u90 90) u102 102),Z1197,Z1197⟩,⟨Z1833,(R (R Z5783 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2725 113),Z7428,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z567,Z4104,Z567,Z567⟩,⟨Z1382,(R (R Z5378 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2050,Z6340,Z2050,Z2050⟩,⟨Z3073,(R Z7538 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z959,(R Z4592 u102 102),Z959,Z959⟩,⟨Z1471,(R Z5507 u86 86),Z1471,Z1471⟩,⟨(R u107 Z2272 107),Z6780,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3274,Z7674,Z3274,Z3274⟩⟩,⟨⟨Z1064,Z4991,Z1064,Z1064⟩,⟨Z1612,(R Z5640 u90 90),Z1612,Z1612⟩,⟨(R u49 Z2523 49),(R Z7109 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1148,(R (R Z5038 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u16 Z1633 16),Z5693,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2575,Z7215,Z2575,Z2575⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3799,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1254,Z5268,Z1254,Z1254⟩,⟨Z1877,(R (R Z5839 u56 56) u120 120),Z1877,Z1877⟩,⟨(R Z2836 u120 120),(R Z7455 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4296,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1408,(R (R Z5433 u86 86) u90 90),Z1408,Z1408⟩,⟨Z2178,Z6438,Z2178,Z2178⟩,⟨Z3101,Z7593,Z3101,Z3101⟩⟩,⟨⟨Z994,(R (R Z4712 u56 56) u120 120),Z994,Z994⟩,⟨Z1524,Z5536,Z1524,Z1524⟩,⟨(R u109 Z2323 109),Z6814,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,(R Z7736 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1164,Z5203,Z1164,Z1164⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5721 u56 56) u120 120),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R Z2651 u56 56),(R Z7257 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3859,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1310,(R (R Z5307 u56 56) u120 120),Z1310,Z1310⟩,⟨Z1955,Z5978,Z1955,Z1955⟩,⟨(R Z2968 u62 62),Z7479,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z776,Z4420,Z776,Z776⟩,⟨Z1425,(R Z5457 u86 86),Z1425,Z1425⟩,⟨(R u107 Z2227 107),(R Z6534 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),Z7614,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1016,(R Z4944 u102 102),Z1016,Z1016⟩,⟨Z1581,(R (R Z5573 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3432,(R Z7779 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3684,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1185,(R Z5222 u90 90),Z1185,Z1185⟩,⟨(R Z1781 u66 66),Z5751,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2681,Z7415,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z531 43),Z3889,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1326,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1326,Z1326⟩,⟨Z2022,Z6302,Z2022,Z2022⟩,⟨(R u107 Z3037 107),Z7512,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z906,Z4516,Z906,Z906⟩,⟨Z1457,(R (R Z5485 u86 86) u102 102),Z1457,Z1457⟩,⟨(R u43 Z2244 43),(R Z6600 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3237,Z7651,Z3237,Z3237⟩⟩,⟨⟨Z1032,Z4972,Z1032,Z1032⟩,⟨Z1600,(R Z5612 u90 90),Z1600,Z1600⟩,⟨(R u113 Z2506 113),Z7050,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,Z7803,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3739,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1201,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1201,Z1201⟩,⟨Z1841,(R (R Z5798 u56 56) u120 120),Z1841,Z1841⟩,⟨(R Z2757 u56 56),Z7432,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z579,(R Z4196 u86 86),Z579,Z579⟩,⟨Z1387,(R Z5392 u102 102),Z1387,Z1387⟩,⟨(R (R Z2072 u8 8) u56 56),Z6364,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z3077,Z7568,Z3077,Z3077⟩⟩,⟨⟨Z968,(R Z4624 u102 102),Z968,Z968⟩,⟨Z1489,(R Z5512 u90 90),Z1489,Z1489⟩,⟨(R u107 Z2276 107),Z6786,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3293 126),(R Z7688 u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1083,Z5001,Z1083,Z1083⟩,⟨Z1616,(R Z5646 u90 90),Z1616,Z1616⟩,⟨(R u49 Z2528 49),(R Z7139 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3599,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1152,Z5044,Z1152,Z1152⟩,⟨(R u16 Z1639 16),Z5699,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2591 49),Z7224,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3811,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1276,Z5274,Z1276,Z1276⟩,⟨Z1884,Z5851,Z1884,Z1884⟩,⟨Z2893,(R Z7459 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z660 109),(R Z4328 u86 86),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1413,(R (R Z5438 u86 86) u90 90),Z1413,Z1413⟩,⟨(R Z2202 u110 110),Z6456,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3105,(R Z7597 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z998,Z4926,Z998,Z998⟩,⟨(R (R Z1543 u14 14) u62 62),Z5541,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 Z2327 109),Z6825,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3351,(R Z7740 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1172,(R (R Z5209 u86 86) u90 90),Z1172,Z1172⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5731 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2662,(R Z7264 u94 94),Z2662,Z2662⟩⟩,⟨⟨Z474,Z3863,Z474,Z474⟩,⟨Z1314,(R Z5316 u86 86),Z1314,Z1314⟩,⟨(R Z1967 u6 6),Z6008,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 Z2983 126),Z7484,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4436 u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1430,(R Z5463 u86 86),Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z6560,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3195 126),Z7626,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1020,(R Z4952 u86 86),Z1020,Z1020⟩,⟨Z1585,(R (R Z5581 u56 56) u120 120),Z1585,Z1585⟩,⟨Z2478,Z6857,Z2478,Z2478⟩,⟨Z3439,(R Z7784 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3710,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1189,Z5226,Z1189,Z1189⟩,⟨(R u43 Z1792 43),(R Z5765 u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2705,Z7419,Z2705,Z2705⟩⟩,⟨⟨(R u107 Z548 107),Z4068,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1331,Z5358,Z1331,Z1331⟩,⟨Z2038,(R Z6314 u94 94),Z2038,Z2038⟩,⟨Z3047,Z7528,Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R Z4560 u102 102),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨(R Z1461 u90 90),(R Z5493 u86 86),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2248 43),Z6686,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3258,(R Z7655 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z1036,(R Z4981 u90 90),Z1036,Z1036⟩,⟨Z1604,(R (R (R Z5621 u56 56) u90 90) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z7076,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3506,Z7826,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3759,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1212,Z5248,Z1212,Z1212⟩,⟨Z1853,Z5808,Z1853,Z1853⟩,⟨Z2807,Z7438,Z2807,Z2807⟩⟩,⟨⟨Z599,Z4216,Z599,Z599⟩,⟨Z1391,(R (R Z5408 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u72 Z2093 72),Z6406,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z3085,Z7573,Z3085,Z3085⟩⟩,⟨⟨Z979,(R (R Z4660 u56 56) u120 120),Z979,Z979⟩,⟨Z1505,(R Z5518 u90 90),Z1505,Z1505⟩,⟨(R u45 Z2297 45),Z6792,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3300,(R Z7698 u94 94),Z3300,Z3300⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u86 86),Z5009,(R (R (R Z1093 u69 69) u81 81) u86 86),(R (R (R Z1093 u69 69) u81 81) u86 86)⟩,⟨Z1620,Z5653,Z1620,Z1620⟩,⟨(R u49 Z2532 49),(R Z7144 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3609,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1156,(R (R Z5051 u56 56) u120 120),Z1156,Z1156⟩,⟨(R u16 Z1645 16),Z5708,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2605 113),(R Z7239 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3820,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1293,(R (R Z5294 u56 56) u120 120),Z1293,Z1293⟩,⟨Z1888,(R (R Z5857 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u113 Z2934 113),Z7467,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4352 u86 86),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1417,(R Z5443 u86 86),Z1417,Z1417⟩,⟨(R u43 Z2212 43),Z6476,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7601 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z1002,Z4932,Z1002,Z1002⟩,⟨Z1573,(R (R Z5555 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u45 Z2334 45),(R Z6839 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,(R Z7770 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1177,(R Z5213 u86 86),Z1177,Z1177⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5739 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2670,(R Z7402 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z484 u14 14),Z3875,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1318,Z5329,Z1318,Z1318⟩,⟨Z2002,(R Z6134 u94 94),Z2002,Z2002⟩,⟨Z2999,Z7490,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4452 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1439,(R Z5476 u86 86),Z1439,Z1439⟩,⟨(R u107 Z2236 107),(R Z6584 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7633,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1024,(R Z4959 u86 86),Z1024,Z1024⟩,⟨Z1589,(R Z5588 u90 90),Z1589,Z1589⟩,⟨(R Z2486 u80 80),Z6865,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3471,(R Z7788 u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3716,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,(R Z5235 u90 90),Z1193,Z1193⟩,⟨(R u107 Z1818 107),Z5776,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2714 113),Z7424,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4084,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1362,Z5368,Z1362,Z1362⟩,⟨Z2046,Z6328,Z2046,Z2046⟩,⟨Z3063,(R Z7533 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z936,(R (R Z4575 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1465 u90 90),(R Z5500 u86 86),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2252 43),Z6742,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3263,(R Z7659 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z1041,(R Z4986 u90 90),Z1041,Z1041⟩,⟨Z1608,(R (R Z5631 u90 90) u102 102),Z1608,Z1608⟩,⟨(R u113 Z2516 113),(R Z7086 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3522,Z7839,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3765,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5255,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1859,(R (R (R Z5819 u56 56) u102 102) u120 120),Z1859,Z1859⟩,⟨Z2828,(R Z7444 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4240 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1395,(R Z5419 u86 86),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6416 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3093,Z7577,Z3093,Z3093⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z4677 u56 56) u120 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1510,Z5523,Z1510,Z1510⟩,⟨(R u45 Z2307 45),Z6801,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3309,(R Z7702 u94 94),Z3309,Z3309⟩⟩,⟨⟨Z1099,Z5023,Z1099,Z1099⟩,⟨Z1624,Z5662,Z1624,Z1624⟩,⟨(R u113 Z2552 113),Z7191,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R (R (R Z5032 u56 56) u102 102) u120 120),Z1108,Z1108⟩,⟨Z1630,(R Z5682 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2557 113),Z7200,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z346,Z3793,Z346,Z346⟩,⟨(R u72 Z1235 72),(R (R Z5264 u56 56) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1873,(R (R (R Z5832 u56 56) u102 102) u120 120),Z1873,Z1873⟩,⟨Z2833,Z7452,Z2833,Z2833⟩⟩,⟨⟨(R Z617 u80 80),(R Z4264 u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1403,(R Z5430 u86 86),Z1403,Z1403⟩,⟨Z2175,Z6428,Z2175,Z2175⟩,⟨Z3098,(R Z7588 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z991,(R (R Z4696 u56 56) u120 120),Z991,Z991⟩,⟨(R Z1517 u94 94),Z5531,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2320 109),Z6811,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,Z7732,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨Z1161,Z5197,Z1161,Z1161⟩,⟨Z1669,Z5714,Z1669,Z1669⟩,⟨Z2648,(R Z7248 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1306 u81 81),(R (R Z5303 u56 56) u120 120),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u45 Z1899 45),Z5867,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2960,Z7475,Z2960,Z2960⟩⟩,⟨⟨(R Z773 u80 80),Z4380,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1422,(R Z5453 u86 86),Z1422,Z1422⟩,⟨(R u43 Z2224 43),(R Z6500 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3145 109),Z7609,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1007,(R Z4939 u90 90),Z1007,Z1007⟩,⟨Z1578,(R (R Z5568 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6848 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3412,(R Z7776 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,Z3680,Z161,Z161⟩,⟨Z1182,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1182,Z1182⟩,⟨Z1771,Z5746,Z1771,Z1771⟩,⟨Z2678,Z7412,Z2678,Z2678⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨Z1323,(R Z5343 u90 90),Z1323,Z1323⟩,⟨Z2018,Z6296,Z2018,Z2018⟩,⟨(R u107 Z3031 107),Z7507,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z898,Z4496,Z898,Z898⟩,⟨Z1448,(R (R Z5482 u86 86) u102 102),Z1448,Z1448⟩,⟨(R u107 Z2241 107),(R Z6592 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3234,Z7647,Z3234,Z3234⟩⟩,⟨⟨Z1029,(R Z4966 u90 90),Z1029,Z1029⟩,⟨Z1594,(R Z5603 u90 90),Z1594,Z1594⟩,⟨(R u49 Z2496 49),Z6873,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3495,(R Z7793 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,(R Z5240 u90 90),Z1198,Z1198⟩,⟨Z1837,(R (R Z5785 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z7429,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4108 u56 56) u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1383,Z5379,Z1383,Z1383⟩,⟨Z2051,Z6344,Z2051,Z2051⟩,⟨Z3074,Z7543,Z3074,Z3074⟩⟩,⟨⟨Z960,Z4596,Z960,Z960⟩,⟨Z1477,(R Z5509 u90 90),Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z6781,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3283,Z7678,Z3283,Z3283⟩⟩,⟨⟨Z1065,Z4996,Z1065,Z1065⟩,⟨Z1613,(R Z5642 u90 90),Z1613,Z1613⟩,⟨(R u49 Z2524 49),(R Z7128 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1149,Z5039,Z1149,Z1149⟩,⟨Z1636,(R (R Z5694 u56 56) u120 120),Z1636,Z1636⟩,⟨(R u49 Z2576 49),Z7216,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3800,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1255,(R Z5269 u102 102),Z1255,Z1255⟩,⟨Z1879,(R (R Z5843 u56 56) u120 120),Z1879,Z1879⟩,⟨(R Z2837 u120 120),(R Z7456 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4312,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1409,(R (R Z5434 u86 86) u90 90),Z1409,Z1409⟩,⟨Z2179,Z6442,Z2179,Z2179⟩,⟨Z3102,Z7594,Z3102,Z3102⟩⟩,⟨⟨Z995,(R (R Z4720 u56 56) u120 120),Z995,Z995⟩,⟨Z1530,Z5537,Z1530,Z1530⟩,⟨(R u109 Z2324 109),(R Z6820 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R Z7737 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1166,(R (R Z5204 u56 56) u120 120),Z1166,Z1166⟩,⟨(R (R Z1675 u80 80) u94 94),Z5724,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2652,(R Z7259 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1311,(R (R Z5309 u56 56) u120 120),Z1311,Z1311⟩,⟨Z1964,Z5984,Z1964,Z1964⟩,⟨(R Z2971 u62 62),Z7480,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4424 u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1426,(R Z5459 u86 86),Z1426,Z1426⟩,⟨(R u107 Z2228 107),(R Z6536 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3185 126),Z7618,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z1017,Z4945,Z1017,Z1017⟩,⟨Z1582,Z5576,Z1582,Z1582⟩,⟨Z2435,(R Z6852 u94 94),Z2435,Z2435⟩,⟨Z3433,(R Z7781 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z165,Z3691,Z165,Z165⟩,⟨Z1186,Z5223,Z1186,Z1186⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R Z5757 u56 56) u120 120),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u49 Z2682 49),Z7416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4056,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1327,(R Z5349 u90 90),Z1327,Z1327⟩,⟨Z2023,Z6304,Z2023,Z2023⟩,⟨(R u107 Z3041 107),(R Z7513 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z907,Z4536,Z907,Z907⟩,⟨Z1458,(R (R Z5487 u86 86) u102 102),Z1458,Z1458⟩,⟨(R u43 Z2245 43),Z6620,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3239,(R Z7652 u94 94),Z3239,Z3239⟩⟩,⟨⟨Z1033,(R (R Z4975 u56 56) u120 120),Z1033,Z1033⟩,⟨Z1601,(R (R (R Z5613 u56 56) u90 90) u120 120),Z1601,Z1601⟩,⟨(R u113 Z2507 113),Z7069,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,Z7811,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3741,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1202,(R Z5244 u90 90),Z1202,Z1202⟩,⟨Z1847,Z5802,Z1847,Z1847⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),Z7433,(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4204 u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1388,(R (R (R Z5393 u56 56) u102 102) u120 120),Z1388,Z1388⟩,⟨Z2080,(R Z6368 u94 94),Z2080,Z2080⟩,⟨Z3078,(R Z7569 u94 94),Z3078,Z3078⟩⟩,⟨⟨Z969,(R Z4628 u102 102),Z969,Z969⟩,⟨Z1490,(R (R Z5513 u90 90) u102 102),Z1490,Z1490⟩,⟨(R u107 Z2277 107),Z6787,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3294 126),Z7691,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R Z1089 u69 69) u81 81) u86 86),Z5006,(R (R (R Z1089 u69 69) u81 81) u86 86),(R (R (R Z1089 u69 69) u81 81) u86 86)⟩,⟨Z1617,(R (R (R Z5647 u56 56) u90 90) u120 120),Z1617,Z1617⟩,⟨(R u49 Z2529 49),(R Z7140 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3601,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1153,Z5046,Z1153,Z1153⟩,⟨(R u16 Z1641 16),Z5701,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2602 113),Z7227,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3813,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1278,Z5276,Z1278,Z1278⟩,⟨Z1885,(R (R Z5853 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2902 49),(R Z7460 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4336 u86 86),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1414,(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),Z1414,Z1414⟩,⟨(R Z2203 u110 110),(R Z6458 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u45 Z3117 45),(R Z7598 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z999,Z4928,Z999,Z999⟩,⟨(R (R Z1544 u14 14) u62 62),(R (R Z5547 u56 56) u120 120),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6828,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3352,Z7748,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1174,(R Z5210 u86 86),Z1174,Z1174⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5734 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2663,Z7398,Z2663,Z2663⟩⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,⟨Z1315,(R Z5317 u86 86),Z1315,Z1315⟩,⟨(R Z1968 u6 6),Z6012,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u126 Z2984 126),Z7485,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R Z4440 u90 90) u102 102),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1431,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1431,Z1431⟩,⟨(R u107 Z2233 107),(R Z6572 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7627,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z1021,(R (R Z4953 u86 86) u90 90),Z1021,Z1021⟩,⟨Z1586,(R (R Z5583 u56 56) u120 120),Z1586,Z1586⟩,⟨(R (R Z2483 u80 80) u110 110),Z6862,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3460,(R Z7785 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3712,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1190,Z5230,Z1190,Z1190⟩,⟨(R u43 Z1793 43),(R (R Z5770 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2708 113),Z7421,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4072 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1333,(R (R Z5359 u56 56) u120 120),Z1333,Z1333⟩,⟨Z2041,(R Z6316 u94 94),Z2041,Z2041⟩,⟨Z3052,Z7530,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u86 86),Z4568,(R (R (R Z932 u66 66) u81 81) u86 86),(R (R (R Z932 u66 66) u81 81) u86 86)⟩,⟨(R Z1462 u90 90),(R Z5494 u86 86),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u43 Z2249 43),Z6688,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3260,(R Z7656 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z1037,(R Z4982 u90 90),Z1037,Z1037⟩,⟨Z1605,(R Z5622 u90 90),Z1605,Z1605⟩,⟨(R u113 Z2512 113),Z7077,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3517,Z7828,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3760,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1222 u8 8),Z5252,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1856,(R (R Z5811 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2809 u56 56),Z7440,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z605,Z4220,Z605,Z605⟩,⟨Z1392,(R (R Z5412 u56 56) u120 120),Z1392,Z1392⟩,⟨(R (R Z2096 u102 102) u120 120),Z6410,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z3087,Z7574,Z3087,Z3087⟩⟩,⟨⟨Z980,Z4661,Z980,Z980⟩,⟨Z1506,(R Z5520 u90 90),Z1506,Z1506⟩,⟨(R u45 Z2298 45),Z6794,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3302 126),(R Z7699 u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5011,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1621,Z5657,Z1621,Z1621⟩,⟨(R u113 Z2549 113),Z7149,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1157,(R (R Z5053 u56 56) u120 120),Z1157,Z1157⟩,⟨Z1647,(R Z5709 u102 102),Z1647,Z1647⟩,⟨(R u113 Z2614 113),Z7240,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3823,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5295,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1889,(R (R Z5859 u56 56) u120 120),Z1889,Z1889⟩,⟨(R u113 Z2937 113),Z7468,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1418,(R (R Z5446 u86 86) u102 102),Z1418,Z1418⟩,⟨(R u43 Z2213 43),Z6478,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7602 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z1003,(R (R Z4933 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1574,Z5558,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6841,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3382,(R Z7771 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,Z3671,Z139,Z139⟩,⟨Z1178,(R (R Z5214 u86 86) u102 102),Z1178,Z1178⟩,⟨Z1731,Z5740,Z1731,Z1731⟩,⟨Z2674,Z7405,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z486 78),Z3880,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1319,Z5330,Z1319,Z1319⟩,⟨Z2003,(R Z6136 u94 94),Z2003,Z2003⟩,⟨(R u43 Z3005 43),(R Z7492 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1444,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1444,Z1444⟩,⟨(R u107 Z2237 107),(R Z6585 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7634 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1025,(R Z4961 u86 86),Z1025,Z1025⟩,⟨Z1590,(R Z5593 u90 90),Z1590,Z1590⟩,⟨(R u49 Z2490 49),Z6869,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R Z7789 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3718,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,(R Z5236 u90 90),Z1194,Z1194⟩,⟨(R u107 Z1819 107),(R (R Z5779 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),(R Z7425 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4088,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1365,(R (R Z5369 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2047,Z6332,Z2047,Z2047⟩,⟨Z3065,(R Z7534 u94 94),Z3065,Z3065⟩⟩,⟨⟨Z941,(R (R Z4576 u56 56) u120 120),Z941,Z941⟩,⟨Z1466,(R Z5502 u86 86),Z1466,Z1466⟩,⟨(R u107 Z2269 107),Z6751,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3264,Z7663,Z3264,Z3264⟩⟩,⟨⟨Z1042,(R (R (R Z4987 u56 56) u90 90) u120 120),Z1042,Z1042⟩,⟨Z1609,(R (R (R Z5634 u56 56) u90 90) u120 120),Z1609,Z1609⟩,⟨(R u113 Z2518 113),(R Z7098 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3524,Z7845,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u72 Z336 72),Z3767,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5257,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1862,(R (R (R Z5824 u56 56) u102 102) u120 120),Z1862,Z1862⟩,⟨Z2829,Z7447,Z2829,Z2829⟩⟩,⟨⟨(R Z613 u80 80),Z4244,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1397,(R Z5420 u86 86),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6418,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3094,Z7578,Z3094,Z3094⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4679 u56 56) u120 120),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1513 u94 94),Z5525,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2309 45),Z6805,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3315 u120 120),(R Z7703 u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1100,Z5024,Z1100,Z1100⟩,⟨Z1625,(R (R Z5668 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u113 Z2553 113),Z7192,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,(R Z5033 u102 102),Z1110,Z1110⟩,⟨(R u16 Z1631 16),(R (R (R Z5683 u56 56) u102 102) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2558 113),Z7201,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3794,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u72 Z1244 72),Z5265,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z1875,(R (R (R Z5834 u56 56) u102 102) u120 120),Z1875,Z1875⟩,⟨(R Z2834 u120 120),(R Z7453 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z618,Z4268,Z618,Z618⟩,⟨Z1404,(R (R Z5431 u86 86) u90 90),Z1404,Z1404⟩,⟨Z2176,Z6430,Z2176,Z2176⟩,⟨Z3099,Z7590,Z3099,Z3099⟩⟩,⟨⟨Z992,Z4700,Z992,Z992⟩,⟨Z1520,Z5532,Z1520,Z1520⟩,⟨(R u109 Z2321 109),Z6812,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R Z7733 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1162,Z5198,Z1162,Z1162⟩,⟨(R (R Z1672 u80 80) u94 94),Z5716,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R Z2649 u56 56),Z7251,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1308,Z5304,Z1308,Z1308⟩,⟨(R u109 Z1930 109),(R (R Z5870 u56 56) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2962,Z7477,Z2962,Z2962⟩⟩,⟨⟨(R Z774 u80 80),Z4404,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1423,(R Z5454 u86 86),Z1423,Z1423⟩,⟨(R u43 Z2225 43),Z6504,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3147 109),Z7612,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1008,Z4940,Z1008,Z1008⟩,⟨Z1579,Z5571,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6849 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3417,(R Z7777 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3682,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1183,(R Z5219 u86 86),Z1183,Z1183⟩,⟨(R (R Z1779 u66 66) u102 102),(R (R Z5747 u56 56) u120 120),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R Z2679 u120 120),Z7413,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3885,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1324,(R Z5345 u90 90),Z1324,Z1324⟩,⟨Z2020,Z6298,Z2020,Z2020⟩,⟨(R u107 Z3033 107),Z7510,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z904,(R (R Z4500 u56 56) u120 120),Z904,Z904⟩,⟨Z1449,(R (R Z5483 u86 86) u102 102),Z1449,Z1449⟩,⟨Z2242,(R Z6596 u94 94),Z2242,Z2242⟩,⟨Z3235,Z7648,Z3235,Z3235⟩⟩,⟨⟨Z1030,Z4968,Z1030,Z1030⟩,⟨Z1596,(R (R (R Z5604 u56 56) u90 90) u120 120),Z1596,Z1596⟩,⟨(R u49 Z2499 49),Z6874,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3496,(R Z7795 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z300,Z3735,Z300,Z300⟩,⟨Z1199,(R Z5241 u90 90),Z1199,Z1199⟩,⟨Z1838,(R Z5791 u102 102),Z1838,Z1838⟩,⟨Z2734,Z7430,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z576 16),Z4112,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1385,Z5385,Z1385,Z1385⟩,⟨Z2054,Z6350,Z2054,Z2054⟩,⟨Z3075,Z7552,Z3075,Z3075⟩⟩,⟨⟨Z962,Z4604,Z962,Z962⟩,⟨Z1487,(R Z5510 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2274 107),Z6783,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3285 u56 56) u62 62),Z7683,(R (R Z3285 u56 56) u62 62),(R (R Z3285 u56 56) u62 62)⟩⟩,⟨⟨Z1067,(R (R Z4998 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1614,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1614,Z1614⟩,⟨(R u49 Z2525 49),Z7134,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1150,Z5042,Z1150,Z1150⟩,⟨(R u16 Z1637 16),Z5697,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2579 49),Z7217,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3809,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1261,Z5271,Z1261,Z1261⟩,⟨Z1880,(R (R Z5847 u56 56) u120 120),Z1880,Z1880⟩,⟨(R Z2838 u120 120),(R Z7457 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4320 u86 86) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1410,(R (R (R Z5435 u86 86) u90 90) u102 102),Z1410,Z1410⟩,⟨Z2197,Z6446,Z2197,Z2197⟩,⟨Z3103,Z7595,Z3103,Z3103⟩⟩,⟨⟨Z996,(R Z4922 u86 86),Z996,Z996⟩,⟨(R Z1540 u14 14),(R (R Z5538 u56 56) u120 120),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2325 109),Z6823,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7738 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z5207,Z1167,Z1167⟩,⟨(R Z1676 u80 80),(R Z5727 u102 102),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R Z2653 u56 56),(R Z7261 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1312,Z5311,Z1312,Z1312⟩,⟨(R Z1965 u6 6),Z5992,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u126 Z2973 126),Z7482,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4428 u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1428,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1428,Z1428⟩,⟨(R u107 Z2229 107),Z6540,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3186 126),Z7619,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1018,(R (R Z4948 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1583,(R (R Z5577 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u16 Z2455 16),(R Z6853 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3434,(R Z7782 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3707,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1187,Z5224,Z1187,Z1187⟩,⟨Z1784,Z5758,Z1784,Z1784⟩,⟨(R u49 Z2688 49),Z7417,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4060,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1328,(R Z5351 u90 90),Z1328,Z1328⟩,⟨Z2025,Z6308,Z2025,Z2025⟩,⟨(R u107 Z3042 107),(R Z7522 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z908,(R (R Z4540 u56 56) u120 120),Z908,Z908⟩,⟨Z1459,(R Z5489 u86 86),Z1459,Z1459⟩,⟨(R u43 Z2246 43),Z6664,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3244,(R Z7653 u94 94),Z3244,Z3244⟩⟩,⟨⟨Z1034,(R Z4979 u90 90),Z1034,Z1034⟩,⟨Z1602,(R Z5614 u90 90),Z1602,Z1602⟩,⟨(R u113 Z2508 113),Z7070,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z7819,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3756,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1203,(R Z5246 u90 90),Z1203,Z1203⟩,⟨Z1849,(R (R Z5803 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2787,Z7434,Z2787,Z2787⟩⟩,⟨⟨Z589,Z4208,Z589,Z589⟩,⟨Z1389,(R (R Z5399 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u72 Z2082 72),Z6402,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z3080,Z7570,Z3080,Z3080⟩⟩,⟨⟨Z970,(R Z4632 u102 102),Z970,Z970⟩,⟨Z1492,(R Z5515 u90 90),Z1492,Z1492⟩,⟨(R u107 Z2278 107),Z6788,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3296,Z7695,Z3296,Z3296⟩⟩,⟨⟨(R (R Z1090 u81 81) u86 86),Z5007,(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1618,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1618,Z1618⟩,⟨(R u49 Z2530 49),(R Z7141 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,(R (R Z5047 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u16 Z1642 16),(R (R Z5702 u56 56) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2603 113),(R Z7229 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3816,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1279,(R (R Z5281 u56 56) u120 120),Z1279,Z1279⟩,⟨Z1886,Z5854,Z1886,Z1886⟩,⟨(R u113 Z2921 113),Z7463,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R Z4340 u86 86) u102 102),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1415,(R (R Z5440 u86 86) u90 90),Z1415,Z1415⟩,⟨(R Z2204 u110 110),(R Z6460 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u45 Z3121 45),(R Z7599 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1000,(R Z4929 u102 102),Z1000,Z1000⟩,⟨(R (R Z1545 u14 14) u62 62),Z5548,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u45 Z2330 45),(R Z6830 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,Z7759,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,(R Z5211 u86 86),Z1175,Z1175⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5735,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2664,Z7399,Z2664,Z2664⟩⟩,⟨⟨(R Z480 u14 14),Z3866,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1316,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1316,Z1316⟩,⟨(R Z1969 u6 6),Z6118,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u126 Z2989 126),Z7488,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4444 u90 90),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1432,(R (R Z5473 u86 86) u102 102),Z1432,Z1432⟩,⟨(R u107 Z2234 107),(R Z6578 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7628,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1022,(R Z4955 u86 86),Z1022,Z1022⟩,⟨Z1587,Z5585,Z1587,Z1587⟩,⟨(R (R Z2484 u80 80) u110 110),Z6863,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3465,(R Z7786 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3713,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1191,(R (R Z5231 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1807,Z5771,Z1807,Z1807⟩,⟨(R u113 Z2712 113),Z7422,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4076,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1360,Z5360,Z1360,Z1360⟩,⟨Z2043,Z6320,Z2043,Z2043⟩,⟨Z3053,(R Z7531 u94 94),Z3053,Z3053⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),Z4572,(R (R (R Z933 u66 66) u81 81) u90 90),(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨(R Z1463 u90 90),(R (R (R Z5495 u56 56) u86 86) u120 120),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2250 43),Z6733,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3261,(R Z7657 u94 94),Z3261,Z3261⟩⟩,⟨⟨Z1038,(R (R Z4983 u90 90) u102 102),Z1038,Z1038⟩,⟨Z1606,(R Z5624 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z7078,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3519,Z7833,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3762,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1223 u56 56),Z5253,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1857,(R (R Z5813 u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2810 u56 56),Z7442,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z607,(R Z4224 u102 102),Z607,Z607⟩,⟨Z1393,(R (R Z5414 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6412,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3089,Z7575,Z3089,Z3089⟩⟩,⟨⟨(R Z983 u81 81),Z4663,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1507,Z5521,Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R Z6797 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3303 126),(R Z7700 u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z1096,(R (R Z5017 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1622,Z5658,Z1622,Z1622⟩,⟨(R u113 Z2550 113),Z7189,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,Z5055,Z1158,Z1158⟩,⟨Z1656,Z5711,Z1656,Z1656⟩,⟨(R u113 Z2616 113),Z7242,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3825,Z406,Z406⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5299 u56 56) u120 120),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z1890,Z5861,Z1890,Z1890⟩,⟨Z2946,Z7469,Z2946,Z2946⟩⟩,⟨⟨Z750,(R Z4368 u86 86),Z750,Z750⟩,⟨Z1419,(R Z5447 u86 86),Z1419,Z1419⟩,⟨(R u43 Z2214 43),Z6480,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7603 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z1004,Z4934,Z1004,Z1004⟩,⟨Z1575,(R Z5561 u102 102),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6842,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3385,(R Z7772 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨Z1179,(R Z5215 u86 86),Z1179,Z1179⟩,⟨Z1742,Z5742,Z1742,Z1742⟩,⟨(R Z2675 u120 120),Z7406,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u78 Z492 78),Z3881,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1320,(R (R Z5336 u56 56) u120 120),Z1320,Z1320⟩,⟨Z2006,Z6160,Z2006,Z2006⟩,⟨(R u43 Z3009 43),Z7501,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4468 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1445,(R Z5478 u86 86),Z1445,Z1445⟩,⟨(R u107 Z2238 107),(R Z6586 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,Z7639,Z3211,Z3211⟩⟩,⟨⟨Z1026,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1026,Z1026⟩,⟨Z1591,(R (R (R Z5594 u56 56) u90 90) u120 120),Z1591,Z1591⟩,⟨(R u49 Z2491 49),Z6870,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z7790 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3719,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1195,(R Z5237 u90 90),Z1195,Z1195⟩,⟨(R u107 Z1827 107),Z5780,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),Z7426,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,(R Z4092 u102 102),Z559,Z559⟩,⟨Z1371,Z5372,Z1371,Z1371⟩,⟨Z2048,Z6334,Z2048,Z2048⟩,⟨Z3067,(R Z7535 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z957,Z4580,Z957,Z957⟩,⟨Z1467,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1467,Z1467⟩,⟨(R u107 Z2270 107),Z6758,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3270,Z7667,Z3270,Z3270⟩⟩,⟨⟨Z1044,(R Z4988 u90 90),Z1044,Z1044⟩,⟨Z1610,(R Z5638 u90 90),Z1610,Z1610⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7103,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3525⟩⟩,⟨⟨⟨Z343,Z3769,Z343,Z343⟩,⟨(R (R Z1227 u8 8) u56 56),Z5258,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1863,(R (R (R Z5828 u56 56) u102 102) u120 120),Z1863,Z1863⟩,⟨Z2830,Z7448,Z2830,Z2830⟩⟩,⟨⟨(R Z614 u80 80),Z4252,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1398,(R (R Z5423 u86 86) u102 102),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6420,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3095,(R Z7579 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4680 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1514 u94 94),Z5527,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2310 45),Z6806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,(R Z7704 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1102,(R (R Z5025 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1626,Z5669,Z1626,Z1626⟩,⟨(R u113 Z2554 113),(R Z7193 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1113,Z5037,Z1113,Z1113⟩,⟨Z1632,(R (R Z5689 u56 56) u120 120),Z1632,Z1632⟩,⟨Z2574,Z7203,Z2574,Z2574⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3795,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R Z1249 u86 86) u120 120),Z5267,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1876,Z5838,Z1876,Z1876⟩,⟨(R Z2835 u120 120),(R Z7454 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4272,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1407,(R (R Z5432 u86 86) u90 90),Z1407,Z1407⟩,⟨Z2177,Z6434,Z2177,Z2177⟩,⟨Z3100,Z7592,Z3100,Z3100⟩⟩,⟨⟨Z993,Z4708,Z993,Z993⟩,⟨Z1521,(R Z5534 u102 102),Z1521,Z1521⟩,⟨(R u109 Z2322 109),Z6813,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R Z7735 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1163,Z5201,Z1163,Z1163⟩,⟨(R Z1673 u94 94),Z5720,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2650 u56 56),Z7255,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,Z5306,Z1309,Z1309⟩,⟨(R (R Z1939 u69 69) u102 102),Z5972,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2966,Z7478,Z2966,Z2966⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4408 u56 56) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1424,(R (R Z5456 u86 86) u102 102),Z1424,Z1424⟩,⟨(R u107 Z2226 107),Z6528,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),Z7613,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1009,Z4942,Z1009,Z1009⟩,⟨Z1580,Z5572,Z1580,Z1580⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6850 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3418,(R Z7778 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3683,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1184,(R Z5221 u86 86),Z1184,Z1184⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R Z5749 u56 56) u120 120),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R Z2680 u120 120),(R Z7414 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3886,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1325,(R Z5347 u90 90),Z1325,Z1325⟩,⟨Z2021,Z6300,Z2021,Z2021⟩,⟨(R u107 Z3035 107),Z7511,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z905,Z4512,Z905,Z905⟩,⟨Z1456,(R (R (R (R Z5484 u56 56) u86 86) u102 102) u120 120),Z1456,Z1456⟩,⟨(R u43 Z2243 43),(R Z6598 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3236,Z7649,Z3236,Z3236⟩⟩,⟨⟨Z1031,(R Z4971 u102 102),Z1031,Z1031⟩,⟨Z1599,(R Z5611 u90 90),Z1599,Z1599⟩,⟨(R u49 Z2505 49),Z6877,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7796 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z320,Z3737,Z320,Z320⟩,⟨Z1200,(R Z5242 u90 90),Z1200,Z1200⟩,⟨Z1840,(R (R (R Z5792 u56 56) u102 102) u120 120),Z1840,Z1840⟩,⟨(R (R Z2756 u56 56) u62 62),Z7431,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u16 Z577 16),Z4120,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1386,(R (R Z5386 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2060,Z6356,Z2060,Z2060⟩,⟨Z3076,Z7567,Z3076,Z3076⟩⟩,⟨⟨Z967,(R (R Z4608 u56 56) u120 120),Z967,Z967⟩,⟨Z1488,(R Z5511 u90 90),Z1488,Z1488⟩,⟨(R u107 Z2275 107),(R Z6784 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3291 126),Z7684,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1068,Z4999,Z1068,Z1068⟩,⟨Z1615,(R Z5644 u90 90),Z1615,Z1615⟩,⟨(R u49 Z2526 49),(R Z7138 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,(R (R Z5043 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1638,(R (R Z5698 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u49 Z2588 49),(R Z7218 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3810,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1275,(R (R Z5273 u56 56) u120 120),Z1275,Z1275⟩,⟨Z1883,(R (R Z5849 u56 56) u120 120),Z1883,Z1883⟩,⟨Z2839,(R Z7458 u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u109 Z657 109),(R Z4324 u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1411,(R (R Z5436 u86 86) u90 90),Z1411,Z1411⟩,⟨Z2201,Z6449,Z2201,Z2201⟩,⟨Z3104,Z7596,Z3104,Z3104⟩⟩,⟨⟨Z997,Z4925,Z997,Z997⟩,⟨(R Z1541 u62 62),Z5539,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 Z2326 109),Z6824,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7739 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R Z5208 u86 86),Z1168,Z1168⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (R Z5728 u56 56) u102 102) u120 120),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2654 u56 56),(R Z7263 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z463,Z3862,Z463,Z463⟩,⟨Z1313,(R (R Z5314 u86 86) u90 90),Z1313,Z1313⟩,⟨(R Z1966 u6 6),Z6006,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u126 Z2978 126),Z7483,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4432 u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1429,(R Z5461 u86 86),Z1429,Z1429⟩,⟨(R u107 Z2230 107),Z6552,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3189 126),Z7623,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1019,Z4949,Z1019,Z1019⟩,⟨Z1584,Z5580,Z1584,Z1584⟩,⟨Z2456,(R Z6855 u94 94),Z2456,Z2456⟩,⟨Z3437,(R Z7783 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3708,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1188,Z5225,Z1188,Z1188⟩,⟨(R u43 Z1789 43),(R (R (R Z5764 u56 56) u102 102) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),Z7418,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4064 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1330,Z5353,Z1330,Z1330⟩,⟨Z2026,Z6312,Z2026,Z2026⟩,⟨(R u107 Z3044 107),Z7526,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),Z4556,(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90)⟩,⟨(R Z1460 u90 90),(R (R (R Z5490 u56 56) u86 86) u120 120),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2247 43),Z6672,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3246,(R Z7654 u94 94),Z3246,Z3246⟩⟩,⟨⟨Z1035,(R Z4980 u90 90),Z1035,Z1035⟩,⟨Z1603,(R (R Z5617 u90 90) u102 102),Z1603,Z1603⟩,⟨(R u113 Z2509 113),(R Z7073 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7823,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3758,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1206,Z5247,Z1206,Z1206⟩,⟨Z1850,(R (R Z5807 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2801,(R Z7435 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z594,Z4212,Z594,Z594⟩,⟨Z1390,(R (R Z5404 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u72 Z2084 72),Z6404,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z3082,Z7572,Z3082,Z3082⟩⟩,⟨⟨Z972,(R (R (R Z4636 u56 56) u102 102) u120 120),Z972,Z972⟩,⟨Z1503,(R (R (R Z5517 u56 56) u90 90) u120 120),Z1503,Z1503⟩,⟨Z2294,Z6789,Z2294,Z2294⟩,⟨Z3297,(R Z7697 u94 94),Z3297,Z3297⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u86 86),(R (R Z5008 u56 56) u120 120),(R (R (R Z1091 u69 69) u81 81) u86 86),(R (R (R Z1091 u69 69) u81 81) u86 86)⟩,⟨Z1619,(R Z5651 u90 90),Z1619,Z1619⟩,⟨(R u49 Z2531 49),(R Z7142 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3608,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1155,Z5048,Z1155,Z1155⟩,⟨(R u16 Z1644 16),(R (R Z5704 u56 56) u120 120),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2604 113),Z7238,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3817,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1292,(R (R (R Z5288 u56 56) u102 102) u120 120),Z1292,Z1292⟩,⟨Z1887,Z5856,Z1887,Z1887⟩,⟨(R u113 Z2928 113),Z7464,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R Z4344 u86 86),Z724,Z724⟩,⟨Z1416,(R (R Z5442 u86 86) u90 90),Z1416,Z1416⟩,⟨(R u43 Z2211 43),Z6474,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u45 Z3125 45),(R Z7600 u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z1001,Z4931,Z1001,Z1001⟩,⟨Z1572,Z5550,Z1572,Z1572⟩,⟨(R u45 Z2331 45),Z6833,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,Z7762,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1176,(R Z5212 u86 86),Z1176,Z1176⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5738,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2669,Z7401,Z2669,Z2669⟩⟩,⟨⟨(R Z481 u14 14),Z3868,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1317,(R Z5327 u90 90),Z1317,Z1317⟩,⟨Z1996,Z6132,Z1996,Z1996⟩,⟨(R Z2996 u90 90),Z7489,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4448 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1434,(R Z5474 u86 86),Z1434,Z1434⟩,⟨(R u107 Z2235 107),(R Z6580 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7629,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1023,(R (R Z4958 u86 86) u102 102),Z1023,Z1023⟩,⟨Z1588,(R Z5587 u90 90),Z1588,Z1588⟩,⟨(R (R Z2485 u80 80) u110 110),Z6864,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3467,(R Z7787 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z176,Z3715,Z176,Z176⟩,⟨Z1192,Z5234,Z1192,Z1192⟩,⟨(R u107 Z1815 107),(R (R Z5775 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2713 113),Z7423,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4080,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1361,Z5364,Z1361,Z1361⟩,⟨Z2044,Z6326,Z2044,Z2044⟩,⟨Z3054,(R Z7532 u94 94),Z3054,Z3054⟩⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R (R Z4573 u56 56) u120 120),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1464,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1464,Z1464⟩,⟨(R u43 Z2251 43),(R Z6739 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3262,(R Z7658 u94 94),Z3262,Z3262⟩⟩,⟨⟨Z1040,(R Z4985 u90 90),Z1040,Z1040⟩,⟨Z1607,(R (R (R (R Z5628 u56 56) u90 90) u102 102) u120 120),Z1607,Z1607⟩,⟨(R u113 Z2515 113),Z7081,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3521,Z7836,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3763,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5254 u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1858,Z5815,Z1858,Z1858⟩,⟨Z2827,Z7443,Z2827,Z2827⟩⟩,⟨⟨Z611,Z4236,Z611,Z611⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6414 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3091,Z7576,Z3091,Z3091⟩⟩,⟨⟨(R Z984 u81 81),Z4676,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1509,Z5522,Z1509,Z1509⟩,⟨(R u45 Z2300 45),Z6800,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3306 126),(R Z7701 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1097,Z5018,Z1097,Z1097⟩,⟨Z1623,(R (R Z5659 u56 56) u120 120),Z1623,Z1623⟩,⟨(R u113 Z2551 113),Z7190,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1159,Z5194,Z1159,Z1159⟩,⟨Z1658,Z5712,Z1658,Z1658⟩,⟨(R u113 Z2617 113),Z7246,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5300,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u45 Z1892 45),(R (R Z5863 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2949,Z7470,Z2949,Z2949⟩⟩,⟨⟨Z764,(R Z4372 u90 90),Z764,Z764⟩,⟨Z1420,(R Z5449 u86 86),Z1420,Z1420⟩,⟨(R u43 Z2222 43),Z6492,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7604 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z1005,Z4936,Z1005,Z1005⟩,⟨Z1576,(R (R (R Z5562 u56 56) u102 102) u120 120),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6844,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3388,(R Z7773 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z150,Z3674,Z150,Z150⟩,⟨Z1180,(R Z5216 u86 86),Z1180,Z1180⟩,⟨Z1754,(R (R Z5743 u56 56) u120 120),Z1754,Z1754⟩,⟨(R Z2676 u120 120),Z7410,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u78 Z498 78),Z3882,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1321,Z5339,Z1321,Z1321⟩,⟨Z2015,Z6182,Z2015,Z2015⟩,⟨(R u43 Z3018 43),Z7502,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨Z1446,(R Z5480 u86 86),Z1446,Z1446⟩,⟨(R u107 Z2239 107),(R Z6587 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3220,(R Z7643 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1027,(R Z4963 u86 86),Z1027,Z1027⟩,⟨Z1592,(R Z5595 u90 90),Z1592,Z1592⟩,⟨(R u49 Z2492 49),Z6871,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3491,(R Z7791 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z187,Z3722,Z187,Z187⟩,⟨Z1196,(R Z5238 u90 90),Z1196,Z1196⟩,⟨(R u107 Z1828 107),Z5782,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2720 113),Z7427,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,⟨Z1381,Z5375,Z1381,Z1381⟩,⟨Z2049,Z6336,Z2049,Z2049⟩,⟨Z3070,(R Z7536 u94 94),Z3070,Z3070⟩⟩,⟨⟨Z958,Z4588,Z958,Z958⟩,⟨Z1468,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1468,Z1468⟩,⟨(R u107 Z2271 107),Z6779,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3271,Z7669,Z3271,Z3271⟩⟩,⟨⟨Z1063,(R Z4990 u90 90),Z1063,Z1063⟩,⟨Z1611,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1611,Z1611⟩,⟨Z2522,Z7104,Z2522,Z2522⟩,Z3540⟩⟩,⟨⟨⟨Z344,Z3773,Z344,Z344⟩,⟨Z1232,Z5262,Z1232,Z1232⟩,⟨Z1866,(R Z5829 u102 102),Z1866,Z1866⟩,⟨Z2831,Z7449,Z2831,Z2831⟩⟩,⟨⟨Z615,Z4260,Z615,Z615⟩,⟨Z1400,(R Z5426 u86 86),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6422,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3096,Z7584,Z3096,Z3096⟩⟩,⟨⟨Z989,(R (R Z4693 u56 56) u120 120),Z989,Z989⟩,⟨(R Z1515 u94 94),(R (R Z5528 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2311 45),Z6808,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3318,Z7708,Z3318,Z3318⟩⟩,⟨⟨Z1104,Z5026,Z1104,Z1104⟩,⟨Z1627,Z5671,Z1627,Z1627⟩,⟨(R u113 Z2555 113),Z7194,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31288 ok31288)
