import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s28479 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213327) (lf 3589) (lf 3589)) (node (lf 32124526247) (lf 17070110579736) (lf 32124526247) (lf 32124526247)) (node (lf 11688643994620996) (lf 14523476500522) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 32408721101) (lf 15964963917860) (lf 32408721101) (lf 32408721101))) (node (node (lf 73355) (lf 42749976) (lf 73355) (lf 73355)) (node (lf 64320165) (lf 8883525435584542) (lf 64320165) (lf 64320165)) (node (lf 16522794080456) (lf 8314800089090056) (lf 16522794080456) (lf 16522794080456)) (node (lf 32408720081) (lf 7331428933073962) (lf 32408720081) (lf 32408720081))) (node (node (lf 6564361) (lf 13770115551286) (lf 6564361) (lf 6564361)) (node (lf 25145726619) (lf 8883527583068206) (lf 25145726619) (lf 25145726619)) (node (lf 25475669) (lf 8177086256685064) (lf 25475669) (lf 25475669)) (node (lf 33481405113) (lf 14319173532732) (lf 33481405113) (lf 33481405113))) (node (node (lf 7661178405) (lf 13765120637976) (lf 7661178405) (lf 7661178405)) (node (lf 35395) (lf 8882980243169344) (lf 35395) (lf 35395)) (node (lf 62245541) (lf 12664263700500) (lf 62245541) (lf 62245541)) (lf 218023))) (node (node (node (lf 99979) (lf 215393) (lf 99979) (lf 99979)) (node (lf 8385998717799566) (lf 14039999598622) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020685853485732878) (lf 16246162642992) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12885191691901998) (lf 12254362756134) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 23529856651) (lf 33337176088) (lf 23529856651) (lf 23529856651)) (node (lf 15988452903) (lf 15418152481832) (lf 15988452903) (lf 15988452903)) (node (lf 8600133718083732) (lf 6485625043702792) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16808995443) (lf 12255704933424) (lf 16808995443) (lf 16808995443))) (node (node (lf 113301) (lf 17068651507770) (lf 113301) (lf 113301)) (node (lf 8740695599) (lf 8459666921144374) (lf 8740695599) (lf 8740695599)) (node (lf 48719) (lf 6274107298039822) (lf 48719) (lf 48719)) (node (lf 128699) (lf 16248963387452) (lf 128699) (lf 128699))) (node (node (lf 14105727497) (lf 32241635352) (lf 14105727497) (lf 14105727497)) (node (lf 8036632260609156) (lf 8458432923343948) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60657319) (lf 6204153822991396) (lf 60657319) (lf 60657319)) (lf 202021))) (node (node (node (lf 43330181) (lf 201071) (lf 43330181) (lf 43330181)) (node (lf 29655601) (lf 8456777481874462) (lf 29655601) (lf 29655601)) (node (lf 21274189) (lf 28371386436) (lf 21274189) (lf 21274189)) (node (lf 62758575) (lf 8316590822030374) (lf 62758575) (lf 62758575))) (node (node (lf 21258767) (lf 17068644167710) (lf 21258767) (lf 21258767)) (node (lf 94777) (lf 16520084232232) (lf 94777) (lf 94777)) (node (lf 111193) (lf 12250336224264) (lf 111193) (lf 111193)) (node (lf 65399509) (lf 7331842055243824) (lf 65399509) (lf 65399509))) (node (node (lf 49695) (lf 15420057501768) (lf 49695) (lf 49695)) (node (lf 50691759) (lf 7895343110854714) (lf 50691759) (lf 50691759)) (node (lf 120549) (lf 12663458394126) (lf 120549) (lf 120549)) (node (lf 17419646130396) (lf 8600956045414468) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 28595749) (lf 16517131430936) (lf 28595749) (lf 28595749)) (node (lf 5912387943877872708) (lf 8883534293954656) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33483510501) (lf 12116673191972) (lf 33483510501) (lf 33483510501)) (lf 197939))) (node (node (node (lf 52252295) (lf 213369) (lf 52252295) (lf 52252295)) (node (lf 10774259678340642) (lf 8739489411272734) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 29672017) (lf 8383657005292552) (lf 29672017) (lf 29672017)) (node (lf 17343765073) (lf 8386135469876266) (lf 17343765073) (lf 17343765073))) (node (node (lf 18977856170500) (lf 33337176104) (lf 18977856170500) (lf 18977856170500)) (node (lf 65368759) (lf 7894104549651502) (lf 65368759) (lf 65368759)) (node (lf 47691) (lf 15961199507464) (lf 47691) (lf 47691)) (node (lf 17345867369) (lf 15966836652082) (lf 17345867369) (lf 17345867369))) (node (node (lf 60115589) (lf 17070935568468) (lf 60115589) (lf 60115589)) (node (lf 17331158589) (lf 8880231464079424) (lf 17331158589) (lf 17331158589)) (node (lf 28627557) (lf 8317824551395342) (lf 28627557) (lf 28627557)) (lf 17346916929)) (node (node (lf 8468059687) (lf 17068231524376) (lf 8468059687) (lf 8468059687)) (node (lf 8177095005538440) (lf 28358768660) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248651) (lf 14315683870756) (lf 62248651) (lf 62248651)) (lf 213313)))) (node (node (node (node (lf 4650039322884967428) (lf 212309) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25681548967) (lf 17070915889176) (lf 25681548967) (lf 25681548967)) (node (lf 53843653) (lf 14525355555882) (lf 53843653) (lf 53843653)) (node (lf 34020383437) (lf 16789597644836) (lf 34020383437) (lf 34020383437))) (node (node (lf 44899979) (lf 26221245464) (lf 44899979) (lf 44899979)) (node (lf 32797451428) (lf 15416541862952) (lf 32797451428) (lf 32797451428)) (node (lf 108227) (lf 6203875186985992) (lf 108227) (lf 108227)) (node (lf 16593399697616) (lf 13079551179818) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 5047131659050690568) (lf 13219146793018) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17205419664538) (lf 8738530559816758) (lf 17205419664538) (lf 17205419664538)) (node (lf 32815701) (lf 14311938367496) (lf 32815701) (lf 32815701)) (node (lf 8777846451450040) (lf 16793084132412) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 14105727527) (lf 15414394371096) (lf 14105727527) (lf 14105727527)) (node (lf 100933) (lf 8458294947518536) (lf 100933) (lf 100933)) (node (lf 8601235784829092) (lf 16237689075732) (lf 8601235784829092) (lf 8601235784829092)) (lf 213265))) (node (node (node (lf 9703941) (lf 197987) (lf 9703941) (lf 9703941)) (node (lf 12869161) (lf 17063668109342) (lf 12869161) (lf 12869161)) (node (lf 28105873039) (lf 28368205880) (lf 28105873039) (lf 28105873039)) (node (lf 32409245391) (lf 8316178505166886) (lf 32409245391) (lf 32409245391))) (node (node (lf 27824823943) (lf 12528863702046) (lf 27824823943) (lf 27824823943)) (node (lf 24878343847) (lf 15418957791272) (lf 24878343847) (lf 24878343847)) (node (lf 6165082517612825622) (lf 7330049980126216) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 13096848487663700) (lf 13080339183664) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 5155429569463331854) (lf 14182435036224) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471211551) (lf 8883528656810038) (lf 8471211551) (lf 8471211551)) (node (lf 6345578553394901072) (lf 5992769758186510) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17346917997) (lf 16386939738172) (lf 17346917997) (lf 17346917997))) (node (node (lf 5372024291182003210) (lf 13767268129816) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 54366919) (lf 8881882342146124) (lf 54366919) (lf 54366919)) (node (lf 16270021161) (lf 6696735035905060) (lf 16270021161) (lf 16270021161)) (lf 197927))) (node (node (node (lf 3936775) (lf 213361) (lf 3936775) (lf 3936775)) (node (lf 29647401) (lf 8879264827995166) (lf 29647401) (lf 29647401)) (node (lf 15192072783) (lf 16799283079276) (lf 15192072783) (lf 15192072783)) (node (lf 17343766125) (lf 15965232353318) (lf 17343766125) (lf 17343766125))) (node (node (lf 41521) (lf 25007256616) (lf 41521) (lf 41521)) (node (lf 7664849433) (lf 16521157978152) (lf 7664849433) (lf 7664849433)) (node (lf 25473609) (lf 12250354050056) (lf 25473609) (lf 25473609)) (node (lf 64342741) (lf 8177091625394224) (lf 64342741) (lf 64342741))) (node (node (lf 49729) (lf 14183643782220) (lf 49729) (lf 49729)) (node (lf 50165431) (lf 7895892866672698) (lf 50165431) (lf 50165431)) (node (lf 120551) (lf 14312731080718) (lf 120551) (lf 120551)) (node (lf 17419646130396) (lf 8389851421921360) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 28604977) (lf 14043757704216) (lf 28604977) (lf 28604977)) (node (lf 31327621831) (lf 14522662278152) (lf 31327621831) (lf 31327621831)) (node (lf 8742248285587656) (lf 8175028430464036) (lf 8742248285587656) (lf 8742248285587656)) (lf 210231))) (node (node (node (lf 19149321) (lf 219513) (lf 19149321) (lf 19149321)) (node (lf 48064147) (lf 8458289310373918) (lf 48064147) (lf 48064147)) (node (lf 30253883081) (lf 10188751906824) (lf 30253883081) (lf 30253883081)) (node (lf 17343762993) (lf 8175441552633898) (lf 17343762993) (lf 17343762993))) (node (node (lf 55913093) (lf 13770113454126) (lf 55913093) (lf 55913093)) (node (lf 95803) (lf 8738941802938414) (lf 95803) (lf 95803)) (node (lf 6237280849675981850) (lf 18287196168) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 16271069753) (lf 13080624921650) (lf 16271069753) (lf 16271069753))) (node (node (lf 5298136284355380230) (lf 17347415701600) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17331157561) (lf 8739768852584512) (lf 17331157561) (lf 17331157561)) (node (lf 30726757) (lf 8601223675566094) (lf 30726757) (lf 30726757)) (lf 17345864289)) (node (node (lf 14914706987) (lf 16519547359256) (lf 14914706987) (lf 14914706987)) (node (lf 104011) (lf 14523474927652) (lf 104011) (lf 104011)) (node (lf 62772907) (lf 22045292580) (lf 62772907) (lf 62772907)) (lf 204101)))) (node (node (node (node (lf 83589) (lf 213335) (lf 83589) (lf 83589)) (node (lf 32128196267) (lf 17347405463576) (lf 32128196267) (lf 32128196267)) (node (lf 62235341) (lf 16246161070122) (lf 62235341) (lf 62235341)) (node (lf 16524545476812) (lf 6696735304340518) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 105099) (lf 26894700568) (lf 105099) (lf 105099)) (node (lf 93751) (lf 12806265531432) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 6696456399899656) (lf 15725791765) (lf 15725791765)) (node (lf 16593398636720) (lf 14316501770282) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 79499) (lf 14043780519994) (lf 79499) (lf 79499)) (node (lf 17070651) (lf 7472305472045110) (lf 17070651) (lf 17070651)) (node (lf 66437853) (lf 15961205821448) (lf 66437853) (lf 66437853)) (node (lf 32831091) (lf 16244131530812) (lf 32831091) (lf 32831091))) (node (node (lf 7663276581) (lf 23365963800) (lf 7663276581) (lf 7663276581)) (node (lf 5840189336398889988) (lf 8458432386473032) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29150759) (lf 6485353923890212) (lf 29150759) (lf 29150759)) (lf 206101))) (node (node (node (lf 18106885) (lf 199017) (lf 18106885) (lf 18106885)) (node (lf 8737021481) (lf 6767377853209630) (lf 8737021481) (lf 8737021481)) (node (lf 16383207118022) (lf 31193878588) (lf 16383207118022) (lf 16383207118022)) (node (lf 63299279) (lf 13491315439654) (lf 63299279) (lf 63299279))) (node (node (lf 14179603649670) (lf 13426109218846) (lf 14179603649670) (lf 14179603649670)) (node (lf 33200369319) (lf 14045636759592) (lf 33200369319) (lf 33200369319)) (node (lf 111255) (lf 6486037360566280) (lf 111255) (lf 111255)) (node (lf 65399539) (lf 16241447172144) (lf 65399539) (lf 65399539))) (node (node (lf 25543128214) (lf 16518897262656) (lf 25543128214) (lf 25543128214)) (node (lf 25954186935) (lf 7894518477127738) (lf 25954186935) (lf 25954186935)) (node (lf 59095248) (lf 11701385712654) (lf 59095248) (lf 59095248)) (node (lf 16807942717) (lf 32782739516) (lf 16807942717) (lf 16807942717))) (node (node (lf 16105367754402) (lf 16516057685016) (lf 16105367754402) (lf 16105367754402)) (node (lf 102985) (lf 8741145121177678) (lf 102985) (lf 102985)) (node (lf 6489413298765219880) (lf 8385584908751908) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 208167))) (node (node (node (lf 37556871) (lf 219505) (lf 37556871) (lf 37556871)) (node (lf 32262677166) (lf 7472302250819614) (lf 32262677166) (lf 32262677166)) (node (lf 15187876425) (lf 5850382196022280) (lf 15187876425) (lf 15187876425)) (node (lf 15195755089) (lf 6697148158074922) (lf 15195755089) (lf 15195755089))) (node (node (lf 39660179) (lf 26886311976) (lf 39660179) (lf 39660179)) (node (lf 16257413673) (lf 17347405463592) (lf 16257413673) (lf 16257413673)) (node (lf 23368217) (lf 8175436989231112) (lf 23368217) (lf 23368217)) (node (lf 65400563) (lf 8319478382252080) (lf 65400563) (lf 65400563))) (node (node (lf 26147) (lf 17344739735628) (lf 26147) (lf 26147)) (node (lf 25683648159) (lf 8742241948459066) (lf 25683648159) (lf 25683648159)) (node (lf 124651) (lf 16786641680398) (lf 124651) (lf 124651)) (node (lf 64872127) (lf 8390129521055848) (lf 64872127) (lf 64872127))) (node (node (lf 6589011495) (lf 17067426214936) (lf 6589011495) (lf 6589011495)) (node (lf 28104297097) (lf 14311929716744) (lf 28104297097) (lf 28104297097)) (node (lf 17074703682760) (lf 7331015810904100) (lf 17074703682760) (lf 17074703682760)) (lf 219447))) (node (node (node (lf 35982468) (lf 212349) (lf 35982468) (lf 35982468)) (node (lf 8527424342803602) (lf 8739901728136222) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32401365705) (lf 5992631513925640) (lf 32401365705) (lf 32401365705)) (node (lf 6633810031209914416) (lf 13079533877290) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 14433815) (lf 15416559452206) (lf 14433815) (lf 14433815)) (node (lf 8202774059) (lf 8739903875619886) (lf 8202774059) (lf 8202774059)) (node (lf 113307) (lf 8316586795498504) (lf 113307) (lf 113307)) (node (lf 6777925770117435448) (lf 16379960391736) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 5299825684776764422) (lf 17349571573872) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33849905) (lf 8739906291539008) (lf 33849905) (lf 33849905)) (node (lf 30722597) (lf 11289874155540) (lf 30722597) (lf 30722597)) (lf 197891)) (node (node (lf 14914706959) (lf 14595931543576) (lf 14914706959) (lf 14914706959)) (node (lf 61710027) (lf 22036641828) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 13078745873444) (lf 121453) (lf 121453)) (lf 213321)))) (node (node (node (node (lf 83591) (lf 212315) (lf 83591) (lf 83591)) (node (lf 32123997839) (lf 11978407432222) (lf 32123997839) (lf 32123997839)) (node (lf 8318658068976836) (lf 28366108720) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 122479) (lf 12116923801638) (lf 122479) (lf 122479))) (node (node (lf 12336655) (lf 30107549720) (lf 12336655) (lf 12336655)) (node (lf 7664848407) (lf 14592978742312) (lf 7664848407) (lf 7664848407)) (node (lf 32939281045) (lf 8385306272746504) (lf 32939281045) (lf 32939281045)) (node (lf 6669628066400871474) (lf 8390121199556650) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 49102491) (lf 15419384053818) (lf 49102491) (lf 49102491)) (node (lf 97855) (lf 8879680366084150) (lf 97855) (lf 97855)) (node (lf 66435789) (lf 10189557213198) (lf 66435789) (lf 66435789)) (node (lf 66451179) (lf 16245742149692) (lf 66451179) (lf 66451179))) (node (node (lf 14107824677) (lf 27400359960) (lf 14107824677) (lf 14107824677)) (node (lf 28641168005) (lf 8742243827507272) (lf 28641168005) (lf 28641168005)) (node (lf 61198023) (lf 8174203796737060) (lf 61198023) (lf 61198023)) (lf 217375))) (node (node (node (lf 51712645) (lf 209257) (lf 51712645) (lf 51712645)) (node (lf 15183667759) (lf 8878440194268190) (lf 15183667759) (lf 15183667759)) (node (lf 16383071587470) (lf 55377980) (lf 16383071587470) (lf 16383071587470)) (node (lf 62772911) (lf 16377544472614) (lf 62772911) (lf 62772911))) (node (node (lf 12852745) (lf 14594742986782) (lf 12852745) (lf 12852745)) (node (lf 8668436978558118) (lf 16519547359272) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126663) (lf 8174887233413128) (lf 126663) (lf 126663)) (node (lf 34022484709) (lf 6909217270168624) (lf 34022484709) (lf 34022484709))) (node (node (lf 15897) (lf 17343530989632) (lf 15897) (lf 15897)) (node (lf 25954184879) (lf 7261749530628154) (lf 25954184879) (lf 25954184879)) (node (lf 58983) (lf 7330463102296078) (lf 58983) (lf 58983)) (node (lf 6849983639568037948) (lf 8317830993846334) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 12867109) (lf 13768341875736) (lf 12867109) (lf 12867109)) (node (lf 10890807817) (lf 8882982927523924) (lf 10890807817) (lf 10890807817)) (node (lf 6489413298764681256) (lf 6697147352768548) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 204075))) (node (node (node (lf 39657095) (lf 205173) (lf 39657095) (lf 39657095)) (node (lf 63013041) (lf 8879677144858654) (lf 63013041) (lf 63013041)) (node (lf 29663821) (lf 9776435043336) (lf 29663821) (lf 29663821)) (node (lf 15195742769) (lf 8597104265027626) (lf 15195742769) (lf 15195742769))) (node (node (lf 76309) (lf 30115938344) (lf 76309) (lf 76309)) (node (lf 10985779033828392) (lf 6556823522405422) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 65385173) (lf 12662670913544) (lf 65385173) (lf 65385173)) (node (lf 126707) (lf 8601228238968880) (lf 126707) (lf 126707))) (node (node (lf 91811) (lf 17070130262094) (lf 91811) (lf 91811)) (node (lf 6768549873409182) (lf 7472856570040384) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 124579) (lf 7331837491841038) (lf 124579) (lf 124579)) (node (lf 64609470) (lf 16798724450408) (lf 64609470) (lf 64609470))) (node (node (lf 8468586023) (lf 14182002491416) (lf 8468586023) (lf 8468586023)) (node (lf 31327621769) (lf 28357195790) (lf 31327621769) (lf 31327621769)) (node (lf 28628523) (lf 8597653215539236) (lf 28628523) (lf 28628523)) (lf 210235))) (node (node (node (lf 52499078) (lf 219517) (lf 52499078) (lf 52499078)) (node (lf 47008405) (lf 8741138678726686) (lf 47008405) (lf 47008405)) (node (lf 15421268400328) (lf 6696318960945160) (lf 15421268400328) (lf 15421268400328)) (node (lf 32409246385) (lf 16240641865770) (lf 32409246385) (lf 32409246385))) (node (node (lf 48053911) (lf 17340704815150) (lf 48053911) (lf 48053911)) (node (lf 25684698779) (lf 8741140826210350) (lf 25684698779) (lf 25684698779)) (node (lf 128715) (lf 8176261622958088) (lf 128715) (lf 128715)) (node (lf 33485083321) (lf 15967648272440) (lf 33485083321) (lf 33485083321))) (node (node (lf 15828877395078) (lf 11978407427096) (lf 15828877395078) (lf 15828877395078)) (node (lf 25953923248) (lf 8459668263321664) (lf 25953923248) (lf 25953923248)) (node (lf 61196997) (lf 11702191019028) (lf 61196997) (lf 61196997)) (lf 205711)) (node (node (lf 23802500751) (lf 17344721098776) (lf 23802500751) (lf 23802500751)) (node (lf 14649955909) (lf 16246159497252) (lf 14649955909) (lf 14649955909)) (node (lf 29678157) (lf 14315696463908) (lf 29678157) (lf 29678157)) (lf 212301))))) (node (node (node (node (node (lf 5639) (lf 215375) (lf 5639) (lf 5639)) (node (lf 25682075279) (lf 17344989535256) (lf 25682075279) (lf 25682075279)) (node (lf 11688645606021706) (lf 14523744937002) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 34019333837) (lf 8390120394250276) (lf 34019333837) (lf 34019333837))) (node (node (lf 79499) (lf 51138584) (lf 79499) (lf 79499)) (node (lf 64320149) (lf 13217510218792) (lf 64320149) (lf 64320149)) (node (lf 108115) (lf 8385168833792008) (lf 108115) (lf 108115)) (node (lf 32408720049) (lf 8175853869497386) (lf 32408720049) (lf 32408720049))) (node (node (lf 14955029) (lf 14182432414774) (lf 14955029) (lf 14955029)) (node (lf 33737762475) (lf 6768205708162102) (lf 33737762475) (lf 33737762475)) (node (lf 25475661) (lf 8317823746088968) (lf 25475661) (lf 25475661)) (node (lf 17144231350488) (lf 15968447265852) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 5513169417) (lf 14039999593496) (lf 5513169417) (lf 5513169417)) (node (lf 101059) (lf 8883529998987328) (lf 101059) (lf 101059)) (node (lf 64342725) (lf 8316176089247764) (lf 64342725) (lf 64342725)) (lf 220075))) (node (node (node (lf 99987) (lf 217441) (lf 99987) (lf 99987)) (node (lf 8386960926002318) (lf 14589757509662) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 6020685853485730830) (lf 16383601597488) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12885191690853422) (lf 8175028698899494) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 27824823947) (lf 33865660440) (lf 27824823947) (lf 27824823947)) (node (lf 5588619561984091158) (lf 13769684058152) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 61017) (lf 11700580406280) (lf 61017) (lf 61017)) (node (lf 16807945813) (lf 8315767530480688) (lf 16807945813) (lf 16807945813))) (node (node (lf 57750676) (lf 17342315427898) (lf 57750676) (lf 57750676)) (node (lf 8740695583) (lf 8741141899952182) (lf 8740695583) (lf 8740695583)) (node (lf 48671) (lf 11289068849166) (lf 48671) (lf 48671)) (node (lf 65922747) (lf 16386402865212) (lf 65922747) (lf 65922747))) (node (node (lf 14107824649) (lf 33317474328) (lf 14107824649) (lf 14107824649)) (node (lf 8036632797480068) (lf 7895895282591820) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8671741968485542) (lf 6274522567693348) (lf 8671741968485542) (lf 8671741968485542)) (lf 204069))) (node (node (node (lf 51718789) (lf 203119) (lf 51718789) (lf 51718789)) (node (lf 57905) (lf 6768202486936606) (lf 57905) (lf 57905)) (node (lf 13040393801) (lf 16246171031632) (lf 13040393801) (lf 13040393801)) (node (lf 8460704723606702) (lf 8177090283216934) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 25097) (lf 17343522076702) (lf 25097) (lf 25097)) (node (lf 8739122729) (lf 15420836846632) (lf 8739122729) (lf 8739122729)) (node (lf 25473621) (lf 7330599735944200) (lf 25473621) (lf 25473621)) (node (lf 34021427925) (lf 8176266991667248) (lf 34021427925) (lf 34021427925))) (node (node (lf 33305) (lf 16519569137736) (lf 33305) (lf 33305)) (node (lf 50691743) (lf 7895480549809210) (lf 50691743) (lf 50691743)) (node (lf 124645) (lf 8316175283941390) (lf 124645) (lf 124645)) (node (lf 34022746348) (lf 15969258885188) (lf 34022746348) (lf 34022746348))) (node (node (lf 28604971) (lf 17066889341976) (lf 28604971) (lf 28604971)) (node (lf 5911824443228325896) (lf 8883536441438320) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32407669449) (lf 12254094320676) (lf 32407669449) (lf 32407669449)) (lf 199987))) (node (node (node (lf 6977933276680327) (lf 214393) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10774259140674578) (lf 8880226900676638) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 28105874121) (lf 8594763239398408) (lf 28105874121) (lf 28105874121)) (node (lf 17343765041) (lf 12254917452842) (lf 17343765041) (lf 17343765041))) (node (node (lf 76435) (lf 33865660456) (lf 76435) (lf 76435)) (node (lf 33470902967) (lf 7261198164197422) (lf 33470902967) (lf 33470902967)) (node (lf 63069) (lf 16236078462984) (lf 63069) (lf 63069)) (node (lf 16271594041) (lf 16241715607602) (lf 16271594041) (lf 16271594041))) (node (node (lf 30644978820) (lf 16522781974624) (lf 30644978820) (lf 30644978820)) (node (lf 8740696625) (lf 7473131447949376) (lf 8740696625) (lf 8740696625)) (node (lf 30724709) (lf 14312743673870) (lf 30724709) (lf 30724709)) (lf 17346912865)) (node (node (lf 6319525391) (lf 17343110479896) (lf 6319525391) (lf 6319525391)) (node (lf 8177644761352328) (lf 16246155302932) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248619) (lf 15964957603876) (lf 62248619) (lf 62248619)) (lf 198981)))) (node (node (node (node (lf 69253) (lf 214357) (lf 69253) (lf 69253)) (node (lf 23533014671) (lf 17345794844696) (lf 23533014671) (lf 23533014671)) (node (lf 62233291) (lf 14526160865322) (lf 62233291) (lf 62233291)) (node (lf 34019330765) (lf 6204154091426854) (lf 34019330765) (lf 34019330765))) (node (node (lf 53288587) (lf 25812566040) (lf 53288587) (lf 53288587)) (node (lf 32797451412) (lf 16516057685032) (lf 32797451412) (lf 32797451412)) (node (lf 124627) (lf 6274243931687944) (lf 124627) (lf 124627)) (node (lf 16593399697584) (lf 8177090820087850) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 15482395) (lf 13426116558906) (lf 15482395) (lf 15482395)) (node (lf 17205419660442) (lf 7050093003833398) (lf 17205419660442) (lf 17205419660442)) (node (lf 32815693) (lf 8319473013542920) (lf 32815693) (lf 32815693)) (node (lf 17144228196536) (lf 25534954556) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 7661178377) (lf 16513910193176) (lf 7661178377) (lf 7661178377)) (node (lf 11428729413) (lf 8739769926326344) (lf 11428729413) (lf 11428729413)) (node (lf 118375) (lf 19897808916) (lf 118375) (lf 118375)) (lf 198933))) (node (node (node (lf 18092549) (lf 200035) (lf 18092549) (lf 18092549)) (node (lf 17064495) (lf 17338547064862) (lf 17064495) (lf 17064495)) (node (lf 32132931215) (lf 16246164740152) (lf 32132931215) (lf 32132931215)) (node (lf 32409245359) (lf 8597653483974694) (lf 32409245359) (lf 32409245359))) (node (node (lf 27829026447) (lf 13424767036446) (lf 27829026447) (lf 27829026447)) (node (lf 25684176551) (lf 16518473613352) (lf 25684176551) (lf 25684176551)) (node (lf 111315) (lf 8174474916549640) (lf 111315) (lf 111315)) (node (lf 13097123365570644) (lf 13492657616944) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 25677346447) (lf 15418975371328) (lf 25677346447) (lf 25677346447)) (node (lf 8471207455) (lf 7050093540704314) (lf 8471207455) (lf 8471207455)) (node (lf 30256771280) (lf 6274244736994318) (lf 30256771280) (lf 30256771280)) (node (lf 17346914925) (lf 16799258171452) (lf 17346914925) (lf 17346914925))) (node (node (lf 25144678027) (lf 14042147085336) (lf 25144678027) (lf 25144678027)) (node (lf 60658375) (lf 8742244364378188) (lf 60658375) (lf 60658375)) (node (lf 15194165801) (lf 7330053738222628) (lf 15194165801) (lf 15194165801)) (lf 200999))) (node (node (node (lf 10228231) (lf 215409) (lf 10228231) (lf 10228231)) (node (lf 29655601) (lf 7050089782607902) (lf 29655601) (lf 29655601)) (node (lf 25469519) (lf 31730761836) (lf 25469519) (lf 25469519)) (node (lf 15195757137) (lf 16240110262310) (lf 15195757137) (lf 15195757137))) (node (node (lf 18702447680520) (lf 26221245480) (lf 18702447680520) (lf 18702447680520)) (node (lf 16255315497) (lf 17070915889192) (lf 16255315497) (lf 16255315497)) (node (lf 31769177) (lf 12662653087752) (lf 31769177) (lf 31769177)) (node (lf 8883537143515348) (lf 8317829114798128) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 18979) (lf 15420594372684) (lf 18979) (lf 18979)) (node (lf 25684696735) (lf 8459667458015290) (lf 25684696735) (lf 25684696735)) (node (lf 124647) (lf 15962004813838) (lf 124647) (lf 124647)) (node (lf 34021169372) (lf 15970869497936) (lf 34021169372) (lf 34021169372))) (node (node (lf 28604965) (lf 14593515615256) (lf 28604965) (lf 28604965)) (node (lf 28104298121) (lf 28355622920) (lf 28104298121) (lf 28104298121)) (node (lf 17074703682788) (lf 12666411184164) (lf 17074703682788) (lf 17074703682788)) (lf 213303))) (node (node (node (lf 19157513) (lf 199555) (lf 19157513) (lf 19157513)) (node (lf 49112723) (lf 8880501778585630) (lf 49112723) (lf 49112723)) (node (lf 32401366729) (lf 7328538151626760) (lf 32401366729) (lf 32401366729)) (node (lf 15194169905) (lf 8316179042037802) (lf 15194169905) (lf 15194169905))) (node (node (lf 109205) (lf 14044991363118) (lf 109205) (lf 109205)) (node (lf 8471737907) (lf 8879679292342318) (lf 8471737907) (lf 8471737907)) (node (lf 113363) (lf 6909211901459464) (lf 113363) (lf 113363)) (node (lf 17345860185) (lf 14318368225336) (lf 17345860185) (lf 17345860185))) (node (node (lf 5299825684777029154) (lf 17347424090208) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17070641) (lf 8880506341988416) (lf 17070641) (lf 17070641)) (node (lf 28625477) (lf 16786644854798) (lf 28625477) (lf 28625477)) (lf 17345864257)) (node (node (lf 14910510607) (lf 17069305270296) (lf 14910510607) (lf 14910510607)) (node (lf 20748875) (lf 14524548673572) (lf 20748875) (lf 20748875)) (node (lf 65918635) (lf 7331428127767588) (lf 65918635) (lf 65918635)) (lf 206149)))) (node (node (node (node (lf 99973) (lf 214359) (lf 99973) (lf 99973)) (node (lf 32123999887) (lf 17074673999896) (lf 32123999887) (lf 32123999887)) (node (lf 58038981) (lf 16383600024618) (lf 58038981) (lf 58038981)) (node (lf 17349582640332) (lf 7330054006658086) (lf 17349582640332) (lf 17349582640332))) (node (node (lf 105093) (lf 27431573528) (lf 105093) (lf 105093)) (node (lf 8470687283) (lf 13218583964712) (lf 8470687283) (lf 8470687283)) (node (lf 6128983214411523140) (lf 7329775102217224) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16593130201264) (lf 8319477576945706) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 95899) (lf 14182433463354) (lf 95899) (lf 95899)) (node (lf 16794286651) (lf 7894517940256822) (lf 16794286651) (lf 16794286651)) (node (lf 115421) (lf 8601222870259720) (lf 115421) (lf 115421)) (node (lf 32831035) (lf 16793889441852) (lf 32831035) (lf 32831035))) (node (node (lf 6587435529) (lf 24441802776) (lf 6587435529) (lf 6587435529)) (node (lf 5840189336935760900) (lf 8458844703336520) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27037223) (lf 11429460593700) (lf 27037223) (lf 27037223)) (lf 218393))) (node (node (node (lf 70277) (lf 201065) (lf 70277) (lf 70277)) (node (lf 12869161) (lf 7189590321421342) (lf 12869161) (lf 12869161)) (node (lf 14321487285390) (lf 31730751548) (lf 14321487285390) (lf 14321487285390)) (node (lf 63299247) (lf 14315952306214) (lf 63299247) (lf 63299247))) (node (node (lf 14179607584394) (lf 13770109259806) (lf 14179607584394) (lf 14179607584394)) (node (lf 25683650215) (lf 14183076237352) (lf 25683650215) (lf 25683650215)) (node (lf 108231) (lf 12112897269768) (lf 108231) (lf 108231)) (node (lf 34021435093) (lf 16378886649904) (lf 34021435093) (lf 34021435093))) (node (node (lf 25543128206) (lf 17068242825280) (lf 25543128206) (lf 25543128206)) (node (lf 25954186927) (lf 8457468434743354) (lf 25954186927) (lf 25954186927)) (node (lf 52837) (lf 7330050785432590) (lf 52837) (lf 52837)) (node (lf 6849983639570143324) (lf 7331843934292030) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 16103756350602) (lf 17065815596056) (lf 16103756350602) (lf 16103756350602)) (node (lf 10890808901) (lf 8742244632813646) (lf 10890808901) (lf 10890808901)) (node (lf 6489131342348980264) (lf 8596691142857764) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 216361))) (node (node (node (lf 39654023) (lf 212339) (lf 39654023) (lf 39654023)) (node (lf 63005358) (lf 7894514719031326) (lf 63005358) (lf 63005358)) (node (lf 21273161) (lf 5991119685426184) (lf 21273161) (lf 21273161)) (node (lf 15195755057) (lf 7330466860392490) (lf 15195755057) (lf 15195755057))) (node (node (lf 47000211) (lf 26894700584) (lf 47000211) (lf 47000211)) (node (lf 16257413657) (lf 17074673999912) (lf 16257413657) (lf 16257413657)) (node (lf 31765017) (lf 8316174478635016) (lf 31765017) (lf 31765017)) (node (lf 127735) (lf 8389847126954032) (lf 127735) (lf 127735))) (node (node (lf 84643) (lf 14596229081166) (lf 84643) (lf 84643)) (node (lf 50163375) (lf 8882979437862970) (lf 50163375) (lf 50163375)) (node (lf 120515) (lf 19092502542) (lf 120515) (lf 120515)) (node (lf 65662190) (lf 8601235755161704) (lf 65662190) (lf 65662190))) (node (node (lf 8468586027) (lf 17342305170456) (lf 8468586027) (lf 8468586027)) (node (lf 31325522569) (lf 16246152157192) (lf 31325522569) (lf 31325522569)) (node (lf 17074703681736) (lf 8175440747327524) (lf 17074703681736) (lf 17074703681736)) (lf 201017))) (node (node (node (lf 26879528068) (lf 213919) (lf 26879528068) (lf 26879528068)) (node (lf 48588453) (lf 8880639217540126) (lf 48588453) (lf 48588453)) (node (lf 32405562061) (lf 6203737748031496) (lf 32405562061) (lf 32405562061)) (node (lf 6633810030940430384) (lf 13491852310570) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 41758355) (lf 15419380908078) (lf 41758355) (lf 41758355)) (node (lf 8471209515) (lf 8880641365023790) (lf 8471209515) (lf 8471209515)) (node (lf 108235) (lf 8598061774306312) (lf 108235) (lf 108235)) (node (lf 6777925770117427256) (lf 16792278825016) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 31052357287) (lf 17350636927096) (lf 31052357287) (lf 31052357287)) (node (lf 5769115597764849712) (lf 7895893671979072) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 26511909) (lf 11427313110036) (lf 26511909) (lf 26511909)) (lf 199555)) (node (node (lf 5444222897855679502) (lf 15420568410136) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 54367883) (lf 14526159292452) (lf 54367883) (lf 54367883)) (node (lf 32823915) (lf 7331840444631076) (lf 32823915) (lf 32823915)) (lf 214345)))) (node (node (node (node (lf 99975) (lf 207763) (lf 99975) (lf 99975)) (node (lf 32128196239) (lf 12528165343262) (lf 32128196239) (lf 32128196239)) (node (lf 106063) (lf 14526162438192) (lf 106063) (lf 106063)) (node (lf 15195741743) (lf 7330466323521574) (lf 15195741743) (lf 15195741743))) (node (node (lf 20725263) (lf 30115938328) (lf 20725263) (lf 20725263)) (node (lf 15986880039) (lf 15417615608872) (lf 15986880039) (lf 15986880039)) (node (lf 8600134121530564) (lf 8596412506852360) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64349875) (lf 8601227433662506) (lf 64349875) (lf 64349875))) (node (node (lf 49100435) (lf 16517681700922) (lf 49100435) (lf 49100435)) (node (lf 8740697655) (lf 7895342573983798) (lf 8740697655) (lf 8740697655)) (node (lf 113357) (lf 5851894829828110) (lf 113357) (lf 113357)) (node (lf 66451131) (lf 16383181627452) (lf 66451131) (lf 66451131))) (node (node (lf 14103628297) (lf 27669319704) (lf 14103628297) (lf 14103628297)) (node (lf 8036632798268098) (lf 8882981316911176) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197991) (lf 8314941286140964) (lf 61197991) (lf 61197991)) (lf 218399))) (node (node (node (lf 76421) (lf 200045) (lf 76421) (lf 76421)) (node (lf 29647407) (lf 6556821374921758) (lf 29647407) (lf 29647407)) (node (lf 107089) (lf 33603132) (lf 107089) (lf 107089)) (node (lf 62770895) (lf 16789862905894) (lf 62770895) (lf 62770895))) (node (node (lf 21241353) (lf 15415081746462) (lf 21241353) (lf 21241353)) (node (lf 8668024526163094) (lf 17069305270312) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 102039) (lf 8315624722817032) (lf 102039) (lf 102039)) (node (lf 34022484693) (lf 8175854674803760) (lf 34022484693) (lf 34022484693))) (node (node (lf 17055257) (lf 14045667956808) (lf 17055257) (lf 17055257)) (node (lf 25954184863) (lf 7895068232945722) (lf 25954184863) (lf 25954184863)) (node (lf 58987) (lf 8315625528123406) (lf 58987) (lf 58987)) (node (lf 6849983638762731580) (lf 14319186124862) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 16015915) (lf 14043220831256) (lf 16015915) (lf 16015915)) (node (lf 14116229701) (lf 8883532683341908) (lf 14116229701) (lf 14116229701)) (node (lf 33483510503) (lf 7330466055086116) (lf 33483510503) (lf 33483510503)) (lf 211245))) (node (node (node (lf 43851399) (lf 207221) (lf 43851399) (lf 43851399)) (node (lf 91699) (lf 7472852006637598) (lf 91699) (lf 91699)) (node (lf 15192072777) (lf 6694807132445704) (lf 15192072777) (lf 15192072777)) (node (lf 17343765097) (lf 12117478498346) (lf 17343765097) (lf 17343765097))) (node (node (lf 18969802318852) (lf 32255041576) (lf 18969802318852) (lf 18969802318852)) (node (lf 10985779033828376) (lf 6767929756511278) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 59093705) (lf 13074970474504) (lf 59093705) (lf 59093705)) (node (lf 126695) (lf 16241452439600) (lf 126695) (lf 126695))) (node (node (lf 84517) (lf 17345008171086) (lf 84517) (lf 84517)) (node (lf 98881) (lf 7895069038252096) (lf 98881) (lf 98881)) (node (lf 100003) (lf 8176262428264462) (lf 100003) (lf 100003)) (node (lf 33619041470) (lf 16386944457836) (lf 33619041470) (lf 33619041470))) (node (node (lf 6589009423) (lf 14594320924696) (lf 6589009423) (lf 6589009423)) (node (lf 31329718921) (lf 16246153730062) (lf 31329718921) (lf 31329718921)) (node (lf 29152811) (lf 12666429009956) (lf 29152811) (lf 29152811)) (lf 212283))) (node (node (node (lf 52499076) (lf 211867) (lf 52499076) (lf 52499076)) (node (lf 64317093) (lf 8881876168130590) (lf 64317093) (lf 64317093)) (node (lf 16520780028104) (lf 6907425195051016) (lf 16520780028104) (lf 16520780028104)) (node (lf 32409244369) (lf 16378081343530) (lf 32409244369) (lf 32409244369))) (node (node (lf 48049799) (lf 17343526271022) (lf 48049799) (lf 48049799)) (node (lf 33738815155) (lf 8881878315614254) (lf 33738815155) (lf 33738815155)) (node (lf 104091) (lf 8387367857063944) (lf 104091) (lf 104091)) (node (lf 33484559065) (lf 8601229312710712) (lf 33484559065) (lf 33484559065))) (node (node (lf 15829951136902) (lf 12528165338136) (lf 15829951136902) (lf 15829951136902)) (node (lf 50691256) (lf 8741143242129472) (lf 50691256) (lf 50691256)) (node (lf 61196965) (lf 12114507882516) (lf 61196965) (lf 61196965)) (lf 207763)) (node (node (lf 32124526251) (lf 14596199980056) (lf 32124526251) (lf 32124526251)) (node (lf 14651005509) (lf 28362997796) (lf 14651005509) (lf 14651005509)) (node (lf 32823885) (lf 8319476771639332) (lf 32823885) (lf 32823885)) (lf 216397))))) (node (node (node (node (node (lf 9735) (lf 216399) (lf 9735) (lf 9735)) (node (lf 32128197295) (lf 15421642156056) (lf 32128197295) (lf 32128197295)) (node (lf 11688645606021700) (lf 14524550246442) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 34020383461) (lf 8601226628356132) (lf 34020383461) (lf 34020383461))) (node (node (lf 87691) (lf 26218093592) (lf 87691) (lf 87691)) (node (lf 64309909) (lf 13767268129832) (lf 64309909) (lf 64309909)) (node (lf 43603) (lf 11288281368584) (lf 43603) (lf 43603)) (node (lf 32408707761) (lf 8316591358901290) (lf 32408707761) (lf 32408707761))) (node (node (lf 14955017) (lf 15419383005238) (lf 14955017) (lf 14955017)) (node (lf 13081846043802) (lf 7894105623393334) (lf 13081846043802) (lf 13081846043802)) (node (lf 32817757) (lf 8388192490790920) (lf 32817757) (lf 32817757)) (node (lf 17144231350456) (lf 16243326221372) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 14103629349) (lf 14177439071256) (lf 14103629349) (lf 14103629349)) (node (lf 102083) (lf 7262026287585352) (lf 102083) (lf 102083)) (node (lf 64342693) (lf 13076581087252) (lf 64342693) (lf 64342693)) (lf 198921))) (node (node (node (lf 6836920372497540) (lf 218465) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8386960790473870) (lf 15414394376222) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 6020685853350202382) (lf 28366143536) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 12885122300288046) (lf 12666679619622) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 27829018251) (lf 33874049048) (lf 27829018251) (lf 27829018251)) (node (lf 5588619561984085014) (lf 14044563013672) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 60999) (lf 6696731277808648) (lf 60999) (lf 60999)) (node (lf 16808995413) (lf 12668021796912) (lf 16808995413) (lf 16808995413))) (node (node (lf 81439) (lf 17343529416762) (lf 81439) (lf 81439)) (node (lf 8740691487) (lf 8881879389356086) (lf 8740691487) (lf 8740691487)) (node (lf 115297) (lf 8174063404992526) (lf 115297) (lf 115297)) (node (lf 65918651) (lf 16798721298492) (lf 65918651) (lf 65918651))) (node (node (lf 5335924988247821320) (lf 33855393816) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 101959) (lf 8459669873934412) (lf 101959) (lf 101959)) (node (lf 119401) (lf 6485628801799204) (lf 119401) (lf 119401)) (lf 207141))) (node (node (node (lf 51726981) (lf 205711) (lf 51726981) (lf 51726981)) (node (lf 17064489) (lf 7049677465744414) (lf 17064489) (lf 17064489)) (node (lf 15187877449) (lf 27950884432) (lf 15187877449) (lf 15187877449)) (node (lf 123505) (lf 8319477040074790) (lf 123505) (lf 123505))) (node (node (lf 41481) (lf 23396637736) (lf 41481) (lf 41481)) (node (lf 8739122713) (lf 16520352668712) (lf 8739122713) (lf 8739122713)) (node (lf 23374409) (lf 8175024672367624) (lf 23374409) (lf 23374409)) (node (lf 66448101) (lf 8317004481071152) (lf 66448101) (lf 66448101))) (node (node (lf 49689) (lf 17069324955720) (lf 49689) (lf 49689)) (node (lf 25684700847) (lf 8458430507424826) (lf 25684700847) (lf 25684700847)) (node (lf 117443) (lf 12663476219918) (lf 117443) (lf 117443)) (node (lf 34022746332) (lf 16793892612164) (lf 34022746332) (lf 34022746332))) (node (node (lf 16015909) (lf 13219120837656) (lf 16015909) (lf 16015909)) (node (lf 5912387943877872648) (lf 28364553770) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481411273) (lf 6697284791723044) (lf 33481411273) (lf 33481411273)) (lf 202035))) (node (node (node (lf 70153) (lf 215971) (lf 70153) (lf 70153)) (node (lf 10774259677545490) (lf 7262020650440734) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30253883085) (lf 5780425768183816) (lf 30253883085) (lf 30253883085)) (node (lf 15195218481) (lf 12667216490538) (lf 15195218481) (lf 15195218481))) (node (node (lf 55913107) (lf 13425308103726) (lf 55913107) (lf 55913107)) (node (lf 65372857) (lf 7894516866514990) (lf 65372857) (lf 65372857)) (node (lf 63051) (lf 16373517940744) (lf 63051) (lf 63051)) (node (lf 17345866345) (lf 23924340786) (lf 17345866345) (lf 17345866345))) (node (node (lf 85543) (lf 16522790363232) (lf 85543) (lf 85543)) (node (lf 17071665) (lf 7895343916161088) (lf 17071665) (lf 17071665)) (node (lf 27576901) (lf 8389842563551246) (lf 27576901) (lf 27576901)) (lf 17346912833)) (node (node (lf 14910510631) (lf 14595394670616) (lf 14910510631) (lf 14910510631)) (node (lf 8177645701663880) (lf 28358803476) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65920747) (lf 16239836559396) (lf 65920747) (lf 65920747)) (lf 200005)))) (node (node (node (node (lf 71301) (lf 217429) (lf 71301) (lf 71301)) (node (lf 32123999911) (lf 16522768597016) (lf 32123999911) (lf 32123999911)) (node (lf 54893253) (lf 14527771484202) (lf 54893253) (lf 54893253)) (node (lf 8882986311862476) (lf 6485629070234662) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 44906123) (lf 26222821400) (lf 44906123) (lf 44906123)) (node (lf 32795871380) (lf 17065815596072) (lf 32795871380) (lf 32795871380)) (node (lf 108179) (lf 6485350165793800) (lf 108179) (lf 108179)) (node (lf 8495820645179568) (lf 8317828309491754) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 81563) (lf 13768902611002) (lf 81563) (lf 81563)) (node (lf 17205014647962) (lf 7190830493237302) (lf 17205014647962) (lf 17205014647962)) (node (lf 59095765) (lf 8389841758244872) (lf 59095765) (lf 59095765)) (node (lf 17143959761080) (lf 14319978842172) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 14107824679) (lf 17063668104216) (lf 14107824679) (lf 14107824679)) (node (lf 5840189336936548930) (lf 8880507415730248) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 29151847) (lf 5992772710976548) (lf 29151847) (lf 29151847)) (lf 199957))) (node (node (node (lf 9710085) (lf 202083) (lf 9710085) (lf 9710085)) (node (lf 25135) (lf 6415534129699870) (lf 25135) (lf 25135)) (node (lf 32132404879) (lf 28371355708) (lf 32132404879) (lf 32132404879)) (node (lf 63299303) (lf 12666697445414) (lf 63299303) (lf 63299303))) (node (node (lf 11978432910470) (lf 13425303909406) (lf 11978432910470) (lf 11978432910470)) (node (lf 33201943223) (lf 17068231524392) (lf 33201943223) (lf 33201943223)) (node (lf 111303) (lf 8315212405953544) (lf 111303) (lf 111303)) (node (lf 13097123769010260) (lf 14317294483504) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 25677344399) (lf 15419385626688) (lf 25677344399) (lf 25677344399)) (node (lf 8470158879) (lf 7190831030108218) (lf 8470158879) (lf 8470158879)) (node (lf 30256771280) (lf 11426507803662) (lf 30256771280) (lf 30256771280)) (node (lf 17346914877) (lf 31708993596) (lf 17346914877) (lf 17346914877))) (node (node (lf 31590276779) (lf 14179586563096) (lf 31590276779) (lf 31590276779)) (node (lf 52792967) (lf 8883531609600076) (lf 52792967) (lf 52792967)) (node (lf 16267907625) (lf 8174478674646052) (lf 16267907625) (lf 16267907625)) (lf 202023))) (node (node (node (lf 10231303) (lf 216433) (lf 10231303) (lf 10231303)) (node (lf 32397157039) (lf 7190827272011806) (lf 32397157039) (lf 32397157039)) (node (lf 29663823) (lf 32804503668) (lf 29663823) (lf 29663823)) (node (lf 15195757105) (lf 6486041923969066) (lf 15195757105) (lf 15195757105))) (node (node (lf 75283) (lf 25812566056) (lf 75283) (lf 75283)) (node (lf 16255315481) (lf 16522768597032) (lf 16255315481) (lf 16255315481)) (node (lf 25473561) (lf 6697693350490120) (lf 25473561) (lf 25473561)) (node (lf 126583) (lf 8388197859500080) (lf 126583) (lf 126583))) (node (node (lf 20003) (lf 16520106008652) (lf 20003) (lf 20003)) (node (lf 50165423) (lf 8741142436823098) (lf 50165423) (lf 50165423)) (node (lf 118467) (lf 16236883769358) (lf 118467) (lf 118467)) (node (lf 65924847) (lf 8390126299830352) (lf 65924847) (lf 65924847))) (node (node (lf 20630354288682) (lf 15418152481816) (lf 20630354288682) (lf 20630354288682)) (node (lf 31325523593) (lf 14311926571016) (lf 31325523593) (lf 31325523593)) (node (lf 16524007557320) (lf 6697697108586532) (lf 16524007557320) (lf 16524007557320)) (lf 214327))) (node (node (node (lf 9808654857) (lf 201607) (lf 9808654857) (lf 9808654857)) (node (lf 63796915) (lf 7473264323501086) (lf 63796915) (lf 63796915)) (node (lf 32405562063) (lf 8313700577454088) (lf 32405562063) (lf 32405562063)) (node (lf 17343750705) (lf 8597654020845610) (lf 17343750705) (lf 17343750705))) (node (node (lf 55913093) (lf 14182430317614) (lf 55913093) (lf 55913093)) (node (lf 8471737899) (lf 7895341500241966) (lf 8471737899) (lf 8471737899)) (node (lf 113355) (lf 7331424369671176) (lf 113355) (lf 113355)) (node (lf 17345860153) (lf 15967641958456) (lf 17345860153) (lf 17345860153))) (node (node (lf 5299825134215644166) (lf 17074693664880) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33849917) (lf 7895481355115584) (lf 33849917) (lf 33849917)) (node (lf 28625445) (lf 5992633124538388) (lf 28625445) (lf 28625445)) (lf 17345856065)) (node (node (lf 14914706983) (lf 17344184225816) (lf 14914706983) (lf 14914706983)) (node (lf 54368971) (lf 22033496100) (lf 54368971) (lf 54368971)) (node (lf 61707947) (lf 8175853064191012) (lf 61707947) (lf 61707947)) (lf 209221)))) (node (node (node (node (lf 71303) (lf 217431) (lf 71303) (lf 71303)) (node (lf 25681546895) (lf 17349552955416) (lf 25681546895) (lf 25681546895)) (node (lf 62233285) (lf 16795916888106) (lf 62233285) (lf 62233285)) (node (lf 17349179197644) (lf 8174478943081510) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 53548164) (lf 27700010008) (lf 53548164) (lf 53548164)) (node (lf 7664854567) (lf 13768341875752) (lf 7664854567) (lf 7664854567)) (node (lf 6128138514200037396) (lf 8174200038640648) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 124531) (lf 8600952555753514) (lf 124531) (lf 124531))) (node (node (lf 41760403) (lf 14594750326842) (lf 41760403) (lf 41760403)) (node (lf 32799291) (lf 8457467897872438) (lf 32799291) (lf 32799291)) (node (lf 58043085) (lf 16236083730440) (lf 58043085) (lf 58043085)) (node (lf 129787) (lf 26340263996) (lf 129787) (lf 129787))) (node (node (lf 14105727525) (lf 25786601496) (lf 14105727525) (lf 14105727525)) (node (lf 28642218693) (lf 8459669337063496) (lf 28642218693) (lf 28642218693)) (node (lf 62771943) (lf 6696460157996068) (lf 62771943) (lf 62771943)) (lf 213279))) (node (node (node (lf 39129733) (lf 202089) (lf 39129733) (lf 39129733)) (node (lf 15179472425) (lf 7893277768440862) (lf 15179472425) (lf 15179472425)) (node (lf 16383207117966) (lf 32804497468) (lf 16383207117966) (lf 16383207117966)) (node (lf 32409231023) (lf 15965226039334) (lf 32409231023) (lf 32409231023))) (node (node (lf 14179607584390) (lf 14044987168798) (lf 14179607584390) (lf 14179607584390)) (node (lf 25683644055) (lf 14595394670632) (lf 25683644055) (lf 25683644055)) (node (lf 126675) (lf 6908249828777992) (lf 126675) (lf 126675)) (node (lf 66448115) (lf 16791205083184) (lf 66448115) (lf 66448115))) (node (node (lf 25543126158) (lf 17068653080640) (lf 25543126158) (lf 25543126158)) (node (lf 25954186911) (lf 8738943413551162) (lf 25954186911) (lf 25954186911)) (node (lf 54885) (lf 8315213211259918) (lf 54885) (lf 54885)) (node (lf 6849983639570143292) (lf 8176268870715454) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 16105366963338) (lf 12806265531416) (lf 16105366963338) (lf 16105366963338)) (node (lf 14112034373) (lf 8883531878035534) (lf 14112034373) (lf 14112034373)) (node (lf 6489412817325690920) (lf 11704356328484) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 199979))) (node (node (node (lf 43848327) (lf 199029) (lf 43848327) (lf 43848327)) (node (lf 32262677166) (lf 8457464676646942) (lf 32262677166) (lf 32262677166)) (node (lf 15192072781) (lf 6202225919532040) (lf 15192072781) (lf 15192072781)) (node (lf 17343766097) (lf 8174891796815914) (lf 17343766097) (lf 17343766097))) (node (node (lf 47003283) (lf 27700010024) (lf 47003283) (lf 47003283)) (node (lf 16255308313) (lf 17349552955432) (lf 16255308313) (lf 16255308313)) (node (lf 59093717) (lf 8386543223336968) (lf 59093717) (lf 59093717)) (node (lf 65400551) (lf 15966574530608) (lf 65400551) (lf 65400551))) (node (node (lf 85667) (lf 15420862808142) (lf 85667) (lf 85667)) (node (lf 50163359) (lf 8883529193680954) (lf 50163359) (lf 50163359)) (node (lf 120483) (lf 7331425174977550) (lf 120483) (lf 120483)) (node (lf 65662142) (lf 16248968632424) (lf 65662142) (lf 65662142))) (node (node (lf 6589011471) (lf 13769684058136) (lf 6589011471) (lf 6589011471)) (node (lf 31329723081) (lf 14521858541582) (lf 31329723081) (lf 31329723081)) (node (lf 120427) (lf 8316178236731428) (lf 120427) (lf 120427)) (lf 205113))) (node (node (node (lf 26879528068) (lf 215421) (lf 26879528068) (lf 26879528068)) (node (lf 48588437) (lf 7895889108576286) (lf 48588437) (lf 48588437)) (node (lf 32405562057) (lf 6485212726839304) (lf 32405562057) (lf 32405562057)) (node (lf 32409246441) (lf 14316489177130) (lf 32409246441) (lf 32409246441))) (node (node (lf 48049811) (lf 16518892544046) (lf 48049811) (lf 48049811)) (node (lf 5660817894048289818) (lf 7895891256059950) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128723) (lf 13074987777032) (lf 128723) (lf 128723)) (node (lf 6777925770114281528) (lf 24729647160) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 12530342511750) (lf 17350645315704) (lf 12530342511750) (lf 12530342511750)) (node (lf 25954185905) (lf 8740318608402496) (lf 25954185905) (lf 25954185905)) (node (lf 62247653) (lf 6204151675507732) (lf 62247653) (lf 62247653)) (lf 201607)) (node (node (lf 23802500775) (lf 16520084232216) (lf 23802500775) (lf 23802500775)) (node (lf 8247326714725514) (lf 14527769911332) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16806894157) (lf 8177090014781476) (lf 16806894157) (lf 16806894157)) (lf 216393)))) (node (node (node (node (lf 75403) (lf 211297) (lf 75403) (lf 75403)) (node (lf 6697148857535630) (lf 13215362732062) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14919441935) (lf 14527773057072) (lf 14919441935) (lf 14919441935)) (node (lf 12885191691914286) (lf 8174891259944998) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 20733455) (lf 32255041560) (lf 20733455) (lf 20733455)) (node (lf 8470160935) (lf 16517131430952) (lf 8470160935) (lf 8470160935)) (node (lf 7755433910044820) (lf 11425720323080) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8813030826419378) (lf 16240647133226) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 49100427) (lf 16518895689786) (lf 49100427) (lf 49100427)) (node (lf 8740697647) (lf 8880642438765622) (lf 8740697647) (lf 8740697647)) (node (lf 129757) (lf 5992632319232014) (lf 129757) (lf 129757)) (node (lf 128755) (lf 16795500060732) (lf 128755) (lf 128755))) (node (node (lf 7663276553) (lf 28476198936) (lf 7663276553) (lf 7663276553)) (node (lf 7473132551373956) (lf 8883531072729160) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62770855) (lf 8385310030842916) (lf 62770855) (lf 62770855)) (lf 198949))) (node (node (node (lf 84613) (lf 207213) (lf 84613) (lf 84613)) (node (lf 25129) (lf 6767927609027614) (lf 25129) (lf 25129)) (node (lf 10892384841) (lf 25534965310) (lf 10892384841) (lf 10892384841)) (node (lf 62770863) (lf 22313728038) (lf 62770863) (lf 62770863))) (node (node (lf 25103) (lf 15419376713758) (lf 25103) (lf 25103)) (node (lf 8668436978551958) (lf 17344184225832) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126615) (lf 8597099701624840) (lf 126615) (lf 126615)) (node (lf 66450165) (lf 8316592164207664) (lf 66450165) (lf 66450165))) (node (node (lf 25443865) (lf 14183106911304) (lf 25443865) (lf 25443865)) (node (lf 50691767) (lf 8458018190561338) (lf 50691767) (lf 50691767)) (node (lf 6381115388755739682) (lf 8597100506931214) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34023009005) (lf 16243331487806) (lf 34023009005) (lf 34023009005))) (node (node (lf 28598827) (lf 14592978742296) (lf 28598827) (lf 28598827)) (node (lf 14112033289) (lf 8742247048732768) (lf 14112033289) (lf 14112033289)) (node (lf 32407670473) (lf 8174890991509540) (lf 32407670473) (lf 32407670473)) (lf 219437))) (node (node (node (lf 52240007) (lf 203659) (lf 52240007) (lf 52240007)) (node (lf 15450533427) (lf 7895064474849310) (lf 15450533427) (lf 15450533427)) (node (lf 25469513) (lf 7328125834763272) (lf 25469513) (lf 25469513)) (node (lf 15195230801) (lf 8175029235770410) (lf 15195230801) (lf 15195230801))) (node (node (lf 9716662359303172) (lf 32263430184) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 10985779033821208) (lf 7893829671742510) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 65389273) (lf 13487288907784) (lf 65389273) (lf 65389273)) (node (lf 126647) (lf 16378891394096) (lf 126647) (lf 126647))) (node (node (lf 10766853) (lf 15421668114516) (lf 10766853) (lf 10766853)) (node (lf 8740698681) (lf 8458018995867712) (lf 8740698681) (lf 8740698681)) (node (lf 8530729332999330) (lf 8387368662370318) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 17346916977) (lf 16799261321324) (lf 17346916977) (lf 17346916977))) (node (node (lf 14911036967) (lf 15418957791256) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701663940) (lf 19092514318) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62773995) (lf 13078728570916) (lf 62773995) (lf 62773995)) (lf 203071))) (node (node (node (lf 71179) (lf 21918923800) (lf 71179) (lf 71179)) (node (lf 64317077) (lf 8742238190362654) (lf 64317077) (lf 64317077)) (node (lf 16522794081484) (lf 7329637663262728) (lf 16522794081484) (lf 16522794081484)) (node (lf 32409244337) (lf 16790399776810) (lf 32409244337) (lf 32409244337))) (node (node (lf 12528190825606) (lf 12806293058614) (lf 12528190825606) (lf 12528190825606)) (node (lf 25684694683) (lf 8742240337846318) (lf 25684694683) (lf 25684694683)) (node (lf 128667) (lf 8598474091169800) (lf 128667) (lf 128667)) (node (lf 33484559033) (lf 16242526181432) (lf 33484559033) (lf 33484559033))) (node (node (lf 8104935922943110) (lf 12803044293656) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 50691248) (lf 8881880731533376) (lf 50691248) (lf 50691248)) (node (lf 64346853) (lf 6697145205284884) (lf 64346853) (lf 64346853)) (lf 208131)) (node (node (lf 25682075303) (lf 15420836846616) (lf 25682075303) (lf 25682075303)) (node (lf 5984586550283113540) (lf 14522670142502) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6561611630829422668) (lf 8389845516341284) (lf 6561611630829422668) (lf 6561611630829422668)) (lf 218445))))) (node (node (node (node (node (lf 34323) (lf 218447) (lf 34323) (lf 34323)) (node (lf 32124526223) (lf 16521157978136) (lf 32124526223) (lf 32124526223)) (node (lf 54893259) (lf 28364535850) (lf 54893259) (lf 54893259)) (node (lf 32408718029) (lf 16239841826852) (lf 32408718029) (lf 32408718029))) (node (node (lf 104075) (lf 25007256600) (lf 104075) (lf 104075)) (node (lf 24742807700) (lf 14179586563112) (lf 24742807700) (lf 24742807700)) (node (lf 109267) (lf 5992768952880136) (lf 109267) (lf 109267)) (node (lf 32407659185) (lf 8386960103603242) (lf 32407659185) (lf 32407659185))) (node (node (lf 23360025) (lf 16518894641206) (lf 23360025) (lf 23360025)) (node (lf 17205419664554) (lf 8457055581008950) (lf 17205419664554) (lf 17205419664554)) (node (lf 24422989) (lf 8599298724896776) (lf 24422989) (lf 24422989)) (node (lf 17144231342264) (lf 16380765699132) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 6587436553) (lf 14589757504536) (lf 6587436553) (lf 6587436553)) (node (lf 104131) (lf 7895344989902920) (lf 104131) (lf 104131)) (node (lf 60132005) (lf 15962810120212) (lf 60132005) (lf 60132005)) (lf 206089))) (node (node (node (lf 68101) (lf 220075) (lf 68101) (lf 68101)) (node (lf 90673) (lf 16513910198302) (lf 90673) (lf 90673)) (node (lf 32132931275) (lf 16246163167282) (lf 32132931275) (lf 32132931275)) (node (lf 63299307) (lf 8175441015762982) (lf 63299307) (lf 63299307))) (node (node (lf 23529856647) (lf 26213896222) (lf 23529856647) (lf 23529856647)) (node (lf 25684176563) (lf 14182002491432) (lf 25684176563) (lf 25684176563)) (node (lf 36375) (lf 6907837511914504) (lf 36375) (lf 36375)) (node (lf 13097123769017444) (lf 8316179847344176) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 16530959) (lf 14044585826368) (lf 16530959) (lf 16530959)) (node (lf 8471211567) (lf 8882978900992054) (lf 8471211567) (lf 8471211567)) (node (lf 33866321) (lf 8314800894396430) (lf 33866321) (lf 33866321)) (node (lf 129661) (lf 31172120636) (lf 129661) (lf 129661))) (node (node (lf 15490603) (lf 13217510218776) (lf 15490603) (lf 15490603)) (node (lf 20746823) (lf 8741144852742220) (lf 20746823) (lf 20746823)) (node (lf 16270021193) (lf 11704338502692) (lf 16270021193) (lf 16270021193)) (lf 208165))) (node (node (node (lf 69127) (lf 209263) (lf 69127) (lf 69127)) (node (lf 15183667753) (lf 7894102402167838) (lf 15183667753) (lf 15183667753)) (node (lf 21274185) (lf 16248990390376) (lf 21274185) (lf 21274185)) (node (lf 15195757161) (lf 8389845784776742) (lf 15195757161) (lf 15195757161))) (node (node (lf 21258761) (lf 24470383656) (lf 21258761) (lf 21258761)) (node (lf 16257413687) (lf 15421642156072) (lf 16257413687) (lf 16257413687)) (node (lf 31765077) (lf 8597237140579336) (lf 31765077) (lf 31765077)) (node (lf 66448085) (lf 13492673349680) (lf 66448085) (lf 66448085))) (node (node (lf 25461273) (lf 17344202864712) (lf 25461273) (lf 25461273)) (node (lf 25684700831) (lf 8880642975636538) (lf 25684700831) (lf 25684700831)) (node (lf 117411) (lf 13488094214158) (lf 117411) (lf 117411)) (node (lf 34022742236) (lf 8319482677219408) (lf 34022742236) (lf 34022742236))) (node (node (lf 28598821) (lf 13768878748696) (lf 28598821) (lf 28598821)) (node (lf 5912387943877871624) (lf 14521856968712) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33483510473) (lf 7330603494040612) (lf 33483510473) (lf 33483510473)) (lf 205107))) (node (node (node (lf 10760713) (lf 217465) (lf 10760713) (lf 10760713)) (node (lf 49114803) (lf 7473126884546590) (lf 49114803) (lf 49114803)) (node (lf 32401366733) (lf 5991532002289672) (lf 32401366733) (lf 32401366733)) (node (lf 17343763025) (lf 7331016616210474) (lf 17343763025) (lf 17343763025))) (node (node (lf 76421) (lf 13217536180270) (lf 76421) (lf 76421)) (node (lf 33336423094) (lf 8457466824130606) (lf 33336423094) (lf 33336423094)) (node (lf 38427) (lf 16785836374024) (lf 38427) (lf 38427)) (node (lf 17345866297) (lf 8316592432643122) (lf 17345866297) (lf 17345866297))) (node (node (lf 7394316839) (lf 17072546181216) (lf 7394316839) (lf 7394316839)) (node (lf 17070649) (lf 8458293873776704) (lf 17070649) (lf 17070649)) (node (lf 27576869) (lf 15962011127822) (lf 27576869) (lf 27576869)) (lf 17346904641)) (node (node (lf 8468059663) (lf 15420031537176) (lf 8468059663) (lf 8468059663)) (node (lf 8177645701662856) (lf 14522669618212) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772939) (lf 16377276037156) (lf 62772939) (lf 62772939)) (lf 202053)))) (node (node (node (node (lf 75397) (lf 218453) (lf 75397) (lf 75397)) (node (lf 25681548943) (lf 17072526508056) (lf 25681548943) (lf 25681548943)) (node (lf 58041037) (lf 15971283161130) (lf 58041037) (lf 58041037)) (node (lf 17349582640356) (lf 11704606938150) (lf 17349582640356) (lf 17349582640356))) (node (node (lf 53302923) (lf 26886311960) (lf 53302923) (lf 53302923)) (node (lf 32797444244) (lf 17340694551592) (lf 32797444244) (lf 32797444244)) (node (lf 109141) (lf 11425702497288) (lf 109141) (lf 109141)) (node (lf 16593399685296) (lf 8388197054193706) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 79507) (lf 13770116599866) (lf 79507) (lf 79507)) (node (lf 8809174868251802) (lf 7261199237939254) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 59095757) (lf 8600947992350728) (lf 59095757) (lf 59095757)) (node (lf 128635) (lf 15969252575292) (lf 128635) (lf 128635))) (node (node (lf 14103629321) (lf 17338547059736) (lf 14103629321) (lf 14103629321)) (node (lf 5840188786643076100) (lf 7895482428857416) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27577895) (lf 6203878945082404) (lf 27577895) (lf 27577895)) (lf 205077))) (node (node (node (lf 18098693) (lf 207203) (lf 18098693) (lf 18098693)) (node (lf 29647407) (lf 6556271619103774) (lf 29647407) (lf 29647407)) (node (lf 32132402831) (lf 28374507580) (lf 32132402831) (lf 32132402831)) (node (lf 32409243311) (lf 13078997006374) (lf 32409243311) (lf 32409243311))) (node (node (lf 14177456166022) (lf 13216058474526) (lf 14177456166022) (lf 14177456166022)) (node (lf 24878337687) (lf 17343110479912) (lf 24878337687) (lf 24878337687)) (node (lf 126681) (lf 11700598232072) (lf 126681) (lf 126681)) (node (lf 34022484723) (lf 15966568216624) (lf 34022484723) (lf 34022484723))) (node (node (lf 21381065870) (lf 16518487007296) (lf 21381065870) (lf 21381065870)) (node (lf 5730834862954798110) (lf 7472306008916026) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 59095256) (lf 6204150870201358) (lf 59095256) (lf 59095256)) (node (lf 17346910781) (lf 31977430076) (lf 17346910781) (lf 17346910781))) (node (node (lf 12805221467274) (lf 15416541862936) (lf 12805221467274) (lf 12805221467274)) (node (lf 54365831) (lf 8459670142369870) (lf 54365831) (lf 54365831)) (node (lf 6489413298765219912) (lf 8315216164049956) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 204071))) (node (node (node (lf 18632199) (lf 218023) (lf 18632199) (lf 18632199)) (node (lf 50422446) (lf 7261196016713758) (lf 50422446) (lf 50422446)) (node (lf 13040392777) (lf 5780013451320328) (lf 13040392777) (lf 13040392777)) (node (lf 17343766121) (lf 12117460672554) (lf 17343766121) (lf 17343766121))) (node (node (lf 13380115) (lf 26222821416) (lf 13380115) (lf 13380115)) (node (lf 8739115545) (lf 17072526508072) (lf 8739115545) (lf 8739115545)) (node (lf 31765065) (lf 7331012052807688) (lf 31765065) (lf 31765065)) (node (lf 31780407) (lf 14317307076656) (lf 31780407) (lf 31780407))) (node (node (lf 22051) (lf 17069861826636) (lf 22051) (lf 22051)) (node (lf 50165407) (lf 8881879926227002) (lf 50165407) (lf 50165407)) (node (lf 118435) (lf 16374323247118) (lf 118435) (lf 118435)) (node (lf 65920703) (lf 16245747406928) (lf 65920703) (lf 65920703))) (node (node (lf 89647) (lf 16517668303896) (lf 89647) (lf 89647)) (node (lf 31327621829) (lf 14527762571272) (lf 31327621829) (lf 31327621829)) (node (lf 17073763371208) (lf 6908803342692388) (lf 17073763371208) (lf 17073763371208)) (lf 217399))) (node (node (node (lf 4758337233296296964) (lf 211325) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32664022707) (lf 7895476791712798) (lf 32664022707) (lf 32664022707)) (node (lf 30253882057) (lf 5851894024521736) (lf 30253882057) (lf 30253882057)) (node (lf 6633810031209926736) (lf 12667234316330) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 14430743) (lf 14594747181102) (lf 14430743) (lf 14430743)) (node (lf 8471737883) (lf 7895478939196462) (lf 8471737883) (lf 8471737883)) (node (lf 128733) (lf 8175849306094600) (lf 128733) (lf 128733)) (node (lf 6777925770117435480) (lf 16242520913976) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 5299825683971458054) (lf 17349563185264) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17331155505) (lf 8458431312731200) (lf 17331155505) (lf 17331155505)) (node (lf 30722629) (lf 6203739358644244) (lf 30722629) (lf 30722629)) (lf 17343758913)) (node (node (lf 14910508559) (lf 14183613110296) (lf 14910508559) (lf 14910508559)) (node (lf 61709003) (lf 28362962980) (lf 61709003) (lf 61709003)) (node (lf 8812479994762410) (lf 8316590553594916) (lf 8812479994762410) (lf 8812479994762410)) (lf 211273)))) (node (node (node (node (lf 75399) (lf 210267) (lf 75399) (lf 75399)) (node (lf 32128196263) (lf 17350626701336) (lf 32128196263) (lf 32128196263)) (node (lf 62241485) (lf 28364570666) (lf 62241485) (lf 62241485)) (node (lf 17349582637260) (lf 8315216432485414) (lf 17349582637260) (lf 17349582637260))) (node (node (lf 73231) (lf 28505319448) (lf 73231) (lf 73231)) (node (lf 8470687271) (lf 14180660309032) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523092) (lf 8314937528044552) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 30729779) (lf 15965769224234) (lf 30729779) (lf 30729779))) (node (node (lf 41760395) (lf 15418170064954) (lf 41760395) (lf 41760395)) (node (lf 32801341) (lf 8738942876680246) (lf 32801341) (lf 32801341)) (node (lf 113365) (lf 16785839548424) (lf 113365) (lf 113365)) (node (lf 66451187) (lf 15970863194172) (lf 66451187) (lf 66451187))) (node (node (lf 7661177353) (lf 26862440472) (lf 7661177353) (lf 7661177353)) (node (lf 30789702341) (lf 8881881805275208) (lf 30789702341) (lf 30789702341)) (node (lf 64869095) (lf 7329778860313636) (lf 64869095) (lf 64869095)) (lf 215327))) (node (node (node (lf 43324037) (lf 207209) (lf 43324037) (lf 43324037)) (node (lf 17064495) (lf 8737702704864286) (lf 17064495) (lf 17064495)) (node (lf 16383207115918) (lf 33596988) (lf 16383207115918) (lf 16383207115918)) (node (lf 62772943) (lf 16240104994854) (lf 62772943) (lf 62772943))) (node (node (lf 7689) (lf 14182426123294) (lf 7689) (lf 7689)) (node (lf 6697699689188502) (lf 15420031537192) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 108183) (lf 7330462296989704) (lf 108183) (lf 108183)) (node (lf 64349909) (lf 23655905328) (lf 64349909) (lf 64349909))) (node (node (lf 13078081645710) (lf 17343120734272) (lf 13078081645710) (lf 13078081645710)) (node (lf 50691771) (lf 8879680902955066) (lf 50691771) (lf 50691771)) (node (lf 54887) (lf 12113702576142) (lf 54887) (lf 54887)) (node (lf 6849983639570135100) (lf 8177093504442430) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 8245948290253962) (lf 13218583964696) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14114132549) (lf 8459670947676244) (lf 14114132549) (lf 14114132549)) (node (lf 6489413298765205544) (lf 12116655366180) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 203051))) (node (node (node (lf 52236935) (lf 200053) (lf 52236935) (lf 52236935)) (node (lf 32262677166) (lf 8738939655454750) (lf 32262677166) (lf 32262677166)) (node (lf 25469517) (lf 6483700898339848) (lf 25469517) (lf 25469517)) (node (lf 17343766065) (lf 8315629286219818) (lf 17343766065) (lf 17343766065))) (node (node (lf 7400970914441363) (lf 30107549736) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10981929802813464) (lf 17350626701352) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 56994505) (lf 8597649457442824) (lf 56994505) (lf 56994505)) (node (lf 65400503) (lf 8390122004863024) (lf 65400503) (lf 65400503))) (node (node (lf 87715) (lf 16520374444110) (lf 87715) (lf 87715)) (node (lf 50159263) (lf 7261750335934528) (lf 50159263) (lf 50159263)) (node (lf 124611) (lf 13075793083406) (lf 124611) (lf 124611)) (node (lf 65658046) (lf 16386407586920) (lf 65658046) (lf 65658046))) (node (node (lf 14911036971) (lf 14044563013656) (lf 14911036971) (lf 14911036971)) (node (lf 29180138121) (lf 14522663851022) (lf 29180138121) (lf 29180138121)) (node (lf 29153899) (lf 8386546981433380) (lf 29153899) (lf 29153899)) (lf 207161))) (node (node (node (lf 26879528068) (lf 217469) (lf 26879528068) (lf 26879528068)) (node (lf 64320179) (lf 8459663699918878) (lf 64320179) (lf 64320179)) (node (lf 8459670569720008) (lf 11288263542792) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 32409246417) (lf 15965762910250) (lf 32409246417) (lf 32409246417))) (node (node (lf 41758343) (lf 17068648362030) (lf 41758343) (lf 41758343)) (node (lf 25684698795) (lf 8459665847402542) (lf 25684698795) (lf 25684698795)) (node (lf 108187) (lf 7331836686534664) (lf 108187) (lf 108187)) (node (lf 6777925769845846072) (lf 8319479455993912) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 15829952974498) (lf 21216902168) (lf 15829952974498) (lf 15829952974498)) (node (lf 25953923248) (lf 8881056097806400) (lf 25953923248) (lf 25953923248)) (node (lf 64344805) (lf 6485626654315540) (lf 64344805) (lf 64344805)) (lf 203659)) (node (node (lf 25682075307) (lf 17069842143256) (lf 25682075307) (lf 25682075307)) (node (lf 105037) (lf 15971281588260) (lf 105037) (lf 105037)) (node (lf 32825965) (lf 8317827504185380) (lf 32825965) (lf 32825965)) (lf 218441)))) (node (node (node (node (lf 83595) (lf 213345) (lf 83595) (lf 83595)) (node (lf 8386960926004390) (lf 13765120643102) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6020121941324106766) (lf 15971284734000) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6597218146260130862) (lf 8315628749348902) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 10615537167) (lf 32263430168) (lf 10615537167) (lf 10615537167)) (node (lf 8470154775) (lf 17066889341992) (lf 8470154775) (lf 8470154775)) (node (lf 8600134121530516) (lf 6204150064894984) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 125557) (lf 16790402951210) (lf 125557) (lf 125557))) (node (node (lf 79509) (lf 17067437518906) (lf 79509) (lf 79509)) (node (lf 8740697631) (lf 8458842287417398) (lf 8740697631) (lf 8740697631)) (node (lf 49759) (lf 6203738553337870) (lf 49759) (lf 49759)) (node (lf 128747) (lf 27950882876) (lf 128747) (lf 128747))) (node (node (lf 14107828777) (lf 30089957400) (lf 14107828777) (lf 14107828777)) (node (lf 8036082504795268) (lf 7895482965728332) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64868007) (lf 11429478419492) (lf 64868007) (lf 64868007)) (lf 199973))) (node (node (node (lf 100997) (lf 197999) (lf 100997) (lf 100997)) (node (lf 33329) (lf 7893827524258846) (lf 33329) (lf 33329)) (node (lf 13040393805) (lf 16246167885892) (lf 13040393805) (lf 13040393805)) (node (lf 32138698415) (lf 8175853332626470) (lf 32138698415) (lf 32138698415))) (node (node (lf 41487) (lf 16518888349726) (lf 41487) (lf 41487)) (node (lf 8668436843023510) (lf 15420568410152) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 16934037458070) (lf 12112915095560) (lf 16934037458070) (lf 16934037458070)) (node (lf 65399525) (lf 8598067143015472) (lf 65399525) (lf 65399525))) (node (node (lf 33311) (lf 14595423774792) (lf 33311) (lf 33311)) (node (lf 25954180767) (lf 8739493169369146) (lf 25954180767) (lf 25954180767)) (node (lf 118501) (lf 12251141530638) (lf 118501) (lf 118501)) (node (lf 34021432029) (lf 14319991431236) (lf 34021432029) (lf 34021432029))) (node (node (lf 16012837) (lf 15417615608856) (lf 16012837) (lf 16012837)) (node (lf 14114132489) (lf 8882984538136672) (lf 14114132489) (lf 14114132489)) (node (lf 33481412297) (lf 8315628480913444) (lf 33481412297) (lf 33481412297)) (lf 216367))) (node (node (node (lf 43855495) (lf 211321) (lf 43855495) (lf 43855495)) (node (lf 10770410849977362) (lf 8458014432464926) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 29663817) (lf 8172550771186696) (lf 29663817) (lf 29663817)) (node (lf 15195230769) (lf 8315766725174314) (lf 15195230769) (lf 15195230769))) (node (node (lf 18977855382532) (lf 33328787496) (lf 18977855382532) (lf 18977855382532)) (node (lf 50688695) (lf 6768204634420270) (lf 50688695) (lf 50688695)) (node (lf 65385161) (lf 14311925774344) (lf 65385161) (lf 65385161)) (node (lf 127609) (lf 8316180115779634) (lf 127609) (lf 127609))) (node (node (lf 10280713976038404) (lf 16521179750484) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17071677) (lf 8739493974675520) (lf 17071677) (lf 17071677)) (node (lf 117349) (lf 8177087061991438) (lf 117349) (lf 117349)) (lf 17346916961)) (node (node (lf 14911036943) (lf 16518473613336) (lf 14911036943) (lf 14911036943)) (node (lf 7614145052117128) (lf 14522665423892) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65919723) (lf 13491047004196) (lf 65919723) (lf 65919723)) (lf 209815))) (node (node (node (lf 11279883) (lf 26213891096) (lf 11279883) (lf 11279883)) (node (lf 48581269) (lf 8882975679766558) (lf 48581269) (lf 48581269)) (node (lf 16522794081480) (lf 8174062599686152) (lf 16522794081480) (lf 16522794081480)) (node (lf 32409232049) (lf 22850598954) (lf 32409232049) (lf 32409232049))) (node (node (lf 14955031) (lf 13425310200886) (lf 14955031) (lf 14955031)) (node (lf 33738815147) (lf 8882977827250222) (lf 33738815147) (lf 33738815147)) (node (lf 17209452237978) (lf 13487304640520) (lf 17209452237978) (lf 17209452237978)) (node (lf 33484550841) (lf 13494536666172) (lf 33484550841) (lf 33484550841))) (node (node (lf 6587436581) (lf 13215362726936) (lf 6587436581) (lf 6587436581)) (node (lf 50688176) (lf 8742242753765440) (lf 50688176) (lf 50688176)) (node (lf 62245573) (lf 8315626333429780) (lf 62245573) (lf 62245573)) (lf 215971)) (node (node (lf 23802498703) (lf 16520352668696) (lf 23802498703) (lf 23802498703)) (node (lf 11687544482993220) (lf 28363487270) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 34020383467) (lf 8600951750447140) (lf 34020383467) (lf 34020383467)) (lf 210255))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x635c30a64957a320489fd5e6c2b206e98fa66f837e0e5995268190b70428bc60da493320989fd1d1c7022488721013cafa06e98fa013806201699ee635870624c874542cd96e06e98fa42bc38a66f50ab37e999d41accea2e64e1b03082f5021c0867c64e0b382895e386502742e90693f4cbba307423708e82360124faf43d90bd3e9cbb66824f8308d86113dacb023074f2309681593c6cbd627f4f171c1874720a87453bdc7022b789221c941bb0a99f7206e996e2c09a060e499bd355d0d63e041bf35581be3bd90b53a1ce862778e953bbc7061d14eeb38e8d393b9cb2a2e54ee33f4908a42c4d5302d82f1353c2ea0bb802a2a4836d312d0d63d44ad33bb8f591aecbbe2f089fd16dd0da3da41bb06e85b667683fa0a99f722b498d62c29a0e06e9f5a2bd87c23538f166679a023748abe29f8efe6548ee667b805e1c082a60bb82f202380b662e80fe3128eea6768566661819e34b801235486ba3b84c4b1488ad26358b0a68381ba7d68af61f08d4e3c5999e6808dd22af8ee616d99da1598c493bfc2a60fa8ef20b18a7e2a09f693b9c2a60a782a265499860fa8ef20b18a7e2a082ee1338ee53bcc01600682f22a483653bac5da66f4ee70fa836116dcad27d699ee14c9a0e3c5999e0a9807a0b18af62c09a026818dd23b985b666f4c4b6618d2e3128d523e086bb43590a916dd8d62488ade66786ba3988d5a42b8eea3e99ec216d4ee72c09a0629f81ba0a985220bb83ea654838666f4c4b06784bd1dac22618445370a982c506ec1ba68385332c284c70a99f7106ed9260a981ba1319f7668044c766f84c63969a11131cf16667831a2c78dd22b18ad263584c62da87623538d5a42a8ee63d48f166678dd22b18ad2635831a2c784c62da87623538d5a42c8ef23f48b6214d85323c887761da99ed1ddc7060228b0e1cf476b2b498d61d88d4e3c5999e0c68ac65e8979a1c0871201787761da872625490263bf90063128f1a6814c4b41f8c8a2c797a22c08c222ea8bba2f19a0a654994e05a8c4a1f5883d3c8cad263587ee3c899ee1c0805e1c94f233c6882a6814f1b32d9a11353c91e24899ee1c1808a2c38741131cf166678dd22b1852e67684c66618ad263582a64198eea41d90ae3568d4e247892229d99ee1c1808a2c387461fb99be20a9a062fe83863239952682810a17b83ee7b941bb6498ad26358f166679f5a67b87022b7805e2489f7a6808dd22c7831a7df8d5a39381ba3d48ee63f190621c98b621fb8c8a2fa8c2668141bb667831a2c7829a63582d61f3839e0028f223228b624198eea3c69ec206e4f23635999e12886b616c9ec23eb81ba3bdcef63c85f7f0c68b1e0a690aa42b8ee63ba8f523e990660b585b22d8839e1ad8c8a1285f7b0a99f772bd9f7301e82c5131c29a2b498d63c5999e0678d2e14a84c63e08ee642a9f5a67b8ade2488d523739a112b4c2a60208ad26818b020b15f6f3d590da3e14ad30208f1666782a613c850a66f99866838e620a88d2e2b482c629f8a822bd9a023748d4e42a8ee63d48f827db99267dc84c217485e2654810a0da5f7314885260bb83fa6765f6f0a8831a14a87ce00284c57dac2f200a83657d9c9ae7d7ca2e24f4fcf42e8fcd3c5c2a67d699ee7d7801a013808263584e6140998668399be0a8819e34b892206f8f163b98f8213285d217885d665499da7d8c3ee0d75f5f7d699ee0a982c613f84e61408a822af8b02635998668399be681819e24882a234b8e6235590aa3b98f8213285d217885d665499da0fb83617d6c2a60228b0e0b14f4342e8f417d5cbda04783697d4ceee4168a795d9cbd20d94c2f28689aa2964c273098a8230b416b0a7809a0f182d9059c16600a816953ed4fa04d976552fd4be7d4971222097217d4c8b222697097d3c5a216385a64c9559316585aa4db54bf22f88a622397413c9cdca3c950cf0258b1e0b64feb56a95a635295913c9ccb639597853c1c9560888f0304789fd2e9cba650f94c22d494bd084d0ce4348f023c18fea3c9878a253821167dd09e3fa594f65383ca682876e67d594f654876e6534ba72e994522d3944d2e9cb562d694f92e8cba629f8ba17d2c3120bf98fd7d1c9ba2975f4323287da2195f3f086825d7cec29a0a5829e6c65f371069f332f48c857cbc5ee1388aa20db5f2b2f583657c9c61a7c8ce4a3918ab97c7c22e01247cf2c782dd1f0c7ce25687c17c6c70624c8b061d15f171c1881a2c381d61d15f130e781327c44bcf2f38bca27f5f134bc813a4c25f0f08782220125f0b40f8b7343990112dbcb722998b6d7c1d0e640f47ff1f587fd7c0c7e621c500f3c1900d7bfc7521f688c62195efb1d4886d7bdce423ab5ef32379eef2878a557bac7da20c5ee72f4836d183c35e0d982262f58bda27f460b18389fa1825ee32c68bb630f5edf10c82f97b6caee2e45ed73019ed33058ab97b3c2320985ecb269859a3795ec708682617b0d8d6081999d266ca0628f88ae2668a517afc10604389fd) (ReplayFast.packedGroup 6 0x38160b708c869609960b301980e182bcaee3658f6f2a58b95361cdb63db4d673618d665e760ab38a865d829ce968278e8d828cd6a5e747cf28b890e07587cd827cbfe7fe609b2cb8b9d3a5cc0a3628e95825c75225f60930c79b253edcfb63ca608f1e6897d822d0f23fed04e3fe501f40790f13e3c74e1ff87863e38ff1821caf62e660830b39c7981fce0e3858d623d6607b1658d9e3796077287a073232883181bcd7a383606b2d68de9819ce3238b8ab9818c9e227e8e913f9d0ca3f9605b302a059817ca227fc605b2ff8ab9815c5963678de9814cb5a03587161e3465f1aa865d3f7cffe3f7492b2428929813cbba7fe604b1c59e85811c2a614442c714482c614560430d199090b1c0820b1603f1d49fc164cc8be764501f413901d641da1a641830a64c4fff43d8ffd42cc2ae42c4a2b2438a291e2cb5a26780d61d3888e1e2603b3198ead426d09e4266037258897a38360333698ea980bca323a3602b0b38549438c8d67be4f7f4278f7d15cc5724384fc34058fc17ece01237941db0719fb1072c1da072602708c826d15cd0e6430456f15b897a15c602336e9fe5807c9de2788611806c90a352892d1f3cd8e24f46931a487cd805c85605960132dc90c1803c21a802c1f21aa82617d9c90e7d94fb74398fb5801c90a1c589253ebc06604a45473eb85453e4d0f63e4600331c9ff93ebcfae3e45fff0899fe97fecdb236d8ab97fddfba1a1897a3aa5f5f2439f5d7fcc8ea7fbc9b62955feb28e8245402d09e4025fe738a8ea97f8c66e1be5fdf1a79ecd5d9c99e2d38de9137df2213750ab0869765264c99222d8a51137c68a184861613790a97f6cb362e65fd738b8e897f4cb822ae8bfe38c8e817f3c97a7f2c66a7b35f8b2439f893e6d0ca3e64dab36a8da22ae41cb07280497f1ca3a38d8e897f0cc622185fbf1a18eaa27e82617eec6867b15f7f38f8e3a2ae4eeb2458ee97ddc3d67595f73390869e3ad5f6f243893d7c6caea30749372438935412d04e4125f072ee8cea0035a0f1ab80f73198eb103cc0f200580f53d6cb823d6506b2ca8aea41a5a0b31c8c7a2ae5a073588d7e2ae59ef389862639b599f1a1998717286f5654ca3a3a359273a9979f3138c5a2ae576719d81f209850bb26f8b8e38550b32f1836542bca323048e8d42ac35a2ae505b2899f45405d0e643850132898a5d3f8c78e3e9d0123e3d0e63f84f8b43290151a3c68e07c9ecd3e1ce42369866e3aa4f7326e8f513dbcb2a3a94f5f7c190e13d6cda62dd8aba38f8c4e3a94d733578d722ae4f374138f353d4ca222974f0b412904e434422f08b8261386c9ae28b893928aca2a1ca89392d0c10a10697652c5cf524358f0929dcb422cf897d1f3ce42197cdba3aa45272b18dca2d842d30aa8b42386400706e98fa00190ad013caea2e5400f2ba8c21001df7e67690b266187ce42c99860139a0e34b81ba63e8ae27df99da0e782965e7865e654800664982aa10083fe0b49a0a62e80fe0d48f6e42e8f8a41684c21328522149800e6678a7a0e08b162c69a060bd9a027e680c202f8df2380897d001c65e65490b2661804e6838d2e06e98fa7df99da0e7829614e84c23e3908a3d78f7229d98ba1039a0a2ed8b220014a7703f809a7dd8351197d0b2661804e6838d2e06e98fa7df99da0e782960fc83ea0fd98ba6499a0a14e809a2c884c27db82e1013c1ba63e865e0138abe2b98ada2b399ee6819a023419f1a2f1882a308465f1979a0a0fd9f19197d0b26619f7e67687ce0e781ba63e82960b4992629b90b26619f7e676853a2ed99520fc98ba02682e23d590da3e18a7613042d30fa84023e99951013df7e67690b266181ba63e804e0b4853a149992666783ea10099526828b1a6808dfa7e6838268142d32c59f7e676839e42c998606e98fa0a5865e68283f6100840e654992662e85e62c7809a03f9a020d48aee33e8f6e42e8f5a0b4830242a8b95197ca727df99da0e790b266181ba63e82962c899260fa83fe65498ba17980fe0d48f6e42e8f8a130404f013865e68147cf17599bd197c1ba7dc98f9013c04e1979a021f399bd7edcc9e30e42bf0a582bd3eecf5a42e908630e47cf7df99da42c998606e98fa0a5837e65483f20fa98ba649809a14e830a1f39f6a0af465f7df99da0e790b266181ba63e829634199be175837e65483f20fa98ba649809a14e82e23d690ba3ee865e12c40070b880060d45f7f66f9fb67df99517edc1ba63e83ee42bd0ae65b5fb301d80497ebc8162185fab04689fd7e9c3ee2f183617d8c10a7d85fa32be8e89197c6b61975f9f26f897d7e6cd062ba8b362e55f970ff8b363545f9335e9f8f38a8e897e2ca1a24f5f872898a615e6c1125e65f8328e8e897dfc1ba0df98f97ddca6e0b8465f093865d42cc1ba63e90b26819f730e599bd3f5d0363f5579b0fc836542cc2b27c68bc642c810a0d950b35e685ee42c83f67bd5f6b3128f397c6c1ba63e99520df99bd7b0c6ea0fe84a1653c81620b89fd)) (q (ReplayFast.packedGroup 6 0x89d8a5e89ec95e2589fbd89dc9e2277868684ba2731a18ea989bcc663454e1b2878e1989ace262fa8e71899c156099549352482724e9484704f884609462630898245866ca0e1c5a199897c28a4c7625b367a1dd895c35e0da842638f8eb5894cbf639c624f0dc838e0e29cf1892c37e0e09d61891c99626389a65026243283892d1e4c7aa1e4897d2cbcb322cb897d88fd41a09c94ed87fcaee87f623b0df838a72d6237304812988cd37e09c947d88bd48e09c939988aca0e850492b1c58929889d04a28f4f0b3798f0a28f6223888931a0a0941d888c28a09c94f1887c6127ca8609886c71686562172368a61884c27a54061df263a1bb3528a128504e1b2398a611ccc22686e41d31cc81d238660ff2e385ca42e8e0a25c8d7e1f2a1de1ee605f8178a222398c1283f90ad883c65a04c9aad882ca323048831881cd4a37960c73698eaa8318eb13f6c5ca38240133f68011880cd7a38261ff2ba8e8529eca7a3f161fb2f18f69843cd0a2954847843884587de1e23a161f3042836587bcc6a87ac8ce21a61e702aa0b1878cd0638259278279925877c0723bb61db8718a3a38a8e8e2be822619b9ef61859fe62ee82ae25a9ffa875c70e27f61d319ba1cf3199ef5872c6823208eb1813e1c638a8a3a3a38afa7f9a04e3ab61c738a9f81870cbba2ae61bf1a08ea940bd02e3f5871d31dcdba31da1a986ece4218461b71008c8586cc5aa2d48ded0d6c35a18561af28d89fd86ac67a7df8ea9869cfda3d361a331d8c6e2ae473f2bf873d867c13683c619b249a0e2202619728387fe8388925864c07e24e618f3908eb5862c75221861874148fe61e0609f302a09d274c7d627461833688d3985fca3a34f8e8985ec07e1ce61772c18741814ca02261889e1c5a051053c26e050c1420538049130c0b61305eeb2339ee981fcda681f617338aa16f3698ea585acb0e3bb61672758245858df0e857ca36091615b4029045855c07e3bb615325a89fd853c75223e614b2ee8c21851c7163e3611f25c88711d2c74a8474fe31c58a0e3f88929850dfb224b613f0818de584ec1d624e613701f873d407d01e3996133040812984bc97a09860f7235a0f584ac1f27cf49cb20189ca39961271418245848cdba1aa8eb5847c0ca1f1610b0898e36842611b02880e5845c69e844ce423aa60df0898e42837610f4028f31842ce8e3a289fe2be8bc230861072088129840c97238560ff27c883201f874183edebe04a4c531f88c522184fa718189fd2a5caee7b6878f2a58d95134c78e3e9892507ac1ea1344bcf019812a00a80e5216cbce21687e983dc75221960f31d3883d83bc0721ce50a71f789fd07dc1f642960eb26e8a557c2df0a24960e71fea0e33fd9019837cea621389fd814c92a2dc903e28f50a326a8f51403d00e428603f0758d957f4c1e601244d313481ad7edcb061cf4deb0848de97e9ca222985f4b1f688617cbc9ba7c5ca262965edf2808ebe3528a3e7c2892d564c9421dd851d43dce2a3ab50e72bc873d1e0c78237750db41490da439871234f8941252cebe3529ec91e0c94a1e050e72d38ed237b50db3f990522d38ed21e0894a37a50d738a8ea5359cd663a950cf02b897d432cafa2bf8e06431c9721ee50a707a8049427cb767f442132688211183c2ae183508f262a051422cb1a7ed507f01e9f1541dc2b27cb5073235a03d353c2ae353505f0ab9fa5168c5a2564504f0c39f493bcc31e4334a530ab8ef1130c2aa7b742a30a884c1132c2a213244bf0a884bd0b6c29a0b642e30a682e10b5c29a0b543530a783511c7c7021c747231c087211c6c7021c647271c0872520fca4220f492f242892d249c90a2494a3f28f8a51094ca46094484b2908849211ca42211484329088413fbd04e3fb502b43690293f2d0da3f24f3f4368f3d415d0da41d4ff74278ff53d9d09e3d9505343290c534cd0e634c502343990213fcd0e63fc49d343d89d13ecd0f63ec4fbf3ef908d40dcfbe41c4fdb3ef8fd93c3d0363c34fab4228fa93c7d08a3c74a7b4358a7940cd0d641f4d334298d3129ed05229e502f4178a7940ad05629e49d340b89d1408d032274495340a89513bed02225440133be8011836cb1e0b7c29a0b7499328f89917b2cd9e7b2603b38aa039386c90e3864ef70178ef55e6c2ae5e64d530aa8d512d0c2ae2d05f372ce9f357cac2ae7ca5ee70ab9ee51cdc7061cd47431c1874134ec91634e41af24681ad0bdc2aa0bd42fb0aa82f90d7c2ae0d742f30aa82f10bbc2aa0bb42eb0aa82e9250c90e250493b24389391fac70e1fa473b1c187391cfc7061cf436f0ab836d0d8c2ae0d8436b0ab83690d9c2ae0d958fb06e98f9138c2b213860d738aa031808c67a8084eeb36c8ee942dc2ae42d5f970aa9f957d5c2ae7d55ef326d9ef1814c8a681460d3289a0cf26d8a5d832ca267fc60c738f8e3a3168f5a6818e09830c21a07c86a209b493f26c8a2e24381d624f60bf1c5878524fcd8224f5f9328e9f9182ecb8e) (ReplayFast.packedGroup 6 0x2ce82f18d0c8228a2633f07182455c7c8ae22088a65c7633b329a3332c68b658cbc09a0f7a3218c9c0aa0124d3334c8ef98c8cb220b6631750e82825546313040815d8c3c09a2c782d98c1c1127b962fb22588c25624e0f3858e0e2dd9a058bdd552553887e55262f30b6a2c72d9a22f40d8f6186fc0a2057619b861944a0a292ed861c28209c933d813cb3a3545fe704484160d95ed32f1979972ec4260d9484330d8892210456b25e8ea63aa8b3a10b856a0be5c9386fa2d55c8d7225c488865d0570b22a889222d97095c8c87e2279721713cbba3065c472408861708c7a62bc80721d05c17262a1996f8caea2be8e05654c99e2d3a18508ece2a08e99516f5c3f60d9423b28e8239690c4e2146423b690a04e2a98a8a38a8eae08e9c216e4ccf230851c34708ed246c5b8b1149ba66cc831663f445311483020cb9929114d9a20c19c4d08ece2a690a04e1c39fe625a89fe2a28eae114a30e1808239114ce2a3a2a31238a90ae690a04e7f98e8a00980361148db6257a0d6808882229586f60bd84ee1829ff68c080e208a9b8a48d8e7e6e15b8b46c9b470a29105690ce2a690802200f812a28e882a3a35a437f98db638a8eae8359be20a9802200f82b21149fe636d8db225c895e38a8eae8359b4604a9ff628e90ae3a3882229587ba1be8ba6129840e6f59b926e2824e6905bd746fa3328c85b9300882aa0ac803203892356d1c2ae0ac82a66e49dc26c7c37e72e598b2bf8b063a15913644832a0c48342637591366283360c29911662e2fa639591759f9cee6f18372757567f59f83760e29b5959fdb7a0df9ca9584cbd287c553b28c8c163a3523748d83360c2991548ddc460c1998947ec51e472c1a6138519708080dd464c24e2e94e7f6e285da6d144b72c08e85114dfe636da02211482aa0bd803681344531148e2a3ab84b67408bba8b186f9114e0d638a8eae7f98db6740a32a2eea32654e91fa12d8db225c895e18284523198c8239f919248d923e5a892427fe9ed22d58d8a2bf91ca59f519354e9196464a04d48dcc823198bba36d8db225c895e38a8b5a2d4967a48e92367fe9ed23628afe472ce8a1ee8a2223e4e7f71a9b320df9c29114c4b6182a0d638a8eae7f98db6740a32a2eea32654e91fa2578e7e465924247284525848cf27059c320df9b1d584ca8a2ee8c22321923a28ca22e2d4961248c4e7f87184b6182a0d638a8eae7f98db6740a32a2ee953a47e895e3628e7e7fe919248f9bd6708cc2233c86f96f5d0ae321923688b8b5248b96133b49c9154ece2a3ab9d022ee91fa7f98db680885d2584a32e8c382f654e56132a28a8e813553b8c59c221759c1d47ece2a6549fe636d8e2a3aba0d68ca9fe638a8eae2eea3266f5853a0b284b6257a0d680886fa33ca2c61828f5247ea30a584a2f68c1952374b837e70051fb14e91fa17985d673f9b4e0c2953e54e8ed254d51fb47e952175dc30a0c49b6d47ed1fa47f96128278b525835bd77f98db638a8eae8359bd67408bba8bca3268ca9e0675d838a6f6632b33a804d8bcdbd67408e2a3ab8bba12d9fe636da0d633ca2c68caa2f28ce632b87f8b028ca633b8c085368cadd066f6837e781630f0ab8bd28c38369740ce2a6545be38c08cfa1be5bd738a995212d8e2a3ab86fa2eea2c61828cf27f9895e740a32a320a3266ee9be26d485e28ce8cce6f588223d488f98ced23a48da04d8cdd2ce2d392818b1c3f68b1a2fd740c30a38a8eae1be8cf27f9897a257a32a320840e3d4826a7409e0388f934209e944d740dd027858cce8cd9e01740c37e7448cce740a33720888f98cccb4e2e9956e09e932d8cbc03200d9ff98cace2a3ab86fa728ccf21295b737289b720df9d518c9cb028bc85358c8d1b646e9ed18c7e31e8c89bde0e49bb98c8c38a0e39e098c7db7275e8396754631b2c085358c5c5e21799c5d8c4c5021bd630f0109ff98c2e30a17985d673b630b78185e2741622f2328a5508ae22e0a282298c1de4e71a9e0614ea2f58c0e1fe2e5423b38a8eae184860a08e8bd20d983f67f862f78bd9609483d20a3b4920d8bfc3f62f483618bec31e6c762f73b4960d8bcc0220099ff9130cb3a13062ef28689aa29762eb22b88c24fa4d673598e8d8b9ceae3ac8db67df62e32818a3d8b7c15205180498b6cd262158d158b5ca9a2a98c858b4ca8232162cf28b89358b2ca2e89862c7182861208e83658b0c9de278861528ac8fe28a88f91f9c7e60124a2b26b8a298afc9ae1f262bb2a48b91864c6861be5aeb01da191402d93e0809ae9359ce2a8278d65254c83e40289517c7c1e609a826607b9f1d8addffa3ac62b328b9ec6079821a25881ee099893a040807e01262af04081618aadf7e800ceaa8008ead857c21a85762a719a86f98a8c9f220c629f08c82658a6c96225d87c508ac2824be41e708a81e60986297379857239d629328ea28f08682457b4cbba7b45fcf3909fce3aa628b21588f98a1c7d6210628327c8ead7f4c1ee7f4627f))) (q (q (ReplayFast.packedGroup 6 0x403c28288f4fc315c89451b9c6e63f089c530dcc36904900e338641330da285773c0160068159771c2ae042804972bdb7e8899cad76fddde73585e276f5c0b74d9e560df9c0969ad4b209c93c5693da9a693837e69a5cbf72f9d0a77385e27825cbf7719cf21759cbd771c5e61769dc5903dcd63749d35902c70a244897d7a1d38a09c948577fc04e2baa38d75fc4020fe8eb575cca822a48b9d6c2c7162d69e851b5c2b20aa85751b2c6d61b286be6bedd5675a89226bd46d76c286d675f9afa2489d716c2db0a77f89227846407028806603a4def38a8c663a94de309f829253a490b2428a0e4084947378894637b4fe32288b4e3f8501f263901d455c51e1438d36138414b0529f01454d1524558049900c35604a63ff1a59ecd076c1da7fa63fb28b82268fdc1d609163eb26d88d229663e72858716216632b289a3298d3c27e4c7632b26a81d67db492b2838929068c1ee06880498b3cb522d3932d89ac27e0a49311895c71224d624b285a26986cc1128955723269a1b13f8c98a3f850cb2ba90c95c2d70a5c85fcf1a79fcd889c3728924a03280a3e9882cb2a8ca456b02f85696f5cbd26f55f630ab9f6184ec9aa8f947e721b886a1d787e5264c99222d90464268ce57eccdb636c9f7e5e78ead216cd4a7ec8925045c9fe045885981dc51e1438d36365605f1c19fbf28ba1397c5cd7a3a152a37469d960dd9e314a6d29a4a88bf24b85e932d49ea56cce22643c529f26ca2cd4a6cbf62fb929949dcb924139ea5286d1c21c18aae2a2905a7a491c281d8a2649da0ce2865277416a209286d05a2a28a9a2e48042092803649d815e2869b32817929e04d927a2d38bee7a9529f2fb9ad149dca1a4169b324708a9a2a29f162e4a0727ef92a24a7a05e49d5fbf4709fbe81dc27245260731c1870e81d52773ae8a2681c92768cdcb4e7ac60731c1870e81c529f1c1870e81d929d7efd05a7efa20b09c91417efe05e7ef5f1726d88d27c5605f1c18936352827244b5fbf2868eba2fa9b327ae4a1b09c913d24dc9aa28689357a4db3a3655e8f1c19b3b26a8a1a84e51bb2d691b964ac40a1bd590764a99060c783366ce5b332a28aa64708c1d407cd4a4075ab77a39d923269e91470ca3a72380262988042470824627ea1063a351c372391c27e48a8a2a68a3a8338b922988f522578706010803609281d638a8e8a14186f609c913e686912e44886826cc815a44288ca04c91261c59ab5723c28209c9135470c0260108a8a0a09c8e075a2363a185061bf812a81791c1724c6fe3428a61723ca3a009804209189fa88d8e8d70ec9fa3a35bfb38a8e8d6ccce2a7248ea5686d1422d3912164ada1a72383066fe504f8cd92c90f9d9120f9904e6cc832664a51c328e91360098912010803612691b2038812a48391e618380ce47088ce48c834e4aa816204e98a56dec9fa7e05a5717e89fd694c8a6705527338d8e8d483ca3a1c389120898e3627f51c31c1870e8824f9b38a870e2448a3a08689fd3dfc70e1c29fc10f9d91265c9b7a0c19c3904bcaba04b83e63b18ede3df8f9a7e492693e6caba7e4823a1a182824604f7f4ba92723698f7e258914a09e9fbe4614f7f1728da624480461c2803625f8f3217286f619e81f93ccc6861bd493b28b89393cbe3de18643e72ae812e4b383e64968eca7e492d50f9caba0f9812e4b385ca01186f63e1867a13843e72ae812e4b38f862ae812e4b399861a08aba48c804200d91e60db91b28d3867a1a1920a45e815a0b381326969a521789a5504bc70e1c2804200d8ed63b48eba49692d608e86861a0917a4798f2e04b83e630d92aa05688713cbced23b5925a3ae92d608e8682479868645e8c3204c83e73b48ed64968eba4b5823a19b92321a1917a0858c8a808920e078868247986320948f323df83e61bf8ed23ae92d63b5925a08e868645e8c8a808920e078866e48c821618c82523cb8f9a36786824798dbe160854a0b391c10f9c44e0f982ce46c412f1c3870a04b813e21c92a98fcc27245e63ef0428369713dc4e3068bbe3a963eb2618a3d407ca12407892d13dc4f618263e728689398f8c69a8444e772ca8bca2ae4e6b121a3e1271ce6a2718e758f8cbee3385edf2659edd72ec1122f49cb98f7c10a42c866642d63db005a3d700a81293c5c07e2bf8f158f4c8a65ad63cf3178c562ae63cb18a822947cd1f247d8ab98f1c35e0d8801a8ea54e704e94e58f0c10a42c63bf0ac82ae1864ef30a68ef17dadf6a0af63bb02a80e18edca920d963b313f82458ebc07a8c663ab2a085358e9c10a0d763a3155a39f2cd82ed132cd2e132639b2bda39701b85358e4d032418638f2a48c218e2cd0612c638702a8b3a0bd63831ec80e98dfc6721bb637b2cd82f58ddc0aa02884418dcd4a21c594958dbcb3602a82f58dacb3a0bb636702d82e98d8c5021bf55c704d95c57b8c83a7b8635f02a82f18d6c0aa0ba63572cd82f181bc5ca81b63537daa32d8d3c2f200d8ab98d2c0968c86347) (ReplayFast.packedGroup 6 0x74e2ee28ba2621ad824a04f8bea1fb8a1621681d261e858236fa18657a8b5234f9eaa7d98ba161ece4e309576f36e8eb157ac24a08aa1863898b523f08e65564df5604294eb27f917738f83691bbc6ee921937d43ecafa2bf894140eca862a88c19074c6b6092813e2fa885a39387ee07446ef16685aa54d41d328b9f6e35b8d92091822208789fa8b2824a309812a0058022009807a6ba81d2143895e2588902138867a1bb8eb615e9d7e868815a52f9ac20939e713ffdb0608099a53e5cb528614d6718a9399216c6b60928c8a0d28a262988a5e257824627e885a289824608889fa297895e298a2621fb812a01e8eaa3a986821ba9ee633b8bf67969cae0dd9d39216c6fe33f8ea50d2c85a0d2813e3598f960a2931e28e899628188ae28f903a3ff90f9408cd3e8904f9f1ba9de93e5c1b20a281d6911930d3cacbc60d84d6706c93122698f2a367859a3e594f645e91768718d6634fa22a53a4f971668d9e06ca1de07594e93cad47e3caa02253d4f2b51f869206c948e38981d625394e904fc28257a813d253cbf6407413f0a0813d212c10a04a413f291885a3e5937e1a4867a36ea0224e680f63ac8eaa50882164d78c323188e1e28586564fe987a1f5813e4088f2a400825225388493e5c85a3e5869288c4f973e5a23216fa0693e5e23216f976e7c2434b21695927a79aae4c4834a3e59ffe53d4f974c4834a089859a1fb866e91c99261cc8c66318896a51a94de059a45e04e8a2e6a294ea13b8d4a6b5434b45e91760d290d253d4f678288ea50d2d48e285a482512834a51a8682814434b03381de16689a636782ce119854a3e58f9e3e48b723d990be0d29eca84f8b5a34fa20e53a648318c864e8149469883df6652e5aaf7a7959257ac85a92095ea19b9aae91c55eb57aa1da19ba48e91c55eb16682261fb866e91c99261cc8c66318896a059a45e28ba20e57a95de35281366b584ee6a264932be8d956abcc66318935e059865a7c49aad923cc6631895f6059a20d920e48209c913644c90d2508648b73f9cb60e29b69920c2724e68652085a481921c5964cf64833898a1618aa25278590de1a08fb217a935d8a1c75e21c4d6728e8d668715e9f564885a7a7947e8a18662133a01e89862874c485be8a1641328b89fd8a1df0a16a94497a7d5928a1937e21687ee90485be19e8dba9188eb233c8cfe8bf8c627a788824fe576f16085aa5db606b7c285aa81a647f2f89c1591ecd4a7056287564885a88c85be1fba4127c285aa861606b80895a17c2c67a36ea4623ac9dea8bf8cf279edcde0e19df95dbc67a36ea4623ac80f6544954233c86562fd9e79564df0a216a2860a089960a29302281889e28f903a3ff976e3679302410905281a87ee564a07a4bb559334f8d4a4c38a2e564606b160a06991dca2e250628721682820a2899628188ae28f903a3ffa4765dbd31e28e90fb43e90fe8a1976d91de476909903d91dcd3e3529f664c3647319b9ef58a1cc323198c624bc930a7c4a28591be2524e5606b81a92ed91ac34e73f64671d58b45359ce2a359646319e86f1894ce26894645f19b8e427bda42e27f8c4e31887e907ac21e07a645b277866e3aba2c2915cc66584645319b86f57c2e44e7c2640f9039d25913c5be912613f352a13e806644b19e86f5894c62a894641316f86629046433352a425904c4ce182850e8f9c10a850c07a04a5e9f78f9d220e19e9d814c49a1be5f0b0a0828a4bd592719ba1115dbce2a8298ea5593cbf620150d328ea1c638a8e9635a99263a3492f19b86f1216d00e21696f20a293bd216d0aa216892e50696425ca89a616690d206c90aa5908d9e075a4325db977e283a41285050d342a9642367821a8a4977e8f9976e28b824524bd0d224b964d434c92e086824628b90d124bdf0a06ca05224b5f0b2658a068a4892e7c28d4a266492f0a293d1216c92e506885a5db81d64b192ca1a1a2b1216d0aa5908d9e16689a6283885a06ca432850a4125df643f84c9f3d216d0aa5908d9e1668a0e26992c64b2821a1fba292091977e277885a1c4821a1a19fba0798266258897625e81ee0408eb6012a28a910492f90f964e90f892e34f9f66434643f24b8d4a34fa1c626641a308681a27b1499b0a2942924bd0aa24b899a90f41a30998102068643f0868246593c1d6434c28a503499b28b940e266963d24bc99628190d28a481b224b8b7240fa421434d0aa90f942a593899b7b290d24128999911c8ae7b7643f265a43e908644301987bd90fd03e22ba425853c7c685387c190ec28252a47cf1f38f161f0641b257a11179fc71679f490b02a80e91fcd0162dc8a162638d4a24987f22425f0b22787167c28a3d403d00e906643721a88721d4890190cc1b2075a1de5db642f3908f0218549c72fd89c590ac0d255c5f6f90a9f6d1fcc7f2399642b26b9591909d0163fc8a162fd89c9908c8ae8b8641f0a9850d906d3160a294ed905c68208e47cf26b87cd17ac34e17a641334fa1c5)) (q (ReplayFast.packedGroup 6 0x1fc93be2fa88b25ee93a9254cbea22c84863fc909233947f383282724f187f24e29aea25457bb5eea47a4ed57bb1fb9529291c8a61f5a19d254c2724ea88a626787f24e28a26291824a4d3813288586924ec81664db87d61d397ba36781e22544ff33fc8bf6909a4322008d3e89593b51fce0ca09c8a264ea88a688593b21f581361d3883e40087f28bb93b57ace3fa4e25e9f25a8ea56bac69a87349c718b89c5272cff240589c930dc8b211d8c3554ac1d628989aa6ba95297a2cafe2ba87b979ccdba1a980f5201c8b22fc880576fcdba3a95b0b0dc9bd13c0cf021834de7367858e3794f6704f82723d95ac32ba8b913d9c24a89a93b93a5ca16894448f28e8e8e8278e9511cc47257b848e544447311884725664d930758d9139bcd4a39b4def38aa0a637b4e9738a8a3a3a58f667e04d933649f5d29dca760bd58db2a28a9a2e557272a28a9a2e45097212a1321124ddf2a38a9e2e54cdf0058129253c10211a494790188d605747f3291821638987f111ac0a205641d31a080f504fc7ee36f81d2253813e289846a32282725c98f52257898226d8a620d28876808a1c638a8d3e3a38ea62f88c328b38ba2337909641489463778f9636787364dc587b03593395c9c1d2253813e09c846a3228a261fb8dbe505a0ce4f6a17a2e887355c8c08a85a47372d3a04911aca261fb8dbe09c87363d4895e26d834a5c8940e11a93d15c8ca62501ce2a3a38cee3a9508f1c593951cdca2650a9416832a21629893da50188761f581361d3883e4018fe6423934911ad3422e89b090d2d98a1cd413f07486b6092813e0d28272508823a1ba846a905935d11ad33e2d48c8a36f846a38a9daa5a4cd868c0537b0898a3a7ff84ea4de563f2a08a922e545472fc8ce50d2c94e09c86fe0d28a3a891a1da808823a38a939a85f8e8e4df863241781e21bb8d9e77a9cde37985e2151560f1ec8ba147ed1fa14455eb040815943eca2e2509f6643ea135563e3f244d434b0748349253e2ee25355330ba82ee02f8a7554bc2724d2552b26a9f8a7eda1394fdc23e27f4b072c1a1354dece3618686128f78e8d407cc820524fff0e29c0d270cbc60da494f074834a202cd8e871480320089c2202485b6368ffd0d2c27250841d3074894e216834a40750e719ba41a2974f974de85aa16695310d2ca26352834a2fa8c8a36f8f968338ba257a903b09c9339407c94e2169ac13fbc79e439494f074885a2538fee289834a3228dbe8338ba28149eb13fbca260d28bea3228e4e1fb8dbe40ea0ae141a0ce1bd9dfa7aaa2ce19e8b4e2d4859a54a4deb263a019253ca1607481b20d2885a2fa8dea3898fee253866e13a87313fbe2465a4939a550a01a804972137ad01e399940a56390ea4149721253c94e216a246074834a2fa81b22858fee77d86ee37a8692806901e2dc8e26430939a5c895413fbc1d23e5c34a32287ee61e4e1f0898e421854deb50285aa563494f21681d20d28bea3228e4e1fb8dbe40ea0ae7db84fa1418dea19e866e1a086ee253836276f4deb074834a2fa8dbe1fb8e4e2168c8a40ea0ae14184fa7db8732253a3ee72f494f4e695422d485aa77b485b07581d1214c85227f478b2ba8b922a48c190d2c1b239386b60928dbe0d28a26075885a160878a79c894e3528fea16f940e58f8d9e298a0ce21d8dea5c9494f21681d61ad824a0d2894e1e28a261fb8dbe13fa0ce7048ba285e9eb27a280f268b83361de957137acb5a0368de91e2c6b6092834a2898a5e257a0ca075a21628599263878d4a09ca46e4fd93ca4ce90f23fb8789387c6b6092834a83280f225387ee68b81ce05ba1326b5485b075894e06c8e4e1fb885a30986f619e866e3878f96352940e2fd859a77e4f971fb8e4e3098f95216c94e1ad824a0d28a2629886fe3428d0e2168f963749e4e3989ea93e5cbf67ae494f1ad824a0d281b239387ee36f81d614186f619e866e253903a2168e1e166939e3898f95387de9e389960d253c6f619e8a2629789822578a6221d86fe8338a168858cfe3428ea62168e1e54b894e4ded33a165937954bc59a16a952a54c952e034a1457a7c94e58f4f97253940d216cbf677e41d31fb885a3e581d22fa8a263938dbe309a0ce2e8a06975fc0a203841d33e58a26898885a36f81d209189fa16f8a62297a0ce2578ba23aa8ea61ba822239387ee309a1427a741d30748f96289824608887ee850851d074cf96289a262074885a39387ee36f903a09189fa0889d7e16f850282b9f0a2faa06b8339eaa814c2728b35f6f2a08aa23655f0b2898a62297a0ce2578ea67a79ee71ba8ea97a7c7ee1be86827b9a36a23d80f221583e654581322fd9a4d79cc98e269940d75fcf9607485322898dbe3938246087a26281d850e2a1a44a1385b0777b9baa0cd99a5636c20608298d93e5c6b6092813e2fa81d22168e4e1fb8f966b08c267ae5ac335282725025aaf8b0a2613e5ce4e36f903a82b8f967aa5a8b2c1a15540ed03a92455eb2d49ea9) (ReplayFast.packedGroup 6 0x7d58bc67ea8369200c716200654300c803e058461f0ac82ae18749cb2838bea5ee8d4a27290c15d5d6fe11d95d151dc46e57e545b11f847a1219555190ca16593463f18f864251d863a516464318d8642517567308691624579f0d3c2d6ea1c596bd191cf0a51497562d5971518fc63e19155bf29f967156dc2aa0ab8441214d5be518865256d425709588513c0c22617f8f017e7cb9a2e58dae7e76227950a24e8899c9d950db6e6f2837a6d3653f77a9bd20c09c7994de53651a653b33ea51194dc2724d765274d78686949653300784e119dc66a19d84e194be52e3768dce792652f7988dd2793652b0cb83166c9569338a9691949c27251a44d31c584d101ac06a75f411738a8a3a0868f52255895e2588ea60459f3d946ca26946454b0e88549211c74e21165232578a5d947c686086a276946c246068c1ce06862e33d7a2e1945e09e33c90d517ace2618a85e9429d0a62ae65133d68e3a85b650b38d8226942650f086994d942d94e49c65077969bd2940c38273f64ff3038ab993ecd7e2ba8e0940bc70240b64f70d986660da452732d852593ccda63ac587b1058b363544d5b2b78d5955ad87a033956961ed87a4f24ee32bc8741356c9221d18ee2356479334387922e8455f258855e02fc2d20bd80be25f64ef341804d93ad25a4b58ec24b364e7939a4ea57c8ec257264eb3b38ebe57464e758095f63b695d58d4e3520af64e35ad888e5b64e6b3af8e69937c02a00680e1156c55a37c868217364db158a36d935c7b603c64d338087aa2e84ae32b8805a0af64cf2b382bd932c3020af64c327e826d514d346930959e0a18272556a27e51464c719fa265930c28a4d164bf1a1823992ec0a28ab64b706781b5853e4a6853890189ae26a4bf82824ee64b3674877a78a64af010802604a64ab00f802204a64a726f89ba24064a30188fca2fc871d1f8c7e221c649f1228492573649b00b803a0585eb73298cbe7ad64879219649925e4963b48ebe56a64975698ec656b648f044836d921cebe3ae96415a8cec65a86483044835d094c2160788652094647b2b08b1e1df8cba2d9646f2b28ef2917c71e912cfca3d564472b99f89201ce42201642f086a3f728ba3f587dcd7a87d4f2f0898f2d907c21a851641b16f86f51d7c86221a875e05663f302683b60b663bf08682658eace2a2888e892f5cbd60d8527328e927159ecd9e16596798b2cdba3ad62873908ea5895c77a1c7613f84f96b622f96f1894cbda0d9621f089812288762475758ec65734b8b2e28b7e7df624300c803e0564e732828ec639c50cb26f90c924ac98a24a50db26790d983fc9be83f610b28ea109134c98a13461ab36ea1a93e3c87a3e3622b36981d1847e11e3ac620f03c8005840c95a84055e304d8132578618f1a6a18d881cc6685b556b034956987bc0d255d61eb35e9fc5875d7063b196fd873defe103a051867c7da8a1619700d80421c2815a219468b2bc8d19137c5ca1bc42e71a282e6137448f38a8a3a1238e8e00f802288d61572e1a15585fc656581616b39082261858f02584896a86361572de8ab9851c912875614322596ad84fc8ba23096b9795de5673e837a75a60af2c29bc1829c2b290760a31f688694dac5a64da4e733898bee39c607b1f6a1e979ede7a77a60771f6a1ed7ebc8227eb42e70b9844581acfca41945471218545815c1726a041eb07181e9814c7da231a189812cdba19e8eb17f0c7da2339fc1680da026fa8306721602b2d389913baceea5e7601b2d4a0557ecce2a42b50237ec8ea9143c2b20a9850e14481b24086013089a3bd6b0cf020468365361c0522b682bd192cd866b09eda3a0445712084564d8464719186497edcfbe3d8508f42393917e2cf3e0af5f670c3a349072c1ca7d95f0b0ac82ae18247871d3887a1e15eb31a69ef55a2c0b60bd567b078865a80a56732a48c1d224c89222d88865a2489359c889259e59f72aa8c1d39cc62a39c59ef02880495eec98e88155b335287814d6c98e352a07943bc3d60d450a301e810a8ea8365424c136579500335299ed192c64a56c4ff3289a2613d9c0b60564deb2848de93c4ca1267b4f0b3c297122d695813c2cb522d3956139aca0a2658f091e0c8a228387162d38781201c80627f4ce73398c6231995dd339d75e32095ed254c48a56647832678781065cd9e8a5413f04f81963d9473704c8735065c27e065473704d9359065c272289819683393a9065c272339819638a91164468a2612393b61d88e2a1fb8dbe4ef8e8a3a3834a2be89521cd4ce74288195254cd862e44783249901a2dc99f64308781065c27e0654807390a42e18587eb2f687e91ffc8821ff47f31c49b391d2ca26885419709c8a264f187f24ef8ce620193b6352898e26d88b21218ff225490023c490922d28e6a30c97ba8fa93b204da19620f81961c48749201cce609c93c61fc93be22c8a1609c8ff24248e6a30c97ba2018ff643b8e967ac57bb1f487d64ec88d28624ce709c93c6)))) (q (q (q (ReplayFast.packedGroup 6 0x460c03607e80ee010815e00980360399726460914243f913e04d8ed66869acd460c276460917e0348ed62d39a21467c36e46792060108036404895e2589a0e47652b309c91814a9c2920db519f0db8292467526b73f9d6e0de9e59489c1d691d519f0db828644d516303887bd0dbc36e4a992590dbd19e44680ce07e926a16a803600980e24588a9a2a2836e80392622e585ce2d499a1458d16209c911946cc9ae817493784e850a24d51070a292590dbd11a009804200d836e09c9162404895e2589a0e058825d0dbc27259c41fb48991b24a980ee46c889641685d21c180262a980422a6803607e80e64ac912244180d646a836e05882f2442813a11998ba62998a262a88fe0f28d0e63052b30a291b107ecda626fa40a07e85ca4ac41fb01180368128eb21a181f94accda626fa40a4ad8aa62a68c864abc6821bd51b3369905a48985d20098aa62ab80462ad870a2a68a8a00d925a44d958e1a1a27293c89fa4ab84e24ac89be70e92b64b2812e038920a2a6803646c82f6033993a67a853a66452b726f8706009870a2e3a57e1f152b34168da6489925a03b958e1a1a4f289c89fa4ab920a44d80260108036039928222380d246a8162479813a19398b546ae22a46a52af010803617181f215e826e10c81614aac28a0a090fd4a9c28a446527b0a29149494c282496520709f9205489c2920a1905a44d52070a190fd476c1627cf51c303399d146ac8fe001516f1c1870e28d883144acda668340ef47680ee41692b103bd1da470912a03b92521c185a649e916e4a992263e692b680392063679b3a46a52a747692933908a26089a14549ed12a03b827649451db44a80ee4769251470d12a03b925247091db0a392a9470d12a03b925241692b23b092b63e6827645b51ab4a997ba35290c24058f11366c23285140ef03b91c24ad40ef98292b203b92aa3af91da49e858264d92a646a81b28778d9a64951ab64d91aa98292b24a98d4a3938aae2a28d9647682262a98a9a0918a364a4a45a4ab8c1a2e58bea7a4593703b92aa476a05e44a896209e9fca45b527b91491db49e916e90b91d949ed12a03b827a4aa51db47092b698292b24a98d4a2ab8a8a365a44e4818046138912a0098a9a00d91aa0bd80e2033998e64d853a0b3827267991da19f916d03bd1c24ada60a4ac87066ce92a63528aae2a28d9628980262a6803644aa0ce49e91aa2e780ee2d680da687660f7b19f3e19fa2ad470d1c292f916d982c5ca9828f3245b660b41682824aa5c3b27a897d311cbc67f94c432789c3929bcc4229b8c452b1c3fe35447472b1877a1d16607020853556cceba56c6603258901197fc5023814fdf6598cdf05e98b120fc102337a2ad1e1c74e1c587d61e18fde20f532397f9322034950997fc0ce035935112dc50212d85350b1e0460b165fb75b831271e65f763b830e6c965f317286fd6c0e5f26c0820a63465f30818202665464b38a864997bc15681d65bf283a5bd82dc9fe203a0f97d7ca2643949b326c9f5d263c15682d41972638d4a06565eb103840a8ef562b404895658a65e70fca481978c7b22406257015a2552f7cc4e2f759ab36989be2e28e1562bd9aa65083d662b65df94a991d3e8cc661ab9a0e3e88ead976dc3269b83c672765d78da953227aa16d974c32a6ca65cf10ba369972ccea852612f155a3693e8c9fa84b4b3f0bba36a2cf8eb13cdcfa23cd8251971c2ee8da8db6435643f086a43e970c07609165bf1c58f8d96eca262089bf996dc71603c99f196cc8767e165af2ba8cea30765ab2b2876e328871e81a8b5d6e4cbba6e4475f1d78165969d5ce57b8eda3b395fa85c95fd968d51e5418ece5444fef2068fed967caf284d659b2c7831a02683c66ac6597100a345964c97e1588a7588bcb1e88b658f2c68b664188c4a0f28ef1962cb1e0c7a22f2d9a22e05a57a301f97a283e658740c8c3d8b1c31e8b1658381481298b1cb1e1de80562b5a46e3bc8bf28b147470178745156ccfa156657f02980e1156c55a11262f30c28b1e026a2f195ec7a603c65771e880e5132c19e132400f341800d911e4464196573372a56f2c79ab195acaa230a65671d880e57afcc263088a3a38c9ebd06fc922017819e34b81bd1b9cbee1b9612380289fa84846f31a086f1593c7d65936563369a512381655f028a0b18a0cda68444fa71808fa5886cda6845611f8a0a11d267c99e352a219943c9d625f56433208ead58aca3a38a81169438e8d520c1d67d753834e094820a19629520d64252082724e0655b26f8e15590d38289f828a590651b086866a94647cb26f87c9955d5120a29321895caca895655308c8e421a7861529cca720b75acb25689762598b2e1e68b996afdcee71a83c66a55abb6ae9b2e0c79a016aec2b60cd9a016acc2da88b8b61630c88e6308cfe6ac9abd630daca6ae877a6305ab362e877a6ac654f2ba8c19952de5e73f83ca71e4eb71ab81563ad89f227e887225d826d875e1d63af8ed25c06547) (ReplayFast.packedGroup 6 0x148891a138820e05e9801083c9ee25b825e27589561028a5e0838cfa19b84ad083d82e160896a255981e38581ff376a221023d80e0b2852e60580623d18faa0c086ce29985b216b97be082820e07f80765e489ee25b89d6255808e6079d7e03c825e1ec8a5a866408f3d28fd63ce8c4a160978a241a0da371808e027809a0398efa5eb87622dc924a1c7850e1c84a671b38d9914bcf4e40d8f4a3c38302243807e299981a14b981e7088ee25e48762014809608280dd299c07e2438fee206981e6a2873a2c7982a1d88dd22da452f2438f16608807e2c78cba2d98b621d88dd285d98290b2c90e0b2890e12f400b243800a12fcae62b698163c59821002c00a3d58f3e24382cb93280626058f160a8d22a603400b604852e0c0890e0028d563ce82a283682de6078a669328062014981670897910a8c3022438002025a4ca93397922b9981e7089815002d80e604852e25a858225b82ca15e830227b89ea245891a18584e260185d612f82a20028a71492c066244891a04099ed48cd22a5fc83865f3522b0e5837e608521725589fd483c306482cb228cb9fb630f520722e88c25c451f7243a41147bc036010815947ac98a80151e722c88c25c351df1c597751accdba1ac45ff17f9a55475d1d67698cb676b51d73248c9e768509304c9091474e1a285c470747980461d28046479870647588ca442ca1e298470747991ea0118706009803647d8f722888f5247ba3ea26a864a44291d24778b4e1c580e603499f147dd1e647a804647d920647b8a267a3a3ea47795b2474520741691e7479828a44251ff3418c25476ccfe8a24d5b0178d59157c97a157485318f885146cc05691b4eb72b9a4a12b7ca163ad41bf2b781bd2f7ce3e2f751a73349eb51c9cae61c9519f10ba12d456cbba96b47eb1c39159047c11e1fa5187047a2513dfcf7e011517381c8045436c4163548a927f942e756d82e522dc8b64364c7731da049151c8b2151516b3b4a02930dc13a30d515b86580451c9c0621c94eef28d8a2e3bb515302aa5951cfc07e3c5882a8af873d10cc43281351276ed9ba63729bb1444dba60c79b21430d0c24449b760c49be9444c30a0bf9d91430dc8670d832a6cb426327f896e0984f6f8ba941a22c93e53adc8825934de7109a305366c20616b4a1b52c94a235294ad271ca863db468f3208eb519ac6ae89940ef28692d5011c04603b9c8d0dbc13e4a540ef4a480ed07ec95e43540ef01181fa09c9111011c36e07e866a44489a603b9232011821a289a41e1a392161698e2a802924a7a391fe3b0922a367a1ba06c82451a3c04607e80ee19aa27e48c466b0119fce4a480ee011920e4b5836e44d8dbe496a4ea169866a4828d9e1a392ba35297ba430901645089c64a5468f28b8e42366466b1a3804503bc04645481fa45a866a8a7868e449804200d816200980e6292836e36f80ee2a68a8a456849a0ff8b9e6d18de623f889614d9a01456c02600d80e636f8a9a2a282f62e79b4614d83e5449d1b2467866a0db80ee009920e0a2914a44b915a449887e7b781b2898884a8b0515b483914a85781b22259edd454c04607e90fe469494b2529f7143fe116252c97a7f740470db91da07e915a03b80460098036010917a43f920e461894a1a49151252ca0a3af89962258a3e41090521c1894a7b2917234f9225476c1fa4a491590dbd1da0db91360a192050dbd05a0db52070db905a476925a47681fa48c8f860db5203369a285476c36e467828a0a48f8644651bb26f87c5469c292485519f07e916b0a29111453cda68f85143390870e244822686b436f07e92424a4914107ec36e07e914e450d2ce0a29141453c36e07e91420db81fa45392b1286cd4a4ae436f0db8a1a3c4ce1a92b436f0db8a1b7238f110dbcf12286836d379cde62d391b9379cde64a151674af8d4a4b8513f28e802624491653c4d19e44f81fa00989123c4918628e91677ec8e2a83e4f1343f828a45e8e1a45a8e4e43f87060098aae2a280363c49e8e45980e645c8d961c580d235299f9467d13e0db804200da1921268162460c6868ef517f73a9ca60e29b55453c36e00d917e404513f0db913e89f914d45fc962983514f07e913e7a38aae2a2917e45c914e4618d963ae8d4a83491665c9a335453d17e07e913e289a0ce5c98a2683391662d38a6243f9e8e45c870645380da96da5ba45a513f44f916345e828a43f513f0db9fba25e86863aca2d697a86f9221ca3a849436f0db92a60a19136834888515cc5724004f131c180261c2803626d88ea458457315c97b9379cb5246948870db919e37988864b2828e44f48873c48aae2ad8a8a2a98a9a04b81fa5c980ee44d9122686888623f9e953c4caae2ad8a8a2a98a9a04b81fa5c98f120a3904d3c4c6227934de7467836e07e91824a292864488ed63798f9a09d9165379d1224a289a67a3928e49f82763528f1245990ea80390523799201460d19e0db804200d918247681621aba6027b151db9809f3d)) (q (ReplayFast.packedGroup 6 0x1ab868e055897a09a5c5738fa48d6fadbea7dc5c3b69b9f767275c233ac8eae25ea4c16fac69e25ea0256ecc80e20789fd6dfcb1a96a527f1c3927d682cc820119a096d7df7e85b5b478688165224c0d64f6484304e8841222c8925a5889259d889222296856d0c9be3815b3327ca16d6cbc9de9485b0b8f8895e7bb5af30bf9bc1590c68259057732fd8bf25dc5aef369a1c96b3dbe27135ab390d88f9695c9f227d8611687dd720da52a73289d5d408d2a6408465f1aa92a619759fb300a4fd5d1caf62c28e115b1e3c262954cf21c8045427d09e38253e353397460a293e1533d4ce68796c5533d9fa89f94cd687c2864f85a1b31986ae3ab59fb09c93e15efd7be4cb59f310a8d5167bc30a646411f04785fd67ac2ae0ac866618259e746888ba46b59af82498ed668c30a71259936749bd20cd9e4d62edcca0f19a8162dd9ae0c79c5545fd17e62e837e62d58bb62e9bc1663d9660df993d488d22e486889e48859376bd83726bc58cf256895e2d143bf73d83be69858c338b84e1356cdca35658bb45f83766dd58b773a837275658a792298a66c29d6d629e23a0dd9b81628c70a1c38862011488731088863a14f838898f8262883760e49b5d628db7e0e19b413e0e226893839672b44d71358f81623c10a61fd0b645d8e8d615c5ca880582f042a4f547aca0e47a508f423938d60acf2a2f58e8d609cc6a011a3cd608c3b6707581f0509f1d200c8a2200581b28892163d4420760682020819941606d8ce0829aed36bc99628f457b36ba03615e478f29f878d605cda695641fb07e8f51604c0d250f580f83488f5602c13e51454470a0951140ed03a5115343566828a4d0558323088ae56058072309b31600c28251557fb90a93415f3d7ce567823a92557cf08ea4965688eba56654374c9827250d57c729f8a928ad57bf4cc87164ce57bb27c8e9e21c4d3b1368d395ebe26a5eb828a09c94a55ebc28689a4853905a1da0d8463f18f88525eb864e19694855ebe17e51e45875499f4e161579f7369cde3729cd1161c59e16193855e4c9be369a0b91a8c1f21a8814d5e2e0667e0553f10980a221581630448161549d5264ca9f4e4d1552754f9526166955954fc58a7d3953d5c9ca7e8e34d5f3578d39574d5d257295ee3b595f13c8ceca57d40b302c8f215c4cd727e055d357495ce3b695f9574ced23b795d1593d64e3b58eba575564f5748eca58055b726f87bd565e2463b38ede57f558f011a2aa32152933b1929155dce3a38f9a0a8ad53cb8d99aa54adc64e51a52b367399d239599c514bc52e2e845e778585e677252a738e8e3e5e7a2b5179c5e673f529322aa2e2892528b2c78ace6ac4fab3ea991d4a1cbea5bc527f1c2804647b8c6221c4f5f3d78e6548acac22eb8b628e48c3946cc09a2c783b66ac4fab3ea9c69130c4c271e4fef0f183d671c4fab0cd9b253bec6960534e83107a481371c41692042d70ee82d5366c7a283b4b732dc988d2e6d7c6624892261f4b736248dd26154b6b5f7832a6184a730c48a71155c5562d2c42a8d942d72c882d5023e06a2d9400b00297ce14c8b6a60a8b4a00297ce020982a5e4896625a89567d684fe14d98166028af66078e121f18dd20d1808d2d2c00a5f38b4a7de981d2d2d7be00297ce7d6981624889662558b6a2d287c65e498161de890e08093c92dacb6a602800a5f389ee27a896a27589562dc850a60aa3968e68a7e2c084f26078e126038e9260898061868dd239895ae5aa831a18885d65fe970660480aa8d786720bd4b735ef8b6a602800a5f3890e25a89568e5a39a7d68b0a607981660a8e122488dd2565831a87997f92dac00a5f3850260a84fe5efa3967d68b021399816608980e6018e6206f4a732c7a3f1299cace0c28b1e2d9490727ba1651c8caea3408b9916ec3ba7d944bf2ca84bd16bcf3e933452f2bc87bd0a8c76203c400b16b852e34f82a227a896a2758ea63aa840a0028e8233c84a1002c9ea25a8eaa3a982a210285ae128800a60282a214b89ea25a8eaa3a9982e34f895633c8cfa608981e381919e3958dca56b830a5fe45b31de91b116bc2a2002980a27a896a7b9452f60a800a60289ee275a12514ac9d6255a10d12fc9162448aea870400b00282a3600838a603400b00297fa0aa891624484be6098b3a4549792014832e14a86b60a88bba2ae8abe2ba8afa0af981e60a8f463748faa08285b914ad80e1b3800a5fe84be60991525e48b3a0aa85822458912259896a255852a2ee8aba2ba8afa2bf981e60a8e1260587c6374877a5af452b00297fa12f982645497920cb982260389ea275982e3a38e5e557450f33c8bba32144bf30c82cb27a9e9d083cdd2514408f1de9575002c90e12f82ca3d28f0e0c0895614b9816018808e14a98060ac980e002924a5e48096083820a06280de60687621de981e343922a2088c263d48901083c08e14a98060ac800a49297920619801002c3020b2852e60580625eba352609800a023852a6018916) (ReplayFast.packedGroup 6 0x1da11a674a2ae02d9c7a09599d278a8c8a3438cfe7d89e4e7979cfe92c8aca7dd42570619d6d072c14632281de07290aa79c86aa84aa1227858c623799cfe0e9847278f91da095447311c863a5a088825a14473576888233943a757296ca5b683a62209f4e75b41cb07781460729a0e44a897a7ee91c244a93ba58996f616690bd072c1de0728145095dede75b41cb05481ca095982a0a182fb4dfa366820933d095c1526a99f3e8ef982a25d897a095825b31897ba3a942570a1813a4fe41cb57281ca75b84c2061817a73f99d26a9a48e37980a22a49e5e0be83ba71e41cb5729662589864e78581ca58995ca8d9a08255441cb6a9813a05b96da6748c627d8a1e69524153086918289d824601da131051c1de051821a289824601d9012258825e26da12e055a11a674a27a0619771051d74e0778646086866a05181ca5bc4147191814605441cb11c9771051c146369890261ca4a6825821a19a864660a81ca8efa28a93c41cb0969c4d051c646051815378f8f6e60482865b24147191a00e054814647096c9054e3be7b1a28a7364147191821a19a982a803890221d98727138146470825605481c9095ce2a28e8255272c28650741cb495925a58996f65be93ba367859a2699286285a2962728d3e07296e5713c9021d4821a6a9825e5ee856a71e83b60f19d6e7d89cfd60ad5ca0a1935d604c8b278f577312b9d6d5d3c8fa78f974e5d288825d7574f23e9e3e22ca175191e4be602434b0c19c79077c1de191834958dd3aa03593294d9d3664c080d64bb55c704c93214d9c0ce60453574d581325715357527813a51851c316190bf1739de90d2d7ae289a0ca8bb9f4685e9e2a42f834a83b50bf8bba17a78a827e0a1a145251ca3a37b464b064817a0619e3e6a999d202881022514647191905a0778646192a22a369822a861935688c865278590be42e8b8e26f86ea793a5d697e50bf86180f2674827203593cd192c1de191864a4c4a22a5128f9e470464707790be4d9874a404895e07481666a982727c48645537c6821be53671d28a2683490128bba17a2578a6278a81d285181666a9817a75b8cfe3ac86ea03c9dea08299d142fc1de3e490bd4d5cc8a8129e72318816604d9aa542fd31242f864b8129e72318946a537816619250bf51280ce6748f9e126847a75b4f9f512947e51aa35a820478b0939e1604ca525192c13a6a9434b09c8f09077c78a07797ae0d2864a09d81de845464b5eb864a0d24f0b4eb813e4f0464b09f8f0a4eb434b1928a228bba0ce0d29e2a0a1a0ed192ca228bba0ce0d2a165191d35604f9365152c5c61bd41df1e2854a07744c30e883aa0eb84c1152ca22808a41608ea0d2416864a7939e921918ba604f94520c4831a3e79d6d077c78a1529f928718d3e28e9bfa08ea02290590be4f9974e57696360778f2a73f50bf28e813e60a4f935dc813e888454b28e9bfa9059c4d077c1de18c859a7b28d9e77a90be1ba8f921529d6d60ad82a73fa17f5a6834e57c5c4f51a948e3caa4691e2c78a602cc265d49e595dcc2724f9478b8349012416895e4fa9e5a1e29c4e5dc8b0260257731e297716b3cda69299acd85dc8fa5cf889a78f616778aa1474c1930e1c593013f0cd4a3f061175eba2ee851a0d285ea115851e13a3c2e2ee289a0d285e9f4678a813e3c2613b09c93ad84bd4be23d9e3d845e0ee78a610f5268bea52c580b79380f22e9999260257731919e4d4fae2ee834a17a4fa9e29535dd6e534c18667453eb53593ea5dc87162fd97354fad3ea09c94d1535cbee8248bf209c94d5836ddea6f4a53e0cb91526745753836977e2fc97514a1d2865b260f32a18aa230760ef8dc9499830c3f283060db2fb8bf65d260bb2a1a569824e09250a8bf64fa60932fb8bf24fc607381c8bee2fc96d581cd7022fd96cd813cbf6705554703480ce5514efb04e8ef9130de5e1309aa504dc13204d8ce580dcbb60258b220f2a02b3ee82d9809c9fa3a9600b3749d5d801ced63b0977d800d3721c5937567ecba2757446f11b95154dac58e4da575734fa47d51dd9fa20c457328485711f9d4765d546b762887e5161c6b6161500328490017b8cca27b8455f25b855d7f7c31e91e5fb73a0a1b134ece4634e4d5f3688d5d7e0c40e80549cb3ae89c9156e4da15645733b08571065ca12065405b016a4457ddc31e9634f2f38d8f2d400cec24005f732b3a2f17b8c3d67b85abb0329ab9267c87a26755e320e83de48254e31ab957551bd5e251b813a538461f7f4861d3bec7d63be5f679458d0a3df5de31c2870e533557755da0016a0dde273283d66a04efb21ea0f1254c496254461f08c86961878ef97d3ccfe78f50a77c890a57bbc362889443b0aa82ae10e4a431ae8c1d1e1c98a21e8785274ca422744e0f36a8e0d7b7c48a11b95117adde2e6f0830a7195e9f1f888f57a5c8ca7d254f353c8ece5405e939719c7951dc49651d46c778586c677a5cdb25e8eb172bc6ae721c68e0798046607468f))) (q (q (ReplayFast.packedGroup 6 0x28a2ae814a4050b6ddca3bd8d2e29e42371ec80f1067c2368eb819d000d0624198c4a3f282da000871d08dc2361579e3e0679d6e0049bd20b99e4e33598a62d09cba20aa3c271e9aa678a839e1db9f710b9c19e08d8bba157801261c8aea2ca8cea629915a72e881620b90b60ab85fe38d958e3a29efe2199eda1c28d7108dc55e78f819e5358012628823601ba31908dde5e75b87ee61c9bd2629882a78a80622b98236793832a1db871e81aa33908dc82e20590b617fa3c2019823675f844508dcaea0aba3c202aa36e61e806642d82360b9455f051819d0eedf5a78a419f0ee9d6e535819e157854b01b9d7d0eec73e06794d60049e5a7938ac275b8cbe01b87ee61c881e206880e78a83ba49a810a2d09cba5848bd271e9aa6108836a0c48a7246c82263d5a0b63f28e46181854a14084fe7988ef66c5454b7859c7a772853a0a99dea15ba52e4e08b0a60943bb7969e4e2b09d6e32f9e5e3458bae1d59c7a0c4926a1528eb60ee850213f9e6251689421728fe90eec10a7979d6e71e83ba793831261c9dea1b19aa611191b248285fe36fa52e20d836a1429f6e24d8a291b1dd6e10786fe1b195551d5c06e8ee473f535a39a067455f1579e3d19ac42e56341472088011037e4b2895a06a339401305180122c980dd158df7271e455f0609aa50e9cd0297840df8eb9bd21579e4e2b399920379e3e67483a661ca4ae92a85621f0807e2bf873e3bba0fa1d58bbe8198c29158c77e292809212491e633c9e2a7978b1a2d990663f288ae895455f0379e3e67483a661c8d0647f800e28e86ba08f9b16080a2e9037dbd20e98a4a342855e24088fa3098a3a0379b922be9f8d037d9d201487621d4987219a8c2628e80de79385622be998a7988e8a78a89f290d810204a80766c587472b8a1a61d145633098a3a61c8c221ae821a86640df61c8aea972800e79786ba1f8823e7e59b1671ea54a08080968d28b1603743a78eb99d275b85626749d6e6f483260148a4a0e99e4e2b38c461d882be2b383263d3903605ca33a6a989527974c476f48ace6749d6e0c9890233b9e5e124a4b28ce906231281726299aa631185ba71e43a72ba8d020e940130048b2701987af93781291e5e57e03a87961eba59111cc0668e0419f7968de66f4409322b9205004c146674847201e8f2a7de9e4e2c9831e0d185327d6853671e9dea7989e2a29f8efe13984fe1c080562b19cfe7729b166a9829e03f819e1d180920044b276748a4a7968b261d89f7a7938ac201e884a04a9cfe0409aa63db9c7a96283c68b19e2a3e48cba78f4f932c3807a3bb812a088907e0914f6f01e812a00a853629f82f60bc83fa100976d2c9c77678a9f7a7938ac201e884a04a9cfe0408bb26a98b263cfc17678f4b2724088f23228cfe2c9883679790622c683d69614f2b11c807a21292693adca3a49c988d11cde5a0519bd211c8de70e39d6d158c18e78f44736f499d279698720e09cfe042847266483060cb9c7a77a8b360faa3a28e9860e0bb855280744737969bd20e09cfe0429bd67978ada6748a4a11c87621589e3e212807601f9b1678a8de6793805a3394de7212807e78a87620429bd67978d0e23e88361298bae0e783f20fa9aa671e920e8cb8eb63d545630e09cfe21d856205d9aa5158c10a6f5979a0fc8bda862883d11cde5a2b68a4a11c9e3e212890201d807e6c59e2a0168b2511cc10a6f59e5e796887632584721589e2a9678d1255c456311c9e5a1fd9561157dbd2674987266483060cb8d0e71e9dea23e89027e58b36934855e1d4897e158953210083fa8474ce7323a3312c9cc8a3438cfe7939e5e1dea331254ccee8a2466b309a10a8bf8f2a05289c1192c76e1c744f72caa085124cafe84d44731df8772793a59e78a43a73088bc662941df6749bd266483062ba9fda71e40bf37c80bd051c1de051847212484f60e9a3ae6298226289a5c290043a77969d6e0e9926913dc4f618ecd0a7e144f72899ff203c99d2796927218e864a71e83fa0fa860a73f866a7d684f678a8936798956a248878b13c9b1519ac3826f4464b0c1831e6f49f7a793463b674863a73f83826f49f7a7d69e4e92c864755e8bf6558463b0e78c8a0fa83f20fd9c7a6a99e5e2eba32e4828f5620e8f3e78f8d0e793a2c678a9f5a3619bd1124c1de051849211c454b61c926a130c10a18344932899ff203c99d2885883e05b9aa511cd87211ca10a3099e5a4a6849212c945a75b449367aa51a4fa447361c84a68429d6e309945a796a2a64fa43a70e39bd201ea4010bece423aba112213895e29541df05190fe077409f2c9809e0b641df05181de0be864a75b42fb6ba849e94d83a60be86621528f910bee5360e9878a6a982720be43a70e9866290643a7512947e3e782ce6749c7a05b93c9077c1de051425725496f21249551077d8728429809072c6ae3199c21051c146077821a07290127e18a26832896226a88da0919ec67cfa17a01da11a67483a610182550e9c246) (ReplayFast.packedGroup 6 0x6c9818e0a68b2230e9bc6421908248a8ad27d490563758dc237282d60278bfa14e853e3948d311c9c81e203881a0a5a22604282ae0e398666719e2201980622b9872616e814602a9f0e1cfe0b6067ce4245d4147067a3520514727889810a0e398662069e22207880e1fb80ca051818e790871e1d8a4051c7cae6018871e81a8a651b1c05a889884a019864b63b838e67143bb05e9a45077c17a6a6418f1eca405016c05a077818e7589d667568c9660ca226042844a0ee852728d860d0eedd622eba22610583ba70c444b1129d59063c1de149818e6f04527077838e15741df0618012016880e2079d666db9d621499a6e2b68052077a35270c41df004805a203881e0619d6614985ba07745af10485fe8e941df60ca226042860e10481de16b45bb1c294cd16bc60e10482ae55d45277588c922eb9832889810a032852670c42bf3d082bd149c3ba18340cb3719fe61b182323c6405b00480ca0169b6e7589d6675780522b685ae2c68ce614987621de864a75a45af16b9065016e226132805a0159bca6f18ac2212807e6ef877a8ce906231285ba4368145016e2260e39e422b3838e212807601f9b12788877a016a3391b1c4163d9464b2c19d5515bca4e5d4455f0639e31112c17669b42e706381726a440cb00480ca0619b6e7589d660148ada0b98449132de520e39bcd112e35269b42e77589d662eb8c92889884a0b983bb2c8839e3eea3490b9e3a62529dcd0b6c2ae7c89175051c1466c940cb03281860aec16e69b42973318cae79441df2a09ef60da419f69b838e6a6414770c838e71b40cb889987a0619c31015c17269140130a5a3ae015819e0a58cf200498726f4814683680ca674915271e830a7938aea6b2906a88287b637c897e05ac06695f40cb6f48bba33c80ca0c199920779c7a2ca9f967bfa1b5051c296015819e004814667482ba73f915271e9bd20b99aa60ee9e4e2c782da91281690eeccf28e2915a90584a50b9ccf210384a5051c1460629e3d0aec296015819e0fda3c1051c1460a5c056067801279682e67938ac21fb80c273f829e2ec82ba6f483ba14c9f5a7989e2a1c0844a674915271e8b1e0a5444b7d69e2a0c783468959c7a77a8fc646784fe1398d566c59dca17984c90eec2ba6f4807a0309cfe2ec8ac21fb83ba674915271e9f5a2c79e2a11284a63228cfe78f876e88b855d112df5a78a8532798915271e80c273f839e957840a6a980fe05a8f5616d8fca0d48ef61e285e50eec2ba6f487ee1129c7a15b9e3e7f790663f2a2560ee456f0309cfe1fb881a78a85b20f19aa607bc40e33f88567e084aa8ab81ee7ee444b10084326a981767d384a50b9c0560679e5a7de9bd20aee502030c3f6584408f023a255015c0568eb805679780126f480c279382ba71e882220a82da78f9e2a3f58ca21db906e29942db2b387ee208882a78f9e2a01886490aede5e0309e4e2c69bd22b3805606780121fb82ba73f882220a9e3e78a8ca2018876e1c78fc63f5903241b9ee22d99aa60b999910aec2ba01540c36f48056797819e00487ee3418aea1129c7a030a54a208882a20b9e3e78a856e6749aca7d280de94fa55e6a9883a29882d915bcae601883060258772917a321150ce36089994d112df966a9882278f817687999d10b6d58a23095850aec19e0faa3c1037c4a612ca55e1ba8449030c19e0158d0600498722f19f1a94290b5015de5e06780121fb9e5a2eb80560309cfe0a783826f49f7a14ca3967939e627d68abe2c69e2a1c080de879829671e40df78a87027969e5e7939e621fba1e671ea54a037809a9579aa5030de5a2eb87ee030a39a8e58efe7d69e4e2a08abe2c29c7a78a8b1a5e69e620a687026a9809a0f780de0a5c31a77a84fe13982da6c540df0a68c8e2c68bae8c8a56e3d5905640a8d422fe40c37968bae61c9bd22b6810a28d860e0fc83ea6a99c7a0379e4e323830a15b80c278a40df6f48a36042987218383ea71e8b220fc9aa602683ee785839e2b68bae1fb986e61d80de0ae823678f8c9620e8c3e42190822b48fce41582e22fe853e150853a0a5a57a78a42970a587021c9871e40a898a35187663888d31037cada2eb80c278a856e2068c9678f40c3018a351015de5e7968bae00487ee67480c21b19cfe0a79f7a7938ac22c69f5a78aa4b2037805640b834614c9dea79884e634b9dc91b1d9d27968bae06780121fb8efe71e9f7a7938ac2323831e037856f61c856d030d9d27979e5a2eb819e00487ee61c9bd22b6838273f80c271e83061b19e4e32380de15bc81a15b9e3e5789aa51b1de5e0c19e5a0e09cfe0148ada1b1a3526a946c70ab819e00498720fc979a4618a922a88aa615b84a63438a3651d456f0fc810a15b40c37969bd20e09cfe0428ada6749e5e06780121fb98720fa80c2793999215b80df67480de78a40c3796838273f810a06783ea0d98aa62a48a820ab98727e5a39e6a98a520bc81f60309f9e3438f3d15bc826183455f75f9aa50b9c3fe)) (q (ReplayFast.packedGroup 6 0x95959611d84662da43bf5cd8ece5ca43a30cea28a0c9dcea0e89c6508dc05a015801208d893620d8326289807a0a9a3e6516a0d24048a7a1be9f86255895a2588e9e19e868297388f6215884e27f833a03187067c343271d08ada24d84660ef8a7108de2262f482365168a261be90e61a09eed08de2262f48d2e3508cc633688366f29e3208d88fa6718c820c99eee19b97cd350cd2e2b684665378a7134cc18269682fe6914d2f0958742339cede8754cdf320980e7e14b8b5738ec257f4b333ae96f90beca268898bd22ca9f327bb82260be8ea27e18a5e255a0dd0bece420bea1528444b0f8898bd27f89eed0efc6fa10d842e0ef4a673318cda78c499b97f8e1524dcaf63b948ef8348b91117c45e59348373318cd2790405b015805a31880463168c4e31996123e09f7a1928e0a172879711f845a11e9505022cb0e0224767369979214090b91b7df3e5eb46c788697ad192c2a668142977f49f3d09bdfd209b405b01580120168c665848f820a59f7a3494297319829631988e231886fa1a1816619242973868295192c0f215b405b00480561b1805a3188c6601e85fe2c38b0a20f812a1bf84e613fa4de19245ff31880460a986de1bf405b00480561b18c660a58a267fc80f21d987763188c660048796016850213f84e617385fe84a847e4d547973188c6620f46df13985023ba43bf05e9a960c49a590eacb3a8d7433b0ce9a620e89a590cec3aa608405b0ce83be01686de37695591d9cb2a2bd8b9d1b1c6c601542e710886f9051c2e605146c7915a225118ccf67e14297939829611887650a5c4661b140571e588ee2878012015829620d9f462549ef27589d663248a2a67e48ef20d8296004805623ba5f27c59d627598c922da9f7a24d850275a8e56266977d24ddd5e24d9d4923bc8360a5801201589527589d6632489421bf9f7a7578f262c1479700480560a588361e5905a7589f1623b49370d1831a659875670c48ef23b85ca1bf88ef7598c9285b893623b8a661409d6a395977e50a828e5c04a6785b89f23699d660a999aa3858a662569c4523bc9f20a98af62e29f7e1dd8b327559c4623b9d5a5c287f65d24b6b555959a3b395a9299dd5e36f82a666a8a661dd88ee6bd9d56756805e1fd9b7d24dd2624b88ece4b2479720d829675880127598c9201589367578a2a1e59d4a1bf8dda33795a528acf2675aa36228a8b6a337cdda5bf859e5094c471e586fd30fcf268d89d692dac5027524943740874325087425de8ece5e14b1707d85752c1c50275a478b1d986c755487665578ebe55644b72c8a0290a5c8362c1945a172801201586c620d8b0628d8296404895e13f87890a5c29601e84b611e8ad92c1c6fe20d94591d0ceda801408b022893e1d0483720d80552b8c68293c4adb9259599299c50a38246a71a9976d1b1ca661b180560048d160a5807a2128a7a0389d7e8dd83224d8828a57b4a7b83480f129cd5fa57b8ebe57f4a671b1a39a01545af55597024ef96ba03685ad28ad5aa5558ec256949533108e861429fe9250e1d65bc49377de805506fc5ae67398d206f998120ddf7a34547971408e851e2e0260914767132959e3b395ad1c9d86a61689225f046c7015833e15b464b17f817233745ff6a69a8e68c9aa269f85bb39581bd16bd9c639599cd0cfc07a84c433b0cf99c20ce9dd90cfc3420cf999515bc18633740bf2cd8e0202f44cb3b08eda56844475119431104d6ce5bf88ae7cb96f10efe05666543230ef83ae0ea9a9d016d9c205c9a95015e22601680566db8412132844670c9d760c09d5e7528322756a55e14fc17e69b432360c8321132c53e104444787984130159966015a2266db805a0c19c320cd9d5e61e82b90c8c10a019852628da57e935880e11c87b202b80a225f844637c85fe68742bf6f2856e6f0405701680560af83226c99d766f1841269182360609bc1104c0a211c81926f0432387980550afc05a0ca82fe95782be6969c6a08d818271942bf016a55e0c8832a0af9a962da9dda0ee818278b43bb02a80661e542bf889a36e2cda35e104976d051d8b206099bd032c0ca63b83426f140cb0ca83266704057032814601598ed051c0ca016832633740cb016809e436a225027e5f60c982fe647405b004805a0279d627599966324853e0328d1e756814669ba0a220e9589051c0ca628853e0199832132a225032c53e0199d627599b6e2b69832889810a0ab881a203881e1499d5601880ca16e814602a85ae7c383b9032db6e018839e7588c922b68bae60ca22604280ca70c8b2230e82be421453f019884a88942d71d888f5027c05a889809e62886c619287265f79bc214f82d51c9e226016809e1b1864a628838e619829a14fc066132c10a0ab80a228d85267c3841e0eedef656442d70609a450a6de320609a99027c4ca00486c60a5805a1c998ee02783b9063cb223eea32d027e22604297de149839e6f2881a6ef8ad61c08bae5f897da207880e1fb841e032a31e) (ReplayFast.packedGroup 5 0x29589b652f42e72bd88ed0a6c08a416805602283aa34988da23988ea0169d5e0048c6660c9d62289811e1dda2ee755846275a85027528dda0b99451047e2260a682260478805118cdca39584624779759106c39e8899b6e10684268bba17a70c9a6e7559f721de8bce65944633728e565ce43bf5d6973a5dd87865da43ab015846202242e70c6834670c83aa659408b0b9a5f20228012015805a0b9848a7408da617f9d627578cb62da807a26689be03c853635f996616b80d60ef408b004805601682e617f8c620118c5a3139d5e1229d621d9864a0229d6a3829d5639580f265984fe1de8d5a6bd46c7026a56d17fc0560b99f7a122e22612284220428bd28a08369122c29a3e186c60a643cf04c93650b9c05a00480560f382e61228c460b9848a758893630f9d5d0b9c48a88982e617f47070c1996517fcb0e122dd622508cb67578936758894232d9d5e7408cc2756a2266db848a320841a70c88fe1ec99660c18789122d61288943cf0158c66004805601683ce2c39d621229d5e7408c621c19a6e17f87e675a45ff2c285fd1f9cdca395960204e97691c1dd5e8b687e61bf94521408dca75a448b01583ce7de8b0d11bc18a65943cf0158c660168056004848a1c19d5e3499d02318a4e61e2883672787e669ba5da0f3813a754846e4678dda75247e710ca4ba1f948371e2a4e620d9a6e04e846e3768dca2c19d4920dc43254f87e770c831e659470733d9d5a318818a659817e92e9a6d122c29a6db92721e28c621a4a36a43f9c32059830a69b9d5e05f8cf6756446f5da96e23b397610cad70e5c58ebe5c6429b8898bd27bb405b740805908dc2360bf83126f142376c9832a71a405b015801201682360a68a367d1829a049812211b945a4538c720da845e889446f049829a584a2261c1845f7de85361728d7e382429b0a694de049848611f925e4ef827272b94a90a6c29a45c8126584a2260a9845e89f901229e9f861be86fe256896213fa01646780c6858445f11787e61168b890a6c29a5378d2d0a6d612889829a24d88350a6c45a29c423708d905a0a644131048466927441311b95550a6c012015805a08d8da636f829a88982a62138c8231e8c7201188fa1928a6610486825638af638189be03c94be46a9e2e0d097f9104ca662da848a5c0841278c8e5678e429b0048056016823636f82ae2f4884e10684221098c8231e958e23e8a661378b6a122829a5c084123959c6678e82fe82b484f97c8707))))) (q (ReplayFast.packedGroup 2 0x4742e71089575047dd620b99d5e32d8a2a28998328898bd2042811e049848a584411f8899b6e75882e67578cb628998320be9f360479c320e7841a10987627dc9a6d0bee22632096110b9cb2a0b98a2660ca2262f4810a0be8c820ea8126122c36a0899b0a390a0b50eaca266039d5a) (ReplayFast.packedGroup 1 0x29b6c983827074057022805a015411f38ba1fe39d405b2889bf9015c29a022805a00480562899f46)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1705716888382521411653671),(1,14317174956040),(2,55399466),(3,16317984118961),(4,65596),(17,105667),(19,17074704732902),(21,61956156),(22,66443489),(26,39132809),(33,32936921749),(34,31734194236),(35,529875341137587553456137),(36,16520107311697),(39,5851894030295593),(44,13148813598346),(47,8776948522511527),(48,62743211),(50,8174062588158505),(55,4331842259737201801),(59,4547524318470662752),(60,102537),(61,33080835247),(69,34016172191),(71,8918926866351266),(75,2236279510273802961521),(77,8424473149586959),(79,8812358572575),(80,3500961729889246852),(81,14312745760817),(82,16383070527115),(83,917894696594268122326148),(84,53576351),(88,14179610992262),(89,27694546063),(90,77449),(99,2021525388812897807),(101,1182847685273247051831),(103,65885834),(104,13357122403989),(107,12252775786643),(110,14315832778760),(111,1154437349400476097214472),(114,32392429198),(116,33080836783),(118,8914999500674182),(119,16236883769393),(121,49888915),(122,93843),(123,32132915855),(125,6838365632402564),(126,66444513),(127,8741138681090617),(129,6485626675287065),(131,17058161259048),(132,3479087575113048270856),(138,30113610810),(139,25543126155),(141,8174203785208361),(142,66421438),(148,19661703626254),(149,16522789568561),(150,8671944762818190),(152,8811238468959898),(155,1792762621682010100868),(165,6836922118378628),(166,5992772728551462),(168,70217),(174,12113702576137),(175,610434161800020172967540772),(177,32808988850),(178,122067),(180,52260007),(181,16520780027977),(182,8847113526531722),(183,10351222039006726),(184,10351222040579590),(185,8424759054128802),(186,24473325190),(187,30917876903),(188,30915776134),(189,30917873286),(200,8385581942858287),(201,3752987651413664303),(202,2328765219462753589320),(206,5992769762910767),(207,53561999),(210,5849409923598857),(212,10492234943714826),(214,8812267649719962),(215,25010198154),(216,31455796395),(217,31452649098),(218,31455794826),(219,4042416295539687455),(232,581415108720694161910555183),(233,8354737942796425),(238,14459190201993),(239,610471719046554054706600968),(243,13765114076681),(249,8174891275718697),(260,16518489890865),(268,62738063),(270,13080368858766),(273,15416558115880),(274,7330463097053193),(276,4185825804378198565),(277,16516045365784),(279,33470892676),(280,610471719010379640174072389),(282,11978432910473),(283,12112902780976),(284,31327588998),(291,66446018),(292,31863181509),(301,2021525388812897798),(303,16455825729186),(304,29583039659),(305,116901),(306,8881872275014184),(308,1071787896534285455880),(309,33604335251),(311,33470905520),(312,16655125669522),(317,16524813635749),(323,8425382369387182),(329,14458650449546),(330,16593262585521),(331,2291727934506762603656),(332,125605),(333,59853444),(335,12113708087344),(336,17417892371131),(337,25305976983629),(338,43327113),(341,25684168335),(342,1168651557805832794610825),(343,8317819975393801),(344,785095449089026515552783),(346,65621655),(347,19094599729),(348,2256065243031828024),(350,8777701752139430),(353,33333740089),(360,13218598908457),(364,3699591022661129),(365,201515),(366,4546838826083861),(377,6697285614336059),(378,11056491107474970),(386,25550480554),(387,15146516305546),(391,1182384329753501452801156),(398,32408715953),(399,6768205737049151),(400,22831664503370),(401,8880507411796008),(407,8495127800399007),(410,1135576565282875677429410),(413,8527906587098770),(418,4349860169929296560),(419,54353567),(420,95927),(424,1792636978496113550468),(425,62484143),(428,8703759729908894),(429,4294759441364491396),(430,16318114931866),(433,1108825958292836601359),(434,4402422453604756033),(437,16929735394966),(439,30115179662),(441,605617924962457683521584),(443,15417622183993),(444,25952346287),(449,3175323341894733349),(454,11406619798704197),(455,2021312224493325861),(456,16317849117384),(457,8599512944781884),(460,49903282),(461,14179574231055),(462,14595962014340),(463,3970570775587001476),(464,4548370671457075824),(465,2111383731701033481),(466,63292111),(469,43862665),(471,4294759099380866698),(474,33604335282),(480,2310108304884669001),(482,8883534311785000),(483,17350658477780),(484,4476242225764065942),(485,50420785),(491,53547652),(496,15970888681608),(498,8776879538801800),(499,8917963847602824),(504,16386830994574),(506,27968494750),(508,59091525),(511,22827235056196),(512,11688991352199753),(514,129749),(527,27702418575),(528,11759358618407983),(529,520199608588817691063318),(530,53565060),(532,34018525867),(534,8316176096614425),(545,66443449),(546,4331351124728128058),(548,8880222315491337),(557,1990149273418728523207224),(577,108180),(578,26887393924),(585,11970670340647492),(586,23376050819604),(587,25953136816),(588,8810551680010906),(590,29046966420),(591,127701),(593,17418425032354),(594,62486175),(595,23395376777),(596,66443429),(611,27832180383),(612,1182631054821037216304),(614,17144228196517),(615,4406372997044809),(620,33484286612),(624,31858448010),(625,33349820649),(626,17072526508097),(628,7444245411029359130),(640,24206461151824),(646,2328764796420014506014),(655,12393708111573072),(656,4548088990866187418),(657,22962928652831),(660,23398796933),(667,25166390008878),(668,2328765783783606902830),(669,7614279932783750),(670,115337),(677,4548371017212733640),(689,30916562575),(692,203559),(694,4548370671440551976),(695,44593094221),(696,33482703535),(709,1163494810061402775557252),(713,104585),(715,16042699105430),(716,2328331742834051039296),(719,25549167783),(720,62740135),(722,25683381903),(730,4548088092657246248),(731,12674635349135400),(732,4403832719413408364),(742,4403831274281687125),(744,33349030600),(745,8742243837465118),(755,53579913),(757,33737497771),(759,16593130984618),(777,33885903564),(779,59091664),(781,4511379444505135),(784,66443419),(786,199463),(788,16592989691590),(797,8036287856864930),(823,16524811540655),(825,4548370667145585249),(844,2996170158649664041),(846,33081648827),(851,12806296000167),(852,30915776143),(855,17419647444658),(857,7894097972984344),(860,4566420599288202402),(865,20080727443977),(868,60141781),(870,14596634151561),(874,8777913827689634),(875,12393711334111312),(887,33349030563),(888,15421658409025),(890,23381431069204),(891,8918237111213730),(898,33484296376),(899,2300969356057775796386),(902,63292109),(903,49903274),(922,2256065247200976952),(923,3507191623460580272700),(924,26130208047675),(927,1755653242558547256356),(928,25684432527),(929,66447596),(933,26130613836347),(941,66443435),(952,16040144767620),(956,20217631100425),(958,22962928652847),(959,23801450149),(960,7755018634353835),(961,17209454057099),(962,2291077966644354498072),(963,207625),(964,63292099),(965,62236869),(967,204565),(968,2328331109514275226158),(971,8917958608647858),(972,50688159),(973,21379690544654),(980,66437848),(982,8777571171140770),(983,6363594879814129756),(986,17349582640293),(988,66450145),(991,63283395),(992,31721608356),(993,65372859),(994,215893),(995,1660426326808758280),(997,14592988457017),(998,66422431),(1000,63266463),(1001,7755020110751403),(1002,4185192348230111782),(1003,53548169),(1004,211771),(1005,161567),(1007,208751),(1008,6867998037942250040),(1011,203589),(1012,17349583166180),(1013,207685),(1014,33484296385),(1015,12113722505224),(1016,2183723905202792456),(1017,215881),(1019,8385296055686671),(1020,59078292),(1021,217933),(1022,219981),(1023,8314799015361073),(1024,13378667591008827),(1026,3176525669672703001),(1027,32271055984),(1028,115416),(1029,213885),(1031,27835063947),(1032,16592046488738),(1033,203625),(1036,199535),(1038,28495620136),(1042,220001),(1043,4476030499710358112),(1044,215929),(1046,127713),(1047,16312200422059),(1050,32140284616),(1052,32400839881),(1053,3447165995216348298),(1058,12886359923020334),(1059,3826243864794264600),(1060,8880641364999695),(1061,8387924877724804),(1062,217969),(1063,1197059743847642410086562),(1064,45700773),(1065,586208347883935445650588826),(1066,50687647),(1067,34022744781),(1068,31855302282),(1069,62223531),(1072,4186670920545378345),(1073,8706511870202564),(1074,17143019446473),(1075,8670227165942407),(1076,34020361378),(1077,66448622),(1078,44912271),(1080,16593392079502),(1081,30256759483),(1083,5372203513187933706),(1085,66444478),(1086,16799417866388),(1087,95903),(1089,15419385610265),(1090,59089101),(1092,2143142813759340562441),(1097,4403688677065388068),(1098,33483480735),(1103,66446019),(1104,53839547),(1108,32124522121),(1109,6556962062936210),(1110,33885641449),(1112,30115970078),(1113,4548087268424084080),(1114,2183725488440119856),(1115,31730014915),(1116,31734471363),(1117,33737496202),(1119,14317318129744),(1120,50675342),(1121,53304491),(1124,4476028844782157327),(1125,4758337232893643780),(1127,32128201383),(1129,16386940523057),(1134,8776878598490248),(1138,16655125669525),(1140,4566420392318436514),(1141,4295746323644473904),(1145,7895344994361928),(1146,23380213668425),(1147,26218151055),(1148,2328657486705893898286),(1149,33610372250),(1150,8601641915870372),(1151,17349178923185),(1152,65395899),(1155,529930752651280512196105),(1157,17209454072986),(1160,4042416646932701754),(1161,64072388),(1164,16246161098813),(1165,4185614698131509797),(1170,28362481289),(1172,15419385610271),(1178,16241463459900),(1180,66443451),(1181,157491313198883474298312919668832),(1182,33874049121),(1183,32397679774),(1186,1108825954581179288070),(1188,2255782325351905339),(1191,33484286660),(1192,8317829131065424),(1193,4185540683907758128),(1194,51199073),(1195,50688175),(1196,8601222872594440),(1197,2069175407332450659870),(1224,26889182217),(1232,32271032360),(1237,7261198185168911),(1238,6777926045389844009),(1241,26884979721),(1242,6556816410702905),(1246,34007774905),(1248,32260022326),(1272,28507678796),(1277,17209452237973),(1281,17419108464849),(1293,24469072936),(1300,65073192),(1302,63012913),(1307,8739903885602831),(1312,64073941),(1316,17342314117178),(1332,18287196209),(1335,50684079),(1336,15694124893343),(1337,4546887279372418063),(1338,3970570296568394890),(1340,2328765216292125835806),(1342,4476029257102974991),(1352,8174478680969277),(1353,17068247773736),(1354,30254930120),(1355,33855393823),(1356,14871640497319),(1358,34022738637),(1361,13769681941001),(1370,28506630153),(1373,15694128832162),(1376,16520080302632),(1379,2217922979068116565154),(1381,4548085891218063918),(1388,4406376756714057),(1389,8775229331048584),(1391,33885903591),(1393,13767257366025),(1396,4476030498631123502),(1400,2021525393510518287),(1402,23395376774),(1411,17074703671945),(1412,62741675),(1418,66437791),(1421,13769681940489),(1423,33349031657),(1424,33608794799),(1436,6766068979761182),(1438,10915477798539807),(1439,8174891812573245),(1442,30917873295),(1444,34022220009),(1448,2291726273957089821242),(1457,16310184003712),(1476,4566456058538198178),(1479,15420864111181),(1480,28507736741),(1481,32274501324),(1489,8777844433973413),(1493,8636469107268169),(1497,6777925770116633144),(1499,62487735),(1506,8918444620743842),(1508,33484301001),(1511,4403688677870694442),(1512,17209452235418),(1515,58818718),(1518,17276423732878),(1519,7473132517740568),(1521,16386290711714),(1523,4476030498769535528),(1536,17338547094056),(1537,13414057050945624),(1541,33481134776),(1542,17419641132186),(1543,3501490389229839492),(1545,8531211577286306),(1547,31457640107),(1557,34022478017),(1567,17415604360842),(1571,34014852267),(1576,62496963),(1577,23666968704),(1579,2198483185216870440456),(1581,2253823276285522374697),(1582,3320640435233250855),(1584,8918919739434642),(1587,16386434642598),(1589,1921456566119264700936),(1590,33349030595),(1598,14311925762056),(1601,4295601049061874729),(1604,6203878968185385),(1605,15966585571432),(1609,64586427),(1610,16449907286703),(1612,4186670913416106544),(1613,6204151678650900),(1619,17211733940890),(1620,3885349735820743971396),(1633,65372862),(1635,6204150064892424),(1636,8174062605989929),(1639,65372831),(1640,3320497155124253221),(1643,2996169749554024996),(1657,15420049105448),(1659,1700095637231528856072),(1660,30920232591),(1661,17349582637219),(1664,2143575159334322085929),(1665,8777776389260450),(1666,16662251265698),(1670,33617698463),(1680,4404040660652468370),(1683,8315216172996622),(1684,7985977137737),(1685,27296102066),(1690,17343119423552),(1696,4293912471106777135),(1698,32939022533),(1707,25550476436),(1708,4331844944100693134),(1709,2199422119911302156368),(1710,4186670233060135433),(1711,4185333223974271023),(1712,8812202962803883),(1715,8883605190582988),(1722,63272623),(1723,33474577071),(1724,3752770632618889767),(1726,4402421487757457456),(1728,12664283625497),(1729,2180901626364667392041),(1735,4185614968717337637),(1739,65924833),(1740,65395915),(1742,59091652),(1744,17144231350473),(1745,2236369509554433113231),(1751,8777294815528098),(1756,6697148184820784),(1758,66447515),(1759,2165640512876349956),(1762,4185825808144715817),(1764,16455824414897),(1772,17208109800090),(1781,32124524170),(1784,17144229513944),(1786,31992921742),(1790,66443484),(1794,8601227446249580),(1797,4088820295309897),(1806,4293630996130062383),(1813,17273598858895),(1825,13080231231108),(1827,58820127),(1828,8495750446154424),(1832,32140255918),(1835,23530651268),(1838,62740111),(1839,8316592448919611),(1846,62487703),(1856,129772),(1884,33347719880),(1885,6203733590430247),(1887,37556868),(1903,65658039),(1905,13354568060036),(1912,62490254),(1919,17074704732876),(1920,16522780663848),(1941,8601228253128764),(1948,63270575),(1950,16242537201720),(1951,3753899834424203849),(1953,13219145482298),(1954,8354461990884038),(1955,59091651),(1957,16385488820934),(1959,2217904998407647366286),(1964,62486191),(1965,4186670233060145193),(1967,8460566474102923),(1968,16518358590119),(1969,49888918),(1971,25550470806),(1972,31856088719),(1973,4566173758384342178),(1974,8742592823282888),(1976,12885122160547343),(1977,17212937433777),(1978,8495681052187332),(1980,59087561),(1981,62487739),(1982,16383207117454),(1983,27836912270),(1984,16383070510219),(1985,32140284620),(1986,49903267),(1987,13353362459780),(1988,14177430941711),(1989,66450156),(1990,17349582640361),(1991,6838846670838916),(1992,8847113526539938),(1993,2125489689979423114394),(1994,33734350474),(1995,65389264),(1998,22860613667),(1999,41757838),(2000,15489719176334),(2001,65389276),(2004,7155734524663464994),(2005,53310635),(2006,101029),(2007,59081403),(2008,25684435627),(2009,17418436305570),(2010,20285677914628),(2011,17350658479828),(2012,2021311946117892623),(2013,1035020967602979360265),(2014,119461),(2015,17279518606498),(2016,16452052925583),(2017,115408),(2018,27020186634756),(2020,129785),(2021,31319215759),(2022,17074301002407),(2024,17419644291804),(2025,66437840),(2026,8811239545853579),(2027,16387099433670),(2028,66446029),(2029,33066407567),(2030,50675350),(2031,56732356),(2032,32400841414),(2033,66447547),(2034,25953123990),(2035,50689695),(2036,6836922120737924),(2037,34021172956),(2042,66401428),(2043,30256767177),(2044,32405567689),(2045,65634975),(2046,17005177570466),(2047,66418324),(2048,3681986688723479576),(2050,4185541234463371824),(2051,93855),(2052,65631907),(2054,6777925769438981673),(2056,66421431),(2059,34022742221),(2060,65663678),(2061,3948283317734921),(2062,34020359343),(2063,8883537143515285),(2064,2959155240359973412),(2065,32797451427),(2066,62489271),(2067,4406029399923273),(2068,31998188233),(2070,4566174034208326818),(2071,56732355),(2072,34021169307),(2073,8918925657080994),(2075,17419512426689),(2076,8882981871606336),(2077,16589230792334),(2078,16593392081550),(2079,8777499085992098),(2082,195405),(2083,4439754863674731657),(2084,17349573925400),(2085,8670227180917398),(2086,17075643205832),(2087,8918652257928354),(2089,48318100),(2090,66416287),(2092,70278),(2094,33886689996),(2095,3026854291336740506632),(2096,12599466743455),(2097,8777496132153506),(2098,63292105),(2099,59095241),(2100,115401),(2101,66450110),(2104,174925),(2105,6146716136868451396),(2106,33479309520),(2108,33886691565),(2109,16589230019214),(2110,17209452238980),(2111,4494079259034358465),(2112,33481133752),(2113,31864460420),(2114,17418295023803),(2115,2327971456855651418142),(2118,26881102468),(2120,62484127),(2121,32941109914),(2122,48053902),(2124,53550724),(2126,14044563013663),(2127,8459669358027328),(2128,3718016174550978624),(2130,16524814698700),(2131,2300951271014707333256),(2133,4367979984651125922),(2134,181071),(2135,53821076),(2136,7226149638835332),(2138,29577803438),(2139,65663726),(2140,66450158),(2142,28507738309),(2143,4475464934907494443),(2144,17213353486002),(2146,16383207118025),(2147,33080047279),(2150,58801192),(2151,16383072345223),(2152,8531072656442530),(2154,8108099710054050),(2159,14177456166025),(2161,129780),(2163,14252499100335),(2164,32397162159),(2166,66421435),(2168,8777708611137713),(2169,85641),(2170,66450107),(2171,8739484290003465),(2172,61430955),(2173,17419511099569),(2174,17349582608037),(2175,66441957),(2177,33619829423),(2178,33348770537),(2179,14320540622856),(2180,4548365023019319833),(2182,65369759),(2183,14113043211438),(2184,33344797816),(2186,33483489967),(2189,17418436285572),(2191,16522780663904),(2192,23396695183),(2197,22279223282185),(2198,2310249382204698132),(2199,17338547094046),(2200,57767572),(2203,16593130184879),(2204,33619018399),(2207,59081375),(2208,65371323),(2209,64609467),(2210,8460703375923343),(2211,57753236),(2212,66403988),(2214,15969947823752),(2215,25550470798),(2216,8847524773337796),(2219,27694538374),(2220,7507628377325204),(2222,8742248554809544),(2224,29712021162),(2225,3842321375841801),(2226,33616919735),(2227,13760165368344),(2228,8460704186473646),(2231,3735817413582200452),(2233,16385888058530),(2235,115413),(2237,4042487291338588200),(2238,16520348738088),(2239,32126886571),(2240,17419376644838),(2242,8175853869495859),(2243,10351427123695119),(2244,27690344070),(2245,15418974044200),(2247,16243344099390),(2249,3500680253165605508),(2250,64078549),(2251,20218434833935),(2255,57750675),(2256,8460705124688527),(2257,32123735686),(2258,10351839440555529),(2259,17338547077656),(2261,31318429318),(2262,24473325193),(2263,30915776137),(2265,24473325199),(2266,32125836455),(2267,31320526473),(2270,31320526470),(2271,13287603134639),(2273,32125832841),(2276,188265),(2277,59853449),(2278,61164169),(2279,31320530087),(2281,48848043),(2282,66447585),(2283,121509),(2284,29576481434),(2285,31049995914),(2287,49888910),(2288,62217387),(2289,25010198181),(2290,15418168769085),(2292,4042275347587439168),(2293,53546628),(2294,104583),(2295,31860293291),(2296,64583343),(2297,53565093),(2298,30256766665),(2299,61437099),(2300,10351221367918095),(2301,109210),(2302,109243),(2303,25144671894),(2305,52502153),(2307,2254762350482360162346),(2309,66421423),(2310,50691255),(2312,24206461153357),(2313,14680696061730893),(2315,109215),(2316,7516516384278618189),(2317,4331844943832257678),(2318,8457464676663872),(2319,29581459094),(2320,7614145052117125),(2323,98999),(2328,25952349872),(2329,8671741968487078),(2332,62489275),(2336,25010198159),(2337,2328621102753317699638),(2339,16105367754383),(2340,8883537143519956),(2342,27694540431),(2343,8457466807606313),(2346,104611),(2347,104643),(2349,18973426985476),(2350,27694538377),(2351,66421407),(2353,14250881662618),(2356,16524004139705),(2360,4042487016464622144),(2361,4548369567645762094),(2363,17074301029553),(2364,65395902),(2366,33482459832),(2369,16240656580668),(2371,16934710119574),(2372,8777502049010850),(2375,26088916127),(2377,7894587888156718),(2378,5851883828957705),(2379,16798722586681),(2380,16655125669509),(2382,8777501367689890),(2384,27694548623),(2385,8812409121240235),(2387,8882986311865036),(2388,49108127),(2389,30110407720),(2391,73353),(2392,4494186809045124258),(2393,18423023689),(2395,1108825958292836601350),(2396,610266432132366504840710),(2397,14388847512708),(2399,39654020),(2400,16383071294596),(2402,1034912703362023300617),(2406,1108825958294313782799),(2408,4547522941264616488),(2409,2217904610207278096430),(2412,115281),(2415,3102076522762760),(2416,57750661),(2417,34004884647),(2419,32128199847),(2420,1755436854615883403814),(2421,17140188535975),(2422,3176526907431739439),(2423,2996169743513440806),(2425,25010984591),(2426,32124526239),(2427,16589230792351),(2432,115351),(2433,59853461)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28479,get4 s28479 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28479 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6285ae75f822d1e6d94623599c9023ca6a0a680fa2b08b1e1de808d16ec79a16e9dda0c09bc5072c056022849e0728d122338046048812623f82aa0fe83fe5eb821a09b48ff01580f2022849e0e781ca344881a0498c8a04d88fe12e8ad70a98a6772b97ad23fc08a12780121e2889344a97ad04dceb63a1853204d80f920dd7961498a851fdc41a191c17624d41cb072805628d808a343849e19188322bc840693ca09a3ac464727c9a1a5eb45ff6f3838273d45af0229f7a015812216b8a8516cd5620349331118d91e67199c266e98b266599462b58dda966442700480f210984627879c6220d9e26025a571118c4625ef85b27909cf271b9a9a1dea58916cc0d2191446311885b2790831e71b45b33958bf679285b271d44630338891109c01264799c667099ba62c99ce0268dca118a56e06f8e0906ec0b68ab413729a829a04d88fe1de99c504de2c629998ed03ec4267884057322805600480fa33f8cfa7408136311849a06e432b31c8cf506edf5a030807a8f6812a11785360408a7e2af82f2038832a78b81ba78c9c6673a9a9278683c68b1432b1f0832a7399c6220d9a8e0f1884d0cacc720ca85fe1fd9cf26a69c6e96299c533dde1e1df99b931cc76e1dc99c11b1c5c238245ff79087f678743c362e9c4906fdf5a13f84e606f4137004805603e9d02311849a8f6a34633f80c2106849a33e8c8a04d83c2318883e2f785fe05a43c3019812a040822f05f893505ac29a29a8ac224d8bde1b14137030829a29a84ba16e830a01986ea05a9b4e6ee812a08b83c20408a4e24d813651a4c470158b0e03e4c3f6a5830a6914ac32b08ace6f24a6b29a9e412f7c29a24d83c605d99452ebe12a5eb4b8b78b9bc20cd99bd2c3cc661274a8763b99c6299c38265145bb16e8799294e3da04095ea04a80768a4441b1069e3103edd0203e497f25f9bc663b83466e5497f25f832e0cc99c125fddda0cd999523bdce26ee838278245bb0c6830a6e5455b0bb82ea29f801614d40fb03e8056004807a212a3da04a803a040855a1268536117918229f8a860bc848a812a472138884e038807a11785b9213d51a17fd5123af951d16edf5a14c80127de81be13fa22294b9dda25f9c49156c0fa01e812a04081cb015849e07297ad06fc83606f855a0c79e427929b0e16e9dc1156dc6e71d9ae616e9c410f8dbce69183e26ee44bb2948fa90d4c2ea0bb802a8ed42e33a9a2862f5415b7bd8bd63ab40fb00480560568d1232285fe156839e126a4ae92aa3da1a99aea213893628a9f3a0a688ee026806695d812a03a803a03e8762299842629a8ac21c08b1e7dc9bce6d38bae30e90864208ad27d485b60b88d2a0d484ba2c1c4e26e14a2b1a983fa5f182f523bc9360a6809a294878a36f88ee790928a6f2484f0ffa55e101a4f21e2884e28a829b0a69c6d29adbc60e09ced299de426f29f7271b4a532138a2b0c2831e63b48ff7949e426f29cf26719c6e2b39f75156c5fe004805615688fd1ddd09251c455b056a3da156893681282ea122918282ca3da81282ea91c87761ba84461e6884e0c6897f0c799951dde5561dd897e093945d25fceae1dd89de27e8e3a0938246472946651c8bf672f494327689f6970812924dc8e66a6455b8f6855923fc49e01548ef12288e60a688ee0268a6a2b084b679148ef12288e60a6809a95b9e46670a03673b48e7691838269848d70f2991d218c28a4ca484f6f199c20c19c6920dde1e66e831e718478720d878671c83c273d48377389e0e0f29c5d201c2ca5db8eb225795311f9e406235a4b91e6dc6a6c9833271247870f683d270747777819c5e0c799b51d9c87246e88f117fc05617f810a12785af0fb83ab6ba82fb45d8ead056cd0e32282fa7949e326f2815a73c8bb60ea849a8f6a35671b83ca16b9a9a20e920e82c99c516be3da126855b05495e90eadcf22ed8d0e78c986632283aa0e7a3da16b9c6e1d99a9a20e95e248383026719dde01980ea1e687b605a855a25f47670e7a55e671830602584b516bde728de43ab3439e320ea9c6e0f2a4e69688b8e0c180f267143ab7e58b368d79a9a05d99c5056c2fa6f28d0e78c9e52322810a212a3da01999c60ea849a294a1f28e9918671b8baa05683065789a990ead9c63439e3212783f205d9a990becd0e0ea85ae0be849a8f6841a76f8eae7fda39e57a848a192ca4e94942fb16b83aa34398a2127a4aa106a16e0b28ea63ab895e25c8db2101886e0bea1562f789da27da0fa5e8a44116bc5ae17fc49a058e4728e9415b058815a21889767f245af0ea849e0fb8ead0eacd0e0ea8b862dea4aa16b448b1229c7270783d669645af6289f7d0eae4aa27c8d0e628a53a3908e3e8fb85ae12683aa106886a0be45af3908e3e8fb8d0e628a53a27c849e10682fa218886a25c84063ac448b1228fee0f29a9d122dcf60f79a61109dbbe0e09ce5106dcea0e09bc10bed71e0be43ab8f689f2277a2ae040815a218897690f42fb0ca88ba223973d) (ReplayFast.packedGroup 6 0x7de822e023835207b805612c81ba460814a0a282728888eba53d415f030a4727d8815d08bc08a004805603e802e12c82a6049853214d845e3a18a8a947822e50a941a3af942508bc28a88f41bb254802f00b805602281ba0fa80c28e9a47212a41bb00ba1e62a1805602284a600b808a0ff87f5052e2223b48eba508402f022805600b84a5023c14a08b402f02281ba00b808e172992906ec02e2b8808d00bc08e02280fa04881ba00b422f7908c92791402f0228012015808e00b864629a822e0d48c9e32d8ac21099e5108bc08a0048056023802e191893629a829a7408ada12e85ba0c2868246080de6ee8c8209394fa53f8ebe53b402f023808a03e812200b81bb03083ee057e4720be402f023808a004805600b815e102840e5f389362b0817e106415f06e960e2a183c21fd84065f3402f00480fa02280560238ba287398da3779d020488ada1a0957600b840e24d899a583852d00bc68223b829a271a4728128eb208b938225ea55e14e9fba2a1815e0c1802e2c1442710297cd08bc93608b899a583841903ec75a02280fa10984020ff9de20a9a3da28a442703e807a015842624088fa04a8752407442703e839e14c9f5a01e922614d8abe3a180127de83528f9a3da04a80e204087c2109414b3278cb679440fb1d6808a192805623e89021d480fa10083fe6ac814a250464b02280fa1d683ea0ff88d50afc4020fea4f1072c066242411f5448ec654740fb1d6808e192805604780f905adcca77783826e540fb03e808a8f6801206e80c2103893682c841a05d8a8503ec08e192805603e811f6bb88f903ec0fa022a3da015801205a80c282c811d05ae3da82c80fa004808a192805604781370fba4f1047c41a0479582566411f2a1829a0c182bd03ec08a8f6a4ae92a8012192805628e8e863a38e3235d8eb635c9a8a82c811e10680fa0728b2a06e411f2408b7e85340fb28e8e8e38c8e8635c8eb60e78dbe10680fa047840e12e816903eceb603e8e8604d8a8637e8b7e1dc83e255c464b0238056004808a192872e129890223e87521e986825f347a71e981ee0308ac30a68936266960e29a8cb60c29bc9266c16e2a147a70528fae0f0472f01587a61cb48cf20d95f23b1960120dced23ae95f51e9c01219281ba02280c20238056102a3da5f3841a0a68cc26f2830682c8a85192c08e015808a19287a612947f705b89351e9c8fa1a0964232089de27ea5c2425464b192875b015872f1298089192c0567408012023808a1a0a4aa92b8ada55d8a82192829a14b8a6a0c282bd192c0c2042a4720da452f106852e103822d14bc41a1a08eb208b895e25ca55e14b4647957840612e97cd16bcce616b96f63b2978116bced62cc416b05a8419154dc6673a83ca78d446b11a8eca3b792d111ad2563b1926d118c8be47943e30f8a5de71243e30f8830694a9b950f8d8ee0c099950f0c3c23249bca71b830667143c371c9bce0c199c90d4c1ca78c8cb678b41cb3308cce79041bf4b792c63b3925d06ec1ba78d8c9278c41bb32a8cc2794416304283ee3ab9ef645d408f01584b2022406b93c8789015c06a0aa805602388e245b808a072849a0588d122ce91528da87c21cba1a9058c05602388e201a82aa45b808a072849a2e18b7a86aa39d01ac05602388e202281ca12680120498a3601a9f7a16b85327d68d121f09eea20c80e2030a4ba27c875a7fd87ba2578eaa1baa22294b9dd60f0864901ac05602281ca126812201a9bd6058406b015808e238808a072849a048841a06e822e11a806a85741bb015829a06e8a6a2c78ac202388e2344841a45b876202281ca126812232287c220d84ba204872e2d990623128ef22f7907231681669509f7e7fd41bb015808e2388012106808a072849a0488a3633ea05206e88361e9a4ba20c848a27c864a3ab41bb015808e0228cfa8148b862388012106916e072849a06e90221928686059848906ee542191408f02281ca126805628d808e06e855a7d6a04a33f883236e867a27c8ea906ec05602281ca023849a06f81ba8e98352198a21e15486f506ec1220048126242849a20d81ba33f84321fd41bb29a8ac212687ee3228d12233881a06e80fa24da2561de8fc63f5903241e88fe25f83361ba9bca6f383e21188be642248ff542813a55944636f29b4e2ec8bf906fc08a072808e1268cfa812a39d023c08a072849a015812628d8c8a004808e0a99f7a14c9f5a14d9eea2a08a8a947a1f205980f28669f5a23f81be0f09abe0d1846123fdf5a06f9322118408f02281ca1268056048808e33e8cfe0308c6229a841a23fa40608b48ff12e88361df956e2259565023c08a072849a0158122322a4728e988fe343881a03c808d23fc122106818a20da406235408f1fb883602385265ff97de61698621de871d235c22e106408f1fb84ba023883516bc9be7d690c626641cb0228b0e015808a07288e245b8d122e1849e16b82ae0fb957516bc05602281ca2388d121279f7a049841a)) (q (ReplayFast.packedGroup 6 0xa684a1103d19a46d8ede46b42e732080460ab82e50edcdfa380a50e3a243270c99d590ecca3a08789fd0e8c3a210384a50e8c40e026802e12e83a20ec852e0ed882a1bf84ca82c80661ed803212f8645132c3b6027814613287e64d044cb2ee8b2a41a8c8621795b50ede20a1f982362b643b30e884ba00b809a2ee8e2a92f8a322148e8a8eb917e1bf8a4e0eca20a1f9823656643b337e87e608d9e010e8c3a212e809a00ba20a1f9852e08d97ce1a19e010e8c4ba103809a00b8da63e184f613287e608d951656695820a09d5a719944e0e883b20ed868689c9c566aa44cb3698bba95384ca41a44f72ee8b02306985636984f6132c9be81b44bb00b882200b809a10384ba132a28a14b82361d0951a5458ed254444cb2ca804d12ec02e20884ba00b809a2ee98561928c1912ecda6103802e0268bba2ba8b2a32188561c89efe1eaa06e306440f00b809a2eea4161a08c8231e88d6537840e4568c1e24c84ba10987f613244bb00b90ca46080f212ea19924ce41600b8822309490b3699b41235cbba0a98b02563426b09a97ad233de2e66f877a78647e71f98cda3339d5d21ec52e08d47e77568cd278b47b703ca0b226f87a702b87b91d0e3c20ce409b00b809a1d0a47242d474300b809a1e9811e1d0811210790b11d0c7a600b809a1d080ba369a28642d474377882ae4358db236d9ed61d047a700b809a04290b26ba89c11e6ded27788bc60ab9ffa8b9a286417474342d8bc61d0478728da2611d0cc222be9fc5192c5ca93e45bb19886720d845af35c9789154c10a3eb453f040a105026c09a14be3ae00b448b5ad887a5b6443f064846d047e4f243d80b903eccce32a9e45037dab203789da27c9fa1037cc222f09ab102ec5ae1d0409b03e80de026802e122843e047833a02e878512bc8226b340bb1a195ea05980ba7eba3d9111c686111448b02680de03e843e12282fe93c448b122868692f8786213448b00b927e122845a242448b462884e110e09e435443f02680de03e843e0bfc686866411f54495160478ed285c951903ec0de03e84a60268ae210941bb8be88ba873957103ec0de02680fa126806606e848a901a4ba040a58103ec09a037802e34280fa06ec49a95540fb06e8551037c0de027806608d80fa00ba57e12b844212d86465ff82fe5f7444308d809e377960e110886a49297b2060983112bc09a03786fd110c04e2e887b62cb422f5ff97de0c09851037c0fa00b80de2ba822e7c68a922aa8aa66d7a4ed08bc0fa129a41602640df12e80de16e40fb02680fa02784ae019a57e08b9fba253422f00b80fa08d8d0221a8d3214f40fb00b809a3418d0a12684ba16e9eb61ba878629391e201998a24088eb2303895e25ca3da7a280e9026c22e026808e85c82f9026c09a08b80fa957809d03ec33a11080f912dc236027983270c9b6e191852d08bc09a1e9822e192446711984b6466464b192a5a21e2833a24288d615487e60618799192c02e3048bfe302a4ae92aa172119dffa192422f00b809a08d8d026288aea1e988ce08b8466242dc3272783ca759422f9398b7608ba511233c02e026823634098a20278c122ff806692aa3da03aa15636c90d51e9c09a1e9843e23386ae8c5890a09f9449242cece60048d785b8e3a21d8d226288b8e6798f59233c02e304a4ae92a894521add5a6bc9c6508dc23670c9d7675747a7026809e12be55e110409f12b809e70c409b026849d12dd1ae3b691bd026c4b2026840612da03a01a44b700b8d0695784b9026c48a02684b603ee5a6574a17203e44b700b84b6968918a7d944b700b8d0a34187a67ad84b620e84cb30f9a5912dc02e3418d0a7ad8a4e47895de7d9886a6cca4e50bec2fa12d8ed63b7959d12dd59a3b695a5026c4b2122802e3228d06342809a6969a626a79a466a49a962c88bb62b3830a12d88ce46b8c8a30e9f6642184ca4098b61233ceda2258a6e8e48b6112dc8d6554409b00b8d0a3418c8a12288ce24284b671c9e466f39e360268ace7dca56e22e88a61328c1255f44b7322848a24c9c6673a809a12d4933322883a24c958681d90e255f88a655b493320e8eda22e8a6e42190262b48b6e8cb9c69242cc8a12295522359c6673a809a78d84b72ed84b5235c8ae225954a81e954d233c02e3418d0a1fdc17e7ad47a771c9e460c29bcd1d6d7325cd8ebe5ca472f2cda301112cb4291ca04a35343230c89c39032c0ca6db99660cd9d5d051c14611299651c1cdba971456f2938b890aecfde15b82b9029c0a6433433b0cea5d9192d0d61e2464737c8e0295fa08e03c452f0c082fe75244af02787066db446b2338a71109d7ce0f0c68212943538e5a39a2c28e0906fc46a06f42fb55595523b49559023c08e2da429b85c840a835424f204893108bcab22aa91f24738ece47841bb0628799052c3ee1bd40fb5658f22572408f0238eca3b795a1023d5523b1955d022c2be12b4057454a04a8d6402f022805603e802e12c8126117808a004802e) (ReplayFast.packedGroup 6 0x1c8c7220a2872d1c8c722508483f27ea125201c28289747f70059e4d1f9c7e651f865656e47e719492b51d9ddd21789d111d6ce5e68947435a58eba5a6471f1c796451cbc27253d47230a0931d1c7c64692147078f088311b5c8ba85046a779d85da748466b22596dd197c2b2811464b1928ebe3b496a5192d6a25aa46474e08ec63b496510cec67e0ce46433239d9917ad88e62945c78daa39e345459f94b9de90e8c94a0e8a551134ca0e134445f01e845d10bc59e10b43b324683b1124c82a12441570489ebd050c15601181410d6ce4a0d645af0059d6d168d25e3b4926515bc28a0a493c515adafe762892276c45572fb899114bc286508439b0d38bf60e68f763de8fb23fe85ea2738641143c28a4f044f70a19399132cec61324253194821604c825217a44cb282980639c415f042815d12fc9561838bd63c144bb3b0813d12ddc960c19a29094cfb609444af0a19301128ceba5b3448b262a5bd11ac27e4c1446726880d2229a0bd112ceba59942372848235111c6d68c98b1510fc12a83e810225b9f3d10bc5a2164962d03ecfc203e442b7f49ec5109ca828ae441350e82724ca440f84e94990edd01603e421322f8b4e03482125d943a372ea29d0cec1e6607432b0499cad0c8c32254a432709f82864c543236ce881a30b429b09f92f9095ce968228add08dca164f8417f1689525051cf0a4bf411f0a1a34d03eca1239b40df0a1827e4bb409b0a1827e4c6408b03380d64f5402f87b9345004c012005c016022802e0ff849e005802e02283fe10ca04a8d9408b00ba55e005802e02d82aa022809a354a3668d58a7e2a680de14b80ca023865e57a40df005802e0268432095409b005802e10c86a6005802e10a82aa5a28a7e2a69575022c01600b86fe15586f901ac32a233402f005a1e601a801600b809a02280fa0479f9a20184a634280de8f0a3ae12786ea05f884e5148dda6a0411f03e808a026806a00b811e051a3c28eb8d020c880ca213411f03e808a026806a005846a02e844a0c840fb022806a005802e03e811e3428d06201a3ae127868605fa19908bca7e0a6417f2e2818a05f98b1047c0fa01a84a503ec08a778809a01a80160aa802e0478806944840e8f08322111a5a1022c09a01a801600ba36a0229ca288280fa33b814503ec0ba103867a5f3408b01a80162ce82f200da36a00b82aa08b8cf214380fa022422f005806a8da822e2eb411f02683b503ec33a31d40df6a599c205d9e2d026c0160aa802e0379f6600b80de2ff8c12302809a01a801603ea3ae92ba3da8d582f20328b3a11940fb00b80de304806a005a3da80882e9037c06a129802e01a809a005872e037840e8daa0220be40df037802d026c06a005802e0268c128f682f22ce8255026c06a005802e0aaa0d6095a5c638a8bba2ce8c8646785660bca4fa3578036474406b005806a1009de20fe82aa00b809a28aa2e6303a3d9026c06a026801610083fa047409b005806a1009de20aa809a02a8a29026c06a1268016100809a00b8236309a3ae20a88221f083261098b8a03e832a1d643270af801508dc06a1268016100809a00ba3ae10b842608d882a20887c20e8423701a809a00ba3ae126842e109897e00585be5c9a3da0bd406b02680160aa802e01a94de8eb823687980c908dc78a0be8c66778844101ac016879809a005802e1048326348843e8eb8822032823601a9e7288182d227c97ba1d988f23c58d825e442371048326778823510fe22a0c9442f0269855104cc660c9440f8eb80c90c9c02e8eb83260edc02e12b8145026c01600b809a3418cea34081461a9a36d026c02e0058b360138aea0aa809a7789b5d037c14620880dd026caea2ee80990e9c82224043a32e2856e03e832a5ca433b171a4f90c9c0169058e2a15a83260b286a685c90d60be969225780ca02a8a750c9ce2a905801600b8bba10b809a8358eaa87f82fa36ea38603240b302c96c90a6ca9230a42571c190d508dc0160aa844200b40b3122889e21f96ad026cb3a0aa8c8219a401700b809a02c8c6631882560058c0e20f401702680b23188c66095a4ba00b8cee33aa2ae040801688d81669508cf214b82368f08f7e3168bba7df9ffa89ca5a210f8325095c09a00b80b233a8cf214b8236319a3c23188cee0ce9512543889645f422f171a46102cc3a202c84b208b40b302680b2456802d08bc3a202c887a02340b30e8802e8eb80b25a482fa12c823502cc02e8eb83a2026829a02c823612e84a28d087e6104959a70c9b6e7569d5e22b88ba1c7958220a9d5502cc02e0e8829a8358da68eb8e2a0268bba2ca906a26f825632187520e9810202ca0960ed84be08b840d0e9e3c28eb84a20ce809e927806612d425700b809a0e8829a0e98b2a2baa3ae2ee8c8201184ca027886a01984b62938255132c40e16b43a78eb88228a288fa0e98c8202784a112ec3a200ba3ae0a682361038e2a0268bba3208c7a0119711128e3c20ce95165448ede541429b))) (q (q (ReplayFast.packedGroup 6 0xb2a10934cc34e0db4d2f0028d2e0dd83725f74d2f60c837e5f44cf74e8862a50b4ce75e0862a5a648cf089821e2334cdb01d823e653a0f9133c4ce1444cc74cf9536166959d00bc08a00b4cc37778dd27904caf3308cae7684cc30dd83927494ca313f8ca132dcca2142a1c5244c91232d8386795a00a7524cb772c9c9a3749ca932bc38672a4ca328e82468eb84c62c2a061324c10a149a3d9321c0167964c8309093f531ede326f0838e75643572f48ab9009c0260d54c77009a2dd0cec0260ce44470098445110c02611042db00982d90a5c0260a5426f009826d31cc0266d74c470098e0d30fc0264294c1b00994e1302c0264274bfb0098da91a8c0261a8414f009814d2f9c0264084bdf00995752ecc0268164baf0099fd12e4c0269584b8b009a5392e1c0269444b7f009a51d123c0261234b7b0098ded2dbc02643441a300981a1076c02607641f700981f52dac0268ac4b570099f1d2cec0268314b37009a1612ccc0268684b2f009a0652c5c02681f4b0f0099a052c1c0263d64af30099ff92b8c0267df4adf0099f0d2b6c0267c84ad30099f252aec0262ae404b00980492b0c7d647a87162fda0e52ade2ce4f58b564d14aaf0dda40d244dda22449d4d2a9ca8e67d4a9b6389b1a0c59b490cbc30201d8a990c0c3960cb99a60c0992d0cbc32e0c19c512a6c0262a68aa60c59baa0e19dc66d24aa70099b360e19dc66c64a9b00999020e19dc66384a8b5d1a60529dd8ea665837e0e599428f09b0529bca6e6fd837e7494a6f0e583866d64a1328483326684a136c9831a6e5485f2178a120cc833666c4a138109bb521fc37663845c70bb822e171486b048812610ac02610a480721f88060c58869201d9b20c19bb5036c6fe87d8a121bf8f324168012036862a2014a133cc905a08a4a0b00995be3078aaa2ee9b5d036e52619e86ea18c80120368b8e60540db03687433599421036c74218a960a55080da59d474359295a2036972d192c64a1d0969d24cd7ea27f4883282893222088965d24a0b22688b2230973d24cd75e22b9741098df563a0917609847eb36e82aa0ac86aa07c857d1c3ce42804470b4858a59155ca4e4b444cb00585e50edcbee72f436f0059cfd04bca268a340ef29fa2d1039c9de8a8404738d8bd5010d522793403747e82c694c8535009c7ea04b804203b8a120098aa62a68a8a00da05e7a38046132913626b836e4a08a760398c1e2e4904e0349a1504bd2aa011e42e03b40432b087ea010927a4b54043011870a0108ebe3ae8ac20ed92c9010c0ee2848aa62ab8ab62a68a8a01092da7a3812d0eddfc292b40ef0ed8aa62a287ea30780ee45ca4ad0edcf1203bc7ea0ed84ca28492ce03b8aae2a28d960118aa62a6a4ae29d8c1e45b88c649d44cb4b580461c28bee2fd92ca7f092950edcaa62a287ea0108c1e155870e284804692b916e450887623184ca2fb92da4af923a2808e2618a83b640f44cb28287ea28484ca4b692be48e91662808e263d744cb28489324b084ca4904933282899628f903e4058e7224c921d244cdd276c45571c387ea01092e22a98a8a3078a124ba8046121a4ae45b88c64a38b4e1554043009804229b470f2ab8a8a1fa80262a98ab60108a9a04b870e24492e229bca7604a49132848046009870a0108ebe4b69fc204a470f2a68ab62ab8a8a2a9812e1fa8a12011870e1c292ce4ae92d603b92ca41c9fc23df92824a5887681348cf16f84e11face2a244870e28e89fe3e688ce1fa802600d8a6e49496710dbca124b3836e45e48cf011874a2888e2a3a38aa62a28f9a30880462ab8ab61c28a8a7a59f4268288cd1fad13e92fa4162a98a8a7408c2220887e92b0c04600980427e188ca04a4a77011870a7f04a1329d8a12446905a0a4913529dd05a29d4abf1db99dd29dca120a1910529cc3966e04a13416999e29c45570a2912e448914a284855529cdc8e45844cb26184c9270c9c249a9cb60e19db529bc27e0a4917928ac6da00549db59796561c59659273c7de1ae88311ccce420898732186869a3c0494f43a9001187cc127c543570d5861d113c44e253897d271c3920de9cee73e8dd273249c349a83760e49d39266e5062669c0e0e19b69266c37e0e59d39264c89a22396b9262dc8a0c19a150f2c3ca6c683d668d43cb0f783ca68e46431909d927688c9676946431908cba3289dad190c642765497f6ad8cb23329ea1253cca63359e99251ccae3319ea1250daba68098d663e40b31b580b1216c38668e4207081885a0e19b0124de3a63e049331219169240d5c64d948d72889fa683388f5118dfd647e40930248461233e24247b9b4522ec0ce883489f0898615118c4625ca88a65d2459304f9375036c59203682ce03c999a6468d4e973a36662b487f716993a0cb9b3d21eccba75747e7626988224897c91c7c51e0698511191c6461c7465b1f9948e1f995c2196960921ac302642485f7009df20cb9a21214d52e515484f59e81323cd472f8bb930d) (ReplayFast.packedGroup 6 0x8d8dbe082a0d21bd8ba20fb8575082c5820828a2640483ce1bd420b08d8dbe266a4aa8f68dda3738a26404a0d27e1a2ee256896223da43e57a84be08283c6164dc0a0e183966d943c72a59eda31081da2ca9f01082cbce2a1820a0f1816e69343c76fea09108dce1a08d86f61bf849a28990127e18d0e34283c60f3816a15dc99a37684bf29b8a690f3ce5217e84bd0f1c2361bf8e1a1269f863438d0a8f68e4a1d2816629ea0ca14c84c68f9859e29f82f20f3979e38883864c89a860f19c510f3d01225882361bf8e1a1268a267e18d0e8f684c629f82f2257a4aa01e8ade09184f215d85328bba0ca85e8e4a36f8a4a3e583ce16a8de616585924bd43cf8bb82361bf90122588e1a1268a267e1a3da1318a7e0bc895e92a807a2b7824613c857614c8cb68328a7a1d28e4a50d83ce166934908dce9e8bba0ca3868e4a1d28a267e18a7a19882361268d0e34283ce0598e8621487760358b5a62f423708d85b211e80d62d699723409f7a36d45b32148ca24de8e866de85ea2f88d023948ea2372991508dc87608d88fe1d680d6034956a16c93363528ac123fcd02393822e1be85be1a08be20bba3c28eb83e664598a63728ea1198e2ee29e9f861d28e4a3a7a0ca3868eaa39383ce1be89021d68d0208b8ed618a8ee6874866205982ee8eb8de20f988fd3b5d9c26748dca67349031be956a35286820599322240845a69e43cf1268d0a059875a4c883ce55a8d4a6a89ad23979ad53aadf863928e9e8328eaa3428edd3aae0ca3928e9e3b58eaa2f88edd3b5dfc63b54ee752282724e34eab7e18e4a3a7a0ca3aa8d023b7ce863b54eab392a0ca3aa8ed74f682725314eab8bb8a7a2898e4a3a7a0ca3868ca26de85ea0918e5201d991684c8dca3aa4e9f28990127e1895e5018e9d3aaceaa11e8ece0cd998d3b3da3e05b98e53aacea24cb827250f4ea340e9a524cc82725104e9f404895e8bb8a26386850236f9f6e3a7a1261418ff227e82220da9ee63e04e9f82ea4913a5cbc62c08c29167c59e94b9dda3729de53a0d1862f59faa0d74dd70fa8dd539dc03a007812939cc3326cd8e6f0e19b19398ce620e1837e6f74e636d48396742404728e80463a34e576098d1524acade091480324aa0e22004e53091807621247df1f78ab91b4c6d20054d3b2ac8d392a2c4fe2a240270ab8025302c65e30242fb5f382f936ac2aa36a43570ab835514fc07a14f43ab31983a9122c18612247ff4068ff61c58a0e1ff45931649385392ca26386a60290f442f66398e505fc17e161842e5494de337898a938fc00a38f83760e1984138fd8320de98650f4d9060f498f26778e3b0c299210f4c3da0f4990d10bc42e4f047771dd909253947377c487364bc4e330318049388d9a60e19941383d54658d416b05a8e0e6d283967354e0f0df83866ea4e033809a6a1889491380c62e18a9e8537bcdee5f497f20e497dd37bcdee0e283966104def619838e60c438348c800a61983825f7475b4ac8dee1d69a2d37bce5a3989a29379cdda373859616aa0027a04d3b2c38d39378c38a6274dc33709d95377c1ce0718049375db8a2848dd60c0831e0d19b21375c3026e298ea0c698dd371d8ea0e2996136dcdc63758db66394dd70e3839263b4dc765d99020e299c5370c3966dd4db70e5996536cdc826f7830667840ff2ed80fe43b4dab04080b60124d7760f89fd0d5cb2a0d54d730c4a5d1359c2865024d5f2938255353c1420a54d4722ba3d134ccd4634ca13d351c8ae22c825534ccd3219aa05223096cd19ac98e19a4d3309596ca814898d2e4caf2863498f230889a5b6497f37894a20a096e525dc3f20fba3bd211d3aa0a493cd1b9c77a423834e4d446433198b9118dceca1b944572f483690d9cbd20d9444f2c08fd1094c6421138cbe25f42170059871078c1e24c5821638a8a3a09481163a383a32089f85094c1e24c5821692f8251085c83e078931608593be0e886ae1a79362115939e0d3a3a612a9c9d094c2524ef43a308593be20f81e24c5913a80383a221a93824e78c268248636782421720f81e24c5913a89f868621a821520fc1e24c5883e50a862a18b939e7f393bd20fc1e24c5a4be4ef862243f939d094c2920954217309a09232141e308581e29139381078c84650982820958216078942a289a2ee404940e439895e352939e18a865209493621a086f63aa883e78448470a0905a09541e3078821709f93bd078e0224e081e2876939e085823a18ca4164d8913a8719d022be8d6a0a0825683493d27e981fa21d8c322cc88464ff439b18a839922ecc425d59b790e6c45a0e646670059de9095cd3235192c6095866688f898e8ff9c8621a941a2588976019807e23e888256687be22e42573518d321a0969688f8d4e5df8d4618a801634c92c6086a4c621a975e095974934ccd4e5df8d4657b8d5e53b9fce5a5a3a618a8d31357c2725064d5b0cd9d05355c1a28a44d4f351a4be88f4d475bc82865064d437f192722bea14a)) (q (ReplayFast.packedGroup 6 0x318b350b8ca820f08f8208dd82e1be41d32088a61072c4fa1bd86821bf905a0748a7e2a082e20f0867a07284a608d9f860bb88ee51441cb01e81d22c2a3aa1bf81ca8bb86820f0a27e4168a26404a0d27e1895a17aa0fa84c8bce5ee88f608d946e00b875a0ef45eb38684a5159c59e14a83865e79d2a3739d2d0b8d9260b886f20d843c30e8800d074c3c2386800e074874a08d992689f905a51b81668e984c60f843c30f086fd14ac52a79e9df63729ded14ac52a7ae8dd27aa452b3768dce7a943c30f086f50b8d9268bf8eb21a082e1145cbd22ee8f8113ec95e404446338681e1114c1a20914447048829510fc0a201242c7245890e259896a33c852a2b78b462ec8d95072c90621c81ca13c8905083c5e227641cb07289ee27a861a18483ee42841cb10f800a111850a114838602082c66149f7a61881ca25a89561428e1208341cb0d1831a5e581ca5ff445325a89560b19f7a38489ea2758e9210f800a6138b72619989217896aa3969895111c2c614c851510fc07a0a98efe042a3ee9798a828e589f50b1c9d627ba3b1020df5a020414b2bd82c5020c906020814a25989567de87ae1f1414b2419f7a255843e23884fe27584520a9812213c89ea1428e92118814a02088de246896625a896e1f1924a11180367cf892e5eb414b12c814a428446310f88de0a989ee27a896625b89561869f7a1f1924a7cf8a960854453208843f25989561efa39a1ee42ff44982fe7048dda6ff42ff3748dce700421f0059e61022d8a645f8cce645400f92a800e02286ea0878076068884a0bf8c263429f8629d84ea18242ff022823a003421f022800e087823b1ba8239087c00e02286ea309849a8f09aae003808a3098d0a7e1801282e8e768eb821e172a49290b8a95087c5be690408b2c9821e090823e003a1268eb86fa8f78d2e1ae808a004807684c82fe10f8aea8718c2910fc3c664583420cd8ecd022c00e08782428eb905a17a86fa8348a628f785be10f8d0251480ca02283c510fc6fa8f785ea5c99dfe8f699160bd991251443c710b838a10f421f08790b67ff83c5110d7f60e298490f1c21e42d8c26874a3c1087cb2608742f3568862a550421f39d800e8eb8d2e17282f22be821e82ea49230aa42e28b8b2a1ae421f0bca4aa003a3ae34b85ca16f821e39ea292363937a0f198a61bea222866822a1148a4e3b4844245f8cee07844534c4937e21386824d744433b4844207843c728e85ea8348a620f1981a4f593ee504887622e42f38f6800e16fa3ae087851a0bc8a3a4de98c23a242f314685ca16f858208ba0ba0bd84e243e8ff20bc83e67c1a4710bcd34a4c9933a4cc93464cf8d9e35288ae39a421f8eb80870bc821e021820210fc87e63942f30bc843e080993510fd98e0dcc37265142f36b8820263b421f0e2837e40240876b783766b6400f00380868718c25021c0862899c91021e3ae10fa0ba08ba3da003851e1bf91fe878849a0bc86f68f6807604a803a144867682c808682c821d10fe3da0038a3a7f18e8a38b8c0a8eb851e118851201d90aa1bf86f60388d061598086087e19a8889b8a3728dda62d4087201a199003c6fe1148a3a003824608789ee7ff8e7a83e807a9139155003c4521bda3de2be9b9239e8a3a01d823e142800e2f08bfe1ae981a085800a0dfa1322849ab25fa400f021850a01d84521bda3de39e8a3a2be800e308849a342a3da83e843e7e98956259890e085800a2b787ba0df80ea13e97e65f597ee5e38f2e1b9a19a16aa221114cafa30a84527db8bbe2f0a42e47d8b2b089a2ee29dca9600444532ee8bc6309822e416893e1bf86f647f849a342a3da8eba1020bca0fe314a2ae29d897a1144a771bd905a3858962114c0f27cf8b2a86684520cc833629d4b2b03ca19a20189426418a4e0f2a5252b7c95625a82160028e160dd837e341a3ae5f44ac330a8a2e1ae45f7888900e2d4a19917cc5f617c994d2a6c102048a4350edd00e1c883b608a48ff23e88fd2a5e3ca1c84a7b8ef886a84c4a6f64b991e0e1990d29acd5608a492b8f68a2624a4a1321d88827be809106ec25606e8a11294c2560a281e1284d58209588b255f420f614820e61a40370da8a822a8803527dc96e259891a38c4903256896203148ef05a831603c87b212f8a120c68e71239ce6223b43e369388e60e588590c5c16a0f883022358a9a0c583866cd48ff220841b10688fe0e183966d548ff746837e6fb48d76388386640485b2169a4d21ccb0298148530cd994115ddcd2776837e8eb9ba5082c5ea0828236214815e15d8169214c5ea08d86ea19887e333784a5198ceb26cb8ead17ad012257895a1be9f868348a2608d88f617a8f82309a1c64358afa85245eb17a982e108841e1f8420b160820a1bf45fb74c9e520df9c0517ae3a60898e5116cc1a204b457730983cf0f381f9082c58208282363098a2240486f6235895625683c60f388721018a510f3cc268528afa8ea43c727c89f63368245082c582) (ReplayFast.packedGroup 6 0x17f857633c839e02fa4aa7ac8c1a38040bf02f8cf232287ee386882a1e280fe6d29bae6e7829e2ed8b1a1c0876e2b28c3a42190263f39f522d7871a34a82fe247a49103fc30a0df8336706a1e665040bf737837e6ed40b3341805f1e684c605a4007001805e416817608b80b203f81360ad8d062e380f202f42b70e5837e0ad830633c840212f830a70b43070df849a0c183fe0b4a1e616d8d0a21b87ca18243071b980f22c988e21868d110c0c9be18740b30ad86660df834a0ab83f60fa830602c8d120c08b8e03c40b30ab8d062f180b2878434b0ad85fe05a8876341861a214857508bc17641684f905dd05a01781760d282b604d822e005899a0058dbe3228d0633c9e5e1fd8b1a2b3861a2d899d241980527e241370fd81350d2c2b63428cfe0d28162266434b08b801505dd05a01782b600181763428d0e0d2816a0e084be03f830a0df839616d83ba70b434b05d8d0e342905a01782b600182ae0c180fe1bc85b50c1cd0e342855a1e4417701782b6001834a0e5840a05d83fa34480be0fb83ea36c86c212d40bf0e5837e0ad816a48c995a02f830670b43fb0df8d061af86de1b086e60fe8d5a65246e71b99c2a0c199551b9c3360c2990d1b7dd2e0cd995d1afc3ee0fa86be1b5c6d671f830667746d70cd8e39102c3960df80f22e3861a102461f381a4662c3461b2c9882a1ed440b34483f61029d3a1b09d0916dc39615883ea26283360c2992d158c3960df82b612f8336656434b416805e001866603fc016322821603f80f21d88b8e1fd839e957a1e61589aa503fc2b666499d202f8349017d05a01780fe13e822f188862e08b8292568422f35e9fc60a4954103fc4c6186405f12684c6186805e07380fe3418d0a08b80320aa8aaa038894217a86d616d8c2a5eb8a2a97b860916de1ea18792221888d46493422f017823e03f849a34181ce07185b625582421ae896208b861e84c86dd08bc22e30a45b716d896a2fe8bbe0908cd916dc5b638546d726f87ca25ca10216dc50638140ff0178006131861a16d8cfa3438b8e03c86d60ab83ee03f87ae6e646d71eb880503fc05e13a850607384c618685b62e3893e3b88b7634380fe28d80e620ca1821f740ff131861a01785b62e380f234381c6073a3da012810a03f880516dc5b61f8817634445b707380f203889be00c855a1418e0636898261b98d11156c0f21b98559112c1a25eb431f0c78e6d017c4c61b58176186893e1eb805d05dc40233e844903fc63292a8be5017c7e236f849a2138d0633c885a93c83fa1018942641817663298fe62798e27b8908216d8f1603f87c263d86220178d466df4177250885e05d9a49217c31e05d9a35216c3ee0fa86d1213c7e21e6880710688d6239840605d88591f8cd0a33f8d0e1e684be235831e1eb88e60fe8e6e0b847af18ca4f11e6c2ae0fb8be51b4c6d26f647933438d0a21d8dd617f46d703c8b8e131861a24f86d61bcc0f21b9c8e22c946d71ed80f22e389be01c80e200c8f1634483f631592322fe80a51b4db2a0c798f1186c0166f445ff05a8d0a7759ba20df9ccd161c5fe17e40071608005156cd123828d626094007131849a001824205f9f4622440070018e76455a2621568976186455b0018e764558ff2156400700184c61268586048812685789760718d4e00c82aa82c831646386d64664587386855b12697ad0b1cd0e382422f0488d4e5eb400712680060ab83ea2f1822e05f426b33c879908bccf2341a1e293e80b38408bfa2d18b0d001c49a05f849a1988d068788d823c5a10293e822e3428cf27cb87b61f2800602c8c2a7eb855902ccc0231480b108bc6d209aa3da198822e0bd8e768eb8d0a341849a161a1e293e9f2e2c382c61b98242455861a5eb46e72ef8e761ae8cda089915509accf2341849a3868c0230385862fea1e2311a1022c389622d183fe0fe82691b4cd0a33c8d06198849a2a382a62aa8ab2829865e30a8e1a20aa03e1ed87c28409fae18286d2217918e1b5c58a4404663126866200f80220a982ae87d817e88d816919dca3a49c987d198ca3a2de461b1a5a2c113ec49a13e461351e8282589460b156800703c8e0e00145eb7009b3e0c79909156c6d693844fb2189551112c3e633c83f612f844a0cd830a29b444b0b8844a0c788d663b444b6c683860bb43bf0c6834663742ef66b83360c2991d0b8db366fd831e640420b03184b1072cec211240c7072820a13f80c60a9807a24a420b03183c2416820a0bb82e20198db6834802d0bbc1ca1ba866203187e233f9f850b8c0c60f0884a3e040c70b881ca03184c67bc8a1e38683c289f905a1ba815e1988a5e29888e67e0a4d20f8919212f42e303184c60f09f5e1be80ef1a08935031d10a2328a8e7bc8a1e38683c2072a27e41680c61ba815e1988a5e7e080ee255895e25884021e480f224082e212f88e646483e10b8c07a13f8b35031d10a2328a8e7bc8a1e072a27e0b8807a03c84fe16f8a5e1be895a2588682059855a)))) (q (q (q (ReplayFast.packedGroup 6 0x106806606282b500ec0563e080063438cfa3a180c626680161648e5a00e812a00f80b22eb9fb902cc0b20f8a19e1dd40b31d787da059403f0158f820018d0e33e8e86031899a0058592396803a04a804a1c786ea21a872100ec2ee106802a006803a00f81028d586b60f8883a57983ca0f783d60e59c2d015c2420b68f8212f80063a1899a0318016015859200a801a00e803e040810e3728e5a0f8960256b813204e95025da80b203a973a03582b5015c2da2668e8612f824200583361648dca39695ae02f8a3687980560e5830a0df9c2d015c0663e0800658080560d396aa19ba169015cf8256b800658092e626680160159b1a0c682ce05a96521ba869216140bf0ad8f82266801612f834605a80be1ba80069138b3d02fc0be12f43370b68f8292a812a01f80762c4851e1ba8be50b6c15e0428d16584a1d2115424309082da0cd8d250b6c57600d42c715b852e5be403700d8e09090c24215d82c5090c3363e08dee03f8b1209089ba26f8d1604284565848c5e0898c6a0b68359090c3363e080fe2c4810a37b826a133807608f824204a9bb218385623918305133cf8215e8e76146833603f851e042854e14485524a7851e1728db641697ae7b3a29a1334513147851a04285c2144457b3e0810a37b826a19085250cdc0360cd857717282fd153c54e17b85131388aa20da43377de8f82042826a0cd84562e143377de83361468f822e0826a17b8be5133ce0e1b295690cddf7a3e08b762e0810a0b68dee09a803637c823e0908c821588bda34e8ab900ddf7a14783363e08dee042803608f8242133856100ddf7a0cd8f822dd8b8204282da37b851e197803614484da2ae8bda32043371978b890ccc3320cd44df001a26d0cddb8a0cd99ee63a43370cd911110fc066040843d114c02e02e444b4758cd225142bf0af9eae7aa8c9a76a42bf4699db63238cbe76e421f75692a675941bf6bf9af60e59add03fc81a01f884903dcbc6307408f0aa857608791a100bc08e00ba03227e89de03d82be8ec8b3903dc02e0a982bd023c02e023845e0af408f80c89fa2778246416a0d606f844900be03227a89de835905a369a28293c8452005808e33c80f63188cee3a0802e0a985b603f917d00be2828358452416a032005808e27a89de36980f63a0a4f233b8c6233c915a27e802e38189622f984de2c0967e45f9ec61b1863e1719b7235c86e28bd408f80ca4f22f2a0d64168f6a023445393ca0d615e84522a9457b93ca0d6456a03227e89ea277802e3f644df3038be5114ccf213742bf80ca4f22f2a2828fb905a005a0d68a08f8223986c266185b611482be598966e3978e5a3b19c0a5998d7e2f942bf8a0a0d616d862a52c865619495d658c8bde0af85c235f8579114e03227e89de11445b7484862a49b458710a8a95023cda68a080162829be2258808e7ee8a95023cc268a090b6208a4f245680160bf945a186808e022842e033883d15dc5766769e661de9e6d15dc576675877e79a45771dc8abd158df5653a455b37b852513ec10a1cf44d76959f5512dca82131449f5e983925e543f7729838675643f30fd83f10fecf821319f7a2c283f90edca7a0ed449b0dd9959102c40232b83920e18cba72944031008cca21e440378b8cbe75643ff7589e423299e510fec9120fd89c62ab8cc10fcde560fc9db10fdde560e4837674d43f30e19cb10fbca361c141ab27881aa18088ce183a37e13843eb42d860665343bf27e89ee278860295143bb7b1a3be43f897a7ed438b0a282924ca43336e283320ef438319a898e095435b6ec88f10d2c22628d8c3d0c7d4f23b68ec253d402708c8696135802618542e70b98ea50c1c00639541f707d857d0bfc49e00184b10b0ca22074429f07893c23ae93c509ac2a60ab8f81087c6d61b4417f31e8dc20e4838a6fb416326496de22f96ad02ccc7683d402f2be8be62904007001a3ae058400700b81620018e1a8f9400700b849a02c849a5eb80062a0802e0fc83f66faa3ed02ce0c25eb402f79c82c212680b200b8e4a0a7817e19940b305880062bd8b0a7d6839e41697920af801603c80b100bc2fe05880062bd8b0a0b09f5a126821e7fc826a173817e167802e665421f0589f5a0018b0a48982c2126821d0bfc1627d680062c292260b0849a289821f005821e0c79e2a6c5892225f42c30bf8306126816200182c22b5430707a81620bf82a6126807a0c142ff058849a39289520bf8e010c7c1620a9849a0738a650c1d7ae08686a10bfc69a38742ef17e85860e183966d842e338d9175058c1621268fa25eb42b72a188d60e5837e65641631268c6679c905a173817e058863a05a429f126912a173426b01b80f203888ea26d87a508bcb0e382417701082ee17a837e1b741371a682260d68b9103fc62218b968e225969d02fc5620b8831e23540b379687f678a9c7a8b199d1017c62218b9245001c006126817e173805e34280b27e1866502cc49a001817e173866213180b2017826a) (ReplayFast.packedGroup 6 0x26c046129a3c605483f9011c01206280da0018046026a3c625482a607f82f2165807a7de853208d86ea29e8a9508dc05679e418b01180da0018952062845e339418b8f1836e117a17d054c5021319f7a2a0823627083f20058dca32b40db1bf80461be86820a98b6e14085ca8f189c20fc9f7a0058e5a32b8dca5e04047026804617280da3e080061ba803a2398506196a15e05440db0aba3a6001a3ee0428a822a48aa214586760c18b9e34787aa1e7818a00e404701180da1bf80068e940db3e0800603686f507fd64a18a9609011c09a0118f8205a899a00181ea007a3da2c98cc60ba831507ac6f600581831a18a95011c03a1bf80060119f56060409b9068672099803a0b0809a90682660b081ea16f90aa05a899a07f84bd0b0c67216f80d907ac67216f803a42a81ea0b0809b7d5804602685b90b0c99a0058a960078c427faa3da2c9a19a8d5832d099c5be42a823b25484c62bd8b0a382a2222a5859d079c39229c41bb12da3ed02fda760e19a5d023ccb6007c01e09086fe0238c12129824200792ad023ca326fe401f09080c600782ee02398a6083917e0228d5d023c01e0bb823a09085ca4de812628c86ea1299fea84984ea3a1882220a82da355a5ea93181e6099a55e00487ce02f808e22285d617682c239f86e606e401f08e824228c8c12849801d0bbc242172969108ec24217289fa310821a42b88220f0823a403969202242db17da19a08a82da8c287f600c82aa39fa0b248d42db29a85f68c287f66c78e7d08ec23a09042c30b085d61789d0e32a9d110b0ce7e0df9cc632a9cc102fc0be25082f9090c2c20908c167ec8a322088e2a3a28d6a0b680160bf917e1b68a4e0e08d324958b310b6dfb212c98a50b0c2c209040eb04b882220580e9090c2fe3e042170488126353420f2088f81079c1e60aa8daa2d541fb62990b66ba96c5077c3be0fa41ab1108215063d0b25b180be34180421df876e67f418b365a03e24e41830d8809b2f5835e7db811a47d406f0268ec20474003321818a75881de083818a758826a0009e52215806e04b81a2061843692e99c501bc20e0009e52215818a758810286f8241000c20e00099c6062818675840030629d620778c32063800201b82a610f81020cfa406814a1be926867e10a40030b69c6e07e80a20629d6206a9cf20eb818e01b818230ca11a11c87621e89e420ff9e222b280021fb833d0b6c75606341fb06281aa06381fa1d59c6d07eda9a7589cf20eb8bb6060818e30c8b228fc8f628e68fbe0ff8c3906ac18e0629d620a9817a1e59a9a10782ed060c18a07e9a9a75881aa0639d6207e9a9a1d580f271b831279087b206041fb06382da67181fa01e83420c39e4271b80b68de81ea36a42db152818f063818a3e09d6209a820e0b6841e0bb8241056c12a20381590bbc0a210f855201981e68c488c684642db063820e0408f8275898669209f2a32495ea08c9bb2154824306199c508fc81a01fa131083c18e083a55e671420f15781fb0629d6106ac17267141830609e31063c18a0779d61062c2fe0318c85056c10a0678c8104ecb920da41333a58e1a87e40932458d2e0ab8bc62ae40872ff8c0600384b204c8c06086800e0568bc628e813227b8bbe301a0fa019807a08f808601f821a0248bba2ff81fa0e988fa1d48139056cf725eb413b0038bc658f99165eb81e22ad89b61f1413328e824601d8bc20248c062ee8bfe84c81fa6ac410f2598bba14f80827a740937e9809103ac23e1c240930248bc2301800e2eea18a2f18bfe2a084c622084b245f40938eb8c062ff8bbe2f08bc60248a3a03a813208f810e320413303a8c062ff8bba2ef8bc20038bc60ec809245f84922ea8aa228e81323a2880a35e842635082ca76f8ea643d86ba45584e27b0821a1ac8a2a0e7840604e9b567479d167099a66327830a063413b0df9be60839b8d04ccc062ff8bc602480bd043c9320df800903acc062ff80920059e3d02fdbf278f837e74840b32938419015c56614a8dda0e1979d000cb1e0008b6500fc50e5bd403b015803e3e0810a00e801e0ea86ae5eb405700f8f82584810a7ca91868e982ca0568c8217b851900fc01e0bf403b96c8e1a2899ff28bba17a8f68e4a3a1801e090803e00180b257a803a4f880be10688da01540bf042884a18380761c987e63978b9902cca2600180b21068a56042895618340b33928e1a8f6800657a8a2623687760f8810a18397b25ed83965ea403b3868a26007a3da39282422fd803a236a31200f800633f805604282ca18340570f8899a4d58ec251b403f2898e1a39d8f8237b810a212860e01d851a147854e0ea403b289817e106988600184c1007c03a042803e37b801e2128a36149805608fa1d2158405700e801e212803e28d8dee042851a015a3ee1588aa206a405700e801e1e18849007c03a042803e0078076147851a15386f900fc15e00ec0563e080c6343841a3a1899a0058592396803e155803900fcf820158d0e)) (q (ReplayFast.packedGroup 6 0xeac00e28643a7003a0710e8c00e497439700395510e3c00e457438700392550e0c00e445437f00396310dcc00e526436f00396d10d8c00e586435f00396c90d6c00e4ec4353003949d0d1c00e587434300396d90cec00e4ed433700396210ccc00e5b9432f00396e90c8c00e5c0431b00396f90c5c00e5bb431300397050c3c00e5b5430b00394390c1c00e55742ff00393ad0bec00e4f042f300393c50bbc00e4ee42eb003936d0b9c00e4ca42db00396690b1c00e58142c300393890afc00e598428f00395c909dc00e5734267003934d093c00e52b424300394a508ec00e52a4237003947908ac00e5284207003948507fc00e51841ef00394b107ac00e4bf41e700396f5076c00e59b41bb003966504ec00e589411b10b83c60dc98ed00ec00e0bf9fb206e89fa04e9f5a20a8f82206811a313a16e3469d721ca9f6e00e411b27e89ee2789ac20468c661a2413b20a8269046c9fa27b89e26b0811a3198139017c00e01785b506edf5a06e882a0578f82042819d06ec00e20a824e7d682fe37b418f00382c5060c62e000415f00382fd054e18a03a414b00384a25b440fb1aa85c22ce40eb00380ea07f8e4a076884503ac0ea07681e103ac1da03a80fa052869e16c800e211414b07b930103ac0ea076938d03ec0ea1c3921903ac00e03e8c8a03a85d207f8182054905a04b8076052815e06e9cae08184aa8e986220639d4906ec0ea0a1911d057c0ea163815d063c4fe3e0414b05281fe060815258a81773228c25052c18205483a207f818205480ea188962a0008bee07940fb03e80ea0a1937103ec0ea09f81ea03a814a36f8eca322a00e4c085a606e815205d86925228e260c880fa52d417703a86261a49489052c176063a00e05280e9063d05a80394c105dc176416818d081c49603a41eb07aa0aa07fc0ea12b81ef09f80e907ac1da4f641e70a193d9063c18e4f541db0a180e906ec28e03a418f09d80e9062ce360898a3a091807683e41830a480eb00380ea054828a4ea41770a0815103ac00e03a949609c93a903ad05a03a411718a800103ac00e04583225ac96be04b81b24ea8a268039616166a25a03a411700396be39296ba2898eba03ad6c26fe8e2a03a8115057c58a4f5415300396b60a193cd052c29252e40fb2e980f903bc00e17340e382e8afa2b0a491036c00e10440c70898ad1030d7923168c4e2c340bb11893f1010c00e030804202e80c60908e2a8eba02d031c00e03080ba0108e2a54ea02e30180c62bc82e68f040c700382a60ab8241010ca2a03680c2010a2223b4800e036a43a010c00e0108a3a38a8e8a03680c21689d022be821a85280c5036c04228e8e2a7408e8a2bea14a003804228e8e2a3a29d022be92563a980862bc40c70b28ea61ae8af1030df9201040bf00397ad02cc7d6210408f003808d010ca52003804200380161b696fa11497ae003869e023c62a59840433b1856d003c04202380c600386ea38780c291c405707e802301580b20089bd102cc1e63ff405716b81e676d40471678056011404301086f5011c52a08d8046036408f01086f9013c0be69b40473748565010c0c619b800d008c38e00040138e98999003c0128eb80120038022010801e629801606080221be404342d8011008c01242d801200380220498122208882a02380420018d0629d80461f0818e2df82aa05d91a1011e0b295780320a540430088012003808e04995be2a984a60ce92ae172804e17d8041008c012003808e01180222df8a96005402300c8a8e2a782aa0088aaa2ac8aa645191c633c800634180e247c833203386ea0f44047011801618a8ebe02c923e1728f3208a40b3005862a02c4047005804618a922e02ccb7e08a4047004800e02380164b48b7e53d82721d0401303b804674080120a9807a02c86ea1398a7a2a584ca08a40b33cc823a004c0ee740899a005814a011801203b899a02c801674086ea2a5a3be7b181ee73640ef0119d027d8a3a68fb80062a08a921bd89761728b962a585f61fd409b026849a65d409b0e1839264f40471bf85ca09a9d02004804602689c23e083f200581523968b7e8848cf5026c6fa1a0a3a5011c6fa14080ed004c0123ad809a011825605785ca1bf80120118256026815e1729f621bd40130629d0200481ea266414b06086f5004c046095809a740815e06283520048742081850a13c814a382418b026804609585ca221815f5e08ce62fb8001026c046026815e0628256270801632d9f7a0bc8b5232b418b057809a0a980460958cb601e9f7a14c818a13986ea0ed418b16785662d482f1057c1ba026c09a36f8046095815e8fb851658f816b11282bd057c15e026c09a36f8046095899a0058eba062864a4b482f21a08b7e23994f6194874219185aa16f8169062c01e3a18c4228e8d8a8f688fe92a8e8e27c8b2e31f8a9a076409b7408046095809a24d8dbe8e9899a3ae801620d864a4b48b7e53d865623986ea19e816a59285960bc40db0e19d3d) (ReplayFast.packedGroup 6 0x39283dd096c28a058425705683c908fc1620a28141078c1e208bc28605841e3803820609c8161062c7da08f407301c818906bce1a03c41630b081ae05880f20b08a4a3928e1a4be9392416848e4e884ba4e94163058910e0b081e2050801e41685b28bb93a64e886321aa9396352936a18b822d078c2920b041bb12380f106bc292050c4f60af40f3078828603c41130f4901103cc0f209581ba007819e06b81160c840f3044825a0498a3603c83a211180f208683a28cf8141096c25606e801e0c8862a09d84a6116834e727411303c82560e88a36086812204981120a5425703c81e20a281c2095423f0f5886508ed0b2156422f1208635044c11209842230078a95080cbe210241fb3718051074c01e0fa409b026805104dc70e04d410f275810d023c01e02341c31c383c503ec7ea03e40f700780f506fc01e11341b70078f6906bc01e0e941ab0079f19067c01e309419b0078aa5064c01e56f418f007a0f1062c7621ce40eb1ee80e9061c7be03a417b2e380e905cc9ae03a416f26f80e9058c29a0b0415b23a80e9055cd3e8ea414f23780e9046c40200040ff09f8272051408332b8002757837a73b40231219931002e39a2598082002924a21980ea008847e0dd8162617402327b89ea60d983a1db8d75007ccb60578a3a0078e8e3e0810a0b8401f0088cb61238a3a03f988e00783cd03fc0221238a3a38d8e8a2be81d203f402332d848e0578a3a00598a6623802206a8e363a28afa15080fd043c9e67d68831015c01601540771f080ea043811a01d996d046c76e1df9969043c7c203a9d9265c877276140f3078832609c8239037c00600e91860fb40db1888051032c3f64a840c323480e9029c2720a1824e0dc81ee0d4899e08a4043010818605b9a79010d8c605e997900dcd7a0058e868eb815e07e402f0a28359005c0161238041005ca2a005828a00d4017005802e023c0ca023402f00b80a643f831e09040a709280bd017c3b20c6403700b82f20bb8ebe0be4033093827a0be402f010802e82c8032029402f030804224f8036170801600b8b8e242850203684de0c0870e01740db0578f160f982d246e402f030804200d85c200b8da600580da03c80de1b683860a2838103ce3ae05780420f982d29738d22208810d036c0c203a80d6036875a06340db030804200d85c237e8dfe14084de975815e0f940c30368041029cda603ca0b226f80c20b280a5043c8f22d28259037ccea2e1403701080de005805e0108b160438b8637d8cea00d410f01080be0438c5a85b89fa2778b166338962097824602d8102377410f3828d7e08b8c4e31c40df1c392023168da63138d3a2c1822d032c62218b969d023c08e0c6409f6b1817a76740933e08bbe2f08a922a0809227f409737b8f8204280860278a3a0328095027c09e36d80520218dee3e0810a03291767d5818e0618c8218a862e06f82020b040cb02180be3e080ca5848949032cf8202180be1a583b9009c21a04285260498025027c08637b8f82042826a0198552149809e08980be009cbae1a5802605381a218181ad027cf821548a360218dee0428097158821a02f408737b8f820428a261838a5e257819e8f884563a94077760877a7644053057805101acae67da4053014806a2bf882a03f8192014806a124882a025406b0648052208809e043806a0379d5603a8096014810e7579b6e65980ca2088c260218c222be9d6a046812a01d87466bd411b04082b9043c8222ba8d0203fcc220218c25027c052208807a2c0812a0278d02308810e055409f014882201e812a2c0806a037983203a8156025c8ea05c40530149832061849d014c052000809604682ba0619f7a014833e064823e037822203a4097014807a064810a8f98a3606282261cf405336d81863e0805243682b9014c1923e080fe0e280ea0378db670c809e0428dee0148076056405303a80d26bd80966db80523e080023618f3a3d18c4a3c781c292d81b66be9d420668aee34d83567598b228d282de0e783da14890768c7438b36d9c32025809e0009b6e0148f8204287620e2812a01d9af63618f4a3c391950e2c192088c8de16b411b659837a651406b01a838a0619796046881e208800236d837a01e9946062822613e418b0428222158411b5e5811a0008db60dea3e6651411b30980860628c2242d8b02046438b0e28e1a1d28e4a8f6a3120ae438b00594d10dae3ea03a417300585ae674805605c833e6a940df65980de75740db0368e4a0e2419306483690e2c38a0e582864cf40df1de9d55036c0de036436b11b9d59064c19206199bd088c22208984b60da406b1f0806a03a43eb0bc862a0b043df09c82050f5c75203a41832fb81810f4c9b603a43cb7fb80e90f1c69e16c43032e3979236989be97580c235f83022a48c7100fe0ca03a400f003803d0f0c00e103438b0038389072c00e072416300381610a7c00e0a743bf00386110edc00e69a43b3003856d051c00e05143af003a10d))) (q (q (ReplayFast.packedGroup 6 0x8281fa012800a056804629182d23be81fe00181ea034801a24f822a122871665f8d9a763404b056804629182d207a89a200a89aa0348f5207b8a161fc8f8d011c00a0b48a4a006804609c905a05140474018fe6056874e0b481ea119a2ee08a404317789d100ac00a0dc822a28387161ff892600783a9006c00a0058a2629789567e182560b4820a0a8805200a81c60538006010801a01e860e081404300280160a88052007905a8bb8a2604a8106042824608184fe142804602986da0be402b002801628982564168a5e007804a0138956396862a02f8246073812a00a81029598042038850a021404f0968015012c01e005905a0b4806d00ec2aa02d82f610c99f22b8a2c9009c242004c00a005835e04f81e5002c15e013800a00481e20028055008c2820a281e9002c48600888be013800a05f807a032810a007801205e82c65849cba05081d276540230138012002817a007802201f8026042961272e82c605081d2009804e004800a05e810a0b1802201f80be72e818a58484222d08812209826a04684860079d966109c3e75e82e227f889a7518e9a14e81f658e862e0d1402701380120028486009402301380120028486008802702080ca0808cce76d4023002804e121801201d8066039817a09a810a5849cba0b184220b6802201281a62cd4023013801201d80ae076801676a9db632e809d002c486004804e20a807600282268f0802602b803a0138486004882a01d802602a80a2002a3c20e7801e09e88be0089b767609a724309c36018806a8c340270138486004882a01d8066002810a0668026012403b03a895e08e4027246800a089882e07782b9002c04e004808a0138486004882a01d881620b818e066819200781b606f8b0200289ce08783020868169004c15e00480260139f86121804e00585ae76788c20234013009801206b80160138092048803a04982c2270409300480578eb80f100ec1ae005804e0489612270401306b801603680067de8011009c0920098a3606b80568eb81ae0158af600e801601389c220c812258483560268422135409300981ae005804e0369f7a0378999009c026024815e03d804e03180962bd810e0d58a3602682b9031c10a03d8486013822e0258af604d8525024c0920579f7a3e040930578aea066819208581aa205882e20a88be01380be03182ca02492160b7a39a2598185009c04e121815e60e802645f80ca0a98af606381920c0402700980f72ba80f5009c2ae121804e057983a0079d962fb802604741db0f480e9050c23205040f307680f1096c25a03c42d732282d5002cc8a002403f00f80f10c8cc8a23e425709580f1037c0de03c403700d80f1023c5d202341c307081410c7c5d21d043030d281410b8cfa60504027009814103ec0fa03c403b00e80f1052cc8a052405701580f10b7c5f20504013174801103dcc8a03d429f322829d0b6c76a050413704d81410b4ce4a03c41bf32281bd06dcc8a06d42cb22781410b1c5d211542c3174a3ed067cc8a06742bf8988141066cc8a06642bb1cc81410add0fe05041933228191063cc8a06342b3252814106acc8a06a429b174a48d0a5e21a050427b322a1f909dd12a03c426f03c9aea05042638fe814108ee3e2050422717490b5088c69205042172b68141083cc8a12941c734380f1053cd0a03c412731580f1048cd1e03c40db34180f102fc226050409b1368141013c09a057882209a804e0ca80bd026c09a057882209a804e04880da04b81c608541230538126048815e208826a95980a20a5809a2088e1a03c8142045801e047409b089804e390809a8f841d32fb811d05ac62a04740db014801e05080da18a81ee09c81d1045cbee045409b25a9bb1013c15e013820e0428239013d0a2208804e02680da050822638f8e426ec409b013809a38f805205a82220539bb20348226074422338f80526ec8226086822105ac04e0268052098814e0348e42074404f208812208ea39a05a812208ea39a2088366020804e215a4b9013c822048836609a81260a5826e386814e23280f22d38486416946e013426f0488366208826300589c108ec23a08342331a5823210e826d097c28611a42534c4827e0bb421f094821e3358cb2791411f04783b508fc69e05041330578131001c00603c41fb0d682720d4413365881fa08f999600799b200581320dd994108fd96208f9995096ce4a0ed40c7031814108fc392669415b05680f1068dec62589012005823e06842530879e2e3299e3508fc2b20ab9f0a05085e608f85da1759cc508fc2b20ab9f0a0508766179422f60e98423259845082c74a03c42070828006095874a05983e21cd80d20ad80668f5a565038c01e038416b05a8d1603c41e334980f1076ce1a01541cb28983c905ec25234680f1050c14208f416305e80f1050d05a08b81e2096825e0b6814228981620f48a5d058c0f205882c61668d9e072821209c81b204b8205072c1ca00781d9097c1620968142) (ReplayFast.packedGroup 6 0x26580662818dae4109052004803e0df80c60c1403f00c868e019822284886aa84a8c6e215804500ec01200d803e013803a09381ea289822208d859a36780e206c82bd00fe2ee00c8012289836a010824e0cb812e58a81b200f8311010ca260da805201580d2010822a58a8315015c1ea58a82f1010c032015806e02b84d206c8d3e04ba3aa07b403b00c804e09381ea01089aa0f4803a03580be05581ed013c01204b962a80381b200d81d600c804e0c4803e0cb404f00c804e0bc80d60ce404f00c80d202b83361668d9e0384043007803209381ea0e3801207b80de389804200e80d600d404300c8a167ef8d928ca8d6e1c48d3e2cc806639990f243a8ffa02a80421fe404b09c82f9004c012404802f0f4800a7e1401300c801600080120c680260d0838635586ae0a380ba2f89d01004c032005800200b80120a282f200c80660a2821a2818a3a09181a21ab82fa0998dae85680b1004c032281806600480160ef82820938dae265904241480c60c24013004a00e0088241004c28200440431f480f900fc09203b403b09c822900dc0c2072403300e8036013803e58a803600c403f040803700d82920a1808d00dc03600e828658a803d00dc27e0a1803500ec0420a18039010c04a023905a012808e0208042018a2ee022406304b81b200e8dea3e2894e070404b0a48039010c03a09f8035001c0e6001403b00c804a021905a01f804a803803a166807500ed05a03c807e04ba2ee80381b2022a25a01d403301c828a012400300e8032024800200981e60399dfa80386ed000c0320248e4e02d9dfa1b3800100eca1601a803a36b9046426903e00c809203980ca9098dd277e403b0a4800d00cc01a393803a018802609880320108a1601a8dae90c903d00cce4e00e806200c8025010c28208a403b00e80a203d810500ec01a03f804200e8d4a0798986029403b03f801a003803a0cc8996029c62a036403b28585825208a2e075817201b803a36b80a641040433898a160249e6239990de43c904a010806a9088a0236b8982520832d03dc39e0274063024821a8fd806203d82922728d4a35940f703f80f5018c0fe024821a8fd8062079833235280f702d9eb9018c0a2024806628580f6411909a0188c320ac410718a85ad03dcdae00340430a3804209082720bb40431a386ae01980f60d09e766228041040c04a021c27202140ff0578502039809503ec0c205440070458005002c00600282d503dc006002832102cc0b200140f3002814a00140ef200800503ac29e00140e7002819e00140e30848005037c00a0eb8005036d29200140d756c8005033c00a5c840cb1518005031e01a00140bf1e0800502ecc3600140b7002817600140af3f8800502ad95200140a722d8005028c486001409f0838005026cbf200140932fa8005023c00a4f9408b00293e1021c00a0dc408300293ed01fc00a0db4077002836101cc00a0d7406f228800501ac8aa001406722c8005018cce200140572d38005014ceba001404f002830d012c00a0bf403f00293f100dc00a4c1402b11d8005006c00a001819e060400700a828a0028b2600d800600a801a014808e09c8296090401b00d8006006833200ee42e009401b247803600181e6006802a06e878e00e86ee0e580ee033813100ec036001802607981f21aaa12a0e58dba006802a03385aa04c84ee140857e2b18d5200e84162be8f81006c00600f803600681e60138025006c04a00f8036001839611e815e00a80ce00682a265f404f002803606e800600f831a0d78bf60138332006a00e0ad813a1bb808e065404f0758a2e00d800600f89b28a38025012cda605b8162381404778f829a1a9403f0a2802900dc28600ac00a00f802a011827609980fa0ba829619382fe00d88ae06e839a0bc404700a821a8fd800a00d803e0bf8a0600688ae0be899628f904241481ba0bc833a01182ea4d682e500fc29200dc02a001801a00f8036012937e09d82964d7831e4cf82ce71ea35a97599d2035816d012c03e03e802900fc03e011e00e00a403f001803e06e942100fc02a00f823e001941e4df8d9e1bb82ee00a821a15ca3f6502403f001941e4df8d9e1bb82ee44c802a068803e15c8b6a502403f0ad802b00182520a4828207a4007002801a29282d2289800683a804600a814606e803e2239e3e013826e189804a50b404f011801a00182d200a803e223820a05987366b1404b00682d2292802a06e931e04f80b900ac00a289800683a82d2292801a03f8a26001a0ea0b4828609389a60128046289800683a82d20f489aa00a404b2898006296404700280060b4820a006804601294ca00f88a60348c2e68494da01c9e7d012c272011c00a289800683a82d20828a4a006930a4f7813e50040070b4820a292801a0118006012930a04f905a5004007002804600182d2082827e532404700280060b4825e011815a0b4905a012931a06e931e267872d012c286001404709f800700282d20f082d2)) (q (ReplayFast.packedGroup 3 0x4007005812d000c002003801e001805d000d05a000400f008809e00c800e000905a008828e00a80e6004831a024893e0cc8da602580ce01e853600c80e6762871605b809635f8a8a15a40230008da608e401700c81b203b8035004df92000400f0ad8021000c00e092800200480160168025005c2820034013003828200c80022f8801201b800e09280268ea8d3e705a2ee09c8339004c002003828228e800e09280120da8025000c03200e800e0008a4a04f827203a400300c800e0928016000872100ec04a003c03a003803a00f81ea0a2802500fc0320058002007831a) (ReplayFast.packedGroup 1 0x2802e29640030048002005a42e003801a00140230448015006c09a00c400f0039415000c2860004017000800e0a4852d004c11e003c01a))))) (ReplayFast.packedGroup 0 0x1e00880162898002))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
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
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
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
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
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
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3069:=zu 59 0 [63,51,43] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  intro h8 h16 h22 h70 h72 h76 h78 h84 h90 h94 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28479 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 38 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1181,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨(R Z1966 u6 6),(zp false [20,23] [40] 1 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2763,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (R (zp true [11,19] [16] 1 0 (by decide)) u76 76) u84 84),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u90 Z1348 90),(zp true [14,59,61] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u72 72),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2878,(zp false [20,30,39] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z576 16),(zp true [26,35] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1509,(zp true [22,59,61] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3098,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3098,Z3098⟩⟩,⟨⟨Z991,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z991,Z991⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [31,55,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 47 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1197,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1197,Z1197⟩,⟨Z2020,(zp false [23,53] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2811 u63 63),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z340,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),Z340,Z340⟩,⟨Z1378,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1378,Z1378⟩,⟨Z2206,(zp false [3,20,27] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2947,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [28,59] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1577,(zp true [26,47,55] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,17,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u127 bk109.2.2.2.2.1 127),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩,⟨⟨Z1008,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),Z1008,Z1008⟩,⟨Z1781,(zp true [37,38,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 54 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1216 22),(zp true [14,26,55] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2053 8),(R (zp false [33,63] [40] 1 0 (by decide)) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u127 Z2833 127),(zp false [18,30,53] [] 0 0 (by decide)),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [14,59] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1413,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1413,Z1413⟩,⟨Z2242,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,⟨(R u90 Z2988 90),(zp false [23,33,39] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u127 Z1607 127),(zp true [28,37,47] [] 0 0 (by decide)),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R Z3205 u128 128),(zp false [33,51,57] [] 0 0 (by decide)),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u22 Z1102 22),(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1858,(zp true [47,59,61] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2665,(R (zp false [17,23,63] [] 0 0 (by decide)) u128 128),Z2665,Z2665⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1276 u26 26),(zp true [14,35,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2069 8),(zp false [3,6,54] [] 0 0 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2854,(zp false [20,24,54] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),(zp true [22,28,47] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3057,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3057,Z3057⟩⟩,⟨⟨(R u90 Z929 90),(zp true [41,59] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1629,(zp true [31,35,61] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨Z1159,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨Z1886,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 41 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1185,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1185,Z1185⟩,⟨(R u70 Z1976 70),(zp false [20,30] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2774,(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),Z2774,Z2774⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2887 u128 128),(R (zp false [20,30,63] [] 0 0 (by decide)) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z589,(zp true [28,31] [16] 1 0 (by decide)),Z589,Z589⟩,⟨(R Z1515 u94 94),(zp true [26,28,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3102,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨Z996,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z996,Z996⟩,⟨Z1731,(zp true [35,37,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2574,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2574,Z2574⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1202 22),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2026,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2026,Z2026⟩,⟨Z2816,(zp false [18,27,53] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z344,(zp true [14,26] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1388,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1388,Z1388⟩,⟨(R u43 Z2225 43),(zp false [3,20,39] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2970 u26 26),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z750,(zp true [31,38] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1584,(zp true [26,59,61] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2456,(zp false [6,18,20] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3160,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3160,Z3160⟩⟩,⟨⟨Z1068,(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),Z1068,Z1068⟩,⟨bk107.1.1.2.1.2.2,(zp true [37,47,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2646,(zp false [17,20,30] [] 0 0 (by decide)),Z2646,Z2646⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 55 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u8 Z1220 8),(zp true [14,28,61] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2057,(zp false [53,57] [40] 1 0 (by decide)),Z2057,Z2057⟩,⟨Z2842,(R (zp false [18,51,63] [] 0 0 (by decide)) u128 128),Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1421,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1421,Z1421⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,24,63] [] 0 0 (by decide)) u128 128),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u90 Z2992 90),(zp false [23,39,51] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(zp true [37,38] [32] 0 1 (by decide)),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u127 Z1611 127),(zp true [28,41,47] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R Z3209 u94 94),(zp false [39,51,54] [] 0 0 (by decide)),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u22 Z1110 22),(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1869,(zp false [3,20] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2675,(zp false [17,24,51] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 59 4 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1283 90),(zp true [14,37,55] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2080,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,⟨Z2858,(zp false [20,27,51] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z503 78),(zp true [22,35] [32] 0 1 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1466,(zp true [22,31,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,(R (zp false [24,30,63] [] 0 0 (by decide)) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z957,(zp true [47,61] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1638,(zp true [31,37,59] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨bk49.1.2.2.2.1,(zp false [6,53,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 63 0 [59,55,47] (by decide))⟩,⟨⟨Z1163,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨Z1890,(zp false [17,23] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1189,(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),Z1189,Z1189⟩,⟨(R u70 Z1985 70),(zp false [20,53] [40] 1 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2783 u86 86),(zp false [18,20,30] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1360,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨Z2175,(zp false [3,18,30] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R Z2891 u128 128),(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [28,37] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u22 Z1521 22),(zp true [26,31,41] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk109.2.2.1.1.2,(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨bk45.2.2.2.1.2.2,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z1000,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),Z1000,Z1000⟩,⟨Z1755,(zp true [35,38,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1206,(zp true [14,22,31] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R Z2043 u111 111),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2821 127),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z349 u72 72),(zp true [14,31] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1395,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1395,Z1395⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,23,27] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u90 Z2976 90),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(zp true [31,55] [32] 0 1 (by decide)),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1599,(zp true [28,31,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨Z3176,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u94 94) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R Z1090 u86 86),(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1837,(zp true [38,47,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2650,(zp false [17,20,54] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R Z1249 u84 84) u86 86),(zp true [14,31,41] [] 0 0 (by decide)),(R (R Z1249 u84 84) u86 86),(R (R Z1249 u84 84) u86 86)⟩,⟨Z2061,(zp false [3,6,18] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2846,(zp false [20,23,30] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1431,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [23,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [37,61] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1615,(zp true [28,55,59] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.1.1.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u127 Z3255 127),(zp false [51,53,54] [] 0 0 (by decide)),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1149,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1149,Z1149⟩,⟨Z1876,(zp false [3,39] [46] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2679 u84 84),(zp false [17,27,39] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(zb 61 1 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1306,(zp true [14,38,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2087,(zp false [3,17,20] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2864,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2864,Z2864⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [22,47] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1471,(zp true [22,38,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.2.1.2,(zp false [3,30,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3074,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩,⟨⟨Z962,(zp true [55,61] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u16 Z1645 16),(zp true [31,38,59] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z1168,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1168,Z1168⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [17,29] [46] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(R (zp false [17,30,63] [] 0 0 (by decide)) u128 128),Z2734,Z2734⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 44 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1193,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1193,Z1193⟩,⟨Z1990,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1990,Z1990⟩,⟨Z2787,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z308 8),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1368,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1368,Z1368⟩,⟨Z2201,(zp false [3,18,54] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2916,(zp false [20,53,54] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [28,47] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1572,(zp true [26,31,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.1.2,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z1004,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z1004,Z1004⟩,⟨Z1772,(zp true [35,55,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1210,(zp true [14,22,61] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨(R Z2048 u111 111),(R (R (zp false [29,63] [40] 1 0 (by decide)) u94 94) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 Z2828 127),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u8 Z359 8),(zp true [14,41] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1408,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1408,Z1408⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2983,(zp false [23,30,33] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(zp true [31,61] [32] 0 1 (by decide)),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1603,(zp true [28,35,38] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3182,(zp false [30,39,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u22 Z1096 22),(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1850,(zp true [41,55,61] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2654,(zp false [17,23,30] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 57 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(zp true [14,31,61] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2065 8),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2850,(zp false [20,23,57] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z459,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z459,Z459⟩,⟨(R Z1435 u26 26),(zp true [22,26,28] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u128 128),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [23,53,57] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [38,59] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1619,(zp true [31,35,41] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (zp false [51,57,63] [] 0 0 (by decide)) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1153,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1153,Z1153⟩,⟨Z1882,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1882,Z1882⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,27,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(zb 61 4 (by decide)),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1341 90),(zp true [14,47,59] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2097 u72 72),(zp false [3,17,30] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2870,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z2870,Z2870⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [22,61] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1504,(zp true [22,47,59] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk109.1.2.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3087,(R (zp false [27,51,63] [] 0 0 (by decide)) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R Z985 u84 84),(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [31,47,55] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨Z1177,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z1949,(zp false [17,53] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨(R u22 Z2750 22),(R (zp false [17,39,63] [] 0 0 (by decide)) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1182,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨(R Z1967 u6 6),(zp false [20,24] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2768,(zp false [17,53,54] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u90 Z1349 90),(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2102,(zp false [3,17,54] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨Z2879,(zp false [20,30,51] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u16 Z577 16),(zp true [26,38] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1510,(zp true [26,28,31] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.2.2.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3099 u128 128),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z992,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 47 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1199,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1199,Z1199⟩,⟨Z2021,(zp false [23,54] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2812 u63 63),(zp false [18,24,51] [] 0 0 (by decide)),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z341,(R (zp true [11,61] [16] 1 0 (by decide)) u76 76),Z341,Z341⟩,⟨Z1383,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1383,Z1383⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2952,(zp false [23,24,53] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [28,61] [16] 1 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1578,(zp true [26,47,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1009,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),Z1009,Z1009⟩,⟨Z1782,(zp true [37,41,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2626,(zp false [17,20,24] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 54 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 (R u8 Z1217 8) 22),(zp true [14,28,31] [] 0 0 (by decide)),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2054,(zp false [39,53] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2836,(zp false [18,39,51] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [14,61] [32] 0 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1418,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2989,(zp false [23,33,51] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [35,55] [32] 0 1 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u127 Z1608 127),(zp true [28,38,47] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,27,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [33,51,63] [] 0 0 (by decide)) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u22 Z1104 22),(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1859,(zp true [55,59,61] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2666,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2666,Z2666⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 59 2 (by decide)),Z139,Z139⟩,⟨(R Z1278 u26 26),(zp true [14,35,61] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2076,(zp false [3,6,57] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2855,(R (zp false [20,24,63] [] 0 0 (by decide)) u128 128),Z2855,Z2855⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1446,(zp true [22,31,38] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3061,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(zp true [47,55] [16] 1 0 (by decide)),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1630,(zp true [31,37,41] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,39,63] [] 0 0 (by decide)) u128 128),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨Z1160,(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨Z1887,(zp false [9,53] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1186,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1186,Z1186⟩,⟨(R u70 Z1979 70),(zp false [20,33] [40] 1 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2777,(zp false [18,20,23] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,18,24] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2888 u128 128),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1516 u94 94),(zp true [26,31,35] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3103 u128 128),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z997,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z997,Z997⟩,⟨Z1742,(zp true [35,37,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨Z2575,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2575,Z2575⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 48 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1203 22),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2032,(zp false [27,53] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2817,(zp false [18,27,57] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z346,(zp true [14,26] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1391,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1391,Z1391⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z2971 u26 26),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z764,(zp true [31,47] [16] 1 0 (by decide)),Z764,Z764⟩,⟨Z1586,(zp true [28,31,35] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R (R Z2482 u111 111) u128 128),(zp false [6,18,24] [] 0 0 (by decide)),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3169,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3169,Z3169⟩⟩,⟨⟨Z1082,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1082,Z1082⟩,⟨bk107.1.1.2.2.1.2,(zp true [37,55,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2647,(zp false [17,20,39] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 55 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u8 Z1221 8),(zp true [14,31,35] [] 0 0 (by decide)),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2058 8),(R (zp false [53,63] [40] 1 0 (by decide)) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2843,(R (zp false [18,53,63] [] 0 0 (by decide)) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1422,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2993,(zp false [23,39,53] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [37,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1612,(zp true [28,47,55] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R (R Z3210 u94 94) u128 128),(R (zp false [39,51,63] [] 0 0 (by decide)) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u22 Z1113 22),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1870,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1870,Z1870⟩,⟨(R Z2676 u84 84),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(m.conC 0 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1286 90),(zp true [14,37,61] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2081,(zp false [3,9,39] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2859,(zp false [20,27,53] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [22,37] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1467,(zp true [22,31,61] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3069,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3069,Z3069⟩⟩,⟨⟨Z958,(zp true [47,61] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u16 Z1639 16),(zp true [31,37,61] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [6,57,63] [] 0 0 (by decide)) u128 128),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 63 0 [59,55,31] (by decide))⟩,⟨⟨Z1164,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨bk45.1.1.2.2.1,(zp false [17,27] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,30,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 33 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1190,(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨(R u70 Z1987 70),(zp false [20,54] [40] 1 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2784 u86 86),(zp false [18,20,39] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1361,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1361,Z1361⟩,⟨Z2176,(zp false [3,18,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R Z2892 u128 128),(zp false [20,51,53] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [28,38] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(zp true [26,31,47] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,53,57] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨bk45.2.2.2.1.1,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1001,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),Z1001,Z1001⟩,⟨Z1756,(zp true [35,41,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.1.1.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 51 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u8 Z1207 8),(zp true [14,22,37] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2044 u111 111),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 Z2822 127),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z350 u72 72),(zp true [14,35] [32] 0 1 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1397,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2978,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(zp true [31,59] [16] 1 0 (by decide)),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1600,(zp true [28,31,55] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,20,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3179,(zp false [30,33,39] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R Z1091 u86 86),(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1838,(zp true [38,55,59] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨Z2651,(zp false [17,20,57] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 56 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R (R Z1250 u72 72) u84 84) u86 86),(zp true [14,31,47] [] 0 0 (by decide)),(R (R (R Z1250 u72 72) u84 84) u86 86),(R (R (R Z1250 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2062 8),(zp false [3,6,20] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2847,(zp false [20,23,39] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1432,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1432,Z1432⟩,⟨bk43.2.2.1.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [23,51,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [38,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u127 Z1616 127),(zp true [28,55,61] [] 0 0 (by decide)),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(zp false [51,53,57] [] 0 0 (by decide)),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1150,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),Z1150,Z1150⟩,⟨Z1879,(zp false [3,53] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2680 u84 84),(zp false [17,27,51] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(m.conC 7 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1335 90),(zp true [14,38,61] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2089,(zp false [3,17,23] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2866,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2866,Z2866⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [22,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1477,(zp true [22,38,61] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,30,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3075,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z980,(zp true [59,61] [16] 1 0 (by decide)),Z980,Z980⟩,⟨Z1647,(zp true [31,41,47] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1173,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1173,Z1173⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,33] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u22 Z2743 22),(zp false [17,33,39] [] 0 0 (by decide)),(R u22 Z2743 22),(R u22 Z2743 22)⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1194,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1194,Z1194⟩,⟨Z1996,(zp false [23,33] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2797,(zp false [18,23,39] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z309 8),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1369,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1369,Z1369⟩,⟨Z2202,(zp false [3,18,57] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [28,55] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1573,(zp true [26,37,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z1005,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u76 76) u84 84),Z1005,Z1005⟩,⟨Z1778,(zp true [35,55,61] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 53 1 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u8 Z1211 8),(zp true [14,26,28] [] 0 0 (by decide)),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2049,(R (R (zp false [29,63] [46] 0 0 (by decide)) u94 94) u128 128),Z2049,Z2049⟩,⟨(R u127 Z2830 127),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u8 Z360 8),(zp true [14,47] [16] 1 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1410,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1410,Z1410⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2984,(zp false [23,30,51] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R u16 Z783 16),(zp true [35,37] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1604,(zp true [28,35,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3184,(R (zp false [30,39,63] [] 0 0 (by decide)) u128 128),Z3184,Z3184⟩⟩,⟨⟨(R u22 Z1097 22),(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1851,(zp true [41,59,61] [] 0 0 (by decide)),Z1851,Z1851⟩,⟨Z2659,(zp false [17,23,39] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 21 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 57 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1254,(zp true [14,35,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2066,(zp false [3,6,30] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2851,(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),Z2851,Z2851⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1436 u26 26),(zp true [22,26,31] [] 0 0 (by decide)),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(R (zp false [23,53,63] [] 0 0 (by decide)) u128 128),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨Z883,(zp true [38,61] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1625,(zp true [31,35,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.1.1,(zp false [6,33,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (zp false [53,54,63] [] 0 0 (by decide)) u128 128),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z1154,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1154,Z1154⟩,⟨Z1883,(zp false [6,53] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u128 128),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(m.conC 6 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1342 90),(zp true [14,47,61] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2098 u72 72),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2872,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,61] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1505,(zp true [22,47,61] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk109.1.2.1.1.2,(zp false [3,33,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3092,(zp false [27,53,57] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(zp true [31,47,59] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1178,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z1955,(R (zp false [17,63] [40] 1 0 (by decide)) u128 128),Z1955,Z1955⟩,⟨(R u22 Z2754 22),(zp false [17,51,53] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(zb 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1183,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨(R Z1969 u6 6),(zp false [20,27] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2771,(zp false [17,53,57] [] 0 0 (by decide)),Z2771,Z2771⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u90 Z1353 90),(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2882,(zp false [20,30,53] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z582 16),(zp true [26,47] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1513 u94 94),(zp true [26,28,47] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3100 u128 128),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z993,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z993,Z993⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [35,37,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1200,Z1200⟩,⟨Z2022,(R (zp false [23,63] [40] 1 0 (by decide)) u128 128),Z2022,Z2022⟩,⟨(R Z2813 u63 63),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z342,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),Z342,Z342⟩,⟨Z1385,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1385,Z1385⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2958,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z724,(zp true [28,61] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1580,(zp true [26,47,61] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨Z2435,(zp false [6,17,51] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨bk109.2.2.1.2.1,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1014,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),Z1014,Z1014⟩,⟨Z1784,(zp true [37,47,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2628,(zp false [17,20,27] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u8 Z1218 8),(zp true [14,28,35] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2055,(R (zp false [39,63] [40] 0 0 (by decide)) u128 128),Z2055,Z2055⟩,⟨Z2840,(zp false [18,51,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [19,22] [16] 1 0 (by decide)) u84 84),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1419,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1419,Z1419⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,24,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u90 Z2990 90),(zp false [23,33,53] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [35,59] [32] 0 1 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1609,(zp true [28,38,55] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,27,63] [] 0 0 (by decide)) u128 128),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u22 Z1106 22),(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1862,(zp false [20] [40,46] 1 0 (by decide)),Z1862,Z1862⟩,⟨Z2668,(zp false [17,24,30] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 8 (by decide)),Z141,Z141⟩,⟨(R Z1279 u26 26),(zp true [14,37,38] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2077,(zp false [3,9,17] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2856,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z492 78),(zp true [22,28] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1452 90),(zp true [22,31,47] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3063,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3063,Z3063⟩⟩,⟨⟨Z936,(zp true [47,55] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u16 Z1633 16),(zp true [31,37,47] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 63 0 [61,55,31] (by decide))⟩,⟨⟨Z1161,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨Z1888,(R (zp false [9,63] [40] 1 0 (by decide)) u128 128),Z1888,Z1888⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1187,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Z1187,Z1187⟩,⟨(R u70 Z1982 70),(zp false [20,39] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2781,(zp false [18,20,27] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,18,27] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2889,(zp false [20,39,53] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [28,35] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1517 u94 94),(zp true [26,31,37] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.2.1.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R Z3104 u128 128),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z998,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨Z1752,(zp true [35,37,61] [] 0 0 (by decide)),Z1752,Z1752⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u22 (R u8 Z1204 8) 22),(zp true [14,22,26] [] 0 0 (by decide)),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2038,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2038,Z2038⟩,⟨(R u127 Z2818 127),(R (zp false [18,27,63] [] 0 0 (by decide)) u128 128),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z347 u72 72),(zp true [14,28] [32] 0 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1393,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1393,Z1393⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z2972 u26 26),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z767,(zp true [31,47] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1589,(zp true [28,31,37] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R (R Z2483 u80 80) u111 111),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3171,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u94 94) u128 128),Z3171,Z3171⟩⟩,⟨⟨Z1083,(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),Z1083,Z1083⟩,⟨bk107.1.1.2.2.1.1,(zp true [37,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2648,(zp false [17,20,51] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 55 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1236,(zp true [14,31,37] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨(R u8 Z2059 8),(R (zp false [57,63] [40] 1 0 (by decide)) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2844,(zp false [20,23,27] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z406,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),Z406,Z406⟩,⟨Z1423,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,27,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2999,(zp false [23,39,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [37,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u127 Z1613 127),(zp true [28,47,59] [] 0 0 (by decide)),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u127 Z3248 127),(zp false [39,53,54] [] 0 0 (by decide)),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z1873,(zp false [3,39] [40] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2677 u84 84),(zp false [17,27,30] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z161,(m.conC 1 (by decide)),Z161,Z161⟩,⟨(R u90 Z1287 90),(zp true [14,38,41] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2083,(zp false [3,9,53] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2860,(zp false [20,27,57] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨(R u90 Z505 90),(zp true [22,38] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1468,(zp true [22,37,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3070,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨Z959,(zp true [55,59] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R u16 Z1641 16),(zp true [31,38,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨Z1166,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1166,Z1166⟩,⟨bk109.1.1.2.1.1,(R (zp false [17,29] [40] 0 0 (by decide)) u94 94),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1191,(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨(R u70 Z1988 70),(zp false [20,57] [40] 1 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2785 u86 86),(zp false [18,20,51] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1362,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Z1362,Z1362⟩,⟨Z2177,(zp false [3,18,51] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2893,(zp false [20,51,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u22 Z1528 22),(zp true [26,31,55] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u128 128),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R u127 bk109.2.2.2.1.2.2 127),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),(R u127 bk109.2.2.2.1.2.2 127),(R u127 bk109.2.2.2.1.2.2 127)⟩⟩,⟨⟨Z1002,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84),Z1002,Z1002⟩,⟨Z1768,(zp true [35,47,55] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,18,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1208,(zp true [14,22,47] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨(R Z2046 u111 111),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2823,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2823,Z2823⟩⟩,⟨⟨(R Z351 u72 72),(zp true [14,37] [32] 0 1 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1403,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1403,Z1403⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,23,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u90 Z2979 90),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(zp true [31,59] [32] 0 1 (by decide)),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1601,(zp true [28,31,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.1.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3180,(zp false [30,33,51] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R Z1093 u86 86),(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1840,(zp true [38,59,61] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨Z2652,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),Z2652,Z2652⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R Z1251 u72 72) u86 86),(zp true [14,31,55] [] 0 0 (by decide)),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2063,(zp false [3,6,23] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2848,(zp false [20,23,51] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1433,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1433,Z1433⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,27,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [23,51,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [38,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u127 Z1617 127),(zp true [28,59,61] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,30,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (zp false [51,53,63] [] 0 0 (by decide)) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1151,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z1880,(zp false [6,17] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2681,(zp false [17,27,53] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zb 61 2 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1336 90),(zp true [14,41,47] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2092,(zp false [3,17,27] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2867,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [22,55] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1490,(zp true [22,41,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u128 128),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3077,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3077,Z3077⟩⟩,⟨⟨(R Z983 u84 84),(zp true [59,61] [32] 0 1 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1656,(zp true [31,41,59] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨bk113.1.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1175,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1175,Z1175⟩,⟨Z1939,(zp false [17,39] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2748,(zp false [17,39,51] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 47 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1195,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1195,Z1195⟩,⟨Z2006,(zp false [23,39] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2809 u63 63),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u8 Z310 8),(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1371,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1371,Z1371⟩,⟨Z2203,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z2203,Z2203⟩,⟨Z2942,(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),Z2942,Z2942⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [28,55] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1574,(zp true [26,38,61] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩,⟨⟨Z1006,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1006,Z1006⟩,⟨Z1779,(zp true [35,59,61] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 53 4 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u22 (R u8 Z1213 8) 22),(zp true [14,26,31] [] 0 0 (by decide)),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2050,(R (zp false [30,63] [40] 0 0 (by decide)) u128 128),Z2050,Z2050⟩,⟨(R u127 Z2831 127),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1411,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1411,Z1411⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,23,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u90 Z2985 90),(zp false [23,30,53] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 Z1605 127),(zp true [28,35,55] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2505 49),(zp false [6,23,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3189,(R (zp false [30,53,63] [] 0 0 (by decide)) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u22 Z1099 22),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1853,(zp true [47,55,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2660,(zp false [17,23,51] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 21 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1267,(zp true [14,35,47] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨(R u8 Z2067 8),(zp false [3,6,39] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2852,(zp false [20,24,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1439 u26 26),(zp true [22,26,47] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [23,54,63] [] 0 0 (by decide)) u128 128),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨(R u22 Z895 22),(zp true [41,47] [32] 0 1 (by decide)),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1626,(zp true [31,35,55] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u113 Z2521 113),(zp false [6,33,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3275,(R (zp false [53,57,63] [] 0 0 (by decide)) u128 128),Z3275,Z3275⟩⟩,⟨⟨Z1155,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z1155,Z1155⟩,⟨Z1884,(R (zp false [6,63] [40] 0 0 (by decide)) u128 128),Z1884,Z1884⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 30 2 (by decide))⟩⟩,⟨⟨⟨Z194,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),Z194,Z194⟩,⟨(R u90 Z1343 90),(zp true [14,55,59] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2099 u72 72),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2873,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z559 u76 76),(zp true [26,28] [16] 1 0 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1506,(zp true [22,55,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.2.1.2.1.1,(zp false [3,33,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3093,(R (zp false [27,53,63] [] 0 0 (by decide)) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z988,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z988,Z988⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(zp true [31,47,61] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,23,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 0 5 (by decide))⟩,⟨⟨Z1179,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨Z1964,(zp false [18,20] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2755,(zp false [17,51,54] [] 0 0 (by decide)),Z2755,Z2755⟩,(zb 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 38 4 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1184,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1184,Z1184⟩,⟨(R u70 Z1973 70),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2772,(R (zp false [17,53,63] [] 0 0 (by decide)) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,18,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2885,(zp false [20,30,54] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u16 Z584 16),(zp true [26,55] [32] 0 1 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1514 u94 94),(zp true [26,28,55] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R Z3101 u128 128),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z995,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [35,37,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z35,(m.conC 10 (by decide)),Z35,Z35⟩,⟨Z1201,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1201,Z1201⟩,⟨Z2025,(zp false [24,53] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u127 Z2815 127),(zp false [18,27,51] [] 0 0 (by decide)),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z343,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),Z343,Z343⟩,⟨Z1387,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1387,Z1387⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z2968 u26 26),(zp false [23,27,53] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [31,37] [16] 1 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1583,(zp true [26,55,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u16 Z2455 16),(zp false [6,17,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3158,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u22 Z1044 22),(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨bk43.1.1.2.1.2.2,(zp true [37,47,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2645,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2645,Z2645⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 54 5 (by decide)),Z88,Z88⟩,⟨Z1219,(zp true [14,28,47] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨(R u8 Z2056 8),(zp false [51,53] [40] 1 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,(zp false [18,51,54] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1420,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1420,Z1420⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u90 Z2991 90),(R (zp false [23,33,63] [] 0 0 (by decide)) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [35,61] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1610,(zp true [28,38,61] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R (R Z3208 u94 94) u128 128),(zp false [39,51,53] [] 0 0 (by decide)),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u22 Z1108 22),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1863,(zp false [3,17] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨Z2671,(zp false [17,24,39] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 59 3 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u90 Z1281 90),(zp true [14,37,41] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2078,(zp false [3,9,20] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2857,(zp false [20,27,39] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [22,31] [16] 1 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1464 u76 76) u84 84),(zp true [22,31,55] [] 0 0 (by decide)),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3065,(zp false [24,30,53] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z941,(zp true [47,59] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R u16 Z1637 16),(zp true [31,37,55] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,51,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨Z1162,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1162,Z1162⟩,⟨Z1889,(zp false [17,20] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1188,(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),Z1188,Z1188⟩,⟨(R u70 Z1984 70),(zp false [20,51] [40] 1 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2782 u86 86),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,35] [16] 1 0 (by decide)) u76 76),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2155,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨(R Z2890 u128 128),(zp false [20,39,54] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,35] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1518,(zp true [26,31,38] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3105,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z999,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨Z1754,(zp true [35,38,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u22 Z1205 22),(zp true [14,22,28] [] 0 0 (by decide)),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2041,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2041,Z2041⟩,⟨Z2820,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨(R Z348 u72 72),(zp true [14,31] [16] 1 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1394,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1394,Z1394⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u128 128),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2973,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [31,55] [16] 1 0 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1593,(zp true [28,31,41] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),(zp false [6,20,23] [] 0 0 (by decide)),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨Z3173,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),Z3173,Z3173⟩⟩,⟨⟨(R Z1089 u86 86),(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨bk107.1.1.2.2.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2649,(zp false [17,20,53] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(m.conC 9 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(zp true [14,31,38] [] 0 0 (by decide)),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨Z2060,(zp false [3,6,17] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2845,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2845,Z2845⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1430,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1430,Z1430⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [23,39,63] [] 0 0 (by decide)) u128 128),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [37,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u127 Z1614 127),(zp true [28,47,61] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R u127 Z3252 127),(R (zp false [39,53,63] [] 0 0 (by decide)) u128 128),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1148,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z1875,(zp false [3,39] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2678 u84 84),(zp false [17,27,33] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 61 0 (by decide)),Z165,Z165⟩,⟨Z1293,(zp true [14,38,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2086,(zp false [3,17,18] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2861,(R (zp false [20,27,63] [] 0 0 (by decide)) u128 128),Z2861,Z2861⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [22,41] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1469,(zp true [22,38,47] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨bk109.2.1.1.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3073,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨Z960,(zp true [55,61] [16] 1 0 (by decide)),Z960,Z960⟩,⟨Z1643,(zp true [31,38,55] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨Z1167,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨bk109.1.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2731,(zp false [17,30,53] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 44 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1192,(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),Z1192,Z1192⟩,⟨(R u70 Z1989 70),(R (zp false [20,63] [40] 1 0 (by decide)) u128 128),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2786 u86 86),(zp false [18,20,53] [] 0 0 (by decide)),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z300,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),Z300,Z300⟩,⟨Z1365,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1365,Z1365⟩,⟨Z2178,(zp false [3,18,53] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk49.2.2.2.1.1,(R (zp false [20,51,63] [] 0 0 (by decide)) u128 128),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,47] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u22 Z1534 22),(zp true [26,31,59] [] 0 0 (by decide)),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z1003,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),Z1003,Z1003⟩,⟨Z1769,(zp true [35,47,61] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u8 Z1209 8),(zp true [14,22,59] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2047 u111 111),(R (R (zp false [29,63] [40] 0 0 (by decide)) u94 94) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2827 127),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zp true [14,38] [32] 0 1 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1407,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨bk107.1.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u90 Z2982 90),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [31,61] [16] 1 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u127 Z1602 127),(zp true [28,31,61] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3181,(zp false [30,39,51] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z1094,(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),Z1094,Z1094⟩,⟨Z1849,(zp true [41,47,55] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2653,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2653,Z2653⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 57 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1252 u72 72) u84 84),(zp true [14,31,59] [] 0 0 (by decide)),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2064 8),(zp false [3,6,27] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2849,(zp false [20,23,53] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨Z455,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z455,Z455⟩,⟨(R Z1434 u26 26),(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,27,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [23,53,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,55] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u127 Z1618 127),(zp true [31,35,38] [] 0 0 (by decide)),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,30,63] [] 0 0 (by decide)) u128 128),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (zp false [51,54,63] [] 0 0 (by decide)) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1152,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1152,Z1152⟩,⟨Z1881,(zp false [6,20] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,27,54] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 27 4 (by decide))⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(zb 61 3 (by decide)),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1337 90),(zp true [14,47,55] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2096,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2096,Z2096⟩,⟨Z2869,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2869,Z2869⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [22,59] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1503,(zp true [22,47,55] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3078,(zp false [27,51,53] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R Z984 u84 84),(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [31,41,61] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1176,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1176,Z1176⟩,⟨Z1943,(zp false [17,51] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨(R u22 Z2749 22),(zp false [17,39,53] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩,(zb 35 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 47 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1196,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1196,Z1196⟩,⟨Z2018,(zp false [23,51] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨Z2810,(zp false [18,23,53] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z320,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),Z320,Z320⟩,⟨Z1377,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1377,Z1377⟩,⟨Z2204,(zp false [3,20,23] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2946,(R (zp false [20,57,63] [] 0 0 (by decide)) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [28,59] [16] 1 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1575,(zp true [26,41,55] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,17,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩,⟨⟨Z1007,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),Z1007,Z1007⟩,⟨Z1780,(zp true [37,38,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 54 0 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u22 (R u8 Z1215 8) 22),(zp true [14,26,47] [] 0 0 (by decide)),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2051,(zp false [33,53] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2832,(zp false [18,30,51] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [14,55] [32] 0 1 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1412,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [3,23,63] [] 0 0 (by decide)) u128 128),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u90 Z2987 90),(zp false [23,30,57] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [35,41] [32] 0 1 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1606,(zp true [28,35,59] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3201,(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1856,(zp true [47,55,61] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2662,(zp false [17,23,53] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 59 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1275 u26 26),(zp true [14,35,55] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2068 8),(zp false [3,6,51] [] 0 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2853,(zp false [20,24,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [19,59] [16] 1 0 (by decide)) u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(zp true [22,28,31] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3052,(zp false [24,27,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z907 u26 26),(zp true [41,55] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u16 Z1628 16),(zp true [31,35,59] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2522,(zp false [6,39,51] [] 0 0 (by decide)),Z2522,Z2522⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z1158,(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),Z1158,Z1158⟩,⟨Z1885,(zp false [9,20] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u90 Z1347 90),(zp true [14,55,61] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2100 u72 72),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2876,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u16 Z571 16),(zp true [26,28] [32] 0 1 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1507,(zp true [22,55,61] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [3,33,63] [] 0 0 (by decide)) u128 128),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3094,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3094,Z3094⟩⟩,⟨⟨Z990,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z990,Z990⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(zp true [31,55,59] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(m.conC 8 (by decide))⟩,⟨⟨Z1180,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨(R Z1965 u6 6),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2762,(zp false [17,51,57] [] 0 0 (by decide)),Z2762,Z2762⟩,(zb 38 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
