import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s42671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9224480056519836713138) (lf 846777895753318456) (lf 57349)) (node (lf 123708011454623) (lf 3391869) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 1080987067414872160) (lf 141300197744801) (lf 141300197744801)) (node (lf 761883) (lf 140752455024682) (lf 761883) (lf 761883))) (node (node (lf 4899020805) (lf 141304224686305) (lf 1153018273038991402) (lf 4899020805)) (node (lf 1044936280432230536) (lf 13087719478) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259970569) (lf 1135012667536113728) (lf 57729259970569) (lf 57729259970569)) (node (lf 942183) (lf 5239505895649074839560) (lf 942183) (lf 942183))) (node (node (lf 1225023080049508360) (lf 3211559) (lf 1153052358839484472) (lf 1225023080049508360)) (node (lf 12953460909) (lf 138551552344184) (lf 12953460909) (lf 12953460909)) (node (lf 130305886822541) (lf 116009886015530) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227529) (lf 8781587002582412951560) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 88520954929289) (lf 3539279) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524816023577) (lf 1008900885134966814) (lf 66524816023577) (lf 66524816023577)) (node (lf 942163) (lf 122606687879206) (lf 942163) (lf 942163)) (node (lf 1957999) (lf 8560226076996030562318) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335431) (lf 139104664461525) (lf 1044939577892864062) (lf 1335431)) (node (lf 160535408844834) (lf 107212585238552) (lf 160535408844834) (lf 160535408844834)) (node (lf 1597507) (lf 109963377180726) (lf 1597507) (lf 1597507)) (node (lf 2056403) (lf 1071979318806954034) (lf 2056403) (lf 2056403))) (node (node (lf 5033287691) (lf 3285391) (lf 1153019372953288752) (lf 5033287691)) (node (lf 97318390243469) (lf 954873083104755784) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668971721) (lf 123158724870216) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990851) (lf 801728703729385480) (lf 1990851) (lf 1990851))) (node (node (lf 46730922074117) (lf 3277107) (lf 9003074060844199149628) (lf 46730922074117)) (node (lf 16443220147) (lf 1008900884732313624) (lf 16443220147) (lf 16443220147)) (node (lf 131405666967751) (lf 1071979315988381704) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 1071944681640542220) (lf 1925227) (lf 1925227))) (node (node (lf 2080595979) (lf 3440993) (lf 2080595979) (lf 2080595979)) (node (lf 4228358187) (lf 864777997927317534) (lf 4228358187) (lf 4228358187)) (node (lf 8117540287063797563540) (lf 1004393987374891044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1974385) (lf 1153018271562596372) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630683653) (lf 13872496543863466164312) (lf 1071984265401319528) (lf 4630683653)) (node (lf 1499303) (lf 1008913529518686238) (lf 1499303) (lf 1499303)) (node (lf 97926681115943859833552900) (lf 1008906380142968886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843421) (lf 140750105501756) (lf 1843421) (lf 1843421))) (node (node (lf 1207006482449645572) (lf 3162383) (lf 1153029268558086192) (lf 1207006482449645572)) (node (lf 11879669903) (lf 1135019267223158860) (lf 11879669903) (lf 11879669903)) (node (lf 15772262603) (lf 9298239989218691383372) (lf 15772262603) (lf 15772262603)) (node (lf 16443580645) (lf 6789167505832317108232) (lf 16443580645) (lf 16443580645))) (node (node (lf 1745045) (lf 3350935) (lf 1153055657777070142) (lf 1745045)) (node (lf 1098981675118133396) (lf 7600959361861928157208) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5436465225) (lf 1071979316256817164) (lf 5436465225) (lf 5436465225)) (node (lf 9224444023324234301610) (lf 8560145011103226118156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14832378005) (lf 3244397) (lf 14832378005) (lf 14832378005)) (node (lf 173731159212093) (lf 1008893186003435550) (lf 173731159212093) (lf 173731159212093)) (node (lf 2023641) (lf 1004403883113906214) (lf 2023641) (lf 2023641)) (node (lf 141303419363565) (lf 140748495519780) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 4764803079) (lf 14020088513050675347516) (lf 7674701308757696561188) (lf 4764803079)) (node (lf 15637880999) (lf 1409059) (lf 15637880999) (lf 15637880999)) (node (lf 6912860231) (lf 112163071557696) (lf 6912860231) (lf 6912860231)) (node (lf 12986944728738600517712) (lf 1071972723750453328) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13892706443) (lf 3473689) (lf 8707718984583891894322) (lf 13892706443)) (node (lf 16040386703) (lf 14228676692) (lf 16040386703) (lf 16040386703)) (node (lf 100344237589254090412032012) (lf 1008922872817385556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 9002839845076273135624) (lf 7449927719) (lf 7449927719))) (node (node (lf 12282159251) (lf 3375433) (lf 1153051262549065832) (lf 12282159251)) (node (lf 101717107957927) (lf 8855392002071987912728) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595533) (lf 1062972117136277518) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104396091621) (lf 1044923084010487822) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10551960982613777367054) (lf 3178869) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691372703) (lf 954868685662224448) (lf 106115691372703) (lf 106115691372703)) (node (lf 5973385241) (lf 1004406082405629994) (lf 5973385241) (lf 5973385241)) (node (lf 141303419117745) (lf 846773497706807344) (lf 141303419117745) (lf 141303419117745))))) (node (node (node (node (lf 155655) (lf 68727329415253) (lf 1062950677867495480) (lf 155655)) (node (lf 123708011454617) (lf 3539325) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 131952939040880) (lf 106115557105825) (lf 106115557105825)) (node (lf 1007691) (lf 950367285326413872) (lf 1007691) (lf 1007691))) (node (node (lf 10268778631) (lf 141304157569248) (lf 8707709972986590625834) (lf 10268778631)) (node (lf 11611234443) (lf 954868685058244672) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877768) (lf 8265060189303468556360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892581) (lf 6936606350433440595976) (lf 1892581) (lf 1892581))) (node (node (lf 1225023082331209736) (lf 3162411) (lf 8707746011679214305340) (lf 1225023082331209736)) (node (lf 1466419) (lf 1597560) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1004393985495842824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960349040712) (lf 1153051256106614792) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 101715094446217) (lf 3473749) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405189058732695576) (lf 7084369466302363254814) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1728659) (lf 122607358967856) (lf 1728659) (lf 1728659)) (node (lf 13503521126143666995278) (lf 792721505279934484) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 1597579) (lf 1135041812513980628) (lf 140750240350270) (lf 1597579)) (node (lf 1417381) (lf 10939990040) (lf 1417381) (lf 1417381)) (node (lf 1614019) (lf 918834387595395126) (lf 1614019) (lf 1614019)) (node (lf 2056347) (lf 1071979319209607224) (lf 2056347) (lf 2056347))) (node (node (lf 10403029131) (lf 3350935) (lf 7674692308155511570480) (lf 10403029131)) (node (lf 130304007577741) (lf 109962102505544) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 1135017065582624840) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 882793497022201864) (lf 1876069) (lf 1876069))) (node (node (lf 1243039678052057092) (lf 3506487) (lf 7674728344649111994430) (lf 1243039678052057092)) (node (lf 12685090981) (lf 7822239225953552613400) (lf 12685090981) (lf 12685090981)) (node (lf 131405532717199) (lf 122606285062156) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742763) (lf 1153012773467504652) (lf 7315742763) (lf 7315742763))) (node (node (lf 1302683) (lf 3539297) (lf 1302683) (lf 1302683)) (node (lf 4094058523) (lf 9298059819944828796958) (lf 4094058523) (lf 4094058523)) (node (lf 974937) (lf 1004403882979688484) (lf 974937) (lf 974937)) (node (lf 62129856913489) (lf 1153025968144105492) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074084997) (lf 13872496543862660726840) (lf 140753327358060) (lf 11074084997)) (node (lf 15503646887) (lf 1135014319085289502) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853765) (lf 131953610063926) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353229) (lf 1004410481794383934) (lf 16980353229) (lf 16980353229))) (node (node (lf 13758472325) (lf 3457297) (lf 9002947953457562779696) (lf 13758472325)) (node (lf 16040468647) (lf 13690830915) (lf 16040468647) (lf 16040468647)) (node (lf 8634004080183119200394) (lf 138552156323916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676933) (lf 6936768480020026228744) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080579607) (lf 3473729) (lf 9003056050843736145988) (lf 2080579607)) (node (lf 31339772796967) (lf 900803496411463704) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395977) (lf 122606285078542) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722662989) (lf 1153035863212032012) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14832279693) (lf 3244399) (lf 14832279693) (lf 14832279693)) (node (lf 139101174472877) (lf 131951999451166) (lf 139101174472877) (lf 139101174472877)) (node (lf 1728663) (lf 950373881725190182) (lf 1728663) (lf 1728663)) (node (lf 132507192074449) (lf 1062940782262845478) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4765048839) (lf 141304224768245) (lf 1153035864822644772) (lf 4765048839)) (node (lf 15637815461) (lf 900819991971561526) (lf 15637815461) (lf 15637815461)) (node (lf 15503794375) (lf 9298086860234290741312) (lf 15503794375) (lf 15503794375)) (node (lf 141302345441489) (lf 140751447777360) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13892837519) (lf 3408159) (lf 1153051258925187122) (lf 13892837519)) (node (lf 1071953479747289230) (lf 1135030262339436640) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323595) (lf 9298239993616737894484) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577798375) (lf 1153024867827154952) (lf 16577798375) (lf 16577798375))) (node (node (lf 6715326495144419672198) (lf 3490121) (lf 1153055660864077932) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 1008889887468552216) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556937) (lf 950352989795991572) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091565) (lf 1153011674090078222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 105014166282383) (lf 3342709) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 13423181896) (lf 1581121) (lf 1581121)) (node (lf 8120901705) (lf 1004410480452206634) (lf 8120901705) (lf 8120901705)) (node (lf 9445818464107209818288) (lf 1044931881311469616) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 77978150488493595035746308) (lf 68727329300565) (lf 936852087324147772) (lf 77978150488493595035746308)) (node (lf 352291) (lf 878288798956634136) (lf 352291) (lf 352291)) (node (lf 141300197695665) (lf 7379562420672666271798) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827037) (lf 1004417077924724784) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 141303352131776) (lf 1153025969620500522) (lf 110511187370117)) (node (lf 97318390292621) (lf 1080971125838446656) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 8265069196502723313736) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876131) (lf 6493893499862860808200) (lf 1876131) (lf 1876131))) (node (node (lf 3422724115) (lf 3326251) (lf 8707800054874742849596) (lf 3422724115)) (node (lf 16308920467) (lf 7084261376612771282968) (lf 16308920467) (lf 16308920467)) (node (lf 1695823) (lf 1004406080123928584) (lf 1695823) (lf 1695823)) (node (lf 132506789404873) (lf 6936615359831718608908) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6789122479188201341064) (lf 3424599) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526455) (lf 8264961087021922041886) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632900) (lf 122608298491966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090831) (lf 6125057704176870785044) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 872488965) (lf 8121147447) (lf 1071964474192019524) (lf 872488965)) (node (lf 11611185285) (lf 819744752982736926) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 8265069186607118663734) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 1004407183125233724) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3383707) (lf 1153024870511509552) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 13423108168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 8855365009061525962828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258149) (lf 140748226887688) (lf 7047258149) (lf 7047258149))) (node (node (lf 14295408787) (lf 3277113) (lf 1153029269497610302) (lf 14295408787)) (node (lf 16443187365) (lf 100065759117336) (lf 16443187365) (lf 16443187365)) (node (lf 8781650092566125265038) (lf 1004396184787566604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846266603) (lf 7674638245168773726220) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671579275) (lf 3342691) (lf 10671579275) (lf 10671579275)) (node (lf 4228276267) (lf 918821193455861790) (lf 4228276267) (lf 4228276267)) (node (lf 679959) (lf 1004417077119418404) (lf 679959) (lf 679959)) (node (lf 62129722695729) (lf 765702107344224292) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13221601413) (lf 1007731) (lf 7010555471708161441828) (lf 13221601413)) (node (lf 11879637157) (lf 107214598930486) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 900825486644019264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 794719) (lf 1062972120357503038) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 3195157) (lf 1153049059767681072) (lf 1171471)) (node (lf 12819194023) (lf 1008922877850550356) (lf 12819194023) (lf 12819194023)) (node (lf 42336231399437) (lf 9298167932724164952142) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 7674647250169005228040) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080563207) (lf 3178821) (lf 8707908152260916215888) (lf 2080563207)) (node (lf 34638307680295) (lf 8855355973274968883224) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510223437) (lf 1004396184921784334) (lf 6510223437) (lf 6510223437)) (node (lf 13429788191944845590604) (lf 1153055654421626892) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 990895282853200020) (lf 3375473) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 2072765) (lf 900819992575541302) (lf 2072765) (lf 2072765)) (node (lf 2023623) (lf 1071979318001647654) (lf 2023623) (lf 2023623)) (node (lf 141303419347177) (lf 846770199171924010) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13355786375) (lf 141304224719085) (lf 1153018272770555942) (lf 13355786375)) (node (lf 12416589961) (lf 1080963973643681827) (lf 12416589961) (lf 12416589961)) (node (lf 15503777927) (lf 954868682172563520) (lf 15503777927) (lf 15503777927)) (node (lf 9445746397716005191888) (lf 1099005867393450088) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5435940877) (lf 3522847) (lf 7231979461982978293816) (lf 5435940877)) (node (lf 7583834161) (lf 131952335061104) (lf 7583834161) (lf 7583834161)) (node (lf 130305886871693) (lf 138552693194836) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911015) (lf 8707718961494147710984) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759285257) (lf 3375437) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 9298239960631389061144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906966728) (lf 1004410478975811604) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 130307497500845) (lf 1153019370671587342) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8191210140627843104910) (lf 3424633) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222010417) (lf 13691617356) (lf 35738222010417) (lf 35738222010417)) (node (lf 14564368585) (lf 1044957720505810986) (lf 14564368585) (lf 14564368585)) (node (lf 7852679219) (lf 140749300826160) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1335429) (lf 13724936103172250566740) (lf 1098981673909780540) (lf 1335429)) (node (lf 1400995) (lf 918823944382414872) (lf 1400995) (lf 1400995)) (node (lf 9445602264933595545776) (lf 8855301946572114755638) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810587) (lf 1099000916437008432) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3219847) (lf 1153049059365027882) (lf 1138699)) (node (lf 103915460059277) (lf 1135014321366990912) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912455598217) (lf 954873080219074632) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892515) (lf 7674512142180183867400) (lf 1892515) (lf 1892515))) (node (node (lf 12013756563) (lf 3309873) (lf 8781695117560772362300) (lf 12013756563)) (node (lf 12416606357) (lf 86871619387416) (lf 12416606357) (lf 12416606357)) (node (lf 100948774286038799349235726) (lf 936823495659749384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145189) (lf 738678309214519308) (lf 16175145189) (lf 16175145189))) (node (node (lf 7969822190145161576584) (lf 3490139) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526425) (lf 7527136360068471586846) (lf 12953526425) (lf 12953526425)) (node (lf 134704738771141) (lf 130856044986478) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194319) (lf 6936723450620822208532) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1409392645) (lf 66528440393785) (lf 1071971071261786192) (lf 1409392645)) (node (lf 1324114369164140578) (lf 864777994370547742) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 55531042086981) (lf 8855392018564662329398) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389369933) (lf 1044957721713770556) (lf 8389369933) (lf 8389369933))) (node (node (lf 7453250302387237781643) (lf 3178765) (lf 8707718983484380266544) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1008918479804039244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 116561923440716) (lf 5167996939) (lf 5167996939)) (node (lf 7852564549) (lf 1153011673687425032) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268876933) (lf 3440955) (lf 1153035866567475262) (lf 10268876933)) (node (lf 16443023509) (lf 8265006119719660945432) (lf 16443023509) (lf 16443023509)) (node (lf 53331750412365) (lf 1004407179904008204) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943819) (lf 7674692288364302270476) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403094669) (lf 3309929) (lf 10403094669) (lf 10403094669)) (node (lf 11585104750432842235930) (lf 8265096195010743402526) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 103367511432038938879508502) (lf 140752454975524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312605488510795824) (lf 855774099891798052) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 7231862348606289805445) (lf 138555311407338) (lf 7674674287159932289060) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 11543707683) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172895966150788) (lf 8265060184905422045248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827023) (lf 1062972120760156228) (lf 1827023) (lf 1827023))) (node (node (lf 5301854223) (lf 3326229) (lf 1153055656837546032) (lf 5301854223)) (node (lf 16040583339) (lf 1135023667417153620) (lf 16040583339) (lf 16040583339)) (node (lf 59929625468997) (lf 1135020364117508174) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986815079) (lf 7231952413996934955016) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671562903) (lf 3293509) (lf 1153051260938453072) (lf 10671562903)) (node (lf 93696104730989123407855638) (lf 927825094175735832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7583965257) (lf 1004407180038225934) (lf 7583965257) (lf 7583965257)) (node (lf 132507057873069) (lf 828750301896310798) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1080963977670688822) (lf 4362592287) (lf 4362592287)) (node (lf 1777753) (lf 950357389318963242) (lf 1777753) (lf 1777753)) (node (lf 141303419347121) (lf 1098971778305130538) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 7305658333200028598407) (lf 9445872513900345000124) (lf 7674701309857208188966) (lf 7305658333200028598407)) (node (lf 828759099600830600) (lf 1135007172595253302) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445746397715736690848) (lf 140753327775852) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 3288440841) (lf 3260709) (lf 8707800052675719594040) (lf 3288440841)) (node (lf 16174686381) (lf 16107044899) (lf 16174686381) (lf 16174686381)) (node (lf 121510062301325) (lf 138553498501216) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 9002893888271801679880) (lf 1908841) (lf 1908841))) (node (node (lf 84628054252196339615170568) (lf 3490125) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 138548666662936) (lf 1515577) (lf 1515577)) (node (lf 1080987069898670280) (lf 140752454844436) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8855504637150434525356) (lf 1153024868229808142) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12953329823) (lf 3539321) (lf 12953329823) (lf 12953329823)) (node (lf 1441187618913452080) (lf 1008922876307046484) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 14564270233) (lf 1071979318270083114) (lf 14564270233) (lf 14564270233)) (node (lf 16443662515) (lf 1044932980823097394) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 90117) (lf 2007157) (lf 855785095008075832) (lf 90117)) (node (lf 12953329817) (lf 3416479) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171377) (lf 123156846018656) (lf 106115557171377) (lf 106115557171377)) (node (lf 778315) (lf 1004403883784994864) (lf 778315) (lf 778315))) (node (node (lf 40133852209157) (lf 141304224686273) (lf 8707664936990316838954) (lf 40133852209157)) (node (lf 1044936280432214152) (lf 900827140743299136) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874249) (lf 12885884992) (lf 57729796874249) (lf 57729796874249)) (node (lf 942187) (lf 720652915320127496) (lf 942187) (lf 942187))) (node (node (lf 10035389090457404407816) (lf 3227943) (lf 1153055657374416952) (lf 10035389090457404407816)) (node (lf 16174686381) (lf 983075) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629901) (lf 1004379691844468744) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500738633) (lf 9002947931467330224136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 88520954912905) (lf 3375445) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405158271937331224) (lf 1080958479173025822) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1745107) (lf 116009886548010) (lf 1745107) (lf 1745107)) (node (lf 62129856929871) (lf 1153035863346249742) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 1597575) (lf 16980549861) (lf 1062953976402378814) (lf 1597575)) (node (lf 1315106069256880132) (lf 1134996726496591896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 565315) (lf 7600977392753112088630) (lf 565315) (lf 565315)) (node (lf 1728667) (lf 1004406083345154104) (lf 1728667) (lf 1728667))) (node (node (lf 2885902347) (lf 3293443) (lf 7674674293757002055728) (lf 2885902347)) (node (lf 130304007577765) (lf 954873085252239432) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013001) (lf 1080973869785677896) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990819) (lf 828750301493657608) (lf 1990819) (lf 1990819))) (node (node (lf 1243006692703223812) (lf 3359031) (lf 1153051259596275772) (lf 1243006692703223812)) (node (lf 12013838485) (lf 1080958478770372632) (lf 12013838485) (lf 12013838485)) (node (lf 114912858267791) (lf 1099000913752653832) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449976939) (lf 140748226920460) (lf 7449976939) (lf 7449976939))) (node (node (lf 253979) (lf 3473761) (lf 253979) (lf 253979)) (node (lf 4228358171) (lf 9298023791147809767454) (lf 4228358171) (lf 4228358171)) (node (lf 9003002018649834406036) (lf 950352990869733412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 8707709960891962720276) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630814725) (lf 13872496543863466164280) (lf 140753058922600) (lf 4630814725)) (node (lf 1368199) (lf 1080971123556745246) (lf 1368199) (lf 1368199)) (node (lf 117111747322053) (lf 9298167919530025418806) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 140751649865788) (lf 14832804045) (lf 14832804045))) (node (node (lf 11610988683) (lf 3293455) (lf 8560226095687728234544) (lf 11610988683)) (node (lf 16040468651) (lf 1135019269370642508) (lf 16040468651) (lf 16040468651)) (node (lf 13758980235) (lf 131955086458956) (lf 13758980235) (lf 13758980235)) (node (lf 15638241477) (lf 7674611221371986198536) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295408773) (lf 3375425) (lf 8560226106682844512324) (lf 14295408773)) (node (lf 1098981675520786580) (lf 7822320290746845429784) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 62128917192783) (lf 1099000914021089292) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 8781505939988143390732) (lf 1941613) (lf 1941613))) (node (node (lf 12684894349) (lf 3309933) (lf 12684894349) (lf 12684894349)) (node (lf 12953559213) (lf 9298167906335885885470) (lf 12953559213) (lf 12953559213)) (node (lf 1777815) (lf 1004406082137194534) (lf 1777815) (lf 1777815)) (node (lf 132507192107217) (lf 792724804620124198) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2617368583) (lf 14020088513050675216444) (lf 1153025969217847332) (lf 2617368583)) (node (lf 15637733513) (lf 1409187) (lf 15637733513) (lf 15637733513)) (node (lf 5302181895) (lf 7822347334334842257472) (lf 5302181895) (lf 5302181895)) (node (lf 1585320401457348696) (lf 1071979320820219984) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671480967) (lf 3490073) (lf 1153025970157371442) (lf 10671480967)) (node (lf 16040583311) (lf 1080987068958376032) (lf 16040583311) (lf 16040583311)) (node (lf 100344827885064449117683724) (lf 9298167936022699835476) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798631) (lf 1153022668803866632) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671546503) (lf 3408201) (lf 1153052362060709992) (lf 10671546503)) (node (lf 101717107957911) (lf 954846691940007960) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573321) (lf 1071979316391034894) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057823949) (lf 1062937482520002574) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86441664369572064459407374) (lf 3195253) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 12886310976) (lf 12953575583) (lf 12953575583)) (node (lf 6510288969) (lf 950363986388828202) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464107210014928) (lf 855780696961564720) (lf 9445818464107210014928) (lf 9445818464107210014928))))) (node (node (node (node (lf 548871) (lf 68727597867109) (lf 1071957877122252856) (lf 548871)) (node (lf 1008911880453079192) (lf 3383707) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728433) (lf 16107536496) (lf 141300197728433) (lf 141300197728433)) (node (lf 614427) (lf 1004410480854859824) (lf 614427) (lf 614427))) (node (node (lf 110511187370119) (lf 141304157569216) (lf 1153024870108856362) (lf 110511187370119)) (node (lf 15772000427) (lf 954870336271843392) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485861384) (lf 8855355999663247949896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925349) (lf 7674476113383164837896) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3195179) (lf 9002893916859104002108) (lf 1204243)) (node (lf 11289920813158002606098) (lf 16912769148) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8707854109071898132620) (lf 950352988990685192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13282196222757368004680) (lf 1153055654153191432) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 101715631349897) (lf 3490133) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526455) (lf 7379517371482252951582) (lf 12953526455) (lf 12953526455)) (node (lf 1744981) (lf 122607493185586) (lf 1744981) (lf 1744981)) (node (lf 1648379043718709326) (lf 855771900063236116) (lf 1648379043718709326) (lf 1648379043718709326)))) (node (node (node (lf 1597587) (lf 2023543) (lf 936856485370658884) (lf 1597587)) (node (lf 15369347237) (lf 10201096216) (lf 15369347237) (lf 15369347237)) (node (lf 1630403) (lf 9298077847537477845046) (lf 1630403) (lf 1630403)) (node (lf 9224371956932425629850) (lf 140749837066296) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3482023) (lf 8560136023695180660784) (lf 11476770955)) (node (lf 103915460010125) (lf 109964249989192) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 13422755912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726437) (lf 936836692550746120) (lf 7315726437) (lf 7315726437))) (node (node (lf 1243039678253408260) (lf 3178809) (lf 8560172060188781084734) (lf 1243039678253408260)) (node (lf 12685090965) (lf 8264961083723387158552) (lf 12685090965) (lf 12685090965)) (node (lf 8781650092566125297862) (lf 1004392886252634124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960491) (lf 1153014972490792972) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269907) (lf 3162467) (lf 1269907) (lf 1269907)) (node (lf 8254890035) (lf 109961766567966) (lf 8254890035) (lf 8254890035)) (node (lf 729111) (lf 1004406082002976804) (lf 729111) (lf 729111)) (node (lf 62129856913457) (lf 7674728321559367811092) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13221568645) (lf 13872496542763149099064) (lf 140753461575790) (lf 13221568645)) (node (lf 12282290311) (lf 10940039198) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 12214796342) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810637) (lf 950373883335802942) (lf 1810637) (lf 1810637))) (node (node (lf 112711552835717) (lf 3490065) (lf 1153035865627951152) (lf 112711552835717)) (node (lf 12819243151) (lf 13691805772) (lf 12819243151) (lf 12819243151)) (node (lf 1679437) (lf 954876378753957966) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 7010555456314998652936) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677910023) (lf 3506497) (lf 1153049061109858372) (lf 1677910023)) (node (lf 34638441930791) (lf 109961363914776) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843418185) (lf 1004392886386851854) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930637) (lf 1153049057351761932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14832607373) (lf 3285391) (lf 14832607373) (lf 14832607373)) (node (lf 16980123837) (lf 1134993975838441502) (lf 16980123837) (lf 16980123837)) (node (lf 1827015) (lf 1004417077253636134) (lf 1827015) (lf 1827015)) (node (lf 141303419363537) (lf 140748629737510) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 9597689991) (lf 141304224768237) (lf 1153049058962374692) (lf 9597689991)) (node (lf 12416491657) (lf 900827140072210486) (lf 12416491657) (lf 12416491657)) (node (lf 13490512007) (lf 113262583201856) (lf 13490512007) (lf 13490512007)) (node (lf 123709622460577) (lf 140752455336016) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 927828394254614662) (lf 3440927) (lf 7674692312553558081592) (lf 927828394254614662)) (node (lf 1071961176731369614) (lf 1135030264486920288) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912724082829) (lf 131955623329876) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257863) (lf 7231979435594699227144) (lf 15638257863) (lf 15638257863))) (node (node (lf 1253401) (lf 3539273) (lf 1253401) (lf 1253401)) (node (lf 135802505322675) (lf 9298167903037351002136) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178579145) (lf 1004396185324437524) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057627309) (lf 6936768483318561112078) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 105014031999119) (lf 3252619) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356260921) (lf 1008918478260535372) (lf 35738356260921) (lf 35738356260921)) (node (lf 5973286937) (lf 950373881993625642) (lf 5973286937) (lf 5973286937)) (node (lf 9445818464106941382832) (lf 1062946279820984368) (lf 9445818464106941382832) (lf 9445818464106941382832))))) (node (node (node (node (lf 1106053) (lf 13724936103172250681444) (lf 1044938478381236284) (lf 1106053)) (node (lf 417827) (lf 107213927677976) (lf 417827) (lf 417827)) (node (lf 141300197695649) (lf 7527136373262611120182) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810643) (lf 1044957720908464176) (lf 1810643) (lf 1810643))) (node (node (lf 13490004101) (lf 1157563658807279808) (lf 7674728333653995716650) (lf 13490004101)) (node (lf 130304007577771) (lf 105564055994432) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 6789041405042750504968) (lf 1925351) (lf 1925351))) (node (node (lf 10134659219) (lf 3178801) (lf 8781587031169715273788) (lf 10134659219)) (node (lf 1089971177395601554) (lf 8264852997332330070040) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 61028331806735) (lf 1004407179635572744) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175145191) (lf 7674485122781442850828) (lf 16175145191) (lf 16175145191))) (node (node (lf 7969714099905612644488) (lf 3359067) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115288719513) (lf 819742001653530654) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762089264516544363790356) (lf 116011631378500) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194347) (lf 1153011674492731412) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1409359877) (lf 16577880247) (lf 140750643003460) (lf 1409359877)) (node (lf 15369347237) (lf 878301993499017246) (lf 15369347237) (lf 15369347237)) (node (lf 42336097181701) (lf 9298086854736732602422) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389402717) (lf 1004410481660166204) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624270987) (lf 3178761) (lf 7231979457584931782704) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 13423370312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 927853681478058060) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 6789140484234552836104) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268876933) (lf 3309881) (lf 8560226103384309628990) (lf 10268876933)) (node (lf 16443187349) (lf 7527136356769936703512) (lf 16443187349) (lf 16443187349)) (node (lf 8781650092016033906830) (lf 1004399483322499084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726091) (lf 1153018271025725452) (lf 15906726091) (lf 15906726091))) (node (node (lf 10805797013) (lf 3178857) (lf 10805797013) (lf 10805797013)) (node (lf 8254906411) (lf 9298077834343338311710) (lf 8254906411) (lf 8254906411)) (node (lf 974919) (lf 1044957720103157796) (lf 974919) (lf 974919)) (node (lf 62129722499121) (lf 792723705108496420) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 11074183301) (lf 1007723) (lf 7674638258362913259556) (lf 11074183301)) (node (lf 12416508069) (lf 131952939393136) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 9298059838636526469184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778319) (lf 1071979319612260414) (lf 778319) (lf 778319))) (node (node (lf 2080497675) (lf 3227925) (lf 8781713125362212110384) (lf 2080497675)) (node (lf 11476983951) (lf 1080980469741125716) (lf 11476983951) (lf 11476983951)) (node (lf 59928820162629) (lf 123159127523406) (lf 59928820162629) (lf 59928820162629)) (node (lf 9003074085041038983332) (lf 1153019370268934152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691241495) (lf 3195205) (lf 8781695128555888640080) (lf 3691241495)) (node (lf 34638307581975) (lf 918817894920978456) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965261) (lf 1004399483456716814) (lf 7583965261) (lf 7583965261)) (node (lf 13429788193594314358860) (lf 738678309348737038) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 990895282853200012) (lf 3408241) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16980091053) (lf 918834391085056054) (lf 16980091053) (lf 16980091053)) (node (lf 1630359) (lf 140752454991910) (lf 1630359) (lf 1630359)) (node (lf 132507057856721) (lf 855777398426681386) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10134610055) (lf 141304224653501) (lf 8707709970787567370278) (lf 10134610055)) (node (lf 15637881009) (lf 1080963977066709046) (lf 15637881009) (lf 15637881009)) (node (lf 8486430125394151096454) (lf 9298113881832055013440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8302034753247350751392) (lf 140753059340392) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 3288457225) (lf 3178789) (lf 1153025970560024632) (lf 3288457225)) (node (lf 167133284139057) (lf 131954482544752) (lf 167133284139057) (lf 167133284139057)) (node (lf 130306155323589) (lf 131956428636256) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 8781505937789120135176) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330428896601853558792) (lf 3391821) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076626847213796245654) (lf 131951596797976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322191048) (lf 1004417076045676564) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104127393965) (lf 1153022669206519822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8191210140627843072142) (lf 3449251) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047702584) (lf 1008919577772163150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14564368537) (lf 1062965521945559082) (lf 14564368537) (lf 14564368537)) (node (lf 111830139851395719213236274) (lf 846774597218435122) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1597573) (lf 139104664576213) (lf 140750106132540) (lf 1597573)) (node (lf 1466531) (lf 918841536568459288) (lf 1466531) (lf 1466531)) (node (lf 9445602264933595545760) (lf 9298023804341949300790) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2056415) (lf 140751649767472) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3227907) (lf 1153052357899960362) (lf 1006739467)) (node (lf 130304812884139) (lf 12886237248) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668906181) (lf 116561655005256) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990891) (lf 738678308946083848) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3162419) (lf 9003056046445689634876) (lf 7748434236364146507923)) (node (lf 16443187379) (lf 819749700382408728) (lf 16443187379) (lf 16443187379)) (node (lf 100949364644900102929465358) (lf 1004417075240370184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241481) (lf 747685508469276684) (lf 15638241481) (lf 15638241481))) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515673) (lf 7600923336363444011038) (lf 1515673) (lf 1515673)) (node (lf 119311307415701) (lf 130856850292846) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040943823) (lf 7674593213570546450452) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 2483134469) (lf 66528440295481) (lf 1098992669026058320) (lf 2483134469)) (node (lf 1324114368157466630) (lf 900827138461597726) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 46734412128261) (lf 954863184614424630) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305045) (lf 1062965523153518652) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3244301) (lf 8781505959779352690736) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1080976073842098252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7181295691) (lf 8855446073854818779212) (lf 7181295691) (lf 7181295691)) (node (lf 7852564517) (lf 6789149491433807593480) (lf 7852564517) (lf 7852564517))) (node (node (lf 14295441557) (lf 3178813) (lf 1153049060707205182) (lf 14295441557)) (node (lf 846777896962130068) (lf 864774699392434200) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 62127843434573) (lf 1004410478438940684) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943787) (lf 8707709956493916209164) (lf 16040943787) (lf 16040943787))) (node (node (lf 12684845197) (lf 3342697) (lf 12684845197) (lf 12684845197)) (node (lf 11585104751532353863706) (lf 954849990474891294) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1777875) (lf 950352991003951142) (lf 1777875) (lf 1777875)) (node (lf 13577312605488242360368) (lf 936838893184614436) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1105927) (lf 2072701) (lf 1153022670682914852) (lf 1105927)) (node (lf 11879637129) (lf 11544060024) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 1826975) (lf 1099000917779185732) (lf 1826975) (lf 1826975))) (node (node (lf 9961593097067773902854) (lf 3375385) (lf 1153022671622438962) (lf 9961593097067773902854)) (node (lf 16040419471) (lf 14227767331) (lf 16040419471) (lf 16040419471)) (node (lf 51132458639373) (lf 13825409102) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274567) (lf 7674674271766769500168) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268893319) (lf 3342661) (lf 1153052360450097232) (lf 10268893319)) (node (lf 93696104703966975552176150) (lf 9298086838244058185752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7584096337) (lf 1004410478573158414) (lf 7584096337) (lf 7584096337)) (node (lf 139104127639757) (lf 846764700405825550) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10551960965571011592206) (lf 3506545) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 100067101835318) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288981) (lf 950360687853895722) (lf 6510288981) (lf 6510288981)) (node (lf 132507057660081) (lf 140748898172970) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1122313) (lf 9445872513899808129212) (lf 1153029267886997542) (lf 1122313)) (node (lf 1044936280432230564) (lf 1135014320695902262) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874309) (lf 1080969471739166784) (lf 57729796874309) (lf 57729796874309)) (node (lf 843877) (lf 140753327874156) (lf 843877) (lf 843877))) (node (node (lf 5435924489) (lf 3309861) (lf 1153035866164822072) (lf 5435924489)) (node (lf 1581233) (lf 16107462768) (lf 1581233) (lf 1581233)) (node (lf 130306155323533) (lf 16107110512) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 1153029265873731592) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10330573028832560988168) (lf 3359055) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 819749700785061918) (lf 35737953558553) (lf 35737953558553)) (node (lf 1080987069898653896) (lf 116009483894820) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007368015970476) (lf 7674701296663068655630) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15100813471) (lf 3187075) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389089) (lf 1080980470345105492) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008925627771322520) (lf 1098994318964588586) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16846348531) (lf 1062947379332612146) (lf 16846348531) (lf 16846348531)))))) (node (node (node (node (node (lf 155653) (lf 68727597867123) (lf 882806692772347960) (lf 155653)) (node (lf 15100813465) (lf 3441021) (lf 15100813465) (lf 15100813465)) (node (lf 106115557171361) (lf 1135030262943416416) (lf 106115557171361) (lf 106115557171361)) (node (lf 680011) (lf 1004406082808283184) (lf 680011) (lf 680011))) (node (node (lf 4899151881) (lf 141304224555201) (lf 1153019372550635562) (lf 4899151881)) (node (lf 1400875) (lf 918839888039215168) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 138551351017536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 876611) (lf 6493884492663606050824) (lf 876611) (lf 876611))) (node (node (lf 1225023082331226124) (lf 3309863) (lf 8707718990081450033212) (lf 1225023082331226124)) (node (lf 132504104607917) (lf 1335416) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132676) (lf 1004380791356112904) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642313) (lf 1153035862943596552) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 101715631349909) (lf 3391829) (lf 101715631349909) (lf 101715631349909)) (node (lf 1405189058732695606) (lf 94568604172318) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728707) (lf 122606956314666) (lf 1728707) (lf 1728707)) (node (lf 62129856897103) (lf 1153049057485979662) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 1204363) (lf 16980549845) (lf 1071961175657136190) (lf 1204363)) (node (lf 1315106069256880132) (lf 1135014318682636312) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 581699) (lf 7822338321638029361206) (lf 581699) (lf 581699)) (node (lf 2056395) (lf 1004407182856798264) (lf 2056395) (lf 2056395))) (node (node (lf 5033517067) (lf 3318163) (lf 8707691961886615994416) (lf 5033517067)) (node (lf 103915728511117) (lf 1008916280780783688) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 9298239987019668127816) (lf 128107132035209) (lf 128107132035209)) (node (lf 1597603) (lf 846764700003172360) (lf 1597603) (lf 1597603))) (node (node (lf 10182981044251920580612) (lf 3408183) (lf 1153052359107919932) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 94568201519128) (lf 16443138213) (lf 16443138213)) (node (lf 131405666967695) (lf 1004380791624548364) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255283307) (lf 7010501415318493364236) (lf 8255283307) (lf 8255283307))) (node (node (lf 221203) (lf 3490145) (lf 221203) (lf 221203)) (node (lf 8254906429) (lf 105563719991326) (lf 8254906429) (lf 8254906429)) (node (lf 9003002017000365523092) (lf 1004396186398179364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856946257) (lf 1153024868632461332) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 9463472261) (lf 13872496543863466033208) (lf 1071986464424575084) (lf 9463472261)) (node (lf 1892519) (lf 107212987891742) (lf 1892519) (lf 1892519)) (node (lf 112713432342661) (lf 123157516910646) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 140750105600060) (lf 16980353237) (lf 16980353237))) (node (node (lf 13758472331) (lf 3375377) (lf 8707800048277673082928) (lf 13758472331)) (node (lf 12819243175) (lf 13690830883) (lf 12819243175) (lf 12819243175)) (node (lf 15772278987) (lf 1135019264605880396) (lf 15772278987) (lf 15772278987)) (node (lf 15638241445) (lf 1153014972222357512) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3408193) (lf 8707800059272789360708) (lf 1237015)) (node (lf 1499191) (lf 8265042148516679974936) (lf 1499191) (lf 1499191)) (node (lf 6510223439) (lf 140751649472524) (lf 6510223439) (lf 6510223439)) (node (lf 62129722712141) (lf 1153025967607234572) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14832377997) (lf 3342701) (lf 14832377997) (lf 14832377997)) (node (lf 1581245) (lf 123155906297886) (lf 1581245) (lf 1581245)) (node (lf 1728711) (lf 1004407181648838694) (lf 1728711) (lf 1728711)) (node (lf 132507192107185) (lf 846768000148668454) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4764852231) (lf 14020088513050138345532) (lf 7674728330355460833316) (lf 4764852231)) (node (lf 12416589989) (lf 1409091) (lf 12416589989) (lf 12416589989)) (node (lf 98531217785703672605851654) (lf 8265069192104676802624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348688) (lf 140751447679056) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 113810124955783) (lf 3522841) (lf 1153029268692303922) (lf 113810124955783)) (node (lf 855780697633505422) (lf 123156242038880) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947084) (lf 123159530176596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6912794663) (lf 7674692286165279014920) (lf 6912794663) (lf 6912794663))) (node (node (lf 12282224791) (lf 3424585) (lf 1153055660595642472) (lf 12282224791)) (node (lf 135802102669491) (lf 116558433779736) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595529) (lf 140751649488910) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823917) (lf 1071944681774759950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88521357582479) (lf 3277173) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819292319) (lf 918844286689706056) (lf 12819292319) (lf 12819292319)) (node (lf 8120967257) (lf 1004407181917274154) (lf 8120967257) (lf 8120967257)) (node (lf 9445818464107210014896) (lf 882802294725836848) (lf 9445818464107210014896) (lf 9445818464107210014896))))) (node (node (node (node (lf 155659) (lf 68727597867093) (lf 140749837697080) (lf 155659)) (node (lf 303139) (lf 138551552344099) (lf 303139) (lf 303139)) (node (lf 141300197728417) (lf 1409144) (lf 141300197728417) (lf 141300197728417)) (node (lf 1007643) (lf 936845485086998576) (lf 1007643) (lf 1007643))) (node (node (lf 13490004103) (lf 141304157438144) (lf 7674701312056231444522) (lf 13490004103)) (node (lf 1053936882281627786) (lf 1008913531800387648) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614661) (lf 9298077857433082495048) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990885) (lf 1152998479547695112) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3244331) (lf 1153029269363392572) (lf 1543675923)) (node (lf 12282388627) (lf 16913031292) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 1004396184519131144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282196226605860044872) (lf 720654015100207116) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 119307817394313) (lf 3539285) (lf 119307817394313) (lf 119307817394313)) (node (lf 1515703) (lf 7600878300367170224158) (lf 1515703) (lf 1515703)) (node (lf 64327672045589) (lf 122607895838776) (lf 64327672045589) (lf 64327672045589)) (node (lf 1648379043718676558) (lf 936836693356052500) (lf 1648379043718676558) (lf 1648379043718676558)))) (node (node (node (lf 7158066364012550996100) (lf 8121147507) (lf 1044942876427747396) (lf 7158066364012550996100)) (node (lf 1351813) (lf 13087473688) (lf 1351813) (lf 1351813)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 140749837164600) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3514795) (lf 8707709976285125509168) (lf 13624254603)) (node (lf 130303739076749) (lf 1135017068199903304) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 138551887888456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852597349) (lf 1062937482117349384) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268876947) (lf 3211577) (lf 8707746012778725933118) (lf 10268876947)) (node (lf 16443220153) (lf 8855256894083166552088) (lf 16443220153) (lf 16443220153)) (node (lf 8191291231262545068174) (lf 1004393985764278284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 6936768482219049484300) (lf 7181262891) (lf 7181262891))) (node (node (lf 1269899) (lf 3195235) (lf 1269899) (lf 1269899)) (node (lf 4093992987) (lf 7600977379558972555294) (lf 4093992987) (lf 4093992987)) (node (lf 680007) (lf 1004407181514620964) (lf 680007) (lf 680007)) (node (lf 62129856716849) (lf 1153029266679037972) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10000375941) (lf 2056315) (lf 140753864228980) (lf 10000375941)) (node (lf 15503646887) (lf 10603749406) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 138550679928886) (lf 125908377247941) (lf 125908377247941)) (node (lf 2072797) (lf 1004417078864248894) (lf 2072797) (lf 2072797))) (node (node (lf 13758734477) (lf 3522833) (lf 8707908134668730171440) (lf 13758734477)) (node (lf 16040583345) (lf 13825064995) (lf 16040583345) (lf 16040583345)) (node (lf 59928820162635) (lf 116562057658446) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443547845) (lf 7674638242969750470664) (lf 16443547845) (lf 16443547845))) (node (node (lf 3691192343) (lf 3522881) (lf 1153051260133146692) (lf 3691192343)) (node (lf 31339772698647) (lf 7600977376260437671960) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 1004393985898496014) (lf 5436448841) (lf 5436448841)) (node (lf 13429788193594314408036) (lf 1153051256375050252) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 846764701211852940) (lf 3309935) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548461) (lf 10604183582) (lf 1548461) (lf 1548461)) (node (lf 2023647) (lf 1044957720237375526) (lf 2023647) (lf 2023647)) (node (lf 141303419363505) (lf 792727003643379754) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 10134560903) (lf 141304224768189) (lf 1153055656032239652) (lf 10134560903)) (node (lf 15637880997) (lf 918841538581725238) (lf 15637880997) (lf 15637880997)) (node (lf 15503843527) (lf 8265096213702441074752) (lf 15503843527) (lf 15503843527)) (node (lf 141302345441441) (lf 1062977070374420584) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1006739465) (lf 3473695) (lf 8707709980683172020280) (lf 1006739465)) (node (lf 1071961176731336846) (lf 15033720928) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130305886871749) (lf 1135023662652391508) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257831) (lf 7674701293364533772296) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759301653) (lf 3293515) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418983) (lf 123155503644696) (lf 135801968418983) (lf 135801968418983)) (node (lf 132506252353741) (lf 1004399483859370004) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590605) (lf 7674638246268285353998) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 8191075032088930599054) (lf 3375481) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356260913) (lf 1080976072298594380) (lf 35738356260913) (lf 35738356260913)) (node (lf 8120901657) (lf 1004417077522071594) (lf 8120901657) (lf 8120901657)) (node (lf 9445818463007429755056) (lf 1071953479075741744) (lf 9445818463007429755056) (lf 9445818463007429755056))))) (node (node (node (node (lf 1138821) (lf 13724918087124272316500) (lf 1062952876890751036) (lf 1138821)) (node (lf 1351843) (lf 878307490654584856) (lf 1351843) (lf 1351843)) (node (lf 141300197630113) (lf 7822284278442500816950) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810635) (lf 1062972119417978928) (lf 1810635) (lf 1810635))) (node (node (lf 13490135177) (lf 3162371) (lf 1153029268155433002) (lf 13490135177)) (node (lf 95119232770189) (lf 107215269593152) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 113263120072776) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887))) (node (node (lf 12013707411) (lf 3211569) (lf 1153035866433257532) (lf 12013707411)) (node (lf 12685090995) (lf 711652312061558808) (lf 12685090995) (lf 12685090995)) (node (lf 61028197556295) (lf 936823494854443016) (lf 61028197556295) (lf 61028197556295)) (node (lf 15638257865) (lf 1152999579327774732) (lf 15638257865) (lf 15638257865))) (node (node (lf 7969822190145161576596) (lf 3391835) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 9297978755151535980574) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632852) (lf 116012436684880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058063) (lf 6494001592850987663380) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 2483101701) (lf 16577781943) (lf 1044949473497514064) (lf 2483101701)) (node (lf 1368103) (lf 864777994168983582) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 113261912113206) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820749) (lf 950373883201585212) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476885643) (lf 3293449) (lf 7674701315354766327856) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 954875284275494988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 9298086866831360507980) (lf 5302231115) (lf 5302231115)) (node (lf 7315693637) (lf 7010501413119470108680) (lf 7315693637) (lf 7315693637))) (node (node (lf 1253525) (lf 3359035) (lf 8707800055974254477374) (lf 1253525)) (node (lf 12684927125) (lf 7600923333064909127704) (lf 12684927125) (lf 12684927125)) (node (lf 1712209) (lf 1004403881369075724) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 1153019370537369612) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805797005) (lf 3211625) (lf 10805797005) (lf 10805797005)) (node (lf 11585104751533025017882) (lf 112160789856286) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 581655) (lf 1062972118612672548) (lf 581655) (lf 581655)) (node (lf 62129454063665) (lf 801730904363253796) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13221666949) (lf 16980599027) (lf 8707655926492527198244) (lf 13221666949)) (node (lf 11208532105) (lf 131952938975299) (lf 11208532105) (lf 11208532105)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778271) (lf 140752455188542) (lf 778271) (lf 778271))) (node (node (lf 2080497671) (lf 3277077) (lf 1153051258790969392) (lf 2080497671)) (node (lf 16040419495) (lf 1080980471888609364) (lf 16040419495) (lf 16040419495)) (node (lf 44535388872717) (lf 1080977168320561230) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 6936804508817045258248) (lf 1892455) (lf 1892455))) (node (node (lf 3691175943) (lf 3227973) (lf 1153049061915164752) (lf 3691175943)) (node (lf 93694038668630720082395158) (lf 9298077831044803428376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192777) (lf 1004403881503293454) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091627) (lf 792721504877281294) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 990895282450497676) (lf 3441009) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1564735) (lf 927841590339813430) (lf 1564735) (lf 1564735)) (node (lf 2023575) (lf 950356289807319082) (lf 2023575) (lf 2023575)) (node (lf 132507057856689) (lf 936842191719497770) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11208351879) (lf 139104664527037) (lf 1153024869840420902) (lf 11208351879)) (node (lf 15637815433) (lf 1080971125167358006) (lf 15637815433) (lf 15637815433)) (node (lf 1646665) (lf 116561118134336) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191840) (lf 1071986468652433516) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 5435940873) (lf 3195173) (lf 7674728341350577111096) (lf 5435940873)) (node (lf 1450157) (lf 1135039058432458864) (lf 1450157) (lf 1450157)) (node (lf 114912724033677) (lf 1135030259722158176) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 1153025967338799112) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573011789929414664) (lf 3440973) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 1134990677303558168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080978823360118984) (lf 1044957719029415956) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9298240007368016167116) (lf 7674692289463813898254) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8191210140077751713934) (lf 3473785) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 113261241368654) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101272265) (lf 1062972119015325738) (lf 15101272265) (lf 15101272265)) (node (lf 16577896691) (lf 855781796473192498) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1138823) (lf 16980549875) (lf 882809991307231294) (lf 1138823)) (node (lf 1351717) (lf 954870333587488792) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595480224) (lf 105565330604086) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1826971) (lf 140752455073840) (lf 1826971) (lf 1826971))) (node (node (lf 2885787659) (lf 3252619) (lf 1153055656434892842) (lf 2885787659)) (node (lf 130303739125901) (lf 13087801408) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 8855446071655795523656) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925315) (lf 747685508200841224) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3195187) (lf 1153049060572987452) (lf 1220629)) (node (lf 12685041829) (lf 918828892184739864) (lf 12685041829) (lf 12685041829)) (node (lf 100949364644900102929432590) (lf 1044957718224109576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145161) (lf 792721504743063564) (lf 16175145161) (lf 16175145161))) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 7822284265248361283614) (lf 12953526425) (lf 12953526425)) (node (lf 134704470204565) (lf 17181179987) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040911055) (lf 1153012774004375572) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 4630618117) (lf 66528306077753) (lf 140751448309840) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 918841536971112478) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 9298113876334496874550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 1062972120223285308) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167489035) (lf 3293453) (lf 1153025970023153712) (lf 5167489035)) (node (lf 11879669927) (lf 112161125761100) (lf 11879669927) (lf 11879669927)) (node (lf 99740291179273090748661770) (lf 9298167931624653324364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6778560549) (lf 7010510420318724866056) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220741) (lf 3195197) (lf 1153051259730493502) (lf 1220741)) (node (lf 1098981675520901284) (lf 9298023787849274884120) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 5436465229) (lf 1004417075508805644) (lf 5436465229) (lf 5436465229)) (node (lf 16846250155) (lf 1153024868095590412) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805747853) (lf 3178861) (lf 10805747853) (lf 10805747853)) (node (lf 1548349) (lf 9298113863140357341214) (lf 1548349) (lf 1548349)) (node (lf 1827033) (lf 1004396186532397094) (lf 1827033) (lf 1827033)) (node (lf 13577312604388730732592) (lf 1044925284241702948) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1006706695) (lf 68727329366077) (lf 8707709969688055742500) (lf 1006706695)) (node (lf 15637815463) (lf 11543707715) (lf 15637815463) (lf 15637815463)) (node (lf 5302198343) (lf 918839885153534016) (lf 5302198343) (lf 5302198343)) (node (lf 1843297) (lf 140751649931332) (lf 1843297) (lf 1843297))) (node (node (lf 10671480971) (lf 3408153) (lf 8707709977384637136946) (lf 10671480971)) (node (lf 12819161231) (lf 14228414548) (lf 12819161231) (lf 12819161231)) (node (lf 59928551661581) (lf 138552290541646) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274535) (lf 8707691939896383438856) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282175639) (lf 3293511) (lf 1153055658985029712) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 113259898847256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858317001) (lf 1004417075643023374) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127639725) (lf 855771899660582926) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10551960982613777399830) (lf 3539313) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 1135007173199233078) (lf 4228309023) (lf 4228309023)) (node (lf 5973385289) (lf 1004403883382341674) (lf 5973385289) (lf 5973385289)) (node (lf 141303419314385) (lf 801737501433020464) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1677795335) (lf 9335178535360133824700) (lf 1153035864956862502) (lf 1677795335)) (node (lf 1044931881714614408) (lf 12214255651) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120437257) (lf 9298239982621621616704) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 140753462091886) (lf 876645) (lf 876645))) (node (node (lf 5436219405) (lf 3326245) (lf 1153049060304551992) (lf 5436219405)) (node (lf 1974449) (lf 16107724912) (lf 1974449) (lf 1974449)) (node (lf 130306960629957) (lf 138554572243056) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500755017) (lf 8560226073697495678984) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10330573028832560971784) (lf 3440975) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023607) (lf 900814494077878302) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728595) (lf 122606553661476) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 1153025967741452302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 106113677910169) (lf 3219847) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744825) (lf 116559776251988) (lf 141300197744825) (lf 141300197744825)) (node (lf 761931) (lf 1099000916034355242) (lf 761931) (lf 761931)) (node (lf 16577880243) (lf 1098976176351641650) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 90119) (lf 66528306159701) (lf 936849888300892216) (lf 90119)) (node (lf 15101075617) (lf 3506557) (lf 15101075617) (lf 15101075617)) (node (lf 141300197728441) (lf 15033794656) (lf 141300197728441) (lf 141300197728441)) (node (lf 679963) (lf 1004407182319927344) (lf 679963) (lf 679963))) (node (node (lf 9740205143286557491204) (lf 141303419248833) (lf 1153022671085568042) (lf 9740205143286557491204)) (node (lf 1342130965958639626) (lf 918841539252813888) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 99135164195684672269221896) (lf 7600977402648716738632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 106994141370981130044981282) (lf 6789032397843495747592) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1225023082331226120) (lf 3326247) (lf 1153025970828460092) (lf 1225023082331226120)) (node (lf 16174817457) (lf 983107) (lf 16174817457) (lf 16174817457)) (node (lf 8117504253868195217548) (lf 1004384089891045384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196226605860044900) (lf 1153049057083326472) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 119307817394325) (lf 3424597) (lf 119307817394325) (lf 119307817394325)) (node (lf 1405189058262908952) (lf 11544018974) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1990867) (lf 116010289201200) (lf 1990867) (lf 1990867)) (node (lf 1648379043718709350) (lf 1153051256509267982) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 1335435) (lf 16443547861) (lf 1098982773421408318) (lf 1335435)) (node (lf 1315106069256880132) (lf 10200834072) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 1663131) (lf 1004417078461595704) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3326211) (lf 1153022671488221232) (lf 9597722763)) (node (lf 130304812916909) (lf 1080973874818842696) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769540) (lf 131954818023496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 855771899257929736) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10182981044251920580612) (lf 3424567) (lf 1153055657642852412) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 11543969816) (lf 16443138197) (lf 16443138197)) (node (lf 113813078204559) (lf 1004384090159480844) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315742795) (lf 1153011673955860492) (lf 7315742795) (lf 7315742795))) (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 4094058539) (lf 900806794946347038) (lf 4094058539) (lf 4094058539)) (node (lf 729159) (lf 1004399484933111844) (lf 729159) (lf 729159)) (node (lf 62129856946225) (lf 7674701299961603538964) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 10000343173) (lf 113643491687329514818043960) (lf 1099008062188847212) (lf 10000343173)) (node (lf 12282290311) (lf 1134996726899245086) (lf 12282290311) (lf 12282290311)) (node (lf 125908377215173) (lf 9298239977124063477814) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810645) (lf 140752455172156) (lf 1810645) (lf 1810645))) (node (node (lf 11610988677) (lf 3440913) (lf 8781587024572645507120) (lf 11610988677)) (node (lf 11879637135) (lf 13691543628) (lf 11879637135) (lf 11879637135)) (node (lf 13893197963) (lf 13691191372) (lf 13893197963) (lf 13893197963)) (node (lf 16443613413) (lf 6789194527430081380360) (lf 16443613413) (lf 16443613413))) (node (node (lf 1677910035) (lf 3440961) (lf 1153035866970128452) (lf 1677910035)) (node (lf 34638441930803) (lf 8855337958876459368472) (lf 34638441930803) (lf 34638441930803)) (node (lf 7583965263) (lf 140752454778892) (lf 7583965263) (lf 7583965263)) (node (lf 68726792478797) (lf 1153029266142167052) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12684796045) (lf 3162479) (lf 12684796045) (lf 12684796045)) (node (lf 12953559213) (lf 9298239963929923944478) (lf 12953559213) (lf 12953559213)) (node (lf 2023635) (lf 1004410480183771174) (lf 2023635) (lf 2023635)) (node (lf 141303419363561) (lf 936839992696242214) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 2617434119) (lf 14020088509751603462204) (lf 1153029267752779812) (lf 2617434119)) (node (lf 11879620745) (lf 1597612) (lf 11879620745) (lf 11879620745)) (node (lf 13893181639) (lf 927847084408291392) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457315920) (lf 140751650029648) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13892706439) (lf 3359007) (lf 1153035865762168882) (lf 13892706439)) (node (lf 1071961176731369638) (lf 123158389522528) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344827939109294114897932) (lf 1080980466855444564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040927463) (lf 8707709954294892953608) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282159239) (lf 3457353) (lf 1153052362329145452) (lf 12282159239)) (node (lf 105015642841255) (lf 8855446045267516456984) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353743) (lf 140752454795278) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091597) (lf 140748226936846) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 105014166282391) (lf 3309941) (lf 105014166282391) (lf 105014166282391)) (node (lf 105565935550622) (lf 109962706485320) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510288921) (lf 950367284923760682) (lf 6510288921) (lf 6510288921)) (node (lf 8892402629997261095088) (lf 936845490254381104) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 548875) (lf 66528306045013) (lf 855787294031331388) (lf 548875)) (node (lf 319523) (lf 1597475) (lf 319523) (lf 319523)) (node (lf 106115288670369) (lf 16912842876) (lf 106115288670369) (lf 106115288670369)) (node (lf 104576584825608356753915930) (lf 950373882396278832) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10268778629) (lf 1157563658807279808) (lf 8707718980185845383210) (lf 10268778629)) (node (lf 97318390292645) (lf 1080969474624847936) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 112163608428616) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 720654014831771656) (lf 1876163) (lf 1876163))) (node (node (lf 1812111379) (lf 3309867) (lf 8560226102284798001212) (lf 1812111379)) (node (lf 16308953267) (lf 774706007527112728) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 1004399483054063624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282196226605860028488) (lf 6493893502061884063756) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 119309428007049) (lf 3359063) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639129) (lf 7822239229252087496734) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 122608164274236) (lf 64327135043605) (lf 64327135043605)) (node (lf 1648378493627318350) (lf 140748226986004) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 1089541) (lf 8121147495) (lf 1062957274937262148) (lf 1089541)) (node (lf 1876133) (lf 107213927727134) (lf 1876133) (lf 1876133)) (node (lf 1613893) (lf 7822347328837284118582) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 140752455139384) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403045515) (lf 3547567) (lf 8781496952580097933360) (lf 10403045515)) (node (lf 130304812884109) (lf 1135017070347386952) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769480) (lf 8265069198701746569292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258181) (lf 1071944681372106760) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220755) (lf 3227961) (lf 8781532989073698357310) (lf 1220755)) (node (lf 12416491669) (lf 819738703118647320) (lf 12416491669) (lf 12416491669)) (node (lf 8781650092566125297806) (lf 950352989259120652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960235) (lf 7010555458514021908492) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671579283) (lf 3309923) (lf 10671579283) (lf 10671579283)) (node (lf 8254890027) (lf 8855355976573503766558) (lf 8254890027) (lf 8254890027)) (node (lf 974931) (lf 950373881590972452) (lf 974931) (lf 974931)) (node (lf 62129722695761) (lf 1153035863748902932) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11074117765) (lf 1024123) (lf 1153014974101405732) (lf 11074117765)) (node (lf 127005875298439) (lf 13087522846) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 7822320312737077985344) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826911) (lf 1044957721847988286) (lf 1826911) (lf 1826911))) (node (node (lf 918828891447050372) (lf 3178773) (lf 8781695110963702595632) (lf 918828891447050372)) (node (lf 16040468623) (lf 13826023502) (lf 16040468623) (lf 16040468623)) (node (lf 59928551710789) (lf 8855446074954330406990) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 1153018270757289992) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080563219) (lf 3547567) (lf 1153055658179723332) (lf 2080563219)) (node (lf 65424767508519) (lf 8265060162915189489688) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192781) (lf 950352989393338382) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429734148749317144652) (lf 1153052355886694412) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 990879889287708812) (lf 3342703) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980091053) (lf 138549069316126) (lf 16980091053) (lf 16980091053)) (node (lf 1826967) (lf 1062972118746890278) (lf 1826967) (lf 1826967)) (node (lf 132507191877809) (lf 801734202898137130) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11208302727) (lf 139105067245805) (lf 7674638259462424887334) (lf 11208302727)) (node (lf 15637717129) (lf 1008913531129298998) (lf 15637717129) (lf 15637717129)) (node (lf 13893165191) (lf 8855392024062220468288) (lf 13893165191) (lf 13893165191)) (node (lf 141302345375905) (lf 1071984269629177960) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 3288457229) (lf 3490079) (lf 1153024871048380472) (lf 3288457229)) (node (lf 1450033) (lf 15033983072) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 14228062292) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 8560145008904202862600) (lf 16577847527) (lf 16577847527))) (node (node (lf 31337759301641) (lf 3342667) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 1080947481506611224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 1004407180440879124) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127590573) (lf 1153018271159943182) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8191210140627843104918) (lf 3408249) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356228145) (lf 112161729740876) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101272277) (lf 1044951123436044330) (lf 15101272277) (lf 15101272277)) (node (lf 1990771) (lf 1098975076840013872) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1204357) (lf 13724936101522781798484) (lf 1071960076145508412) (lf 1204357)) (node (lf 1368227) (lf 900827138058944536) (lf 1368227) (lf 1368227)) (node (lf 7121298999747529801888) (lf 8265006136212335362102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056413) (lf 1071979318672736304) (lf 2056413) (lf 2056413))) (node (node (lf 900803497552822404) (lf 3187075) (lf 1153035865225297962) (lf 900803497552822404)) (node (lf 130303739125925) (lf 1135012670153392192) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 8855392028460266979400) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892547) (lf 1152999579059339272) (lf 1892547) (lf 1892547))) (node (node (lf 12013723795) (lf 3244337) (lf 8707908141265799938108) (lf 12013723795)) (node (lf 12416606373) (lf 9297870665461944008728) (lf 12416606373) (lf 12416606373)) (node (lf 100949364644900102929465414) (lf 950373879711924232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789388489) (lf 7010429357724455305228) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7969822186296669536392) (lf 3440987) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581241) (lf 100066161770526) (lf 1581241) (lf 1581241)) (node (lf 102762974708232082422267924) (lf 122609506451536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194343) (lf 6789149498030877360148) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630585349) (lf 135805928259766) (lf 1062963872007028816) (lf 4630585349)) (node (lf 1324087979878400006) (lf 864780749256523806) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 46734143692805) (lf 8265096208204882935862) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389369941) (lf 1004417078730031164) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624500363) (lf 3326217) (lf 8560145030894435418160) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 1008918477656555596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181279307) (lf 113263388508236) (lf 7181279307) (lf 7181279307)) (node (lf 7315693605) (lf 7674584199774221926408) (lf 7315693605) (lf 7315693605))) (node (node (lf 14295441557) (lf 3391803) (lf 8781587032269226901566) (lf 14295441557)) (node (lf 16443220133) (lf 7822284261949826400280) (lf 16443220133) (lf 16443220133)) (node (lf 44535523156041) (lf 950363984375562252) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846282987) (lf 1153022669072302092) (lf 16846282987) (lf 16846282987))) (node (node (lf 12684894363) (lf 3228009) (lf 12684894363) (lf 12684894363)) (node (lf 11585104751533024952346) (lf 113260301500446) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 974871) (lf 1071979317867429924) (lf 974871) (lf 974871)) (node (lf 13577312605488510992464) (lf 846766900637040676) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 13221798021) (lf 16980599019) (lf 1153018272636338212) (lf 13221798021)) (node (lf 15637733541) (lf 131954482970736) (lf 15637733541) (lf 15637733541)) (node (lf 8412670170696942895236) (lf 7600977398250670227520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843423) (lf 950373883738456132) (lf 1843423) (lf 1843423))) (node (node (lf 5301723143) (lf 3293461) (lf 1153052358302613552) (lf 5301723143)) (node (lf 12819193999) (lf 116561319755860) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162573) (lf 131955220676686) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944167) (lf 7010591485112017682440) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268893331) (lf 3260741) (lf 8781713142954398154832) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 112160387203096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223433) (lf 1004406080526581774) (lf 6510223433) (lf 6510223433)) (node (lf 132507057873101) (lf 801728704132038670) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 990895282853150860) (lf 3457393) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4362592311) (lf 1008906383632629814) (lf 4362592311) (lf 4362592311)) (node (lf 9076798002143725928598) (lf 1004399485335765034) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419347153) (lf 1044928582776586282) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 13355835527) (lf 9445872513900345131196) (lf 7231979452087373643814) (lf 13355835527)) (node (lf 15637880969) (lf 107214598504502) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 1008911877701107776) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005126304) (lf 1099008066416705644) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5436219407) (lf 3227941) (lf 1153029269094957112) (lf 5436219407)) (node (lf 12953460909) (lf 1135039060579942512) (lf 12953460909) (lf 12953460909)) (node (lf 130306960662733) (lf 15033368672) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573028832560988180) (lf 3457357) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 10201530392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670284) (lf 1062972117538930708) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9298240007368016167084) (lf 8707709957593427836942) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805829785) (lf 3506553) (lf 10805829785) (lf 10805829785)) (node (lf 1441187619047669808) (lf 13825835086) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101272217) (lf 1071972721200316458) (lf 15101272217) (lf 15101272217)) (node (lf 16846332147) (lf 936846589766008882) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1204359) (lf 16443662549) (lf 936853186835775550) (lf 1204359)) (node (lf 160531180961796) (lf 89620399194136) (lf 160531180961796) (lf 160531180961796)) (node (lf 9445602263833815416992) (lf 8855337975369133785142) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1728715) (lf 1004410480989077554) (lf 1728715) (lf 1728715))) (node (node (lf 2885804043) (lf 3260675) (lf 7674647272159237783600) (lf 2885804043)) (node (lf 103915728511141) (lf 918844288233209928) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 9298167929425630068808) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925283) (lf 792721504474628104) (lf 1925283) (lf 1925283))) (node (node (lf 46730922074131) (lf 3227955) (lf 8781713131959281877052) (lf 46730922074131)) (node (lf 12685041813) (lf 954857689203769368) (lf 12685041813) (lf 12685041813)) (node (lf 131405666967755) (lf 1062972116733624328) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080992019110461640) (lf 936836692819181580) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2080595987) (lf 3408225) (lf 2080595987) (lf 2080595987)) (node (lf 4228358195) (lf 8265006123018195828766) (lf 4228358195) (lf 4228358195)) (node (lf 9003002018649834406084) (lf 17181696160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796814) (lf 7674638249566820237332) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 2483200005) (lf 66528305946681) (lf 1062977066146562152) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 954870333990141982) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 116560447045686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980386013) (lf 1071979319478042684) (lf 16980386013) (lf 16980386013))) (node (node (lf 5167489029) (lf 3326221) (lf 7674728336952530599984) (lf 5167489029)) (node (lf 12819243179) (lf 112163273244748) (lf 12819243179) (lf 12819243179)) (node (lf 13893214411) (lf 123158993305676) (lf 13893214411) (lf 13893214411)) (node (lf 15906709733) (lf 7674593206973476683784) (lf 15906709733) (lf 15906709733))) (node (node (lf 14295408773) (lf 3244349) (lf 1153052359242137662) (lf 14295408773)) (node (lf 1098981675520901268) (lf 105563317338136) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 53331750412361) (lf 1044957718492545036) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 7231979437793722482700) (lf 15772246187) (lf 15772246187))) (node (node (lf 12684894357) (lf 3195245) (lf 12684894357) (lf 12684894357)) (node (lf 8389140541) (lf 116558836432926) (lf 8389140541) (lf 8389140541)) (node (lf 1777863) (lf 1004399485067329574) (lf 1777863) (lf 1777863)) (node (lf 132507192107241) (lf 1062939682751217700) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2617319431) (lf 14020088513050675347548) (lf 1153024869706203172) (lf 2617319431)) (node (lf 12416508041) (lf 13087637624) (lf 12416508041) (lf 12416508041)) (node (lf 6912811079) (lf 9298077853035035983936) (lf 6912811079) (lf 6912811079)) (node (lf 12986944728738600517712) (lf 1062972121565462608) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124955787) (lf 3424537) (lf 1153024870645727282) (lf 113810124955787)) (node (lf 16040583335) (lf 14227767363) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947140) (lf 8855446078252865290324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 8781478916191355863048) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671546515) (lf 3342663) (lf 8781713156148537688168) (lf 10671546515)) (node (lf 105015777091763) (lf 8265096191712208519192) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573325) (lf 1044957718626762766) (lf 123709085573325) (lf 123709085573325)) (node (lf 130307900154029) (lf 936836692953399310) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551960982613777399822) (lf 3359091) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 12215222326) (lf 12953575607) (lf 12953575607)) (node (lf 8120901717) (lf 950362886877184042) (lf 8120901717) (lf 8120901717)) (node (lf 132506789224625) (lf 828759099197292592) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1677795333) (lf 9445872510601273245884) (lf 7674638261661448142890) (lf 1677795333)) (node (lf 1044936279761125512) (lf 12215148598) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745221) (lf 131954281152576) (lf 57730333745221) (lf 57730333745221)) (node (lf 876647) (lf 140753864745076) (lf 876647) (lf 876647))) (node (node (lf 5436219401) (lf 3162407) (lf 1153051259327840312) (lf 5436219401)) (node (lf 16174817457) (lf 138549404860536) (lf 16174817457) (lf 16174817457)) (node (lf 121509793800333) (lf 16912449656) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642341) (lf 8707800026287440527368) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 88520954929301) (lf 3457359) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279136281) (lf 918828892587393054) (lf 66524279136281) (lf 66524279136281)) (node (lf 696403) (lf 116009618112550) (lf 696403) (lf 696403)) (node (lf 9298240007367613317292) (lf 1153029266276384782) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 123705863954585) (lf 3375485) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 14228488276) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007709) (lf 140751649718314) (lf 1007709) (lf 1007709)) (node (lf 16846315699) (lf 140749435043890) (lf 16846315699) (lf 16846315699)))))))
set_option maxRecDepth 524288 in
private def p42671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47401c833f078203041d0885b01de132c7768f051d563a5491287d10ee948967458e990072085468b8d1b0d3a48942c5858f08b23bda912c69d0d3607a420081290256042c0b5831304160da41b586410cda47d4911c0770bad4886214845892af255c90fc9cb13c9487616f8eeca4370b5c8ed521993fa245290bc3a71dc9485644b8909050d484e780921185c63a524e2c8a91389483e4fd88fea41b132c060520b8f823c12481c89d120526c634388a91361480e3ba92018e621ccc31551ff91fe27ec489424f8d4e00b412786a7005a20d48f8c16706e912c648089fd121511fe23f920308fe12c48f5c3a107623b44490c31d1dc912c615e8ec288ff11fc78191eb23e23bb423f8f03073e12c2450c8a1124147c623f8f03066e3b9415f8ec3064a47ca8f5c3371dc924f648d89fb125512c61928ed088ff3afc258847f04d23bf2458d207117111fe8f892011da247ac76d834b1dda0c74772820f0dba11fc42d885d1dfe3c1436587d90eee1c8439a8ec305963a5404f91d712022264485828688ff47ac76d883d0d5a47fc74c86dd127a1c2c23a92091032279445089570e0e0d3c1a68803241618b423f8ef68c5b10a402b86d108a911fe8ff8e9908ea48248f58edb107a200c68c8d151a2e10bc23f84770b72263c458899d0c5a47c45fe462d8b4a18b4322863b0cc233d2905d1ff1d32132c9058ef708460104220520ba3d63b6c1a58eed23fe345c21480570da2115c32185a30bde1e8478283ff112148262c5858f1dee278e21480570da2115a49ed1eb1db620f435692011da247fc74c89b3136a225c44c88ff11a224f44df89e31032204c2c5858f0d063bdc21480570da21164265831d24121d4477f52099dca140474583c100723b6c36e820f06f6048c004823a89633afc10791ff1d3247ac76d82691dfa1ab441e86dd0962162c2c78ef70852015c368845708ea1c2c90489b289633afc1348efd0dba47ac76d883d0d5a200c8ff8e991a2e483477b842900ae1b4425887070e161e8423a845708aa190c2d185ef24160e14496889913c6206442d8f051d561054449520b8f423afc77e86dd1db620f4356820f07d23c14449885b24162062258c20f136626d444b889911fe23442588001241d48361348efd0dba47ac76d883d0d5a083c8ff8e99008248343d08707136626d444b889911fe2344258920f801204a2906d1ff1d3201041348efd0dba47c48f58edb107a083c90484230d5a25444d989e108821c1c40c84cb0e96216c3bd8efe91af083c11c48a5914a235a905c9e12413225c47f8238a40f27ec4845201a3d63b6c1a4820f0fe247fc74c81110616247444c890104d23bf436e8238a3ff47c49008eff0d9609a419a832306723bf47728ed11e061ab48ff885b1e0a1f643bb8735074e3b0a902c90113fa2472901c2c51dd947fe3f8821323d647fc76d5201a3d63b6c19a832306723b947688f0310ba084c3f886b323ff09441348ebf1dfa0d2441e881313c2225c47f891b096247f6004830a8a1f170c1ba45098a1e185428451fb8986142a8fad1ab03a947c68f88ef70da20a8c77f829f1dca0a84745828f1d8608c48fa83a71da20c9478186b31e06217474c8039013a1ca468b91fb0ea203044e188bd933622f28fdc4290996115422c91f98be247de32385a2a3eb0c8c8f951f185423a2c1478ec3013a0a8c77f829f1dca1ad426e91f123e70e9c76851f1807a108c19183251d323c0c2c780c1088247be45d895593d625528f6c09d018147ae18b83291da23b941d3839f1d860afc77651e99382479e4f588f6a3cb1adc8f1c03f044d478639f80b70519477e36b8706a3bb3a2c8edc0ef1d29476631d85ef0ce51dfe157877b8ef61a2c3bf51d78422018c11d51d3918a324e50588e6990f474c6438c8b0a7a324a643c5530a8e321a8ead0fb222a0fac89c51d38ab215342a08cb0a3a3017c36e823a9df3108c0218441087a3be423d858f1d313be6781847b1df1473e14082790d8a1c7a8e6c71f04d21afc15c51cb879a08c409e8342a39306b405b862aa38f1fe43608828a38b0f141cb841ea3870fdc456c9f113e6251a455c9f513ee22ac456896711c612242da8178a38327644b351bf8cae160c2f785d6a37b195c2af84bf0a5946ee0d481eca0ab19648cb4e09a0aa134c8294d399c1638242eb4d379a6e34e42eb51b98e6e1e7a8dbc5d70c561fec41b51b5a31607d48d9c1b1005912c636e823c895712c42df84aaa36310a42ce86cd08b11cde39c87370c5546be262862b0e6e14ca8d6c5f9032d46ae0d581ad005946a62fc8198a34f267c387ca0313091c36387867b0e1946960d880b8a347280c4cf51a1896a13828cfc4c70a6546761cd813b032d466e32c8467097e157429651998cae158c8cbc4670a61465623386570ac614b28c9c6570ad218f43385191897e14128c7c64d07a6075a0cdc8e71416236a0c8c19b0b86064205ac0b50519463636b872b0f11462e0af81af03e908ae115871b04f54626360871ea30f1d6c3b686a6a30b1d743b786a6a307025425651818bda0dfc422517987b645e28bfc6510bb618bc331517d835207ba8bdc6310aa219928bcc15303b945de318855109c145d67808eff0f4e3b328b9c6510ab6179c33351718c6219442a8916f8bce197a8b6c0a9015a18aa8b5c20d0445) (q (ReplayFast.packedGroup 6 0x87c47b89eb127e270435d80ab051a0a7477f885d23b60b6477683ed0781476e77f8f0122ea473e391874ca363486c7664be1800e08ea14dc47f1d6e00fc16b828d053a3bb414d8e8b1dca0fb41e080c105e6216c2658a558f421dd24f4c03b115126de1d08ee4923723cc23f8eb7007611fc75b88a9841a087a44cc03b0e43083435882268d8b01548d8447f8d8a2954761847f0e563c0433f82531db62264772831d1da21c841a3921c91332954761889924a1227645489e891331b1452a8ec308fe1cac16f8f00912f1ec4179447f8d8a095c77e847f0dae3c0444c921c88ff11fc772831d112e3b42390ca551d86084419a83371d323c0c08887f112361c8244bc6c504ae3bf452a8ec304220cd419b8e991e061fc43568721112e24244d58287001e1a1a390c6c504a63b6c12b8efd107a1ab44d989e10e16205423a920888ff1b1412b8efd04a63b6c23f8ecd07e21c841928f030d5a20f444c8eed113a3c043d582f30e0e245c490c9eb136d227616f86c4913329548f58ec28e4329548f946c58d8a0c5c76886c514aa3b0c1d383291dc91b1652a8ebf1d86084476d889d0d8a3b441a482391202226448e921714aa3b0c10883351d32044418587f124691b1652a8ec30d8a47ac77646c588fe3b6c7668921113a295475f8ec3063a3b941928f030d8a3bfc394885d245e4912362c47f05021b14390872f0f7e08a43bc82810dce1e7c171919b239d1c86114889d08fe0a043628edb0e42295475f8ec31d9a345c780872b23fa0c7492288971172233c489893b05e6476c8ba822d06460c9474c8f03244a48f40678be10c9614042d25245842223fc484823b240b001c14351fd88fe3b34490c3f11241477e1f882f2913b08a43408a551d7e3b0c10891df23fa3b9418e83351da23a6444e8111000e48128fec47f1d9a3b6c1f88a551d863aac8f58f051dda10045f151df842a11fc14086c51d7e1b8478086d50cfe3b6c52a8ec304223b341a4834b1da20c741928ee51e060fc48ef802b06221a9c3978eff10ba47f41438909245f225c49d83c0a3fb3bb47808a5523fa3b0a8efca551db619ec33f8ebf0dc23c041a58eed1d8608448ef88971212484614391fd813e48428efc47f1db60a043628ebf06923b4418e8ee5064a3c0c1a2893b1366477a390c72123fa48ba390c72123fa3b44114802514aa11fc75f8ec304223b6c14086c5063a0c947728f03248a242444b893b1366491c33d86e11e02494c74a8063046e0d148efc47f1d9a0fc410a83c110ba0c4c77f869b23bd494e52a8ec305c649461d08eeca48f11fc7668edb23fa3b4400a8281063a3b941f88a55248a242444b891305e624ec46788b906463a6419287211d7e3b0c108823923ae0d2c74a8eed014e0b8c9129174a48b1c8404c8a551d7e3b0c108828723d619fc3958eed23ae484a390d1fd1da208a404c801514aa11fc76182111d9a23fc4808897113222e4467893b1366278448582870cfa1a0c39087291dfe1b2c18b8323063a0c9476d82811d323b9478183f123be489491e8816a3fb026452a8ebf1d8608448fe89011132242c48e8287074e1a0c772833506523a6476d811106920c2a8fec099113a295423f8ebf1d860844766823923ae0d141a483511d2a3b6c77680dd04da0b8c77e8f010f561cac1438909112e244c48fc2f307d20f9a44eca551d7e3b0c108867f0d021b741438efd121624341368899113a3b6c480891f069247f411b523f921a240c8eb522d90ba3bfa902c30b240a08da8edd2511d55225644a801094ab11fc7668a551db6476c1f883ef1dca3bb419a8337063a3a647818ed102221fc4109923f1d7e0d24185891d113224049168238a47f295476d847f1d9a476c1f782d11dd9476e8ed8eed247e11fc7669255041e476c7768a551db611fc76682d905ae3a5492788ff112e244c179924522e9476e52a8edb24a6225c47f91db24823afa8edd25723b608a492382571dfa11fc92c8ecca48f09045ec51db84ae3bf492b822914aa3b6c23f8ecd068e3b441928f03107a0b4c8ed92471dfe1ec460451db9d1611fc8ed8ecca4b30b543d58f00a4af11fc766925524a6225c47f924314aa3b6c23f87350e763c043f382571d7e083c1a586e10471494e929847f1d9a495605580b123b9494e489847f1d9a4914921873b22ea0bca921c229248549161149244a4a31004782524fa482018c776922d0475295652a873b249d29561298ebf041e09b477e847f1d9a3c043d5822906520cc418b8ee51e063b4435687f1249e1cd477f87e710ba2954914524f86523b9418b8ed1073e3bb4114847f1d9a085414682d701564772926c6cb0eed492e4f5893ea493083c11c823b06a2018c77682d71d2948b6370922ca48f02ac922c735248708541465241841e0d2c11c82370dc2018c78082db1d29477e42d87771e0a1e843e087d11e023bf441e91dea47f0b4475f41cb8156072c0dd91e1051a1cf4315523d8b16163c77b923b885248e62808458a46f108c35c858f088148d619b8f02a467234c4f588ba9237225c48d830aa46327ec48d48e582f622be45788e4a45f0c5c768522d85b23c024f3c817025222944f351f3a3e63b0a915c91f13d62432914c7230dae1d3434389bd13f626aa913c39f1dd921de43b861710fd4896745809d0d963b94781847f1d9a) (ReplayFast.packedGroup 6 0x242423f8eb7041a0b4416f82dd24163b0a007c21f11e627ec484847f1d6e071c766820d001e3a2c0778e9505c20b4c7808ec30e56140a007c1c71d9a002c76d83ef043e23cc47a88fb13f627f44cd8909122a256417984591d861dfc74a82e1001d1dfe10f88f313f624247558d1903863b9222cc1c704360b548ba829b8e6a02ac14e828c801f1e84766847f1d6e083478091750e560e843d582871dca3bf47828003001e027437686bf10e63a2c38f877f08ea132c2808ef70d7a10f213fc34b0dc22f820e3c1c7057e3b0c23f8eb7058a0b2c4db8ebe844f492c47b41c79dda002c76d81c71dca087c47989fb11fe0e8414d41c788fe3adc77684591dfa1ac4005827f038e23cc4fd8909044e3bfc23f8eb7041a0af41638ec31d2a1ca48f54503813a0a1a113c47f1d6e3bb422c8efd0d62071c47b89eb1176002c13f8227057a3b0c2818e8b0076027478287d910e648343bd450388fe3adc77684591dfa1ac40e388fb133625641138321063e3c1468b8d1b0fb221cc3bd850303763a6639884ee838f11fc75b820d038d11660058edb04ba3afc1a591e31dca3a6423f8eb7041a08e411b86e100c611628f1c00b1db6087c47989fb11fe0e849208ec29d3323fc4fd88f308fe3adc1068321063e3c0c74c86bb23c524964fd88f3043d071e0e382248537246c76142278536002c76d847f1d6e083449282271d85249623f8eb72422249475f52119dca0b14928520b9e023a5477cc72b23d5087e23f8eb7041a087a14dcef905363b0a492c925059626de74a890b80c60834485823b0cf619fc11087cd23d5242e10688ff120227ec4fe88f31216088433e91ea924b3bb414d89b6843f08842c6821f0d6e3c0c4928efe853711fc75b820d054e0a9477f829b1d1547f603985d6a3d7027c14351db91aa272c47c4ef980163b6c23f8eb7041a089e14982911dfe3a2c35b803b044e23cc4fd88ff12352f86106823892370af415f8ebf24823bb23e6d20711e5140e23f8eb71e061aec3bb877b0d921afc2658ef71df23bf227fc99b12b113c690788f289df13c4281862a88b33c041678e9485371ca404e921512350466277862a801711fc75b831b1e061aec18c8e99007e0c54772829b0436083411388f313f623fc3e6800b02320c4c1a2835f06c23bb475f83a11d8602ac905873b05823c0474a86e100c608fa08cc47f1d6e083435d803f044e23e44e588d50436042c08c81290056005c0128d171a36162c2c78ef708b22f8476144598522482c8f0868b0e7a116427f862a97c3163c77b847f1d6e083435d803f044e23dc4f589c117c21b0c3648efd1dfe21748e783a11e020b347764be18b1e3bdc2c5802b002e11fc75b86bb08b248f42658eff10ba1ca43a8400b80163a2a4f2c6e90d4d002e18c8e990f9a11fc75b820d06363c0c35d803f044e23e44e588d50536086c1398259071a3bf475f8313002e00ac08581290b1e3bdc2c586dd08fe3adc10686bb007e089c47b89eb117623d44fe89b511e627ec47f8be10182132c22c84530d9211d477f870b0e12201c00547cd88fe3adc106831b1e061aec18c8e99007e089c47b89eb1176270418a8ee50536086c346869b0d421fbc3ff827304b23bf475f8f050f9a47ac77f89e510b61dd43bb84cb05260aa48fe49e584360a6c18c8e99062a3b9418d8f030d1a1a6c35087ef0ffe09cc77e82591d7e3c148f58eff08fe3adc10686bb007e089c47b89eb13821f3436e88f91396279445d88f313f623fc40b91db1d162f8406084cb05ea1de25f0c47f1d6e08345f051db8b1e476a8f5c47f1d6e083435d803f044e23dc4f589c10dba23e44e589e511ea27f44da8d171a36217440b858b0b1e3bdc8f5800b1d16014422c84cb09fe1d448b687291d86482e148828c801711fc75b820d007e089c47b89eb0dba22ec47989fb135623fc905800b000e1a1c3a280c0a4171b7423f8eb7041a08ea8f5c7090ea611d42658450a39f1e8c8e747cd88fe3adc35d87a10f9a1f648f552098f4648a28fece8b23da3b0a8f5cf011dfe21748e751b18846163c21f4d19813e47aa14dc29b04c247f476191b11a3223cc4fd890923d6027c74a82dd24a147f677e8ecd05360b541688f011dda1eac18a8ee51a320fb48f9c8f524320bca8f5c47f1d6e0834143872b07424874780429b853627ec4798d18a3630c5477241c7807e00ec74c81c71d15346623f8eb70b1a0c6c78149258d8e11fc75b802f008600fc01d8ef71d323a2c214859d2471163610686bb04410a6e75f83790612086c23f8eb7041a23fc4848319062a0c6c74c8ee51e0600fc10f88f713d6270414d8ec3075e0e841d68eed2362163442d8f05124a3c0468ac6e10e564912492c3fd2416222a2c6c47f1d6e083401f821f11f2272c4f286bb1a3234548f582870cfe1a0c39682390476204c40b8067106216341ac860f124a280c4ca51eb88fe3adc35d820d000e027411d8e8b0d021b7440b8efd0b1e1afc8edcef700a248f28d8c47f1d6e1aec1068eff10ba1ca490891da853711fc75b820d1dca00fc10f88f713d6270435d829b0e761cd491691da853711fc75b820d1d9a3b9401f821f11ee27ac49f88bb11ea27f448a91eb1d1603bc74a80b1051a46c415d82db1dda3c041f686e105e608ec3d580071dfa1afc14d51eb88fe3adc1068ecd007e))) (q (ReplayFast.packedGroup 6 0xf860fc83e08537086414d51e1843247828c9c5f52325462e32d918aa60300b4761815703254bfe0258506a5fb005407552fb83524be60b283e503eb196c0fa52f783460f5496b52f588d2175a979c431090d4bc62a7874b22b14bbe0ed860b0a3145be2f3865102f649448b752ed829a4bae2f3917f25d323944d452e7829a0d722d1c6470b0605042d1487f8ec2208c43f52e58cb2119c2eb52e38cae18f42b48672a5c3281c4bcc9a712f14b7e4c58a06a4bb195c92e4d1988ba46842438d1912e5259e4ec85b312ce1222331c6510cc528062f28a00a5bb05ec0e58848a5b718f42af85049403280443152d9871e4a4296bc6550292077295dc53f25754b5608e9234a5a704740ca52d18b56239a967c85710aa1a9a966c619259718a443e496593e62592964d25102e5237e46f89f3128e0fca956c63f25594b1e3cc9196a58b195c31f88810ce949ae32b926aa45b1d0c91652c39062212290dc5f324354b0605d84e4a57f25ec4b051978cb603a48cb45938afe164a95ec65b0c7e17dc0ff8674a50f195494348e78caa0fdc4a18947141627cc47389f103ba16dc42452bb88ba122295cc97b11894ade4738a0b13da212295ac4310909228e008899b11453bf632a8efca437209490d52b3829205da958d1c111c1262e4d3898a929f0424466c94f11994abe0b9924f118d25ee505897a82fb1b9c3cf417382fa16ac0b952ad910245d2955d24f128d167e2c1859e88b3160c22c49d793b2275a954d02907da406a953c9231339486e2c1864524354a962b29054a5470e0437a477f8caa1dfa500c84506e30dc450046f587b205241f986f51d294a8675b8944a52717b49495247a50621120a1c143248d4a7e3828488a53b191443e529b91064a6617f8418a52f12fc315529581920752949c177039621121b8ca0313dd0dbe1b785d506e149869308840a52304dc0ae928f8be60652946c57f101a16522d1c8250b454a2e1df83f2a51317dc92fc15d071e497a943c1dd0dea0fda942d1ab039d4a0e38789ee923b19442f28633123947e62c191f8926f280c49b52818afe10c42c849239416248a93fc9ef10893bfe3238efe931f282c4c785b89da30f6c768922ea4fb468c1fb51f78b0647da93dc583026e17cc2d151758cae15bc2fa86709da3239c1df8ed0929b253c4a649a5934a0efc8ba5279826a49de32683d103a125fe4ec897ea4eb02140bd5273904a191443c527187320642937c88524d549b6382874b222d49ae31f8674a4d317a43828848a4c7195c0fd926287c306a41f0465f8bc6155432f52678aae02140025265a2da00b2931c16507ca45f2930c5b30911497e09a8194a4bb18f42b68670a4b716d40ba5259810a05d292bc4312055484e4a1894b1416269c47389a52426077277ecefd029226a40ee88f1929e23c292ac62910f1249e4f98926a4a705dc928c9a1249f27cc46f524b8e9645a2924c6412469491e098802c8eff1dfc0ee5175a2ea0fca922c9431296282c4d388e7134a07743008662a4830f9c814523d829a0f7491e51e3a3c6239a91ec5e70ca2068c90c81dc91df23bc8ba83f4a473160c32185a2a46b160c2d1459f8886167a917c1531d29400e80183f11fc548b6259850ca453160c2cf52278c9a48961e88878a43b269c4d2521b826e168a90cc19b02ed485e0a48e94a42b1e043dd52138b56198a908c63322fe482e4cf8a031402481642783bf10c5478e505899c87c3196c1f0816503dd4776102864103a12f862f0857f17c147668bf83f3234726948bac9a712953c0e324876710f53c0609a81d09dff04dc0e84efd8bce198a768ca0b12860fca761c133025a00b275fc467095d3ade5018a009d2b19541ec81a303b93a2e2458985930a34665018962930f27cc4c34d178afe176c2ca8d15a34e45fa5f0c59502ee26de4c28a0311b925664c28a0311d124960ac8194923b218c331891ba3462802484c84f10c523fe06c810691ef269c47748e380f6041a439c9a5134e27da3bfc3f30deb239c50589428de70f6c1be90028a07195c8ec42238086088a23fc5f10c8e168222cc6430886168211fc3810bda05ea11cc6f50de6175a112c28b0d4d072e4fb800f934e238a002c4591dda002c76883b11d86003c169800503964774766421f8d7e1de20e5c4591dda002c76883b11d8608641cf8ee50532345c68d81ca801f1164776800b1da20ec4761847f1d6e083475f8351043e3a5416d8f010dc2003c11c421f88fe3adc75f800b1da211647768351041a018c0078236800b1164776800b1da211fc75b820d043e3c0c35d87f107623b0c16082bd05863a5475f8f0100c60d44370823f11fe24044fd89fd11e6247418580050449087e28189fd11ea087a281c9010a063b6c196877e8a071164776800b1da2246c281477f9dca002c7688459244d140e1d88ec288b311fc75b820d08b23afc16882df05ba3b0c7808e951df224344f588f7043d116622c85031d8511660058ed105b23c043709249001f249447f400b88fe3adc106800b1db6087c47989fb11fe003c75f84591dda1dfc76182d7249e3a523bfc4591dda003c75f8503843e23cc4fd847f1d6e3454485921288b3003c75f821f11e627ec48488ff00163b6c23f8eb7041a0d2c9208239046e3b0c33f9204838f0134016400f801e3bb410f88f313f6) (q (ReplayFast.packedGroup 6 0x137a9fcca07243a19929fbc4b512b94fd60288452a7e717540ca53f18c4e142a9f7c6cd08ad467622e919ca7db18bc2ed854908624cea9a0d3410b294fae22b86c90a154fa60fa93e781ba038c01653e58c9a4f8e93b83d125954f8606893df8ac212fc9a253dd8c964f6e8d581d093d711744f553d9a72221f28c8c56123214f5e1218078a7ab01ec1bc8190a7a716fc2e9819692832504008521581a203cc90a8532a3f719343b3856b018a47ea9e8c33b238e0d0a9e3d3c70b254f3e4bf89a2a79b05640cc53cb8b6a14629e4c53923394f1e21784aca78b0f740d19304a603056c98053c38e964d329e0c60b03b54efe3978778a77b01bc13d52d5810a4b52745c4310c6a3a2c2c953bba48e16529dcd2530cc14ede0288454a76b4b7c42f53b38c8e05041c692350b42209c22a862d14020a0a9d8c14901b205d49d7d24f26cd4eb607291baa757029c06753a98c82074a9d3c56526b94e962b786410bea19ca9d1c1a9274305941f281eea73f117406c939d26cd4c369868594a73b2594244525b891612242c7925aa73713949ccc60910bd4e5e199832d03a14e56217811d0b414d862f588030b4a10bc2459361090d4e4e2da817aa7231894286538f849220d437b538d85fa1d0c3f2538b8096025a9c4c66f111924664518918a70f01ac04b5385829227ae06c89eaa70725fc47653818e8602ec273537f8b6e21129bec0d102014dee1c6930890ff1d9c1e88f0310fe4de6312850b0a0a014422b49b7936e05ca9bbc3e526114dd6419830f10014dce8b680cea6e317bc2d149fb8bde27ea9b7c6a70f2313143c8852aa6db1c8c35587090e9e266e4cd89b483974d4c0e592c2a6d7011c04b532b8d2a20a24c2c48b130a16420b0c16126554da60d181daa6cf23ac4be89eaa6cb4d4c0e59180a6c7068c96b53618b6a20f40bd535f808a033c00e8096a5ab179c382848b091216d42d981750b1e210239bc80325a914a639b852909914b0e1bf92c2a6bb119c296535b8be2168a9acc89110ed4d5e1e8887ca6ab03140165353829a0dfc0bd535188ba14624c8c99113694d3e0258452a69b213c42f534b8e0a49829a4c6c70eed27c60b389f0a68f488436486cd10f94d163cc852ea68718bc406917f234f469c2c853418e1e267c331533f92ee262299ec23504f94cee2c9870f2673267c33052858c824a1294fc45d253d4cde0af802ca66b179c33353338b8646ea998c07b090d4cbe1ee81dca65b01ec0ba532b861a046a994c6cd08a94c9e9418590a64b12fc295527f8bc2203431b859517c21c3c2db927ea64719043395321896a146298fc60b0a314c76317880d263719848d38594a633057c08d53178b4a18b41a1531587562572989c8a313254c4623c898ea61f1b0c22a530d936e05d2985c24105d94c261208374a3e3091c8f851eba3d621028f2c705091546be4b991af23ca10bc40185a4a5df09041405245912a233a909c80d2301473e0bd924f239d47ae2d98484a3cb1c1442551cf9342199a8dacc93133a199a8d7c96512e61c1424285b31091467625a8516a2f71be41414d1784820dba505c4e90c55280e117822d24412806023804b0b4127f603885d693f718ec33849f38e86217a4f8c161005927ae32992ee93bf19448bd49d98c6628024e7c6512489272e3289212915717ac45549c78cb646d24dfc62f1a2d26ee32c91ae84471af411149af8d56473a4d6c20f23d526ae10691e4934f17cc8ce41df8caa077a11bc20f046d199e32886668617084c185423b841e08ea143c211050d10f6211843c887f108c21f4441884611022cbc57f0b2d088610682208a33194c28c45958afe16522c8c57f0b211996328866483c719540f141db8caa076a0f0c65503c11476329851c8a2f194c28b451b8ca6146a4b7c9a712dd232e4d388ca92d3269c4b4489b93d6226a469c9eb11a524be4f5892e932327f44c8495393fa254a468c9fd11a123d64fe88f4933727f44df497793b225da464c9d9119116e64f985b892e727cc4f8495f9406257a4b6ca0312e51fce50587f292bb282c4b64935941624d24a0c94112b9229e4a088a6933325044e74997928226ea4adc94112b512f64cd84bc88cb266c23248c39336230a45ac99b116924c64e5893091ab272c46a468793f61a1a44ac9fb112926564fd89c6918327ec46047f393be1fca343c9ab0d0d264e4d78686932326b4343460f932e183a4b7c9990c1d25b64c9860e92bf265430745b9932216e225ec96d097925764b784bc88cb257423248a792be1192008c8a70021227e44f80109137226c00853078dba08f6107823c8cbf194432f530582a6077632a81dc8cc31944330459f8be2190c2cf5303835207dc0ac81eea30320c48c051798caa45e2963c565258d4a26102928888ff160c23f526f8cae49ba91bc041246d3be61088ef8a377196c8dd519f8cb2467a228c42908a1115e21484569003161c40040b5843202d208dc589023519de32b86768ceb195c33a46738cae19ca338c6570ce116962c185a48b43160c2d044c9885a1322229c42908a5115621484548a5b196429646798cae19e2239c42b08e50a3610c828c8a5f1964297452b8cb214aa298c6590a6114ce32c85328627086c18941f38cb607ca8bec65b22f907b632d81ec83df196c0f741f18cb607c2971c5f525c5) (ReplayFast.packedGroup 6 0x52c60a4921925ad52be02a9220a95b02148b753b1810a4ec2a55c773057552a62ef85ed16bd529e31a8594a94b1bac37485d6a93f527c29654a38a963a2a5a2d4a3294217942f685e91689528e2ed85e10bba2d12a50cb630bce3382a4fc2e30a5552764b684e4a8b71b04a2d549b8aba141aa4cc2110445525e1108227844e0f02929d25322e152560a68176a92710c42c95491906230faa47c84510e721cc330548d90622cc2a45c831188952262f68973249e21242db8176a82710c4a0954878ace19daa42c3010575520e2038674a777177c4068637277552060a69292a8ff15b433b547d8bea19d2a3dcf0d1d1e03e47aa54798ab61992a3bc3db02a6273c1f95475812a0e540ae91a8a8e70dbc1918278a8e3112409f847ea87f50fc253546f938a1d3aa36d207050d4de6956863f0ada1d9c9bc8f02a8d7478c5c054698c921d9c2825467901a2112a32c3911d31518e0cd93c4a8c3005404b52ef85f64bba496c9531259517e058802ca8bb0234016545b8d7e21daa2cc0e90a65515e17d9426a49b1cd4926478397c6081c3c154558ace514e3cc87ea94b34e0c28e49418c2a19c23c1c78317c629644a0545187aa513e1c5929aa89b0e2ca24544ba49e05d2a24c3df253529666038b2717fe29641e58c0b110645fc4ce8c93072e0c1c97b8418a88f200c4b99180a88b0d64a21c92311b551062a8855717c950fe0259220a87b10b43154941a8462c9c6038be314b22ffc607862f0afe0524328917f133a267c3878eb7181a20349a185950242047c2118c9314c22502367c6cf105150b61c892989283068c42781db12ba217c06980d901aa1c9c2678940a783265c00852d5a65e198a602d21310e645fa5f5c9a9119a041a5c0c62f0cc12c868f1917e8f072f8c1038c07164e1e0c5ff91731342493c4b2897317d230342ad92d48397021438281ca94b7092c0164811867e0d0c186822d14b600b21c2c8a312660e123c1cbe30f062044a118c07164e0e5c6068bff164229648bf899d0b861704649943d08024c22590ca5922fe26844b98b2123022f7a590d17f133a324c1e593c1287920463c185c30b822f8c1cb881116422fe46028c0303f22e045f58bd707be4c225f5c149101a18dc5f54811964e2f8c1cb8be314b245cc4ce8c930f4222244084783980e2f8c3c18397284650b45935435848209eaa16cbe3285a2f8c52c9173133a324ca1a943d879650ee0d1880925ad50d66498415080250d2a1cc17500f609e2a1ac14914c6299c0d181db01a2036412082e517ee0dbc176830f0f3a1cec353871b045e09eaa19c7150e361a9aa16cbff285a45cc4d0897317be4604606542d8796156c8b988031342493c4b9899d0c9a50b443c862917be15fc4018651029a30341bf883125864d4c87d8177131e1be403d811d08b612b41a181d509ea280aa16c3cb22e64f0620a8bdf10064f0460653c794060d0a9e1c6c70e5e1a9a3c1cbff0f06303a9e0c9a112e60dfc41892c30df2509a3c1c783164d4cbe4ce8c9327892f560a9917f133a324c0d1932e8f072f8c1cb8783078a50a41ef8bd508312fce167852a97ab0bec5f14bd3802a296a52ec00f02f5296e32580c523e920465f181a325ae0f14404c3d51d311e0e31b8be317e62f8c8bf89a112e629748bf899f1d6e267464994290c6e2f8ca11839702921e0c5e9863722fe267c0a489a112e63adc4ce8c93242650ca3c1c3c5029245fc4d488cd1342493c4ce897b1926156c3d08803101a2024408943517aa1e0c0ba811d0b1e0d0c116822f14b61dec5f78a030e96453252dca5b04de3c14a168efa94b750e452d47838ab645fc4ce8c9312f650d40a4899f0e1e18dc9e386f90f052f56401917f1342493c0bb90fb21de04742c7885d068643dc87f822d045e13cc9104bd3a7862f4c5ea936897e72f5c0fc814d1702300c4068beba30227b44f78c931d6e4f049e180d101b22fac8cd8bf2a86f04040ed80bb033a07525eac0d101b2466c5ea5433a7862fbca1b93c187ba078252dc4ad094e02340498a5a94bb297490981f9170929760fc8b7a94b307e45c347838ab645fc4ce8c9312f650d44d189d7133e1c3c4b6863700f601fc0b88593085e12a43c18bef0e964f043de478394ba296423a84cb0aba10f45fa84ff01b24e1423081db1326182c3c1851a94b7296c52f864b0aba47d4a198bf4a873296c52f92210c9650b4257808d23ea02ec080943781a203648cd8bf4a85b192c27a855d03aa50b45fa53c780f605c49e3543588b6119c9c28bf4a86702eca18c0d9020150be06c8bf6a85b0674a15c0d903b550a63d08888a84f2684927899d124605340bb817b023a01ec19f8281061208d41ad4e9985f61062260c4c10c96141c28281b51d3150961ef8418a847508c58f85e717f1508e2f085db16414f0607c80f327821392a10d16b283f256c47e541da182163c7d0541b8d9211520d8c1b101be07b2a0cc9ff10bd505e06c9350a67f164499f84e6a82b004c07554138c6a468499f8590a5074a0c4205411909e2572a07c42f0a1950361cd8194a7974f2c0ed51bd88de039c8de49f991e227e2a05c0c5039d502690e8662a80f0e6c0c85405a76e0752a01c15d03315006233852aa7ff02240ad8192a7fb190c91c85a1100610bc8f546098c1213929fdc97312ca47aa9ccc74b2732)))) (q (q (ReplayFast.packedGroup 6 0x23cc1458219041a196432d82d505a6385c6a982410f0a2edc32c83dd18691e162898e1101b21c8c4ca83d50cb2195c32d8b97149a293c1eb8ba52a8636943d087a30f0a15e470986870fde50ca6d2c65b17921e1c3ee86d71c2535b617a8e050742375a69cc20d0b9617342e785bd044622a42c68d39007e386428086c51ad936861828888854b083411188a9044200d401f86b10d761adc1528d77055234ec6818d271a62350a6bbcd1f1aee39dc72c8d318b3a5582695cdb31b85272617c82f70cb2195c69882a91bea1adc391822111fa27144e487510e9a132c3d285771bd9272632b885b111e3802157c06304750a9673682a91a7d0a661148d2b053236941578da11b6e27246d382a5059a56846d549c9ab3e0bbc15983c3079e272432b95a8ab3f1b9c32c872f0f7e1e7a6d0cda105ee567c6d695ad1af9567e3c086590cb60f54acf4da19b4a36846d695b11b4e0a941d08daaab631e0432c865b05de567e17582e71b6b029c03a80ea9b4336946d083cd1b6a0aca6d0c2c52b3e1b846d055a9911e36e26dac6571b721f444484db38dc208ea157c229053236946958db31b6a0abcad48d7d1b5656b4ad055af8f42559aad6c4011b7156ae3af86a6ab5308a46da86571b722234ad3c7691121568e05380ea9b6736cc3a195a3079a36aaad2c38d2869568e6d283bd05665684166959f0dae36daad0c3a11b59567e16282cd059636846db8d4b23ae12c477c559d871e082aaccc4750ae536a603186dd047527263e38db8853308a469582911b4e0a746da82991b5602ac2e685cf0cb656644e48db705b20b546d68da107da2e941cb83751b520d2c5cb49c98cb619645db8dab0e461e9c4e48bc91b420b441698dad1a960fb428982f3174a36c448995430fba26546d9959b8dae1e1aaccd5991b4d272632c865b139156666da8dab1a5619642e685cf2b3636dc16c82db05aa36b46a583dd07da036463595991869566e05586590cb61c8c3d3959b1b42272637087871392240c11d805b00c603ac6a5559b8cb20b4416982411b5a352c1ee80d9186956661c58374ab2f20749ba55958162562aac9c61d0c220752ac8c0a72b15561e33286670bfa169c28c4b818bb62e02728d5871ca135460798d50ab1f08ec384958d932e241aac5c06b01d556262e585cd0b9e16f46998d41059a34daac3ce7505be373aac2c7cd050d0d5e2fb867486ab0d5c2db8354ab070cf42ce833aab0300d48b5557f8d6e55dcabed1e90e9d55ee36b95798d6253c4abbc03b22d555d624c862caae719ec33f874eaae30274143556f84060732ab6c0d90a8a46d40ef556b88ba14fc28c55698bee08240ca55678e5e1dd2ab2c79508da14aa3b1c643097e15843b1844d0a09558e06f91a4aac3127c361804b08ad557e10293a4a86314f4a18533f8bba4cfaaaec5e30ccd48263559208aab7169c2da866123c60772aacc64b019a0752aabc5e90e0a4feaaaac04b0d86127c22a55538e6a1b2c14b8778a08341147f687b12081554609b85a0aa9f275c4d1554d88ea1c7aaa5c6c90d9a21da99cc54926711db6324876d10f555261a19547822a0c4a552cae70e0a2a92aa2c4fb0aed550e1cb95418602106249fc93f2a7f479c8b55091874e424298dc5db263554f646689a8aa770bdc159546b8bb651aaa9cc20924dd02d605a862a90e721cc4245537811e54d6044802caa6718ec2f78674aa631ba441b4b518aa2156c5a8552f894e09dc25451b383f246caa96c5e50cc554ae28d95298bfa1982a93c5c307c645f2a92c6310cc1548e318854f0cc1548607280df0059547e0798f66aa3b0b4c13e551b8bce155c042866724a24d4aa8cc9a122e1545e21286db08ca26e438455158ae6544e3f685250fc926464c88708aa23085c10a827caa1f014c02b85a0a903191c914473792e6493c39b44598be2167c22c8803023a5202a86c20f04260d6aa4ed49d133d542e31986608c0b23b44bf88eb0caa1812a84c5ed0e0a02140bd92b10915181606c845d0b72181428c54838bda05da0e5c5ed03951cde2f691810e6e05daa40c831290110162029482aa0f461443d550581e63de2a81c2450ded5406263802ca9ff17c422c54fd8e661322a7dc5f1095d53e608d802ca67b013402885a0a36706a40e941f38df24cf20ebc15f03e607c40b191b2839b073430c81d69327181425a84b7131e264c0308464a9ef179c33154f5a19603e47a454f3a2d653c638494ef932e23f2a76c1a90c9607429e0d3c10e114ce6218862f234225b499c4fcd9fba3f841d38fcca9d7170c2e984ac96432c84982533d80f64cf2a74c6b122d6539e278823aa9cb220c78153418c5e4d02a71c1f929bd4ee631785db27714c66063802c835f06bc98c54e1908a0dc443354df8c9a537a0afc15f22f9537e1e594dd83520742a6dc64929b31dcc43d54d78ee61432a6ac8b51371534e2928576a77315449dc54d18a72533e25a851aa99b1da443d533782c64cda5a1c5df0bd22d0aa65c3010ef553260229386a48f2034923547f8c7a51faa63c74b109e2192a62c4312065491e9238590a98706ac264862a94b329640f1533f8c6a10c499f54c1834648661ee815324324c129d8c45d276152fe41893baa97b479c45d54bb90623132a5cc769057552de0898168a9531794a5454b58ed20acaa59c0cd0575) (q (ReplayFast.packedGroup 6 0x1bc43cf87c301e603fc6ae49c99bf2567c6f891d11b7a0b846a8457187660a941778299045215c415982b1139237e471f8d211a06358c4858dd10cb2195c32d82631cde1ac411088f5122a0e9c1d08e211ca60d9c1f383e905e61e843da8d09aa8a398a681c6590cb656424e4c6590cb6567c4e48df11a3a340cac88d5e9a07567c71c890b1b9a0b7c1d08e4e93931ac411088f5122a27246868d111a0634144858d0907420b7c6894d038cae340c3d087b5000a341e27d94d29a070bcc1f682e31a252726358822111ea245432c865b1392341cac886b1044223d448a8d1b1a060bca683c6590cae13ec3e185769a071ed46f68d5d1216372a4e4c72f0cb20b84378879f0f421f0c68d82f28ae30ecc14c8571053a3504acf8d3f0d620884479920f123f247c16a8d2c923f1b7411d806305b634922b8c3b3054a0a6468188f5122a196432b857105e61e8468188f3241e1aa46908e750f621ecc7378e63094a15e2354c7a10cb21cec16a879f05b61b5437386a90f6235841578dce8d5337341578d5e8ae315c41f4865b0d52340c1f888f31a4e348c90782d707ce0b646b183451a691aa671f82d91c6115c61f486570cb60fb46488d071a210ece15282990cb2196c4e48d3107660a7405585710d520bcc48f80eb05ae01ac68983ed1a21247e14c82a5139234c41d9829d0ae21aa417983e90cae196c48f8d391a3e0fb46488d079a0e363a68fc6a905e60fa468f8d2a9a730fa468883ed1a3f0fc469346a98f4e1aa468f4d2b9b860b44718491f923e13c46814d278cae196c69182d107ce3704ace8d809a47195c32d8d911a26341c712491f8f020bbc32d82350dc2293446b82ed1ac20d143d3891e9a07083411188a90442163401f86b10d6e340a68dcd1b1aae03dc71b4d1b87d2195c32d83f11a3603dc6a48d071aa9346e32b865b1b2e389c683c18b04151aa632c86570f421e9c3d586a90af212947364c9187da0fbc7114571853a34c42b886a905e603cc07f8d5d1c6e0fb416b8e4c8d531eb43d38e5e8ae302ac14e8d310ae211d46b580cd006a22a447e89c511e6483c32c86570cb615dc3d082f301e61aa435b87230e9a216c6488d5701d60b4c02d8d2a99230fa432b83ed111a359c16b8e548d5339b43ee8e7a8ae3033432c86570ae50ece14c82a513920bbc11482b30d5223cc47d920f240e265427f8d07076615c432c865b1a3603cc07f8d5d014e03ac02d80751b66372a327c72b050d15c603d86590b96195c2de84a9095a13ec3e985768767348c02186bd0e8634c42b884751ad60eca2b8cc91087a349c3d6857109f6193a693cc910cb2195c68d864f0a82155c667876b195d346e32c865709f615ca327c6590cb6193a648c6590cae196c26585730c9e196432b85510a7a153464845718cb2195c32d87a10f5a15c4327cded1a361cac77c82871aba0264ac543b39a4611d421f843d0afe18d43278d270e563be41438007014a028c6d98d390f5a13944b8895d07660ebc7188d5705ba370a69cc5cb0b7a34ec29a8d39094d34ee272897112f61e2c3c386df0a3134e632c86570aa214f438e8cce9a4f37846868df1094a37b43d682f307e209dc6ee4d239a761cac6f44d078d52014428086c92476115423a8d231ad6341a354c8a90d520882683c6c900a2140422a8d270e5648ec47988f9240e235414380031a7205046834d2388ea35ac693872b006a348c3e688a89a4f37c469e8d269ad71ac43d586d729e20882691c475006a22a447c88fd11aa265c69186b11ab71eac6a1c6d70e11348e6918df11a7b125c07f8dec9a47162c69180ff028235d424b8d729a7737a47198ef9050e0e846ad80071c9236cc16e8dc69a730144280923b08aa162c6918d279a1a127c6f84d23850e003409446a98d761ac435e86a9005e00d401f8d271a4638cc6b88e5b064e0e9c70f4d238a02115468386c51ce255546914d079a0e127c6ba4d31841a245c48991e7240e088c4548221000600d401f86a90cfa1ac435d86b71a060a741438d279bd235ac6fe85010b3a52ba681cd771cd9272615282ef053208a415d8d030f4252e4693891723ce22a44e482209a4f195c1798d4707d22232681c6571a06088447d88f509fe24546a38d2707d22242693c6590cae0bcc3d68d3d0af215dc2798475099634ec021843c9a07195c35d8d431a8e21c444449c98d76350c3588d3f0d7a34ec01a803f1a0634c469347858cae2222152c5cb0b9a173c2de87851a720a9414882bf1a6d0a9614c8d39054a23cc9038785139236dc6d5890b1b7e35641678e529b7f0b341658d629b5736ac6d24db79bca0b346fc4dab813e0a1c3949589055239424e4c2a511e6481c90789c90e563be414380071b6636966d282cb058a35326d2cd59058e371269cc785053208a46998e071b4a0acc6eb8d3911e6483c9038dab1c2e0b7c1718dbf1216354a6d5c72b1df20a1c6a9800705ba36cc6df4da58f0a381c6998299053a385435b82211adb23cc90782d705a20b646a98dbf1c2e29360318db28f0b0a646b6878505220a94479920f149a0af41608d2d1a4a34d60318236949b0a4415e8d2d0696369469a47859ada0a64699829d1c2a1adc11088f3241e1e146df8a4d0696380c6d2c65b07ba0f5c1cb8ba4949b235c11b86e100c6385c16d8d528f0b0a7470a86b70442) (ReplayFast.packedGroup 6 0x358e2f995509ac318c429c84b5293a2e026afc769079e21da6aec6470b413566a3581dc9a930a4c3bc4d4784520c041414d3d950e10c45454d3995962acc2188ae09a6f0e04a414d358c6e4ed42ca4d338c761682433c59d08ad218643085ff10cd34ae32083569a53179498e4d258df2569268fd1b503c1347602886c924751e4e3cb87930d4d342632c86572a890c7e32c86571cd639ecaa28d4685330c7c14c8be2923f083c8e846a9841e00d435891d10b9713c48b5431f8cb60fa448f83e7071a196c1f4891f07ce090418f85cb05960bf468486a91b3d34261f486570b9e196c2de8d1d0416065c13386a91ba6359c700890b1b71172e18f85cf0b9a196c1f4891f07ce09041b985cb0cae16f468f8d091a3a082c0cb8d5905d2357469295a5064a35b218fc65b07d2247c1f385cf0b9a09041b9830d0436172c18f829901560afc1468d090d3a0c7c1f486570b9e196c2de8d1d0416065c02295349a4b195c648c7c11121247e2e583e90b9a173c48f8e311a823244984491f923e349469c8d909a4b247c1f48c911b21247e1f486570cb6349448f4c91871a350248fc5cb07d2173432b85cf0cb616f448f820b1a3a05ac0cb8c911a82344e12d83749923172c48f85cd0b9e096c13a83751c9e099c6b78dad06860cec01f87f906261ac4085916b1393476c091491f992234f2469cd7322d5172e18f81c307a20fa46af431f9a560c7c69a85cb1a9234a46c882cb1a12363416b82e305ba36146cd8d810e561b84ab8890d23ce240c4f488d71afa0d2418e8d8a8b9734d418f83e90b96173432b85cf0cb616f448f89c90416347416582c1059e36940b58d371ade37947298039013a1cac143890d1206234c09180091b6527266c4831f07d2272248fcd891a6a34ac18f83e9123e27266bb8d66923f27247038d3307a20b5c6eb809d123d27261f486590cae196c689806b01d60f4404c80b11392247e1f482e3123e0c746b18e011b72351c73e803b11521cacac24d1387d2344c32d83e7123e0d9c18e82789a27172c2e685cf0b7a34dc07c8d129a7b38c470383f11c4934d614c865b1a6934ae1c68d2a9a6b0f645c34d2b9a7a34d469583e90cae0f444e44d359a7a0fa46a08d349a7b0fa46ba4d258736082a18fc3e90cae0c7c4468d3d07d2349244ec89d11f90c7e18f83e9071a35846bac65b07670e341f343778666075218fcd3d1aea0ecc68f837707d217342e7865b07ce09041b9831f068a0c7419083671a8e35e473f8db91ba600e435d916b00c613c411b43b39a7a35d41bb83e90cb6363c1f383b306ce0afc6dc8e011216374a6c7cd8f2b260c8c1d94d8f863a0eca6bacd751b1d369e2f493389b1f362469e4d2587a234921d9c5cd0b9e196c1d94d8987d234926bbc3d11ac535d61e883e91ac50dde1f48d2507a2358c72a83e91a8209041bb4d73916a23ea6b8c6930ef135b630d861110fa358a69ec3e90c3a195c30881d307a234f26b1c657111935866a08e549abf195c69e4d5d8f8e1aa26accd031a49355e19181bd05613556037806b05d1347e68f8e469aa7030c0164a5b8512296a6a8c28b0565353643c95a710f9089611282b29a83196c6958d411a970f745d24d419a5630721bbc5cd0b9e0ddc18a83748f9b3be43e6916a9a7f1ca41434d3d911a367a691c14925b93436395946c9a0b1c8c3a74299879a0a6405d8d0d05ee3414687c2290561341668682f7079a0a641448d0504520e5c6878da71c0e35b44f44d0f9a7a343c6914d3d8cb2196c0778d5901f203ac0358d129a1f0b5c2008d0e9a47105c6be82d705a20b644f48d491b0234ec6cd4d0f81de359a682c3d50512343417b829904520e5c6878d051b4e03bc6a54d0f8cb2196c169958b04f1341614c89e911ea245447d88bd00760f3468682f7072e550c11480bb290a0fa469e82d51a0a0a0c68780ef1c2e34fc70986d70f421dac3b287d72af2348c23a804b08a934fe04d86590cae03c4708920d0aed343e6a98d5f1ac61eac1794d0584c6343c6a980f91a09343e07780ed1a1d34f613d959f05d934ee2788a4c9923324470283eb1c0534e61f58d8c9a6b34946c84d31848a09ea696c3a9262934361e68299017634946864d2b8cb6349e1eb83d9172d349630e86111a3a0752691cda71c22384c7058d2188f655ea68fce2f07e2387268ec6570cb6346e09a820a9a23196c1f34d0d85320f34308861d0176074a684cd8f1b120fc46c649c9911a395248fc5cd0b9e196c1f382dd06e515c602f8db287670f9c162837286a30d2c46b4299879a0a62152c09f050d0a6614c8229054a0bbc1d98571006a22a447988f5241e24544e4835105763504acf891f1a7d0d461148299054a0ecc2b88035115223cc90788f5122a272414e80ab06a11e1602f823c8d53195c44843518cb2186c32d861101e603fc35480eb05b60b4c16b805b1c7e3744729823706a20d2c1f68e211c520bcc18d87a110fa1e1473e46a98cae358c6ae86a905e60fa46b387cb11212726177820d05660ac44e48d0d1a12567c68880f31abe47446a64d1181fe0b8c68887a10f860bcc72683ed1c6d344632d8659014e03ac02d872f0cae1e7c36a823b1a0e372a684c6590cae196c71f8dd100be08dc1a283a11ca60f9c1f482f301fe1e846844d0d8cb2196c6da8d0d01e6358a686c6590e5e))) (q (ReplayFast.packedGroup 6 0x51a64fb921d252149c6101813524e1515e36494aea85f30e48d38c1ea81b10c48a34d139a26105a4a7c3c5026a55bc101839910b6222420f82ef19e604d40c8807b017618e42f28663135215444a753f3826a4fca538ceb70e1e18e42ef880d0b2229c442151a78a9210c48d38660a7e717cc7248eff1c3e46aa21dcbc9087633ca9f1c52f0a66119c2bd53db810a4d829bcc42f0b4910ee21d937916cd4ed617d9381848251ca9bcd37916e54c661c583c5060208a48f8833b0566521418680ab26314de631c85e50cc62674649838b078a216c444943a965b2cb491a53658c721794331857f1ba220345ecc99f1d6e267432a86390346213c4ae8a71899e217a21dcb670c72179433189a1249e154421d811d028234a45b08c3906fe4aca21dc3970c721794331899d192610ec5388647078a179433189a112e6132c0a48c4906fe460439b8803165b17c498b443b878a18e42f28663134225cc21d8b61187220c41bf9181114e200c48cc6f928ad10ee2a883c50c72179433189a9119a26746498dd108762464538d3c5165924666e884231a52216c602811f14e22f641148dbf06864f443638d47290a01ec05d810902020bcc06a80d312312d9e5b38cfca5df0e5c9bc4cdf8c5a16925b3ccdf16cd4a462a89524a4af085419d4cdfa5de080c1c983cb2522132c92f85f91cfe15ec9b28cdf193a153492b5365994e33ac2a49256a6a7200c70ac5f31c294bbe10183cb099604d493c8e39873255bc0c881ab035a38e21c8c39125dd2d9e5b38bc8a67f024c116827896cf4cfc9a98b670c622d9c2f292d516594d4e9a9933fa67e2dcc6799171133a324c9b253798bda05ec424807b0df20a029b2c38b02922bec57e81a326c6076c1ea80d101b2335c17d824106de0bb4172830f0e761e743539433045f08bcad2533f97924cfc5b9935399e645c44ce8c93278a312299fd33f16e54d0e3268141104a4c5a99fcca719e605242f6838b079645c42a4899d1342324c4bd924f15f62bf40d1936303b60f5406882fb04820dbc17682e5061e1cec04289eb02ea335c08e879d26771a9c411822f06854ce66499362a64f4944a7b531d848e0a0298dce8b079a4f6a73fd3f51cfe114a98ac3bf0de94c2641e83f69d7f17d42b18ebea5a3068c1ec92d1250d4c0625a80d903b64e0c28c520da47643527efd20d1fbd43ae8759000a5bb4a841fc4179845205344188973124e05e48c08359023a200c96dc30906813fbe86c8fef0cde4322943c1a307b24a1a91dcfeb0cde431287cd0f92011182691d90148bff17fc30452c39fc242c433790a8a477448c3379110a41b428c33790a6a3b70f640a49363033608fa87cd0ff0cde43e26dbc6410bde36da8e8c5ed070221228c1c4dd217d348e2f68d22a1d743ac33790eea2a7090417a82291cf61294ad25151a85e2e1a870c84106e30dc442f50dd84324a14055802ca11f20c460e5083826a385a801c2f5048227c414482e49d17031c1e68e7f827a073273ec1ad0186074a73dc38d045209e273bce77211e43841d391049cef39dc844839f210539de1d883a121b939d606c8b9c9ce310ac2c285d69cdf00942c494c29c63177c7184e6d9ac617cc9948e149cd7170c9804e63a1ee43fc26e8f369cbf16ec2e481949cb717049f94e5982b601e272ac1ad098e02e2729c21b042e0dca436c64d0c5221b40e84e518c9a18a443681d29c9f12bc2548e4d8d86488270cc6470be63862724c1351ac6191c2f98e150d9a1154500933d03220cb40e64e3f835a06ac09a839b032238e60228e289c6f06ac10d83130d4246aa421c57f0c6a257a2d4c8430b52212a6f0c54b0e0a3782719c799280138c6993884a9c5f068ca084d898bbe3622714c1bb019e08a4713c34306761fe41894e2581c2467a711ca31146600b2710ca47149200b270fc15b0116064a70ccd63026e385436681cf267a115270bc095280d385609b91f69c270f449f293810399384609a940c838f0f4493b812f038e074a705c14103a1381e3cc90549c0b17d42b186729c07200c6fec6411bf9380631c880d0862481496f85909bfb17bc0a092349bf318d4a494df582c6044c0164179829a20c42f68973249e249c453817906ba1be403d8235045209f26f8c639298d37b644093789bd31774a514de58bda4d926f0c5dd1d15211e2f688469a931cd46a44d47872e351a6eec62f2635375e35882209ba752a4a504dd18bb64d0a453c5ed25851fce2f693528b0316043f944bd884e12f2212c425114d1196212846490cf1b344334dcf898e558a5a1c5ed1685088e10682229b9b176c317933a9a6717bc6994d2b840a34aa6e5c5f72a71371e47781de9b8b14c4297846f2a01370e0d481f703a1197e32f85551346275c3de4dc1992619544278e95034616c44ae45298c5602cc294492583ee24926dfc34306761fe4414484790620dfc4234dbd885236e63238db7828216826dac3bf298d36b680183eb07da3f7a6d5c64d03a536961cc84169ac7191c6b14d9f885210b496d4d9b87aa105a6c8c5ef0c7648a26c7c3c3083d36362148d629b1721643154d89901a34d26c2c64d028220949f14d81826a07326bed15121861e9c8a94d7990f218a40e84d778c5221ea552caa515c535d617b94249adf153499f4d6d8bf210a4215871d2305359e214842d28d1) (q (ReplayFast.packedGroup 6 0x4fee1148c06a5df4bbc5b653c786fe20c44b9892723020d644018309067d4bbe1ee837f02a620c417f93c511d625cc927892706ba08d497753bd88de14ca9b2c6f900f6351a1b6c01706da2f12692cd251081325e323862a86db005c1b68b6c9467153422e930086db005c21d8c971b3631141b681490bda32842a68085060e0f7c0bd8a3311b50db618385ed1942153404283df14660db44b085b3107612221b6c54d15de213c1c58639078a17b451989ed13fe301c11483430676200c420885f0df21d0c13d836d2a8528ce0d18149192625ec4f581db1466334a64bc0170876325c6cdcc45078a513467c4c97802e10ec9b28c97100620348fc8ce4992f31141c581490bda2bbc38e8c97140e003c6cd817aa70b0e848435365802e10ec9b2880323f2143a9b2c0170876311428785f123f211fc2238dbd103e0de40a481a315da325c4ff8c9303b6034406c8cd30f264a9264bc71d060e213c31c83c510be1d0c6038c9704525274aa1450f829219540d1884f19ca29c447481db01a203642878cd2a6873894298931981ce00b298bc64728d5454634683129c0f191c2d24bd98fca1e642b94017802e10ec96a8b19078a1794a3488a723021be4401837f106217948b88307072e509a5c5c2b3019d2d1e9b282829467034412093c68a1f1594703422586f2211200bc50f163210ec2879151168e005c26583c50c8e0e2c98b934310062f3c183884f0c621794331899f1d6e217c3a189a112e6293c5c383df17b1005e32383c50bca18c42658b8b0aa228c451980850cc2267c4d08eb712ca493c9b08307072e4c5c9a18827103e2e545bd822906760c4c427801710be4ef43a18713044945465a391f910064d6c2f88dbd172e0e2c1e285e50c622f3c4279171133e268475b8973170e217c182874317b2325e38e822906760d9c13d4bd994965282287c43b168e325c8a8850f07be0bfc2f286310aa219844d08973133e3adc1e284cb0c8e0e2c98b8803268628b45148b79109e2c9c42f874329be4c6437c882b1081143e1ef82ff22e226842a88973133a25ec64983c50996191c1c5931710064d0c2f28419285e143c37c87dd0fa21f1c420882b0b664e145ec93fb2a870f14114931904320aca9fdc42b085a14ac5674bd9934225cc42085af17d22f649fd450f8716143aa80c2310575537e1e2864707164c5c40f8827276608a49de85c104f6006400d93190492528e3ac86a68a1f4ecc12085c10a1d4ef66a3822926cb4ef404b51518bca18c42a88661135223344ce897b1926191c1e284cb184229fc5988a8105fe02140a49363286e27ac1cb83d501a230d498b879905d60bb4413881f048a1a9c1458bde992f2d1c2f891f926b636f44018827103e4d9464b94df164d05860d58160992f18c42f28663133a324c9b183d505fe1c740a486310bca198c4ce8c930346076c4cf8eb7285e213c42f8743298e298c8a88793192d4d965a391f9103e209c9ad85f11b7a200c31885e50cc6267c75b899d192629fc6268b310292068c4278bdf03b6217c18280d90e861c743c98c35192f15943f34b47a6ca2efc5a393651756325c58c5365a6ca528aa78d25b0685528e2f286310cc626746499501187d4d965a39365071653c29b2cb47078a53c4a2493652946325c65654f198422cc464bc085192d2d1e5a3838b078a53c41ef953985fe105aa9ac3df082d296e1768a5b05d554065b2814926c6068c1ea81db01a2036417f8241278e3332a78c78329bf0c14a63c71d298708a4ad254a1a94220ac98c54a1949e292c1c583c510821be4a5054a3a6ca2de2a50c2292632527619d836d04f550be0a481a303b6034406c824119ba4f1e3cc82ec9b3701ec1c84b47968e18c46cd8b30883b0bfc20e4d9b8bca0f149e38307072e366a5a3d42f292215442d986310bca198c4ce897b19262d1ca468c4d172e220c9c28c35072e1c742b290fb10764552a17cc3f168e313459888830c62179433189a112e60f149e383d5253221144018d5f0f054a661bc9298a78f198c9dcc99d19264d8c5cb525b84521e0a719c5651c652d1e9b28b96887710ec5a38c7f026a07dc26594df111207dc0ac91bb078a0e64938956f083e01140538df58602033a652c3d12685325e2f286310a9219844d0924f12ca469c218925b090e20f42da916e983f013c11480ce968f10ec63f8df519e6329460f8b470282325a652cc1f168e527260fc3c5168e307c0fc81a903a2191c64bcb612a36325a60fc1f907c206a461c864716e30f140e84b4787c22dc408e93ed168e4ee460f4b718bca18c41f081f929be4f1c65291a7101a546c5b84ca587c207e4a6f93c7194a30145a353c78b161794318942f101a311a6faccf31bea4f1ca4e811d0bca05045b0837f029a494aa4ec3e1028230e29e3cdf5293a200c1f091f916c230e41bf81f929be0e5c444900c9beb37d49e3811d16e64ee61bf814d27714f1e1f08c4894eb06a453a917c9beb0f14a4e880d07c207e4a6f8c4716e20dfc0a6858b1006132c9dc858f072e4f1c8024a7583e2029c6fa4a7394e629d4016549d8bca18c433189a112e60f84624918116e5354e6a98be2a5ab179431892d4a927191c2f981371cda2804a39c395032d51b69979170a8d717c439b4b67a6b63474255443b887631fa4a7c3cd17c510ee5b3894f0875) (ReplayFast.packedGroup 6 0xf1420b83d507be1332a65c11d278d13360a48c45099a4d8c08e93c711d551760d583128427084410983baa897552419e5405802e33e2987c68b0d1a216296ac6470b4a47e4a359404899b1334622528d906a20cc8c251418c8e16948fc81cd28d64eda714c647078a05045964405878a107a1fec01707fa0504202440b81ce01e2202c6470bde102c20282070996140c32b8583249234cc0e681d10d9a4cf431490271ec6351c9b944138bde49249948d328817132c2098141040e54cc20585ef0cae191c2c181cd03a24cf431482f726e5104e0a08413099617bc103926f0c8e303c1e38e7d039a07440d585ef0c8e4cf471450278932280422a4bf9837218aa209c207078a54d21fec14117f10fee1fe914107f641321fec41307fa409a823c735051920fe10a82190561139e1419433107d138e27185fd09cd355e1ee8c4497f30e5c5fc4c31a30227e64fc93c497f3191c00b84cb078a24e467c4b478e0a455249cc825165920fe14182790dda462200bcb47186256dc5fc8207101a200c00b874b023a0e5c6ab83c5208e0c041148417067a0acc184828505a209e403d900916ca20fc1ea89390346213c1dd49398292512c49c5047901a2ffa6abc3970c82081c40180170f42216c265877b285e0f1c1808e7d251a105a5fcd5b718620f144018b47002e0fa42658d5717f206f4ade4bf9968e005c618880d2b6e0e5c1e287a110b62fe418090469aaf0e5c1e287a110b61deca17830104520cf4aa390471aae1cd43ba86bf2b49411e444841e816702cc2644f63892e4c3a618cb472b6e3d8c618493f8d7a24fa7b1c207002e1d2c7b190470996005c3d083971ec60f14103885b0ef60c0420b86410f42132c42d877b1cfa50bc946c12f027a08a419e821b2a8e0d9c13c827b0d7e1dd4349869d28ba1c7a7fdc5df25193d8e00b87a1023a216c26586c52ac60f141938339040e1d2ca6592d50e96081ca6583972b7e0acc804902f1ff63efc16b82d104463d8c7e488f300c60d249078236ab7f1d2c4278d8917fd532e1cb95b898632d1ca6581bf037a56dc1f48c312b7b1e0ca42c229290930c65a38017299606fc3a587a10c72216c265877b11120c041cb8c30a9972d1c00b874b0f42132cade94cb10b650a2a65c39710b60f1420f94cb22d156f6adb8b47002e1d2c3d0885b0996558c42d8889209156ee36487330ee956e617d8416ab6f05045a352618bd21c142a59260ab6b010c35e9421087d56ce39a8774ab5b1afc38f951f8d261dd200bc397002d50e6758951f1fe12d86180841e802f50e40a0811d0c720fa40ec8017040e0f1cad495ad0e860c041148b60ab53221cad3c305083d50e6ad38c0a96c32d8420b82b305a256a45b98149287156c617b9534ab5b213c6c48ceaab532374387928d19d5569e1e283e903b2005c1038887253156863fb8858ab3f11ac04684acab3b090c13e554581b21462aa1cb6508622d2aa6fc2ad0ef52d1e1cb8b46a9431a2c34d882896c3177c2f68b60983f20c46244b47968e550c17d8c1ea5ab0ffc8244c1f840e216c1e284170c8207440d681ab0996073460f8dbf27a20cec13d868d06ce0c4a5a3c397168e5284aa192d4a69b0a8c3bd52d5878a0fa4a784e9984520d0a5a3d4a107d207641b6874b2a864b5442d84cb2ac60f145a3841307f6448caa2913c968f0f141f481d906da2d1c74c4c31a69a10625a3c3e925aa550c0ec836d2942216c1e284150f06132cab188030e9618e411493d105760acc6a3827b0176031c03d824105a60b545a3884f10be27fc5038c9312f2232c9e285532862139461884b308ce14caa50c39707d207641b6874b25aa216c26594a1078a537aac9c2911b355646366958980a24882ab1d42f2899550eab19542aaf30524a1555638bde492469986cd040e140c32384cb078a07340e8933d276e06b424c84971a8e033a970c74b109e18e427392e110bd55461b583690bad550e1cb9542aa8b0c6c1cf90e899bf191c1988cdeaa8752841e283e903b20db432384cb165a3a66401874b0c723a649a6c3d5269950664278e2f28314d360d1954313fe4d32aa1cc9325ae2db2a6fc41f039a4124a60c2a90ef516f62de862aa943216c96a8888a93b0c2419d546b8d8e1b242d2542f8d1a1a6c3ba530d85ee105a96ac3e903b21e8400b8207110e0f141cb929985fe107a717c6551c5d005e21d801706da2f1494c811d02824b5297bc3d5072e4a6a96acbbf179e220c2a88ddd1006357c5c35299823a050494c8bbe8a1f200c6ee436d86da4b5428752ef8a72549294cc5511a51143e5b6836d002e0474266c37f0bda53021b6c01708760db42878b310876005c266836c86e30dc44224d9b8156033a266c50f099a0e2c6cd944916f1366e1e58b78899b143c08e81410bca18c432a8b650346213c2bf8d29251a362426689870c1d143e2f2811d22e2268492792b3133a324c2878d9b078a4bdc62688832531366e8b885e5023a268492792b3078a0de417f83df22e226746498419110650ba287c5e5023a45c44cf870f0c624a342878141187d143e8b885e5023a05244d0924f02ea01ec9598379133a324c183936307aa4e021b6cb6d002e10ec6cd8141023a18e40a485ed0a1e3394650880d010a4c3200bc017178a0db400b92ef087551a63238cdfa3f2337aa26c6c71051))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc6358d89109a2f8c11482f520b2569443e93750eba50ca3b7cc750c6a2a7454d85f50346132c233856317c608a44ac9059068621f49ba875d0ede50cca5784a6a0b32f8c54e8a9b103a21c4718c22905ea5694159828b286525662b184670bea189442a885710d24654a19834301a2129c08e81db085e25642c949858bda154c63a8c550c6a10c438280851bc226145f1811d10063a6249fc93f078127e60d1800b029217b432083d126e228cca848c750aa618d44fc84b501b24c040ed85b311d223ac476896d12e6493c4bf8849108a520ca67858f0f46137a4fccc750c6a154c0d1885b0bda132c635856317c6560c718908f183a27e44244e3184520e3482c90eb292e203c35e8e30ab07158c23385f5029217b437c8ebf094e01ec049817b2442236c41186c9192621f40ed86250b5d54260a4855318ea31542189508946728cc9568c7e9467068c0a484cb18fe2204a028c7518aa28cc218854d206619ac8a34a33a55a220462a86711466159c635400bab06002cae4c38102920f6437a8e95250e476c60783bd11d60bbc03d95bf02f23132ac1c3ff0015531e4a383f6a987030c4f8534388ce4d0a9d9c241071a09e2870c2fd0ace1e643f3400b80163212245d1d30209002e320800b0915348e17a94c292cf05ec691896711c1258e17a95be8917213c24585f50c7205240d18d8918ea31ac538856311d219c40ed888b01a21e648cc448b97c617b463a8c55101a29c4042854d086230c44f789630916307493086f918fe0c0ca614d898caa57220d0c2f529865554adf400b829206844278dfd1b6e0dfc5f183cd06f217bc3208c1d0452560c00594c71116454c4fd400b904e18e4265932918aa2804042854d0016438463f874b1b1143861e6830321c21f4c9d955cb98aa4e9c63555c9896a036429e930103b616b44af88e8834337f440184cb03421d0c3a58be3079a36dc6fe8827100630c460e8c7f21c2531e18194c6a1c318b49db8303057536262f680850e0a3624401922923ee10bc08e848b256205d26c4c85f21c2281c2d98969091116be068919486e30be42b7871d0fcd06864278639029217b41b8885f0b5e27fc5038c931c5e003c0d181db096612d40bd80d118d602148ca8c54833f04746c4406580ca067c0d095c7913e235409155c590620df442255c3965657061be8ed0ab6f1afc38f553b96da54ec1e88c072a6a570417a83d90702052474a95b718895706a9a8c070702052494382ef23b601ecadfc2411cf554eea9a83812a761bd271cc6171c7136fe1a186c71b7d56f64068862ab6f05e4475553b877e33e2a9ac01718f1547e31381d4a833209c8fb540d90421dbc43e53fb835a18aa94cc97f131143761ec8c789c7318a40ea43ff87024c5200bc4cb002e080c1ff9289026a0f1471c91dc9eb31a24a8f4e71a1ba46ac34882151beb1a7c3ba953a9b171a5c35088371ce1327e350869d085a362a5b0c68f0d2e1c7a1ffc01704060fa42658b61079604d41cc92792ade37d4441843b1c7e132c09a83991bea220c1019279079655bc9388e5b02ba344c1ff8c9e9beb0f2c101841f0c9a55bc0c881d11cbe011430e862926e60aa443d4d6f90e20aea64fc2030322011404a8089193e1a4434c8217042a1c7c13d4c9f899615ec0d681ab005a1a3c34b8aa50aa61c7c81a4b61802e080c1f484cb16c20f147ac8399083e35bc67182ff0876154c6fa8e7f193e15eca064df5826a55bc9388203073217e492f8df49adf005c1018399026a0f147ac841f24e22d841f49299087635bc4018267068535be3a581352ade080c05d8ce5210635ba94cc3c5002e3d6410183992531454629987cb0a593d6667c801707323d644444df59bea099c8a84df5808a00946fa51519b7e454419d4d6f9ade32827acc017078a04d47ac9005a7f60d0a7acc017078a2d841018803060e105c6038f590e8633942ef9005283229c632a81a3109e29c2a0cd48b13de210437c82290566402e168827aa00b080ca9a4f598c7233942bf85df109e506442f84b3096a281c669898b0b2210c47198ca096c3005c10181370c8e36342f98d6309963d642658b61002d3d66a388e1f078a3bfc1cc92d927e638dc10a958296c3080c724430d826e358c101839d032202540258e6c802f0c347ac8016880b0f1c1fec39716c1005e00b83fd061a2de42028f59872e0bec801440585f610143208207072e40142fa8e050ce614d41e284172b7a081c1ea814919ba03647ef8f5903c256dc17188eb201625cc3d588a6a00b0e5c2659549078a105c6568cf108624014adec37f2b6f0f7c626554988a61144316804b0d860a0a202c2fb072e1012a12c0851d61183e2dc860ea80b552c2284405a006081c67e88870809400e10383cb110a107a186c3970619384e237802c861b0c3417b8c06861b0c345b644cd9006384a186c4cd06fe31141ef84cd06fe31145778aed2a9250141e28c0704820dbc186830f083208a473d95a52006521415980c7018606f414583431046093a801c8710eba4a348e5943323e2025a266c3c52006355c2665003878a50941fe954907d207641b694a908022bb40d18553180e090411490031cf609ec03d86f91a45400e2d9882b15de052412082291cf60dd413d807b0df205ec46d88e1192647040ed848901a2328499f9002aa93) (q (ReplayFast.packedGroup 6 0x203490240a19cea4b8caf5856d0a060ffc5a18a2b144e2d945a58637101a068c1ec920513fe281c6498dc113163a540ef80a11ff616440a78151086e571aaf9c0cd164d57ae73a863d07d2222c33b855f07fe2dccaf58b5cabe30ef40e64b29ab822ca2af7c6bd22d557b64068978abd7036417881a307b20efc6e355e985e203641ec8dc69ceb39d41ff8b56abcf45b426455e585e20fda477c8ef03b9467629b919cabc71794a3b55e1823a577e31b8ffaabbb110c6b155db8b8a18aaaecc6372409575e17880d91b8d4b4e0a292d2aba709dc81a55d18aae5572a9dc83102a60d64494921d11ee54eaae6d5c513da27dc649921d2a7745e43008662a927192c06681d2a91f1dac066850aa8ef18cc331537f933223f2970c5e5291d49262d5937ea45714842eb5005a4560a1a73ac65d2a752a3e0a481da91c71e643f245af8a9616ba0f1c3d9251505e62f2837d28ed005e0bc81e3243605e447181e3040a132ca9d80171c9217dc09b82050996358c320867324921b34813819302b60644401842f085214d49d29471272e0cb48d581cd151e2a5c05d92e083c7238c0bc8205099604d494495cd002e4014a9d817911c6081432081a3251230541ee8153106217dc3398d2b2926313c2f4888b0a6a07642b38c631cea18140f1529986f21dfa802c17911c617dc32082050ce634ac00b84cb2a7604d494495d111023214406856f0ace31546358431282e4a64802553b91c605e494482050c82005c0ec83e7026a17dc3398d2b099654ecae8c88b2b9b0f4493b8e3f039954ee2b388812a76565e1cd86f2aa7730d42d88c4caa6b10c48025493840a420a2d7c63508621c142d750dd896a574274cc39b1d3140162ef86350b21249e49385ab250d249e1ec95cc91c754d40bc80170996076449390dd1942238c1f38c4506fa054c768928719f20bbc90d959708620e6caa490f091c7249c0bc84cb02ba524c4938ca10a9a54d40bc8ce511c618d4218953b100604d41c783d1200954ee2f485af0b221be4382898313120e3c6798c9323823a542da848700f654eaadfc3d11d3152767998ecf01da3dba493d53502f2005c86e95bf2916574c62281a302a64f1409a877f11d60ef44938c0706b208a41cd949caba70df462255cf828a46b2ae6d2870b6e17faadfc179026a380297ac83525e9565e90d8ce4ab070a546cd553b84820bf414054738ed22f8a500c6470be639b45008196a80b191c2f981371cda280411552c18d9211422d7c5e90b5d470e1e881cca33346ac93c510b8862442a700c15d012a0e548d64a098c724812471c5e919f23804672422b82ba51ca0bcc01702f254ea109c823103a1a9a0bcd1c32b9a084c005817914124b041bc837d16e62cc42a982f111c6034406c822b16b9238e1ec81a303be2c9c47682f52b7e2324471422b84822d2c5148a2d164e46548cc82f50c4a13143ce822b2b2e1a9a960c3d903462d945b985df05e2239c94386f902a62c9c6918b3094134ab45a54179a3865734005817914120de496052d18bd218d42188591107a1212960c54d08ea132caa18b7305e22c9c17a954921824ad67f2866f217d28265b982f1141105e6ae683d908ea470c109800b099622041e89405256a44340bc83f105fa43020bcc1d902f14ad623a9542a54312d406c95d0a4c30f4443d51eb848209f28e1d37104252d062a592b494131c1496849d58bea158c33842138426002c5bc49d385660ac43a192c08b5f16444c4870f238227bc8f54213801616bc109880d16c917fe8e188448427573400582130bfd25e61df83d9240a4a841f949698e7e1322430c2f107f116be2d795cd001617fa425c53d234117fe2d88b5c8b5f380c109c2132b9a18e40d183d9240a27fc6498dc1096616bc0ef4213ab9a002c10985ff1695183606a88948bff2d0c7008b648427573400585ff04262d042d8c0d9096a18e432a81a307b2213c0ef8d8911d216c44af42138bd218e4ae98213077e0f640d1854d0c7227fc5038a09192637044b4894d1d2a077c26783f50b6a03cc24345ff80162d2c2f78dbd2b9a25e470182f10a9a1d2c38287bd13aa25cc4ed896913a63adc4b689d1192617a431c886110be4984425860d0bfe03b41f581de92f3002c31c86410996068c1ec83bf109e084c3a189791c062c8c9028db702820f344ff862d13f224d415c8285076d25e63208a29164e0be4ae78db7079a560a109c84f077e0f640d1854d0c7221944ff8a071412324c49a8dc112f225340ee81df04260edc21384b709720fd40a7815101de0a1c271890d0866226aaeac42f1b6d574e7019204aba314f428c55cf826204fc2b387991b8a039c0708142a82f153425a9416ab9b002c59f55838c5a27e415d55098bde4922a1fc5f508ce158c254539ba49e0f54a6351538a9a0422898c96d1d6e4e6a82cce4f00a212a2519c22917c527e62f7933d082526161c68fde8edf3d543378f6c82f343dc1d9913080171dbc1c08149250e0bc40a4876f1d2a23ac8ed807b07024a1c17786f5077a0f640058985255a302cadf8179189126163b7838102923a5447591db00f64a1c17786f5077a0f640428be92b7e05e461049598ac6119c2fa943f1d7d1dbe00589f906fe4dc41e88379029217b43208a33130a17d460e876f0ce2454c5f1476f98ea18d454e8a9b0346) (ReplayFast.packedGroup 6 0x18a4a1d8dcd0f0550ee9e28c3ea473200c4e6c64b078a080c1f489cca30f324c32e8889072e50ea226c8030c9655ac0a0859f0492156c8b989a112ca493c9ed8cac8493192c0a085a5089a48e42e185c107160f1419f821b04920dd4200961310ee18a428081d4849310a4325918704924b3a8c3c4290492461aab5c3df2bb61894ab5885710aa05841c588030c960f14a078773019a0bdc8e582bb0a1a0adca28821508520a241274dcd8ee63734aac540f84060fa43c14dcd8c9604740de940f1b9957b62e88078abb7200c32583c504060fa44e6956b878a54a632e94ad91124e9a4e6c87d0ee61e0a3c7c953136911966498655131e076c06c80d50f1e11944e654659b7e0aea48cc3971231516eaac878282c304bc0b05453871638a29a5c0852695514632580cd0ee20aec368850c9b8305049ed492d9b820752040c5b50b6e122424288411092020435c880d070624b4220544f8466093aa16c80d10814e9e1ef9464a5ef12fc3268773019a21ec43b850b0aba57b294dc0d90a8a05242f2961d03b6330c6498755133a11745c08ca719d620942cf47618c9a1d9c25f85612322559428581c31e06552c967475591da324c4bf899d2a521462146c755051a18941e592f701a24a6c5ae8a2d14520bfc3cc853308da4b3c3b0945b0fc94a6e0d183cb0292587c9e292d707aa513c318942d186a4e9c94d8c2106f252b2a27d42d18594bde0d183cb0bca4bdc5ab86310cc2267464993c503be2cc41ea942ca5ef17940a4956b03b50a361e58f03051a1d5629a85510aae32dc64783070e3a514a146c3cb0c9a21ec3aa87690346513c0689623278a4bdca288b5d05fe1e641ef865905d647841468533035a576aa28c3cb28a24b5a97bc3cb16624bdc96b544f8796068cb1193c503b6077c0a483d5289e2cc2b11c3cb1e06587e2f2956b992626743308b810c62587aa95c7670a8a1794476952b2ad623243c0810505de1c4c3f2556b8a8a23b4649952b12fe23244ce8781020a198417785fd2ad6588ab12c6250a1615acaf656238ece1fa43f2856b28b62acc55892ceabdb18a431295ed03a958862f281a32c3a03642a28b570292076c649899d1702587eb078cb8ac3b15143188661133a324c4bd93caac37180433053cb896a03649e5561981a24d12b0ac64b2c29585e32585350a8a155c66e8cad097e585622194ff037a141aa95c8ed192625fc4ce952aac270f4493956118c9a0f4491388030b221654217811d2a3f547c283560f87a220940a0927310ee18a496a5283a506165209cc39b027149962e4815b24c9583623685d6ac174f1460c560987ba3052b03c6c92441581621d8c5aac070f7460e56018b42113c01655ff806a57f635b916aabf757a480655f980f61222afbc6b7044157d61be8381165557b6286886780aa219aaf5c5550ccd57a67f883f120355726a5892b30c024c9aae1c999120d57060ae83e6a8eb16849949234a8cf1524968540b88ba55744ce897b27915026a04894aa7ff2d949f68b56a30f4dd48c3887ca7d723d48b553999a5a0d628e1c13523854d561f583ef1fc14bfe0a191f8a5a70c3ca19529d9b5a403a94cd54b24414a161e98e7ca48f209494e5141828220941e891411b09490603d811d0321482e22e8537090d47f636486c724514016446900c9ff70f745eb4efd826a0f14ab74dc18c96189c97f91aa9873189c0e94c2f80ee47f2612c6a7103e4dd25ebc6331df92ca6035802c94e7177ca3348d1901a16ba379c6392731122e9aa928480cb01941f481d9091631341f386f307362342534d3eb0a0d122e245806525122346ae48b788273023c09c8190900b13d49fa448b80ca33e42458a728eff01146cd448b8bca01941f4834509164b641c7888d19e245fc4ce89a119262594a3a8cad1d2a16d40a7815104823f2c11b890111a205ac09a81911f1e01ec09180410aae121a245c06516f202861c080a083c7122c0ef40a187b217940a4936323b64a1c649899d01fe199a032c065026a29a41db80650142078c1be8017184e20145eb41e383c62ca4ae08c3683c70f640d183bf03c61dfc4a38e1512e6200c9244a69876e01940508aef15da0e3c09a801702c2064465f808f011200b48d58a68965318dcaf643b7ab820eda534c64b2815019653480a100ca0ffcae1406587fe0edc2f29477133a324c0bc806522f20ef4594819d0c8e382a539c3e903b20f64446924094d30ffc1a280a116da0ede2f29477133e3adc4ce8935192618cc0d183d9077e0eda4bcd20b28ed201606683cd0399028605085f712f229a405085f7264615b44024a69814217dc5348979901a18dc902897913fe281c1bc8c9313163a549698ffa94d302842fb9289100a18f4339855f03460efcae08a69185e30e2534d5c1014217dc31e86730a6a4b8c09d92391b1a34cc401842f089e13d40e681cf065a06b40d5819527fe05148d58a731d2a29a4aab88ea900b02842fb932301424a2432e81a307b20efcae08805002e3092402c5f70c7604ec69992350d9a409c0c98191028a4a621dbc84f240a370474a83b703be0ed443288050e4e053c04f9005061530beaf48c2e9ceb25341fa49ed8c7a15b43394065901a18dc2ef857f0caa20c41be83db02a6571492393bb13da108c0208c931246263c8bc81e12a1a0192515c637144f))) (q (ReplayFast.packedGroup 6 0xa14040864d0796220c5ab8a2d14521d9c781876110ee58945ae88030176151406c81a30cce54ac0ef81db13420bfc1ea85b712e6089420c4081850a197410183e903b200443d0836d16ae0a1410185e516f251dc4ce8c93139a0a141018b7901020042117c659252d02062f29477134225944b9899d12f6324c5148a2d0c9619741f481d90f420db417f83df078a0e2c0b08419051a2d940a094ff1696155c04084bf0ac21e649a2932501ce03842df960081030e2c1ef82ff068a28a451683e903b22d7406c89eb08ba020428e86f90f02090411783912b2a0b9a146c84f0bca51dc4cf8eb7133a18cc325857f1ba22034717842f10be12cc3a195f30a190a161018011050a1094441962105191096142864d00220f2c441876710ee3c0cb1280cd04060fa44128782850b052432e820307d2076400887a106da1794212844d185a3324a8d837f180a51dc64782851971113621283c5002211941cb844c88cb05242f29477133a324c0d193c503b6034406c93df186911360a485e5189a10541bf83dd247a532c4d04425878a0e2c1ef801105fe10640a4865d04060fa40ec87a106da17942268cc9158e2b2c0d1842528ed11361e2838b07be004417f8419029217942269477133a324c9b480d101b209041b782ed04361e64567822e889b05242f28b0b161a068c20a8425933a324c0ed80d1045d10568bf86672c2e33c2117c24106de0bb418787c7045e1e4a142d31713410046142801104062dca142c65d04060fa40ec801106da0a146618c1f0bca3124a8d837f194e1164675917f13420f144b99181114e200c48c4285850a197422643c190060c94692428580220a1467e43b9897e1574b0a42fb8aae02148e742858cba080c1f481d900220db46618dcd19d6068c94d8cd7029245fc4ce8c9303b603448cd8ca70aae268492789a9119a12fc1c583cb15f62bf42f283df050a20ac17d91f110122044411956a850b0f7c94d8cd707162bec57e81490bca19542bf917f133a2684649898f249e076c22d80d10a66090417d879b0f3a0dbc404830f2675092688a885d22b1004610185e5049200445a88667133a324c9e28b31040600441e2865d050a2224a074285849220bc0b08203049200441dc85e516a2199c5b2862f133e1c3c2c88a2d16ae28a4aa181a32c3a2d741ef838b07d20bec120836f267e0c3c14243b985f6080c00882490bca0f7c0b0838b145a0f141f48b57034658745ae8a29048224e41b793ff061e2d2c99f8285a632090417282ed24b61ceca1995a4802309242f2801128ee26744cf89a1192625b475b897312ca0f042ad8397050a50ec7148141100646049a58c21185a11fc21786f2850b484c5388c2c802309248b989a112e60f041cb828505f60042142ce29100620948c08c4c802345cc4ce83c104920f1410183e9230e0e5c232933907aa10648b9899d192650ec317899f0e1e17942c884230ab6377408f8121134225944b9934b230215fc0a4924f126a19546168a7d087210540d1887103b6587406a80d3112a227c008893b11420a1437d84250b7220b441d89b102f61d1407990a4850b29f41dc8bdf050a20e611482b288cb45cc4ce8c93287615fc23283e9072e24e2232d1731346275c4d0924f133a324c2ad81490bca19549598175107a20e4042898f0346076c07987bb0f7a1b7c39184649273200c20a482f904a514a20ac11d29e10f0617d8249071619741e29173133a268492794ad0c9a17942ad8c93082a48e449c897307be26a4466932c87732104417882d078226c4185885307714cb6326838b02920f1412093db06de207441183250436569413c86f900f62104a1b882b01a20dd417282ed0ba61cec373879f0d4e462421684a50a5910561e2932d082a4e9a996c24922e60f7c0a489a1249e1794996531981c24c62996c80328a60e2c1e2820307d253c4404c11d265a4e02124c3c50406179432e824910b651dc444899d192620249e28b31281f0e2c1ef841905ee2c9a404c5e5049251dc4ce865d10b622241e2839710124ce2226c85b11120f149d342498406179422682490ab6199c4ce8c93139b4f145984249889a080c5bc82fb0406156c2f28667049220945b2862f07be200c4cf870f0b2210bc6ee811d07160f141f4945b083109261e2820307d2092417d961f07be06f41c583c504820dbc19194ab0492503a226c3c50bca11342ad9173133a2684649897312ca46049a589cd2a52584c1cb8c2126b60bec8b9899d26720f542f2855b133e1c3c649943b0c5e37742c8842f2bb6080c1f4961fa5961e0ab09c11d02823774a1d5529878a461a4e6c3c5139a54a2aedc419023a080c1f4945b90e2516a4e6c9cd104a080c1f495db05ee1e0aaedc5e50ab605248b9899d1926268492789cd24720f7c411838b135223341e2956aa8b7516c2cfc64b0b3d55ae325824106de0c94ad2827900f650dc06882ed05ca1b9c39d879f23361c7a965c64b0ee64b2caac49cda2e6268492785e5247209241e2820307d22734314945a939b09244e653db87160f141a1820307d2496a9dac7810f7148e61ef838b029204740ba807b2769373641282488b3f189c0da850c889b192c401844d0ab645cc4ce89a1192625949278dcd0282167c9ed93c5184137362269173133a324c2ad83c504060fa48c392390c4a) (q (ReplayFast.packedGroup 6 0xf640d185e50cba223466486310cc626744cf89a119261c3c4b285512c3a4f1474a81df2ab63374626814501a21e641c792a50eda2804678843125a243dc17e95488b2b179432e8595133e2104b028eb7190a3184319884f0e9629c442f935318e9227e38886a6908317942ca899d19264f144cf81a31536321454e8c61183a5874538815d02c20e3c6358c750f322804a38856526851ede44f8cfc8eb70df41ed83f68b2b51dc331863118bd10560ad819687771dcc15c428d8b0a50f20bcc14907024a1a08cc415023220bc1468179002219743db8891071e04d41e8864b0996179432a875b0afe18bc8bf899d192624d41ec8595100621e419f884d0612068cab681df12ba0eec069872d097a243c1434595a2fe26844b9899f0e1e2674649862f02d617942ca8761084601040d18e9503be16dc0a8814f01a6210409186af119e236444a895b15f21c1421e475b83460f64ab68ccd0eb62ffa3dbc4150ece05e4417828d071e04d41e881190c9617941ec88a1100621f496583430c52075406487b72322068cab68bf6914317941468415105e04643b388a122fe267c38783d9133a324c317816b0c9616543b08423085e01048c881a31d2a55b40ef8151029e2b3406995c69143192c0d183d92ada333425f85610a1603345ff47b78da2380422b4415823220bc1468179114217943db89a9129a04d41c78415076e0bc41ec83f5181e0ef4066822905ea5192450c119051a17943db899d19260edc0d183d903be55b406893df19b91edea3b917f19e11b3e700876c86db1b3c19d4119905e0a3408c921b0bca0db43db94772bd633f23dbce151006358c21789a1082a1554aab4415876e33f21b6d5dd0ed90466417921b0bca0464a3b841482330a3441781372bba38546b1842902f21db436685830c9604641b688a10cb212fc2b095650a161d5cad0862b036e0e3c40f83910d4d0db66b1842f026e0db208cc9a112ca0a3441795dd1c2a358c21481790eda113c2f281b5018a13d43db88a10cb204640b0881f10b21a7c709879091430edc66e436d934225942f985e506d91ede6b1842f026e17cc1b6c15d0a7e1174243838f06d91db61db8cac8eb70f4c97b44258e0a1eda17fc7670ad61412146c5e505fe0a3417f882f026a00442f2899d133e26844d18c930e1e25cc4b289d7084a24ec49c87050aaa27340d181350aaa1c143d084750c96179432e8c8515362a7463a889107a218bc0ea86270c52228443d88790eda58442db85b30eb62074353857903b612242369214927320bc2f28011026a267c3878425127626c43258c8518fe31d41e88767127126c690d8c84927307542cf8629085e21f44018760884b268417f882f026a192c00885e5084a24e44d887050aaa31d44e6c96512e617cc9fe49b18c96109449c884f0c66216c4d0896512e6267c75b81350bca197463f8a9b153a223463a85571c2a17cca0c881f10064ff43c9885f0df24e3249dc01108490e4610d925685ff05e4417838f02ba04d40b080110bca0bfca3b917f0cce156c1c894ff235a31cc6378a891516022c04891fb00590e46629921b189d0bfe0bc882f071e05740b08011072204d464282ff15362a741e8801d17a50e4609a864b084a0e4449c8c7485ff0bfc62a8091235924e64278633133e3adc4ce857f101a3744717885f085e48b21c8d4ff18a90bfe62a8a9b153a46b4045802c82f30e4400885e50cba07640bc82fe913f0df42f2815307b6273c1fb8831265e198c33386010f6a4adc8bc42ff87220bfc00885e5105e227c48dd32f1233156c33348a19082200c9658be2913f17944508c6f113e45fa450d21b18fa51dc44fc99d1926582a417c011102319740ec820a90130f3441292ca8f37052469b46f3909e18cca3b891b10c90e460ec865d0022082c09a86f307222f7c1e8864b0bca1dcc96580cd2ab2200c40e819d0c4e06ac189850b0a6a199c4ce89a1192625cc1ec81dd24920de4114833a8ec318bc2c846fb8b12161c18946f380220bfc0ec865d041604d40b584cb0bca224c37986fb0ab6199c4ce8c930ec203341e69559033a07641ec83e703be07747a28fa901a6053c01c8123246603023b0c01105fe076432e820b0de60edc5ee46fb876e311a379c135183630642ad884f17c60f34aac86f31006203470a8c148de71794a3b899f1d6e2684319885f0e86167c21795571ba23044a7f8c148a3b163c61e44658486396217fc0110bca19740ec851d05fe05e61be83db02f25734a9d83bd10060c24105813508c90bfe28e82ff002219740ec820b0bca486c1ec8c3f22fe068c4ce956d192630d49f081de8a3b0e4417f80110cba0764105921b17aa31d21c8c01118390bfe0ec865d0022082c09a85e507220bfc626837d07b605e4ae6953b077a200c184846587360cfa17fcc1b05fe4f14a7f8c9318a6267414641198c96160c08c8d628723076432e801104160edc2f29477133a324c9e28390889b116c99893d287231794a3b899f1d6e2674319864b109e0e4460a857f1ba22034717842f10be12cc3a1850d084b03345f14391909e1794a3b899f1d6e18cc70a8803123a217c1de874317c608a417e94b286db01ec0cb42ff98362f54639428d8aae199a142c82510ed089638e84a6810309041e0836e8023197410183e903b200443d0836d0bca) (ReplayFast.packedGroup 6 0x191c0a08b7096df36546cb862a96a3196c0d4828c969317943334b458bda0e044224b0b835207c2092d24502492c1e71c887a9607194c31893f68b5b550c5ab45158b5a14544af4adf83f64e920f0c99d03c12b6e32082070ce92b360fd917c951300c435584dd139f120421e436d87ae4a2a19fc36d067d077e0d183d903bd264e073882e8107020c10188f78022320a3b1c3d910211d861ec8c6a83c307840ef85ab2c35169e04187610a8a169a3b0c01119b5169e00882030ec21d8c2d3487f8a8a204622685a7933a169a3b1c44d0ec30f64641475782d6020a3aad1b526c51cde2ed87608c1b13b4add46058bba37e2301c5f91c3d165630189928a170dfc39b44598bd246ba227c64d10fd10ce1bf8458881b150430244098a6e34621dcc6391b690e163f584f30fc90a162f1855701b21d52117ce39244d0356069860c810700441428083133a45fc6774083850a076432e820b07d20044649822f0106113c2064083992619745a28cab11ee268492789cf278a2ddc5818b0719de034c06a8149010a0bec0418175023e0e12117c28503b21974105822f07960fa432594e50ece220c43b9625019a1e0a142c011050a10244ce95d108660ee45bb85e722e6199c2a28cd48867328c8b98b48881b2a2466d44099926076432e820b045e00446e68ada850b076432e820b045e0f2c3b38883050908be008822f08122044206899d29ee1652206c011081208bc2198cdb19261034227d19b01a2273a206c01103b2197410583e9081a0f1c3c1440d8cba2d146558adf1112076410583e916ee052417d83df06f255043c14409802208bc2198cdb077210244ce85952ba245cc65144098cba076410583c5002208bc2198cdb0772324c65585e30cba22240ec820b136205249b182fb07aa0de420c82f7181908be0088acd097e15841178e33102219745a28663133a324c3ab422f959a0ee42b084bf03b21974105864b002232ac2ab822f081210340e190cb29ea3d242838f0501de113c04b806b1f0508be0088acd07722b7c0ec865d0416142c1174757ac32273a285c6590b06192c3148c9f0ac20e2c0b081410722075406280c9005a11bc3c895a110b21ffc19f422f8ec6160c25f85612aca192c11781b3036a141c28584290eae0e2c1c88c2495bf2b6c649899d2ba232aa56dd3c518952b360088cdb08671514219899d19262a2606c89cf8346076c0a48b768b4f03642a289cf0cce18042fe85a703be4e0caa24a7d9cea26a23aac45d0ea928063b5850c93d7151422649cf8a8a1994226899c939b1e7429949b180222dda49dd25102e923de8bf86670ab6339a46dc42d08521432450cf1301f23db244fd21d28ed1db646d924f192626843b6482f897e4ef2408c6330c5e33b23dbd21d11ee1db6a7b860125ad020e041812102e91656219855b16dd14163668504889b25ec64980d903c2077c2da931e886f05240f044358bce51da219c6670cca179c3198b7482a3156c0a843c1812a1eda0a8d1a30ccd049e36582290ef1046638295f8802311342ca83d10232004441781351c020e3c90d816b0bca10d43188663133a26844d48c9312e6253409383d903463a540ef85b502a210c43b641519d2a16dc5f4822905ea0d0c1e0833a824f17943188663134225944ce8c93068a197464d8adb15be15440d183d91d2a556c0ef8151029e034c12084370866228c44a8905119e08dc0938f9b1f3a3e5c7cc857b0fc20fc47ca4437890e121403d86f90e0a0a0417e8cea886b0d141ec8ac9158a32e464781a30c5e45fc2ab89cb1ab2556c4ce8151029e324c0ef824101a61db421b84351146225447d8905119e45ac11b81230d9e3e423b6d17f134225944cf870f0aae17943b08487090a03cc9844011889a165408c80110bca204409a921b0eda18c4331899d1926227c74a839b012a573a44fc3d90bca486c3b686310cc64cbc61f89a112ca267c387813503b20f9c1e8864d0cba15446108431234e200c44f8e3927ea068c1cd955b28ce43c244fc87910fa224496087d722511db665c917f265e30b2305c58906251136008859507a20a6408c85e50cba20bc09a8c610c62198c4d488cd15362a74450816102ba0e3c3b686210c4a215c42a8e390176113423a85f9235a01ec022808b005a029c97a92cf104650c41a186cb10ee572c448444d8176486c630863111420e3c2f28663133a31d454e8a9b134225944cf896d1926197462a93f50a92469c2188da71006138c27083430e86182c02788771122227c2b9893b089a454249dc04f01a2029c0ef80cf07aa513a44fc65d112210c431885e5234e1524331899d153a2a6c4d08965133e1c3c64990f528ce20f42da914303b631ac3e380d11b891db690d8c610c6222841c7815d153a2a6c09a83d10c9a1db444f91ad011602448fa476da436318431888a1071e05740b08a9d153604d41e8864d113e46b4022876c91431794331899d1926228249cc051268d227e63a85e518aa18c432e91a7100621e4448947310f91c5e38b889e91434f1460e4841886247923dbc5f929d6065a3b6c08b1aa516562ca80110cba076468d46cf84522fc22cac1d90cba004410581190b2a1db41db83d9034617943db8c4d199218c433189cb133e268467e870f12ca153c178955b07ee1b3c23a92d1280a33c23b6c595076e)))) (q (q (ReplayFast.packedGroup 6 0x216c1f483810bda17f465c880d0c6e50845da836d2bb2051c5038a05197e003c4c589732832164492485a9191e120411f45fd87d217f4367885b03f650845da46cf90b60fa40328bb50d9e506464780851c0637949d18c2c8d9f0fa42feccbf2bc6052e4d0924f029604740a0879b1971052e3678c2d1342493c4b28973133a324c63083810bfa211465c814b0c8e323c04285571c3e4d8492446cf9342493c4b9899d124631842f6838110620534ae28e492a36200c08e8c8f23f232e46028cc907a20f5c1ac86cf25b517f62fe8c608f3731842f6879b1c922ed46168845871a051a0a5c141134225cc4ce8c9318c247e423f88030d9a46045a28c2d105616cc0a585fda42e2ed20a5c6470be2160c4cf8eb7133a25ec5658ac70cb606a40b283e525ea4b940fa8cb701a2151428c85fd096618ac96792051991051e6308cc7028e30b46028cc90c9a0f444314147998e31848bf89a1249e267c387862f070217945658ac5158e2b240b08845023a04f469b91e12912164c0a3814b0df210bc01b8481139e323c4a8889507ca026401691f10b82567a422c9a112e6331c6308381108a20ac0b29376908b29cc4228cc910060f44367834290c745fc4d0924f12e6162c1c081a90bca20c4ae2814d2a36229c3f98e491006323c37c807b023a509c1a181d5278e0a84501822d07aa033ca7580a703e90db6664837910c632fc1b68bb5262a3b445ab838f1859218e1df8637109e45fc4cf8eb710c62034663436d86f250c45ab836d24c630b21b6c5e106da251c9278e49023a19040fd81a903a20f345f8543186f20e3c6638c2d0bbe20341b688ad2b8950861ff8cc8a83317d456f888b2321142e0a6850aa82739b42295187840a461aa07d41f044550269b58097008a073aa02c883079253329ffc0850a8204029fed3370bad4fde09b85f3032d46a6466894d07ee041c1bc807b23514f861be836ca7b7196c9d18d8aa7b307dc0ac80e923754dd642a9374a4e7193441281410b4a0f44939960f10ee140471c5341901a4d029e5d2ab02e54c361e1930ca77718f42af850684030804937416fa6c204740b98175107a05ba9d5c6450c5524f60a7893ca71b11d4218854d1e3e4fd481553838a7a4f2a9b4c5e9101a504a9aacc6f0cc906560a2924906f206529a9c43124154d260fb9278a68f04cc09693e6a687081493c4739828247da264c73909914cfe92794c6a677068c1ec8bd6a673222c69553319196252a287c5350a1d4cbe0d18bd6a35b0f141f191ac9cd739ac0cc532d8c921dcc9ec53238c92535a98fc64b18721432583c64d160d0dbe10d821706dd273e35789ce9cff1b843958e7e935b483c90391d70cfe26b298bc1f723754c2611d958d0e0d4bde0088016a5a31afc3ba52cb819a5892964c09523514ade9f382d702bd4a760ad93aca3c34b2433140b5a3c21cd405a4d138406344a6cac3d91b294a5e94b929b817618d43a58a73101a44c44f752978c6a177c3a5880d2776538408e95f094bf137c3d18484945f297c0328a2ea4eb04d4a034f1d9e3a03b474f4d3d9a7a2a0a8f7d1ef018149c6af3862a815f02bc0d480eaa4cb56144d5525ba9424d22239c49300e211ca92bc21704320ba2922c15724c948fe2ac8705218548e62f58e48a46702148ed4d1382ba0e6492f92710b82344a916c11d29c5485609a927104ce0cea8fdd127107a44728f2d4210879296622e854101b2296249ec387127a3c4a8e7c0330d5a12042c7843f0f1e1c2a2e5c0350b961e128dac6b72aed46b6100864123590cfe09a833e913f227c5034d8f85ee363a20ec3e3083946be443947ea35b07448d98c25827a30928cdc3e303f2105a8c8c64103f619d273ac6330bce502473a51878bee4c8a6fcc3e51bf145e62f185550f7a276c90e95ea9bdb056c04591a882ef05341bf81768a0b15b43b388810c7e21ec43b8ded0c4a1412581c5392a4a2c0c4ce5001a53a36b49aa9000a1eb48fc4d649e7a8d6169491a85010be24eda4abc6b912ad0a9639482a492af163c8d8895710311fc63f8811113cd43c67e9900f073e0ec47e850a58d8656227e9c39f074e3f4a69dcd3b22d53eb601f8f9a9f5303c478e4f9d9fe23d9c0778f229f371adc8b588f3240e1ca44d64f998f4e34127cbc7a51a093e5601f80431f593e463fa87fd06813c4e3f8830a9e071aec01f916a98a70d246294911920e244473fc23b000e0a1a73ac37b06d939261bd94949c5317d43384e1f8bd649d2709c887290d34d608e8d349bf305940748ddd835207d26e8c4cb0b1610c473f8ea89b9b2204a43420984120d5a6dac13d018e07524dbc9b70c09369e27a81cc9b2f3854724832d28e24fca6cac1a311dd356670a8d630d9a04dc32385f3040a064481385029aa70f949814d258222048a68dcee90902443268cc0290036033a673c0270032033a66ec6cd276d335e47a822299ab13142994ccd8f561ec48b34ca389ba55fa439c5e510e531f64ef8c6faa7a0412629d20f24621e14340830a989f434441e90d8988f311c86887a92195311e3d687ab22a9158632584bf0ac2523a612c1bd14e9307e35586dd09061ebc3844c198d5e247c21e8c1192a624025eec1432a112f562d585b509112dc60fc8b7082df17ac2da816f09112f4e0ac8efd24e20f1409a91bb008a53b49d54b718352) (q (ReplayFast.packedGroup 6 0x21ac3f386f9253612140428d391ac628b23f4c7e90ed2299a9edca9d2736051c55f539b9402299a703c1411c0d4cc699883f6a6eb190c6c653438be236f2980c80d1515469e2f78dbc9403192c214842d019a2802112c429085617d42b78224a01f068c0a493009feb176c8d34fd3a01e3f4c7fa5341834655e299fc1a3068a4cfa408c01b005600a40118c491c46151c4084d89829236222d3d1c12415078656780290046151406c81e10b4e03ac5c08f5f154615ac56a533f95de2b845908a80a62f02140a94d678ada359a988c5f703fe05649ed49d9877e213c418837d13b13f261ed8fc8a58b17949a0433f878a10a435083991ac60cfa1e1c3c329094afe4388774a577188430d85d6a55b184430994a4a537178c95d528f8e461adc3a691e92b0135de63786608f1b18646bb478b8f1619fc3c652878c7a19c2937c149286149463b294a2a41b1ab424091b0a3671ca4ab851ad8c96074a804c0ef1ef12f462ee8705285916e60778e8286db0f1cad44201a7ea4d0c0e7415388ba10c425a920b257e14620a5c14d06fe520c928952c827704ec94740af981e052c057815303f60db452988812011054e607814b015e054c5f182010b860f8c5664505829a46b20a9c1fb14a64af40a99008889f0dec1be8b2482a754cc95e8c0d0a0a2ffa057c0af040e2e1c057814b181e2f8c102920d17a219740a98b230b722204956925d0ada17bc227415397c6054c60588812365054e0a98c09255a2f9a0a9c15306f6518c70f4bd1840a312458d92ad17a202148ed8bdaa41b2f8c9068bdf17c60df4919c15305e24a1a906c2f117b6054c592837b250d46b604285eb06f64cfc0bd4b0f840a2c3a057cc0f029602bc5ef8b870bee4b146e58be314a63034605883106fa0bc493488ad0eb502be607814b164e02bc5299009981a2f7c59381cb1815052e6079263181a46b45f18b8723662204605900914a6052c9448b26a01346b45c391b31102302c5f1820520122c9a8d9c65d002e2fc45f18d2b23262c9c9198be893eb03a49ef46cf810a1c142ac926913ea27dc8e0800f0d9d46b644283cb274d02be52984750c7e22046e6947f010a3ac417e935f1f3a01ac0579408a1f320749ba50838cde42d2804c2f102f13f260d18b209f7f053441888a726221fca708c647026e38542f981f703524e5c49243938726500a689c1591c212b6e2fb888715b52c7658e857094eb0f146894a538c0e420c5f446a982b24c5a303cbe9164e294c97186070cba19043548bf117c60bc45338a63181a005c1c085ed170e4e8c5ef81a907a249dc09e81d3023a29d49cd8e4897eb0b3c1668b0a8d53303c2fa92e30c8238145f88be305e21e843bd86730a6a1d2c9068be30d520d149d182411f922fd4804827304ca09c481f8fbf1d5a1b7435885ca97eb0e045fa85b117091aa65f186a921f20e041bd8bda8d5309cc132825904e240fc7df8fc90d523ab2278c4f1123d2c76278958094a74e946054591901a29cc2c889ee9323203c40389908c0f2fa49718bf10c0e17d4937864115be19cc29a8a53181d295e1f18b0a94a706a458e8a5314ae46b258ecc0d07c219045938bdf10620dfc5b883c517fe4a6c8d94607970e4b8c5f8865d002e30322dccb1d002e2c92206c40d0b72181ca1552598bd649629d7c0d90a8211740a493af1c3d082631e8208a86317ac042939ea843085c10a827a850b12942bd41e181b20a144f581e0a6ef0bf43f449cf806e273a9b0c135078a0e42204c43108114d260d194b0a68701542295309829a387a97ac56528014b9608e8e48a5b749447244505a55a2fa459380850c7e162c1e881fb035214140a38dd126be074a963c72f0f8a1de27b1c4f51ec548460b88033010d47e636b8ac78e122b1c4d951f18dba1c24ac691d68423084404f805d112922de4ca87888f0b483c4dc88b70f0a1c2c1bf8086a36301048d84c538222314a8ccd20f13c145b624c9413012d3b462c790329c33014422a91f92441087e3ea821e9b2f1b749844cb78096506a564c70b29aa021a563d20f123d2b160a0946892cf4134493d043107a4032473c475012d218e3bd87790c9a215c8b648458b1e01043f8414b829217b41c087050ab202144b3414797e22114745886302962ed40a38cc915962b1c0bc8b57026a4664473837901120642473c86302962ed40bc8b57026a21145658e8b158e051c66491990c06323c93c8629228232e42ef81a307b20f4c326892711ce200c382887d0ed2330a431c2f1198621140a38cc915962b1c745886316ae4664044927490c7052c5da8147199202848ed8cbf010a4ab46474845828e33240a58bb50022211465f8b5710c60bc466192ad2466323a431c14b176a21140bc8b56908b00441028cbe8f3702141c085590e0a0fdc4a38965249e1b3e5ea8e1e82971b3c5ab85ed07d21e6c0fd8cbf0296199c8b995d10a8a330c64792c7196d1e6e0d48147199219345658ac707a249dc0e9804d025e4f9c8dd933701862fc2367c147199217f60d4934886db06a49a14147828e0db465c41478bfa051c65f885b07d2081499c80652abe2ed40d48e18828f2b2c56383b7176a1b3c0a38b570be604dc6cb89248d9f07dc2fec14716ad0db6406836d242232fa2c8ceb72bb10db60a38b5710b608140328bb50bee04d41b68924828f) (ReplayFast.packedGroup 6 0x53eca0d4811a83a43623b1d0410ec61e9c3d5903e8ec73fac3d18fe88eb71b84303c2f323fe235a2d8d04b207a1e94824454397722f0c4068bc08a372e8c5ce880d174106ee0dd8aea8a3308a49e84515a2aa45643d1915a890b34cc1998d90883b20c40a6898e87530ea455143fd80f6040219fc0cd0eed07ae4d488cd020107860429352834b069458441bb901a2b420d2c1a5159e16140f581e1067e107424286570c82081c44391af193e14540dd83fd1a31145644382070d421a3c8d38829044a2d0c8e28641110e081c33b8535060a1f7c28a840312cd14560e6811d0c0e4ec4509441d883a0cfc0f081eb034a220c00b84850036008c1128207235e025c54f942514351216577841d867e07ac0d28acf083a220c32680110bca068c6ce8a67280a28044268b03159510760f581e1159e2c34af1899d083a28b219fcafd159e0cfc0f581e1145a150c5a4899d083b324c9a0433f867e2bba1c5c3d526190cfe8d386a10d1e0e2c414841d067d118e50e880d14491076570880d16190fee56a880d15ed0ea64068aae8717069444281a5040e1904a3e8b6120862bf43828ab2867f069410386a100560cfc7fe831307160f7c9868a66867f0f1480c869d00520c241cf83a707f63f64921833c83c307840f581a5159e0cfc1ef8a74867f00ac3508313040610a46b181d907320f1419f8dcb242a105c1ea933f102229ba0f0c1a515b62bbc0f587a10852358c0d181a5159e1794b0e81e107aa0f7453a8a8083c32b3c2a281d913d626745c081e115690d760fc841c83d707ac52742ff872e0f14adc41eb834a0e5c1f0865b05fe362c0fc83c506ba07acadc435d83f2295a17fc1a503f2549a0d2c2ff034a2c242428a9d06ba2bbc1d4820515fa0bc40bc8a2c87534b8c1d1c017028d0d761ae83a32746293a1d1c3a303f6293a1d1c2ff15dd0d7617f81a516122a74567835d15fa03640ef8c931286068c1ec95d7002e151c17883bf03c61d6c05d886486bb2a040d28afd153a121458482ff07ae0df4af28947249e293c57785f50c8207ec8c88a5116a25064516886d0bda4b9217fc1a51612121454e8acf003600ac01480230bca0bfc2a2835d0bf22944333899d135225341d483a31486388c230c2f106fa0fda1d4c3d913d50d762a285e50cce26a44a68475145a0e0454083d707ee0bc41ae43a3803600ac014802307aa0f5c9818e2285ff06945848485153a2b3c17f85e50a8a199c4d48afd05e216c43b18a4e85ff28b458485e5153a2b3c2a28667133a324c1c09217034a2bf452781651612179454e8acf0a86199c4d488cd05fe0f946ee80d107462c3417881050176285c53343a39612179454e8acf0a86199c4d4894d133a19740d286530aee22445658e6522720bc425a863107f20e941d1895c85ff2c2454e8485077e213c214891d100620345208ae0834b12146b68a2d14b22b3c54e848516120ea451781a50352196c2f285450cce267c75b8585161a327c3198a270c8e2b820d2c165070217943d084750ca610a4210842d0c9a0bfc5a8884d141e051c2a284b50c624bbc4ce899f134225ec4b9924f07ca3774068851b0a3216d42d9846108c6145469b823f10922d140d281a700661ab49e04a59953a2c2451780a1149d28be5178484875312141d48a2e94a3196c0ac8d8a945f089457743a99612121454e8acf145e2a043d084750a8a0d761eb837d1062179432984210cce26744d089a9124625cc927894d2b8a21249f083f30d5a28b40a687f31c9254341ae835900661b741d583a90fe226442bf862f09762572520c5f1290128be6b68484942f10a421694d70c922c32432c429085a29ec536932314a116c60d48159260607dc0f683d501a246a229fca41002e2ae2242cab30b6212145848acf10ca14fc5b0857911222d1c57e48658b622bba3cdc543170226844b2899f12da18bc2f1845d096a10c452f940a8b63121454e85b10f362c223f4c37b1c3d1e6e57e81fb27464c445598a81145a0bc41eb879a8b63121457e8b09149e2a742428b61159e2acc2f485b1159e00a401180eb145a1c1410280d91ec116c690b88ed119205240d183d90a82021406c8a5923b64e7c08387ab15e5121654e84850fd21904567845d00361a74350802b0052008c432888110b22d4451785b11a7229ac1df8ac3142e38822d8cabf160216c45224d398c821a8434e885916a2293c32e801700ca081450d4a2f8c821a8434e885916a2161432b8c9f085210b42b68a010a0e06d45174a6ba546293a432c6410cae10a400d842d0b0a008c695809710ca359c2b6850728fe06d464f486590ca34ac5164865959e219453583811abe14dc69c4d5fa75e28f269cc45d085202148078efb086236dc51f4a6b88ba2afc5228a178a6e403a432c5eb0c822b3c0fd93a3232219dca9985c30a6a46ec0688865157e4c5c56b486588ba219428c84b5159521961c0897d249e4c2454047e9890a2a74555865d0fd228ec00b8a9f1ace15b4557918707fe285a3f4caab03f64e8c535837d0c8207ec0d486570b0a327c44092bd201a181c9cb8d5e890b2acc57793db159e132c54e85730bc64bbc4ce897b233a1e044cf8eb70c621214586884f077e21943a1888d26ed12162f192ef133a25ec8ce87811342259425a84cb0a7e11742149545149e0bf43268b510fd2))) (q (q (ReplayFast.packedGroup 6 0xc2c05c88051bf60c2c2c18dff10e2496a185cdf31bf602e40048ddb1bfe10445f1832d0666377c6b4803f135623cc47c923111aa0c2c1df80ae86170bbc6ed8dff08222f8c6fd832d06660c6c6ec8d690222377c2c1812302d6508c094839f07ee251c4a58973243a45fc60185ff2b8a20b418543478c46184c0ea40b98012376c6ea80b9068e0cb46fd43479baa0d1c05c83d1181d0d1e05c86bb0012376c11088f311f248c446a832b1ad200fc1a383151bb10d1e6ed832b1ad237fc2038be3077a04447898d2502521bd473a880d170a300c0fd8d828173377c0048ddb072e37fc3108613068e37dc05c8dfb0782216c43e80af19210f066ff8c0f111621743e08df28173377c0048ddb017237bc1cb8be3068e1ac411088fd132e271423c8df71bb60e5c6ff885b10e202bc6f988910f621d343a987cb0cfe37ac3848549180d0d1e05c8def0d62377c0048ddb072e2f8c11088fd132e27146ff87ab0dae35ac383838d07360f041a384788783377c1e08479877e303a1e0c5e91bfe3404310857d0b06184c42d887d015e0f045918bfb189230040a6917f25d6267423c841c878311d42c187670fae4b046f5847b1bcd0d1e42d8871135e37ca05ccdff0012376c05c8dbb04ee0e5c6858035068e37dc2b8890111ea22a21a3c7c71116224442d80ae817300241308dda801300246dd80b910ea0f0433d88f911ea24c448a8346880310046ff43479b0637542c28d4f068e37fa2c2c0f304c6342a1a3c2dd0dda377c6ea83f1042e161c2c285891bc60bcc3d088970d7e1a9c3978df70f5a37ac3378d5f02d60e0c1a28347062637626afcddf1baa0fc42c385850b061e0c8c28888912f37546ef83f105e637cc3d38d6c878321d46ea80b91bbe0fc46f786b1044223d448a83c1112e37ca1e0cd5f0782360a6afc583008600ec6f38d1d1a5d0f066af8d0b10ea37546f786b1044223f44cb89c50b060f0471184991a3a37ac305c0fd1a5d0f060048dbb1abe342c03788751baa02e46ef8def0d62088447d88bd07e2085c1bc821d0b0a160c2c48de70c1634bc15887831bfe023c0c183c1005a362c04c80c08c1700246dd8217165206f46b48d9f08ea11ec6f584fb0c1637fa6cfc8751baa1ac411088fb09fe00246dd82170b0e16146b58a591bee37ec37893c29abf21d41bc821d00f60a0a43ac0b91bbe00246dd82c50b0e162443a8241062521d66af8de28173360c0e188751a1634bc05c80091b760b1c0768d4e90eb02e4004825b1b7520163ec8dfe8173360c0e180b8864311d424084831bce20146f540b99baa00246dd8d2f0172098c6e540b99a5e00ec6ea88a911f613fc47c88d51bde367c6ff8dcd037e35a405c8de710ea362c91b8dfb064234946ec4d8b8996135426e8deb1be619bc3eb857a90eb379c6f7803b115223ec27f85c50b7611d42538d6b10da29646fb84cb09ba37ec3e58df310ea1b1cab340b9801236ec03786b11a5e00ec45488fd132e271410b86230c3e16142c4804b005a02e46c58e238096160c9f7934f08ae37ec26586c9107a37cc3d895730e0d37366ea8d2f1b9703e46854d9f9bde375469786b1007622a447a891511fa265c0048dbb01de353c1708df70f561b5c383838105e5362e23a8d6b1adb0b846fb460b8c3e1714337857322a215ea004c009069237642c383450c15002633d88f3241e35b40044d7381fe37aa6b6c8d7046e1b840318df705c6353a6b3c85d181d1a0607680f91a9e0b2c6ea467b8cf6160c6b340098b06002448088f50d02359e35e86b71bce37cc68e89e91a5d1a06004890111ea19ee8b5803f007635a46978375837a360a004cde30696160c004923111e60dd4983823d1bde19ec8b58043006a379cab08d0a86eb160c000805f22d61c8468586bd1bde55846f340099bc60d2c46b8de306961a041ba8dd90616002411b43758b8e0de42e4823506ea1bea6afc39f1bb12ca602285850b12029c59445bd8b7616f269cc6e1149a570c3c44d3798a622ca66fc233067932965818c609917155c2ad8c8a992f160c64b4c9f8bba4a0263ec5530ab6322260cc6150a552c365868f47228e135c8a64bd38cb21714293862a9687187c2954b0d961a456426a8f4c961b134c26e8f489607051c6634027803a009c01480a723e92b4601a88a91ae6021a2e5c6e10b9512c6395857109620a1a4f2c83313c92b3e23d886c956b1904a3e4ab3a49208fa551c80d2a69089e113916a94f71f54a60499b8d561b5c4d7899b0e1129d63e794d292af01044ab4a6f806e3062420c54b10810bee2f582fa90db010c43641778bda05da1b6c20706d9211635c884488cb022423241fd83fa2f4a536d35b194929ae3188ff491df1af44774a5f852e49321ccc39926c1296e0fb929c94b31ae48d849698c7e3732032c85b00c902de05b89688b2b367c0d24081871a0202213c4270b29295e2f4934a94a3495c52d4a41829a4f1a127c36f049d15560da8e3e838f19340e344598aaa1162420c5df108128be2ef9282944f0e349c04a1d8bce494a50dc5e72b91285e2c28c9e901305044044a138bce4aca4fcc63b13f1283e0a08cde91df010c22045ab84f6062c13e43f58aa231f20a8c2f111de0fd42d58150940309341ba49eb8d6200fca79496782e2021a48ec64b0c8e4882436c6bd23c921960288d1d0a02) (ReplayFast.packedGroup 6 0x368c12c80b91baa08542c189e3093237ac19a8b2906150cd62c180091b46278c12c84991bd602e43058dd484b308f40048da304b20ca46ed42ab89fe270c4dc95730e110a7e3c7870884b309646f78d0b0012368c11e8379066a35a40b885bb0b92065c19b8dfb107a08a459242599a16096469780b901f2375212cc0091b46342c1bc823d0b8e17242dd82ab066a095c18e8d69032e36ec1b98dd902e20d2458d423d847a0dd412c423d9bbe08f41df829f001228cc6d142b58f42537a11ec29f1bbe02e46ea80091b4608f46b483830012368c18b8dd90c420cc46fd861310fa303c12c8009056a368a1c1cd6904b200246d185831a3a379c1c18317066237644228dfa870700246d1829f1bbe02e46ea85c70b92376c1f88383064a376420082551b760dcc1a48389183510066b48383053e377c05c8dd51bb60fc42e485bb1a16065c0b88b3d071321c46ff43839bbe02e46ea8ddb07e209642c18d1d1bce0a7c6b485c90b7637ec200858f0d722cdc2088196853f35a40048da304b2160c2e485bb07d20e5c6ed829f064a37ec1c484010706379c2c786b908060ab42088197163d104612c80091b460854594826f04aa353c6f78dbb107a36a48cc8818880735a40048da3053e0c941c486210c26100a1c1c0091b460c946fd8259017237542c385830b12280c68e84cb09ea37cc6f586b30f661d4c4e0892f06260d141c144019bb6096405c8dd50012368c10a858302e2342c5948d4f0802379c4f1849901ee37aa200cdfb0012368c31086130802100e43e8229181d100605c8dd50012368c10a825902e2342c5948d4f01ee37ac0b582ad09f609bc9af8def08ea20f44ab43899bf60e5c6ed83e904b2377c0048da30b0621746f982ad071205ac3c18d82871309640048da31bbe21746f985831a3a379c2c780411bfe216c09588d9114a256c49992370712132c41e94df0fa237ba14fcddf1bb20e7c14f42b58b0621146f380cd1405096615a82590012368c311861304520e5c12a826f03aa37bc6dd8ddb0012368c2e385c906720c8c6fd8dd906e620f41a48bda856b02e46e6429f9b0610046f14259817237546ef80091b460d1c197823d9bb60fc451940b98012368c11e829f1bbe0a8469782b51a1602e41918dd9073e1a046f140b98012368c05c823d856a342c0048da304b20ce46b4803304a209941348dbb1bb637bc02f86dd0806379c24089671166483c11e8349064a3762201c05f0012368c19c8d690066160c4f18475064a259c69b8dd884b30ad40048da30c42160c2e286130b7637ec201825104ca09a46dd8ddb1bde1ab441e84111406278c257833509e60962208cdef0dba342c02f80091b46379c240870b1366483c11e834906463762201c0091b46100c1328dda88070ad46858d69006600246d1858302e209441348dbb1bde017c36e86ad107a473c6f389e308ea2b2215ac00904ce368a12ccddf10fa359c6f940b98c46184c150829f03a900260048ddb04b209c415a8d690012376c19580b9043a0dd415843158dba018ca7388a8856b00246ed8259056a353c01f84031bde22a4479920f1b52097c6dd42b5862a37ec01f84031bde1ac412c80b90012376c10e85c50b760ad46c1818b08f2375445488fd132e10440228b29270e085c23a952f1b76356c2c284071bee1e842be94d288f300246ed827104b10ad60048ddb04b20c546fd803f0b06012c9f7847504e2100c6f786b11baa22a447e82b5132e36ec6ad8d6c88230cb4158440f8096581a18ac03f080637bc358916b04b200246ed83151bce103c6dd8271056b100c6f786dd04b2012c47e899711e6483c05c821d0b0637541578d4f056a115c23a8499080e1ed46f542b58d221b2459482b4881f0964004825f1bb5101e35886dd0e110c5605c803f080637bc358916b11f613fc47c88d511e6483c12c80091bb608742c78a5908ea09c412f8dbb0dba0abc6a78407270e011409481111bb20c5415844078012376c12c825f04e2100c10e85ab1b05100e12c800904ee376a185c0f71a9d096612c84071baa00241398dda84b3101c6ea82591a1602e40048ddb043a37bc2078483061637ac27882b9080637fc3f08890881f37bc6858035115223f44cb86b1080e375412c80091bb6103c6fb86d70e121e846ff84111121103e6858035115223ec45a84071baa09640048ddb0c46172423c8d4f00ba021c6c1816b081e082c16681f488f3101c6ea8d0b006a22a4479920f08f1101e6858d731a16101c0798d4e880f342c17785ff080e37bc33d87c908ea096429285788cf7342c17785ff080e19ec6f745ff9a1617fc07c8d2e8bff342c0798d4f04b217fc6f785850dea1d9e3e494d28deb37bc685867b806a22a4479920f0012376c6fb857104c236ea2ffc035115203cc6a788fd132e23cc90786b11ab637dc170891f1b75101e05c821d061613c415a425984b2101c6854585899613d44368de68afb19bc6ff44079baa101c6b942599a1600d405c80091bb609cc12c88a91bde36ec47e8997080e37ac60f80fb1be60aa46974407880e37fa278c58308ea12046f384f3258111e616782c71bee15c46dd44078cde360a190c90111ea1c82185c583064102e60048ddb017209646dd82731bde101c685830b0d7600d4278916a880f02e400482711bb50f062408a6e8617)) (q (ReplayFast.packedGroup 6 0x49e5b695f5197e0fcc4a3924f128a3adc4a18923291622b44018e431be2311467c814d02ee0d643268877023a0c244dd812706811c0e5fa85328dfb15dc88a86fd197614f466746fd8aee44542a991a8882707e480d41a1a3462da480d91e31c6e0684209864122ea34ac38183a30dfa32ac581921711da25fca0b8cda8dfb0f640d186fc8e0734ac8f246fda2ea159c3cc91150ce216fc29880d11b8e03fc07e8ee929923cf2209c64122ea34ac5e091e118ba31447fd854d0ace44520d0cba50c8234ac1a2917516322eac0428ee9048241d42098b85034244346db8ba688270e04877827704d6447482f86fd0e06235c48088f52aee088c8b58f3d221a00bc0de8413269d38de71b91c517493fee62e8c511ff6319a8fec32506e5478e5e291cf997e005c67b4ffb88ba3fea8e2c3e72c06441a8d1d1c516d2468c8f183a323ca473c67d51e587462dda8f1cc8323c3005c63051a3974a2f3471b91a316312e9e5d88ba71775476e13a8ee8a39f05241788d9497832ccc00b8b3a96d32da48e28bc0a3630b2483a4bc1a03646c45898bc1239e4e9c5c851cf86fe0e5c87751c59a56406c5e291b199ee4bdc65f4dd585e237528d7ccbd002e33d28d4c577195e151c88a4c898af632242ac9114a3470e041c690eea33b03e47745199900628228a6cbc907b231fa5b4c207203522c6458864e969f2d3c589801716d1368639e8858905b20b4302441b9b42106a500c83514013546114830304f92126418837d10910f3e1e788711aa2084a878c72b00be1b8411d95c30f0d41061be8ae095a3017c568503f848a2fea7c4cf8911d9406689d91330cde4082456c3f3115a2d124cdc7a313353ff63b58ffc8f131b843c44dc597d6371266fc3cf19bd36d61e68db48d031aac340493387a624ca013c015004d37de2158df69f7f00d4390467b89ba19ea7b1c0511ec5379e2f68fbe82df17a40b744e79bce139a431c0c310c5403e2c5938c9ba311d46e84a578ab2295a7fec6172595173e2e79244883b17b420e4ffb8a7a403a7fac53726d13fce10c92b68c271b5c3094f1d8a8249ba2dcd47b1e3a03cc2dc413ba4f60cb409d4fd3906a3f4a7ecc3e51b3d3f4e2e8883326dd3f3e2898d389f1325fc71f4e9781de3a5a7bed0bd01de3df27b0ce3f25724ffa49ec93d07693c4e32c88352c1938fe25a8e3e9bef1a3c3508df69d1f270c3a74d13885610b46894e3f8a6e4d4271bc3e71a4e441a6ffc97b21b914e629c8dff29a1388e2c191fd240537fe9e786649b9b1d2c6e642e5842e086417241538bba14dc0a94d4d8c3218a46a64cdf9046337a6fdc2d7220937de3c9842d28b20692611c5510a8a308a6f9d0bf0cde43026f7c55f2649343e17a8d0e9bd70b048454de7842e085413c4de388ba14dc4bd93209bbf1dc4ad54ba788622e9a6edd10707de43ba6ddc3031b7537669548ff09bab0b348584dd387ae2e526e6c54f0f71372e1bd88df1c9106c60d880e5005936ee3b287190fd9368e0428541020d367e12082f9071a348c68b87130e320c3c353828b17f5362e95781009b073e247d0866f1f3d25be4b7894a92d717b4042929e86eb1c8c1ba48e591ca25aa6b9d3c523c6277a6b8c5b3273935b61a482b29ad341241548f228333056c0cc4d678792569a6afcf331e2a03dc7a44d4f8f6240d269bd3e30aed34163d490aa87c70f8ca9c4885910a35d2570c5e51a0929f653e947895bb2b8456e802c87970f2ca244d2f81965402689c53303491d7e3af828b056d342e27a82ba9a0b24648d195e49a0317dc6894c9f8c8207ec33b41ef83de07b417882cb1fe129f61788a7c992307dc80d4c6f86f648ca0ffc2bb056247f4ad941938bee07fc0ac819291df503c4774c1f840e46ba2a4c5492ab9300e2f391e0851b069432c828c98031fd441b4bfd8b7e170437b4bfb8f260b9a5f5c42b085a14ac0d24b3d9aae2f12594c635193d2c8e10c8792963f1af469d4b1b8c8a215440d88788f271e640d287929593160c9d544e38a9610c4271489d8bca19822d2c6450b49206644e881894df53d47824a4185de03fc07988a094671a2499549e38ab62fac8b949b98ab631bc8b949678676389c0e8801f1c6d24cea4989318c521864a6c44799fa643c423c83a11f9d24be320867691b31f5c95f48b390624742452c88b0ced225e31983b90a9e4fe21cec39d2a6e064243ac15903ee064a422c99d13bd07ae0f58b80905b49044204805a49e290408e817690031c142ac87ba889f1e943d68fea866b0cd42278bda8f1f068c1ec89cb07e51bd60b283e527d11ae60d49337275a071a359c213259e489a243c5eb12ca493c9c984868d031e8c682467b8d6a00f421e46138f464db2305c60b01ee03fc747460b9d3e03d47aa45ff9fce3aac07c8f1e8b8f1a246b844b1813a12c22c2c311100115f66e994a90bb617845b444f18dba43d223cd0f11fe50ec688383b121bd104610b821905cd0ec61d8908a880747f43ba440183463fea1f8c3d7220d0e260ff835687070b8483a43758d6e55f44d54349868621c46df433789324d3a19ac381089e2c6a194c7a70e4613743a7430b8f86559a12cc8f3115108f635d916a81730d2437088d6801300246d1825904de08f46c181bf1ad202e46f38def0012368c2c18337065237ec6ed858f107a08a45fe40b98012) (ReplayFast.packedGroup 6 0x126488a812715121ac479e803b1b8e015ca9f88ba80af154406040319e7a3ba43f18247221a015c5018f3d1dd200c4562825104ca0cd202bcf3d1dd2015c3f1905f1e7a0ca47744057848e443403384751e7a448c02b84992aaa324488a80b908ef099c54440b9a23a448c88a87af1e7a417c23b907501720aec3f68bec817303c405c4477880e53bc8da4057a2463cf477480570fc50cd60a0847720ea43bc1928fa5119e314c86f4057848e443479e8067066a1b4402b891d14060854774842908ea049c32e84d5222a125c88e86ab0cf63de453a91250f4647e483a8075028247d233dc0ed1e7913568ba8f3c88ef162c507814121de2da47d243359dd21f8c82f8ee908ea049c32e9175222a125c88e80ed1ef229d489287a32af5091e033824708ea135444c8f3d216211dc891867b094a447435781270cba0cd4845809d01de3de464491250c9e24344908d5a866b129424986cb0092085439a9553052e1df42b287c30c9a4d6c0d28095011a09ac35991ab21de4e3c0e983350f0519ee8588f3d01fa445223bc47519221ad433d84ff01fa0c1c07789c3222a02747bc84772115226626a8267048d148e8928ba7211513561238f3d00ce11d4093865d20be1af4291912309aa42c407e9115094a447444c88fd132e03bc651cd5b1ef24494644c7c329a5135679e8067048e148c8918dc720be1af423a81270cba0c1c26a91150fb6124c2bb85e3211622fc892872b2b0a088a3e6c7cd1ef122fe53a82c91ef241d43c5c9ad11e6088a2f1c293058638948234307807a0c1a291c03d08ea324433d84ff12b6270c45f80c1013a026c8458f7908ee445407e82c1216111de25282db223a1a0489242479e7a091c8ce90b0848f3ba479e803d024e19747218e47048e11dc15186cb258e148c3ed934d0ef2465c32687310e66480443c857703660cc419293e31f4a0b1c87790df20ea05c462988cf1a49148e6f88ee888ef3ba479e803d00ce11d489184dd0cf6256c45f847689af0b6c892447781da03047bc809d1bd5091e7748f3d00ce11d482f824722460ca607d91151b8e049c32e8329223a3efc479920701da3de453a82c1224a193c84543298fb6049c32e86bf1a92422c07685771ef214946444247a0be137443640b9858e3de2033cf3d048e42c426b8067221a4d3c0258e6d01de4e1c7bc406789ae091c8588f3d0652468c65187a101fa44543e987c3223a4494357806711762484481911d0dae09ac12a90ef0e0e41d405c91fb064a437a033c049024e19740778f79270e15cc12a826b0a22148c83a816b007a1abc0938e431c823914723901b0406060c0fb818d03023e942eb882b1b2e02f44ef899d00ce356c4d98125932a1e2a033c20f0846178c23b8431131e019c08681249b2f03bc7bc81270182001c04e8d9721160b5c0088ddb173146a623d843c9947468c3d083291e7a091c85881270cba117c479899501fa44543e1857317cb4494288878a88bf417c35e803d22d50ca679e84d7048e328c88a91a3065242c4093865d0ae6402413795128653468c6518f3d048e135c03d81270576448c26e90b117ca178c3d091150d6a19742b980ef2ba214447bc89a10a4a544c4b291250df21c8c1948489137a117c45b51a399464454093865d0af5328e79e8247151303f485847e381f242c2316c7292115135e12390b1233a3cf2123c62d048e32dc886862d1e7a2a2412387db222a135c3ea911d1b8e00f423d86af060f47bc21e424795121e843168f3d024e197489187e3222a1f3c2b991250e46099c82f8ca3221a012ca09938727160c0c1838271048e2f8c19a90ee9947328c79e4189831606240e647e38a6a09d43f180f11ff70b3c7bc4a898c5a3cf4093865d0af6445426b8c8a8c5b3cf47fd862d22463ba43ed8df08c5b1e8477481270cba03ec88a87df0f9e449431685110ae518b6391911d0dae3ba4544910d0c5a417caff88b711e52a2636b86ab09020a7c5445197839a4d3419c864d24aa36aa6e3c09d0136371a8bac0fb1dd13fee7748f3d024e19742bd8df181f644526eac6c9276d135e26b84d5224632dc8864dc79bd63de2648c4d709ba445424c910c99130b1c89284b120e92fd623a827504b6126488e9075222a1ebc2034ba785b63de25b4c17102550e0e1c1912491bf3e940de901a8dfb159c07546e59dd2033c079847f814e3de2209c26704d21bf2123c34500b6059c123846f20ea01e413a8267223a417c983890111ea375a034c6e500d208ea1aec04503a9068607f9114824f068420981a1024e11fc1f2835d1bf2237c5b490b1071a376a5b4c2f9180d237e1a287a118b2319429e91150ae6237c85882410e3a41d488e897f8dba181a46fc2f917c511fe0d0812716d22e9c456910712fe3de417e90b10f4203dc07980ef222a3ba479e804508fe025c2b982430a221e6483a912505d234e414d8723224511fe17e90b1203603bc79e81bd01e63ba45d388ad01ee445424c847f16da3114672814d06f6178446f4ba786ba31e25b4cc91034125fe0f4901a91bf237c0bd46fd9a364472093c1a1024e104e0fd901a824f1bf40d08cf3024e44544bf8df9082525fe5b48c888827104c093911512fe22b48838dd5232d2da62a58c7c92ff154c62c4127882615ec2338c7901d21aa46fc81a919ee049c456c3d71889)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91e137911d0d9655d4123910d224a1abc8c691f10a22566204cc0b9013244548588045050a033c05384d6850b02e404c911520be42c4022829d0186422c152911d0f6a0b7c397832908ea0a1488684291a3a1b2448e847720ea085c03786f107064bfc353881b0ee90e0e7218e4700de0e0c26b44778d621b7420389b3136a483c47a823b000245aa1c1c2170de246ac92892ff0fee14a2194ccb7221a11ec14242dfa23a1ac48589115224a1fac33d84751ab626cc4da920711ea193c001916a854b0a748459555221a043489287bf0cf611d4aaa910d050b1544436410da93223cc90792071cfe0ca204cd05f216201143a180bb0cba14d41528d9b019e422c04c810d224a1f0c9df857b0ef6552c23a8284854b197429a874301760a74845810d224a1f0ca69857b1ef211d424c809f050b4434a4c95b510da23cc3178b81240e267c143896d0e5a1392086c10d223a1ac414284750932356c88689b511ea5262142c10d223a1eac2b98cb70a2244348c6937f293104363e982848173390c72380b90552043402782690d96094488e92c7224a087c88a87a9224a41d40279583019e422c053872b1f9e3de210fc2a90fb6218c067410da0be043488e86b1054a445477480b90552390c7238d1919ce087c25580510d92219448e937308d21cc4967877c843f120c32e867b1baa31f43e2910d224a1b5c38489b512a615444e7410d81720aa47218e4714f6087c326810c854b3ba482f80b905520bbc3a1865d0a6a1f6c2bd8577298211d423385e30c9a422c152911d0d620b7c3c08a75258e3de4aa5910d095a1764164907523e20f043dc8303aa9e548a16fcee929821934152911d05520b7c363954b224e21e4886862527c6029c067804d1f4a3c0ca0f920c85bf530432682a91c86391c0868778854b0aa47218e47043e043690081b5203502e608680b8848f1f0c9df410d809e0ab437290b081733ba485881a11dd242c482f80350cba02e488e86b1021a11d48b586b111fa265c0798ca2821b417c35890b10af61f0c8928dd5221a346c6ad8cd7136902e682f90b11ec6443435e865d0fa615ec23a85350e8602ecac095b510da23cc3178b81241e481c4cf80f312da3de42728c89097244943278571048e422a02bc031024e02e4086826720be448c32e82a505be0a9488a847500ae443435b8bf5136a23d411042dfa22a5104181867a854b0114ac9908b0d6e1ca40b6911d054a11d424c910d117e088c89288fd132e11da152c16d223a15ec3e791250dae0114ac9908b04b60c0c83a80cf21ea11fa0b6c7df0509043601880b9024e043489190b10cba05b488a87b3008a560c8458729054a11d4137911d0d56135412a9074854b19740b691150cf609bc3f6416da16201148919575221a1ad4ac1908b02da11d4252862d223a3de43d882a523e2243490390751242244c6ad82f304d6449416f8dda82db15ec2b9826f11c5043689190b120be02e4093838308ea043488a87b300ae4434aaa87ed02da15445f6416da246417c858838308ea4454159816d09af03dc7bc416da22a015c8869555223a154430984d6821b11d435b8e411c8a14d424c84a5221a447402182232b6a1ec447c88fd0bb62e0446a89c5132e26744d087090e1a25cc33f86d90db61d344c78d2914e605b408681228707448c82f8383222a13c43f6867b8aa2322a278d555221a134c2ab886c8707448c82f865d0af615cc28888e30f4255543e4910d224a088c39188f3132a1e24194c26320e902e601880b90652448c134911d0542013cac980cf2116029c3948f7904a213c483a4329806202e409390b11dd2197419481a121623ba41c184752a0a18b6891911d0d5642c43d8804f014e033c14a908b0e52135483a82e1224a1f946ad86d70aee26cc28888b689ab1b74384899712210e0e8588ee92a0a54542bd4329a1623ba489181a121623ba4a82865d1dd2013c0538767019e449414a908b06521e9c878433582c200b2194c25720e908462b895c30f1102e677491230062049c82f86b7017242c4aff88fd132e084423a80f31ef20ca488e87b11ab6101c1c14329834257fc23a80f31ef223cc903865d1c82391429a8f63221a21b4ada8631099e2e044ce8767224a1e9c94783292116193c0519410865357fc0798f7911e6483c2b8824785a641d2108cee9024e00c405c865d0422091c5ec857a848f049c82f91232bfe084447989950cba15ec2b987a10f922f92108c1a1216102e6891905f0d6e3ba432e80b9222a57fc10888f311fa3d8c0288995132e4474ac9908b048e11d423b912514ea3de44d691b0848f445432e857b0ae61e843e78511231a4492108d10d0846445435b8ee9006a197411188f311f623f445a8997048e15ec23a95b5065201347d28335223a11dc8928a7505863de4108908a88ef1e8c6a1433584ba09cc83a90ef00be4842194d10d222a197477486b7044623f44cb82470af611d405d95930652422a108c05d0422021c08f88de865356d45c089a9119a088c479920705de0ca483a82c7054a3de2194c9ad0209091e3d087df0f9e447489284811a8502e682f80b9221a014435b8ee92bfe23f44e285510ab6564c316874e8173417c774806788fa015e269886c80633cf40338247221a00c424c911508ee417c123910d0062555488e8f3d00ce) (q (ReplayFast.packedGroup 6 0x3ba426584fb0a0244548868d1b0f521abc14f89ce81730004128800681470004134800680d31ac426584fb0a02445488680432351001e82f80030062132c034911d0d62001c84580a31e7a02d602b94bd2aed028e26584fb0a02033c88a4069a0be000c0008031000e422c892827504ba3ba483a84b10ae23cf4480850111ea088c88640078002000c82f803109960b047bc829b1e7a371c01d80c11176001c88684f301e24452003d1e72bdd000e8918001000e4474001806904ce3ba2034c003224a00c42658681137a483c034891f20e901a612880008007449401884cb0d0226f4903920f0002000c8458ef91ef20b1c73f907480af00ec8f640038062132c34089c123ce417c7df8ee9124226f490787a30432000c83a8407236a57f4526822308ea3cf401f8f79221a02ac7d2806b08523b0c9c54007800209a4000912323b6417c35b91250002015c8458007006a1adc16387cc80af1adc0018007963a41d2001c2bd000342c4003911500d2447405a800300ae00c405190b10f6a132c280910d04aa1abc23d90750dba1c244d989b5241e254c11d8001087901a603480b5a0be42c405a911d000e445400180310996043205ad05f216200c400180b5000e445405187bf0dce132c280910d10da11d4adb40b5800e445485891250f5a000c02b8031017201a488e80b521161cac0518501221a095423d86af09aa41d205ac007224a02e403487eb0006015c88a90b10f5a00c47218e47052e297c324826b181243bc8fd886f016902e60039115000642c401884cb20be02e488e810d81fa3cf428080cf959e443205cd05f000e445485884d7000e445485891250006015c01880fd1e7a140405c910d021a422a05cc29d05ae09dc06740078006001c02b8049006213ec79e84f3221a00f427b84cb017244943e1826f223a1abc087908b013a030418388bb117211d44819207050e19fc12a90751b52235c7bc83450a4a4e1c2bc8389041238da087c0b9224a000c01884fb1e7a05b485840b98006001c02b803109f63cf4279910d007a42c426580a521160a5c13580cf05ae4022052c09d11620302003c003006213ec79e84f3221a001c45d91e708bd001e0039125000600c427d8f3d09e6443401e90b1099603bc0608f79013a0292003c003006213ec79e84f3221a00f485884cb08be23cc47d920f117a03bc0608f79000e027484582d31b6641d2052c2db2115000e89180a5223a1aac85887b10006015c01884cb024e3cf4087912504aa41d436e80b9211605b616d9008821f448c01880a5216244743d884cb0e461b5c0874127a246447426581270d5642c43d884cb04aa41d436e80b9211609ac14a82d9019d049e891911d2162449436b87230f62043e34089bd132a1e1a052c00300d309bc02b4003a0be42c4001911d00d2448c88a87b30d6e00c426580a520ea1b7404c80f7224a3de416d908b01731ca4a378910814b417c858800300d2448c88a805701720b54159825f01ee029406740b980ae42c488e91150f661adc01884cb224a3e5c30986d7138211d423d91e71242443412f95fd0e0e43bc01f91fb10ce3e92051c0fd1e79000e89190b100d244543d9803120be1adc26580a320ea026489280f71ef20b6c84587290e9e26f44e0920723ce34fc00195fc81331adc7cb89bd1382483c8f38db3000257f2034d12320be01a479e803b21621adc01884cb2bfa23cc47e9207138a46cc04c40a384c6015a04cc0ef1f32148a034d1232162417c35b80570062132c7208e45008a13d4886804300d244743d895fd10da23bc47988f911fa11d490788d5138a265c34095730ea61d3c89287070c6e1ca43928727211656f416d89ff140e3de44ae898b1b52577c83a810f024601bc0b5809680d3417c021912321621adc7208e450df2098c83a95fd10da23bc47988fd0bba483c90389c51f32449404c908b1a7e01a413b8007014643ba04cc53500f6390472282db1ef2018c1578069046e1b8c2448961131e0d4c16c910680af015c77490b1034200c427d809880af3ba485880991dd242c402b81a0814b0b8c7bc4057a246015c77490b10062132c27a910d0d6a029488e87b11a360aac4e740a5a162448c05c91250f921b9c05240cfa162376c20c8be2814b13d427c8e431c8e03cc80d8f790a4a167c8dc40a38e521ad447988fb11fa483c90384ff138a08dc69f84410ea20d3c1a680a3014a18dc427860e817313d488686b509963e644de89c1241e25542b889cf20ea095c88e40579dd242c401880570132417c26584fb0a024454886847d10d9015e77490b100ae026607c8f3c80af00c426590b12246417c35b8ee9006a57f447e89c51f32449402b950520be3ba401a95fd11e6483c170907504f2017c1cb823717c60b8c1f84057819a00c6093803100ae02e404c80cf04ce417a067ce471c86026415480b9008a033c10f911d015a029c0d69593211605b488a82470f8a530433d85c70c9a4d748dc4247a22a3de489287a90a261cac69c825b20e9087e3ea86bf10c505b604c82a90172011406780a71ef202b4ac9908b0cba390c72387db02da087ca608577223a552c9f1910d0592010c83a86dd0642475a04cc0b901320ab4137911d04aa41d436590b1008a19747218e472b06033c84580a710c63de43d08da9120e266412380f72229) (ReplayFast.packedGroup 6 0x1e4c3f343c5879a0f145f183f3164e4cec5c343f3878a2f8c1de8b270bce39d4324947717be200c4d48165129a30341c0880d07e62ffc1ea87390b824dea378c8f717491b8e2a28c568da30b2c17187e68d570f346034681901a3032329c3cd170e0edc6064649981e178e319889f1211178604780588b8f0f5c1be83f28b77091413e45ad8afe18dc4af413b8c8e04ea0b7c559010a25cc4b2924f02de295a100cf33040243522b6d2ab27c1139642786808983378c4b844078bba101a25cc5eb11ca482a196ce971d190c7677d8e8d09ba3c22100c4dd218106de7c78ed12099064e1e281931a5606dc4a741cf810a454a0dbc1b7039d07be2f580850a9a4bca0dbc1ef0c8206dc0c9865d028e005c58c919103f606a42f785f5040216b481941ef87a2064c0f7953303f60f340db865d07462e1a0f7c3cd070206dc0c9865d074607bc18e8b870c82064c0fd834d201a3ac41968085209a203464d431d8c822f3c65681fb069a50920f7c65d036e0e8c1e681930bea46445c341db9b225424217811d0ca6482a0dbc1931a560f140db83cd164d06de4a781db03de06dc1de831d05e20f342f1431d810a17ac1c086aa83b707bc0c99193077a0f441e681db079a064c8c98b7c83df06dc0c991910b8606a40fd81ee861f03bc07e8f8283b7076c1ff8be683b74a8c65441b789ca06dc1de83cd0b8e31fa0e1cd270c9106de0c9919328fe076c25c83e707a206dc31e8657142e070c04286d083870bf40c9925d0b8617042dd947f038615b44fd86570bc209041c683731ca60c3c18e94350e261c64ab084c10d4d1b465d58cab07fe31520edc2fd0972064ca3f81c30ada27ec8c986cf0da202140ed86e3177e0ffc67746cf8d9e3d12368cc5507b22eaa367d13901fa42f22f0cf051d1a03f476744e583f613940c983cd0bc23ac2329d2b102e5144e0b28512881b11742a086530bda052406c93af1e3a4d9c41d840c8d57156443086cf0e0a35c44a341db990631d40ed8ba48327064c32744f9a682474c35544e58c8207ec971834c83270f1427c8193040a0f3436880af09ca30320c9c1930da20f345c381cf0dcb0ffc59346e3879a073c3598b26832722041de8cff16f24a8c0c98bce8db30a2472a419383f619041e28193069a4e9427c434d83520d3401194088da306a40fd8641078a064c32b83d11116285c9d28d01069b06a4a04834d0026008403582108d6717b41c08a2b0b22281c2db8a5c8d57151c47f46818346362233fcb19002e2d5a327c3c5129d11fe23f8c828c93352c60e4193878a064c4a7462d8ab21c1404288ab24d1184e41892e68c1f203465c41938972216c1f481931115178e2788b848bc3021452945c797064a8c6044573a4c63122294c3cd181d148e5e380171981144e1f2937a89f30f4444544f182923652204c7c117d5076e1de857f101a18dc48489ff192638bc25981a30292076c0689341268a31aa203c6350811064e1e68193080d135604285411d55064e0c981cf879a30320c9c4d509e2064c27881a909aa4e941de84b9079a13e40e78b2707022ffc2c88a2b0b6e281c0078e1f14a513e62b689ed0a06117c2ec83d509f20e041f989451d6e28ac5ff44f98a062d94515880d140a25ccae292631661073e320814113f2073a278c4d5079a02bc272c065170d1356337918703f60f3426a44d781ee03f474044d5964e2e1c1de92a289730f34057448981f63c3a23fd1e117490cae5e08b10832717dc0c9832b2799117e32081fb159a170c33944418c8207ec99986728827104c298441998a2153462e44138a5e16fc30a8672880f221c5f143f1818646ac0de94f8878314f42a88c64853b0a743bf43538c9a06ac315434f96720dfc60b4335869e0cd41a943898c96547a1c1c1a907cd0d3e1a78f1086a73dac07890a8869f3cb407b8f38869b0074a30433581fa03bc7ba43298c9624b2190c64d055f0abc0e642df818a3b0c9ee42af83aa06a410542ab8baa57b2152c0851d49028e0518fe0853f11d42bd406d80da27f2142c87b04cf185c9c842658c324fc2128c55918f9091e0c681810bad087e32d93fc84234cdc8dd4209a66e07d20d0c1c52bce001a051c0a31eb505b63ff8312819f03ac0679222824f283c501410f8bc218d40428408819f01cc07540c183d2082a05cd2071cfd028e0798ea480d3092c19a405f88ea15d201bc18b202900c623a8454800f07140da862a80071c8c10840018002001c03482671dd200c401b8f3d019e00c42658001000601a41338ee904d2447416480c120e900de1338ee909961404134910d223a094413284130d5e00dc4e7907521de254427f895b00be1b743c24069a0be001c00180010062132c0518ee90172422c0348f3d0076015c45d91e722d61ac413a911c80d30b2483a905f059e3de413a911d0dba01a460891d6821b015ca5e82228147000c00080a3222a03d47fd40a3a0be001c01884cb09e613ec8868f3d0d7a02e48458057297a5602003c0010006448c00380a3223903061e0910c81470b2483a86dd0586422c39490f51ff5001e0008003000e028c83a40b980020b0c00140a3a24609a482f82c321160b3c7bc89ad11e657fc8ed400780060b240004003800200c426591250006001c1338ee90146447405c907501823cf41e0910d019f13cc6f840c18dae))) (q (ReplayFast.packedGroup 6 0xdbc4448d2314ba283a0cdc36f033506763f19258833708a468b92d32b490666202819918960664626819f0332066c32e819d123e081c1e380cd039a04745cb8c210292103492c8c3511ba157c38785032bbe30fa0cec19f0332081c32e92e3123d066e1cb819f0332066c53b8b2f12b604d40ce419b833e066432e819b123d0676ab4815b0c05066e0cc841b16610666202819b19fe06640cd8397033e0db4103865d078e138c0ce8523179e005c0e58c8c833b17b41bf8831019a524c0e6819d023a48644a98bc689c7081c32e92e3179e0e2e00b8cc88333066c1e3819f040e190473e839707162bfc5808b7512b617dc0cc8ec30c050e2e0cd83c7033e081c3208e7d072e0db41c58bc7148e292458b895b0bee106c7358bb31ab201ec5de8637175237842d7811d11690e2e0cf865d002e066c664819b08362de20cdc19f0aaa0e2c3008543072e0db410383c71956331c67d8bcd0e96066c08e93c5039a23a405d89f912da138c6774601833e15541c58641040e38142a18cc719b62f34272c63909c9150e2aa837f033e0e2c32e8543023a52fc0a08cb9002e2efa1c5c3c7040e03340e6811d25c60e2c0cdc14d179a32ac9e2819b24b10e2e1e38207019a073408e837f0bda20c49719493033a0e5c1b68601071652c2300cbc90c5a2eaa2aac19f0c0219742aa867e8a870f1c103864103a206ac1cb85428aab04d40cf83c70c0255bc2aa87508c6f0e5c1e382070c8239f41b68e051bda069431b8ec30d22085410c8df48c6f0e5c4ad836d040e0f1c3a881ab1ce1180e3a88391235518060cf83c7040e03340e692e3072e0db420d811d16962ddc5b98705106205045b28637101a28ba20dc0cd1df90f8e090811f11350f763018efe865b2ca440293ec860b5274180c32d01e603e478a419f880a067c67b870907c6067e202819f188a0c040cf83dc8603067c3848b6c833f067c5cb819f060217941e380111512106a180c7091661067e0cf86470b16180418283012a362ea42f884330a1654645d94305829a0dfc41883c7072e00448068889060a105c1ea876d0f6e286c3f989f71252047401988a723020d640e886ad033a2f5c3f846018e122c640cf8647078e0e5c00881411d1608a44b3454384521e22180c5e50c01067e1808cf7033e10161e3839708090f761cb8b3d0e4a23ac528419f86020e5c1ee8c43186e2e4400b8c27019a213c11483c30e86067c32943dd91fe0c041cb854307ba284c9e2454386fe20c40a683970a864a4c6f2811d00f629d247fc3010e122dac5958b13169e2d7c31b80cd101a213c9e288e91d6e27cc1e14301872e0c041e3840585ee466a180c3010e120f8e67f890717990c0618081f9078e0e5c1f183971112363a180c7090afa29ec2028011172e0e5c1808601a8ee26844b9924f11fd101653d87090afa0f1c1cb8601080a22241828417151331341ea93b928ed18061cb841b07aa1c9447589a12bc6198c8bf860125ae2ef253dc70916621c242be8b790c66198c4ce8c9314f5106e1cb841a94f74f1458c4a758a32351a180cbbd22fe0c0439648ff914e4d943f947098406256c77e8399019a23fc3238d8d0e1123fe17b813504060f1c1cb88ff14ea107a186c3c7026e0c34066956e94eb08a446785192015297e3d790aa833302240cc4a5d8fba1f1c5f54a51978a4f146224a138e4a23aa507c3df1b3d0cf61a1811506791cb641889a1288e1cb24ffc0bb1aed27f64fe85d308de271a4fed19f0a66189c104441b8836105a4e7d4430c25270e85083a721012706318862f197126f6a22817a93632ddc663946d189516763b980cd263e524c8c7859d2599263e21d8bae92d7068c1ee8b2119dd258619c82ba92b70f1c06381332add180e09b94710c0525565e180171979254e3168ba892a305040e646038c0646aa472c55111c9253e84890e28cff19fc5bb4945a17a3bd407c8f44927713cc6854939a35e2f0a496c9b1163124869938a12923f2e5c00b8c2c9227179c0a492e929ed24262f38149127653da483cb770802312a47fc13b1b4923de397879e91df56fc6918e01231123962ad8bae91bf20c45e848cf827635b2232c0e708c922fe0238342917710e44078736916f43e409d87730ebe22dc15d82b704660a2435389f1140111962378464917345443c648b7827634ba45ac8030ef522c689c83a1212d22ae4418d66913f1e8c863489984361a4410a86a310520cf243dc229068121e630c925490c71a941b78fd8907704749bc480590061f8e08e83428e5b26844b9837f114e1be4396434fabea0d3a3e7c04b22d91f362ee8b408f8b04eca2547898276389a19bd027066d1e1609d8b2c8c13064c304477f832643aa309c37f0c250d4e2c483528ef704ec74c47798276343a3b3c13b248d1d4e09d8f908ea3064c8ee434182760d021a1c13b06850cf609d833c867704ec19d474f8a023752352c6a51bed0e4609d83908e5b04eca134729827638c2392c13b1009146609d85188e1b344c528470982764fca1a4c13b06911c1e265900e8d5704ec49c4653827636fa29cc6310a71193e0c992c28c9315644b5452981d206949f343d18ee60f0a09dc3d102750f3624389a0827704ec29443c5a2e2331209dc1930d56193c32983c502b20f340fb813a879b0ef41e68c0d17fe1794406864887e7) (q (ReplayFast.packedGroup 6 0x1c3c4b68a71165210c42668c0e80c301840408be305fe303c1f08b870152041c99742ff80c20f845c380a906fe26746499363020f0f54606801105fd02060838321181e02045c381491d2a324c4ce837e81030c84607806107260bc4040439386fe26a44a683f7070230321bfc0a922fe57445ff935b17d10c8603080a90c660efc9978a7d170e020660583e5010108b64d29476820f0f645c383d507d202a432e806102ca37740688df917ee15141e58c0d07020204605889105e2218408383a105820e34843408180c2303405485e71bf22fdc2a28667134225cc5318a6705fa06a40b08513071a1bd4415822d027a02041a141078152179c33389a9119a0fa4030816b0cba0fe40828107077e02ec03d8c0f144e0c820fcc0f301fe347a030c1f917be01846064207940656441a1406197c60dec0a68a6514c202a42f3816b0cba1944418820717fe15fc317917f180a4bac4ce899f134226a4607807b124610744b68973249e25340309181114e39246f388030b1e201c40786f90db604745f4832101760dfc652839316ce21dc44883d70b8e1e841ac89912a2e12ec696439389f615ac9ac437f884e45da103c6470152546c5f485f10866142ca8c814683f302a40fc8c0d17be0e4c5ff8207181e10045b88b86840f0e4c5ff864706fe02a45b88b87186248f4401811d040e04621c9c0a922fe30144ce89a1181e324c92793c502ee48b45c341f987d205ac0fc878307260f445ed80a90eae02a4a368bee87a307e40b583e90f062e141c9c647015200445bd951b16fa17c4219850b2a322dfa103c9e727c90786323813b1c15046609d8950815f04ec6d540a9980e30341e880af01520474aef898923820f7c20f8be3040e294c320811918162b6c60f8e13164e2fc40f08bf68233301c60683d1015e02a408e95df0e1e27bc4c491c1101a0f7c20f8be3040e294c2ac88df14ae2f445ef8b270b6617dc08c83928153301c606841f17c6081c5298641032607440e681ab0352299c5318b87002e2fc4064848b01522c9c20691bd17ed02a620f8be3180e081c0c9864103a2298c53381cd01520e760d5839c87bf301c20f8be3040e294c2ee85e90bd62ffc1ef8b248a47057c2948b0a883f30342918381180e0f4432080af03264c545158b87083e281c0d4898b2bc20742291cc07015e0f4440683e910b6148c29c8a53164e17dc99c89ed16062a8c96f8a088a7307ec5874523980e02bc0328205164d143eaef8987140a28aa278c13b0399138e04482de889b0efc27844178c660efc3c743cd810a57442ab83cc87a30f445ff43df8326081409b8a53039a105c23a89f887a30f7c52983d1083d0f7e23a83d107be107e0fd8b8687a30f445f1820714a611d41ef44178a06064c6d38d3287bf140c0c981411b6e073427a89f887a302bc03282050dc90f2e4a1894b12f64874ac3438b85de0e2c1cb43bb819a0eea1e4c64528190f1e62390d722c61ed48ad43c38786430c86687a5219d0f0e1e187af0f52434a1e1c89f21890e5e6be87ad0f66457a1c5c7ab0f6a455a1b7cb990022317217bc5e72a150a3630a8c38845f08bc1a1426592625562117c877055a08ba127c87710f20aa46d541998c42186ca5292ce810706641e4839704ca221404141dd8ab2432a041c1dd03f2020a0cdd2cf2a0d020e0cd8cf703362f341cb819907920bdc1328d75080a43e40b083df03ba080c32683e9125a020c53689c10452258c03d8909023a56fc1a488cf10d2208c1e1828b051206d4146824e83370664132839705ee0f7c0cd8aef07a2478a0cdc39704ca0f7c0ee819905ee0f2c1f480110bca0f1c48c899f0e1e0e2c536822921f20dbc5278bb5177e0cb45d5819b0eba1ca21e3c36f131e290c1e34405818e472c1188d6e87a30dbc1e3c0cd116d0c36a87933d057509960ee81f904ca0c345cb426583ba081c0ee830d04ca07e45e6426583ba07e4132830d033219341bf82f70792216c1cb8bc51496293ca8d8bab078e2f244418769280a21dc87f90a70c4a215c42a88031ffa38cc38b8de5176a2edc87e80f3133614e21e3c5ed0e5a45ca132c1dd04ca0c340fc8b18861b0c340ee83c7040e33da1e3c1dd040e066400b8cbf071703341e8430d83ba099400883e9010626c2132c20303bb06641cb826503ba0c342028bc4861b07741cb819911560f2432682f72b62101420f838b11ca0e5c5cb8bb5179a18c42f28661061a1cb458c430d872e256c114813512cd07761cb8199079256c40cc839704ca0c340ee8cf6861b077462581dd03320f244b593c50b3a324c4228cc683bb06641cb81dd04cb0bdc80141dd83320f2422685e5072e066445582651892156c33389a112ca267464983c903460bdc20b841f07160f5461692d703ba2cc40a285b525920c346108c3f0e0a1f32132c19907920e5c45583e9078e10ec679864d198603343b9859d1266524c728918f10fa0994675811d0a1d0f1e0cc83c9078e113632691cf019a1dcc2ce8933292639448c7887d04ca4c7c6728d57023a200c29a842f10ce177c2cb855d1306113466943c78bca246a1c5c64d019a1dcc728918f12c221f2128c67b04a1067e1c58cfe83330e5c0cf8199078e081cad8425184a232742a68cba8837191c06381bd28e90db606394c28397030c36c419f83320f1c1cb83df1aea) (ReplayFast.packedGroup 6 0x20e0158b01005210a46de91a70bb22b9c3198e0710060f844bc8a94805700a421488251c0d00a60d2802b005234ac00d80230c82275404b868f0d2e02a438f83d301060fec06681bb010a02947838543160106ee01481a5005619044ea83d307522aaa052c083019a02a41fd8559010a0292066c029005634ac1e984631441029604181a5005600a4695801b004619044ea80970152064c1e9869d0d1e3c14774855f10ba1dd47844083834a00ac0148d2b0036008c32089d5012e1a3c34b80a90e3e020c35083d3105210a48b28f0b229e120455382f100c20bd486c40298056069401480a50ace1022052c0290d1e0f4c34e80a50ee900a60158595015203340148b60819b020c1e980a9005616540c986a10d1e20a40d28959019a06ec5538aab155e1d2c1d483bf224106ee015859501520f4c066842903762c0456c8af70e0a10c42a58513228506ee041802b032610a41df81bb0e9649b4884843115ad06ee01581930d421a3c1e9882908522b541fd910a819b1a3c01581a512b2020c0c986a107a620a45618421157e2aec54f8705077e446a041c3d301060f8454c408387c2020c9808a94815310ac0154083805606940548083014a0f8454340a580560f4c34e868f0b2a0cfc1c940838996020c01483e1014900a634783d30d3a1dd40158193034a10a400d842d005250fc2b1919512b22fac16782db056e09bc5c540a5952a2a2c54188d11521020e0158083110e2a72041c0a5034a00ac2b384cb0d421a3c1e9882908521a748a7915d09a645a43be80831a790296112802b87a6069421683e1037602940158a99152a2a2c543880d14d62a0c71983d307c200ac54c8a95151620340528a870d421a3c414869d0eea224c9258a90805702940dd81a50056122c352879917d614d40fe899d060612ec1db80cc8977324c0d287991a26034435281df14890c0e0dd80a50056122c35284bb034a1e642168e33060512ee55f83b714790c0e1818ad714d62aaa245cafd07c20f4c449868f0d4220a4219848b05e24362245c43307c20f4c449868f014a1a743ba802b08421d2c17890d48843183c55f402b814a0f4c1f086a10d1e20a4214869d15b22b0c015877511262bdc178842108670bd40304421902208040de8ff080570f4c0528ac3141a2b6458081bb034a10a4210801b085a00ac01480230d4a38cc3cc8e21155e2fac97b8a6b0862201c81990310fae1f748179209205910960fb83de860706ec24585e517d614d4330899f1d6e2822153c3031b9903364068a3e814b4e6c34e868f07a60a9c3bb87430996006c216864b019a12ec5348535014a10942198af2884b1a8434783d310521a5c38f83e1112645947a881bb09161794330899f1d6e10945488af714562b52212c429229e1abc3828a83060e21b4178809d20da4364147909c814b14d434786970e3e0f841e988930376122c21483fb027610cc2f28543075244748a58f4b007a198432f89a313ae10943c080a51a26426416b913b07da4c0454c448b87a618bc3198ad8886706ec1e983e10d421a3c4148ad7152a2aac2458a21026a1dea0ddc55503760a9e219806083770f4c1f08a8d0aba2b8c1788ae703761a843478829112643642aa869d0d2e1ddc1548293054e12ec8e68aa522c915769cd85558a7e1a9455c8ae707a606ec57583e10d421a3c414869d15c61dd4449924a8a870f4c38283a887f70f4c1fd8af28a2740b4337914a885702a40d243d3834a0f4c21580a98ace02a2215c55507a619741f081a516122a7457e801705e22b2c0bc855f230e28b21e9c3d3149e10ac1f0801b005600a434b802316122bbc54e8add1f9202845408a2d00c21da409a838f11dd10ae1e981a50a2614fc215855b0a6a2fac3cc8afc885704ec28983d30a7e0f840d2801b085a00ac21580290d2e008c2a1855516122a7456e81fd1f9202844ce8a81145a324c0ef806101a204d493c838f117223ba2aac3d3149d150e1e98a4f00222c22289c51300c10f4e2a181fb07a60694216842b01d21c0a1e9c54300c206940fd81a90c9a0f4c5a8842d085603a429981f123760b642e1926b10d620e22a1c06107a6020c0d2842d08561a940748df9112214cc54e8afd05e20bd4350802b062642c485089c3073e0b6485e43d1835207ec1e8453f8a7e2b9a29cc1a5085a10ac8a880d10cba006c01180970852082c51d80850aae4e6c93381011d5228f43eb84dd1d59144e3b9843289c711ec77744cd9cea3122219c0cd086512ee0d28429085a192c066949a8917156404282f1034a10b4215917f13c6268c06889d7276a14ca230c86b000d10ce32588da883f37e410543f982760ada1f0c08300c10f7e09d8d8087a3064c9d443cb87a6018215bc2b700c10e4e0d28429085a4eea1bfc3e7111e070c81442b9819a01820fec9c10cc9041e5758551158502a63cc8bea81030ae4030c13b00c202a404081a903fa2f8c1bf8c0f0c662c9c0fb81071dfe267c5ff8eb70d0248121bfc64d010201845338a63164e1aa49a38dc283fb020403081fd164d0c861eb8460810301845938081020d0bfe66e81cc820f02a48bf89df2ba22ffc5f895dd17d102066068061164e2e1c4ce8c93278a2f7c1c7899f026a298c53380a900224b640e6925f03222ffc2fc804517d2155c04084e317e10206054862f0022)))) (q (q (ReplayFast.packedGroup 6 0x37bc870827b0dee1854313829b0b8219cc1bb848a80070f840748597038608a416082d305ae039c3cc85670a22064c3d086410b56000c3ae80c70c4e0aec29585bf0ce21f4413e804b00ce026479f80fd2251026604c9019226e41846eb812511e5026604c80fd1e49026607e8f431e2e3d0436b847b13d5019e79790b7216a41448598d212175000e073879905ae0b4c07482c10452165c10c85610b5619042b383e1038614440c987a100520fcc188829b0efa0cec3f3837119ba09dc00190b91d9642d482880672165000e4498099000a44dc83c80032269026607f8ef11de63ad426980991d79224e83b912f225a000c77545ab825e04f4014448b84fa16ac245875d12b2025a2cbc21905ae165a444c46d1109221e29f83990e321f9a442c713271d220e298852f0b7e250243ec0a700ea00b226bca4109ad0f7637383dc90f70c243be45378a6e451a264c51f099121e643c87ad0f66459a43cd1590f4e456a431c0f701e23a123f8c0f50fe1122645080ff0911218632c922a908b088c05c88f289ef13dc505483f86c20d7c17348398dce1bb417348119fce3c7c0778f5e901f15442a98cf2867f0cfc65c47558bce1d52404c11b0059201601a88a88fe3290445080ed1e610f0e09d81d2872f144c0f6438b87860e2c3d883968fc70b6410447db865e0c5c0d747379a2a1cda3e6c13b03a91ede09d8e34818b06a406291ac8ecf0504412872525aa1d9a3c7c13b20291d6609d901a8ccf04bc294443b83520fa609d875884cb22449394023804631fc21d820504ca0fa40ec928918920f9cacb8cfa88772244132cd2b04ca000609d8000877b04ecaf4426599e6099421d8cfb0bfa2f248a683bd002240a41f391c324f20e3c3c6900d055257a221dcc5b087631ea132c3bd026a0992030c66700c118de31b80608397072c030426584ca0182127c24f00c11016202806087930f24030436d86da0182186c30d00c108be11780608837106c0304783927601823bec87b00c11dee431806087e30fc403045e98bd201821e7c3cf00c11de66a880608eef353403047738ef201822cec59d00c11dc666f80608ed735a403045978b2e01823b4cdbb00c11d96a6d80608ebf1d7c030475d9b6a01823acd49300c11d5e49980608ea356fc03045198a32018229fc53f00c11cb64e980608e534cb403045618ac20182392c80900c11c7ea28806086e30dc4030471792c60182386cd2300c11c263868060885b10b403047039cf6018237ace8b00c110a621480608dcb556403046dba97201821cec39d00c11b663ae8060855b0ab403042a385460182118c23100c10a5614a806085430a8403042a985520182065c0cb00c1031e0638060852f0a5c030428f851e0182149c29300c10a46148806085170a2c030428985120182061c0c300c108a611480608d731d6403042f985f20182353c76b00c10aee15d80608d4b1dc403046a18eca0182119c23300c10ac6158806084071dcc030419b833601820ffc1ff00c1008e10180228d3b04bc34bc52904211a3e36e8ac687770eec03042df82760742064c0c905bd1a063bd806087d30fa45e48afb0d5217f4447802b0cf704cc09685288ccf19349424665826a00aa330c63f10f9197e01581c28c87193443e40b9a41e02e231bc229071a0cea316c58f2241186e0e48bf8810f05c4469808687bb1cec1cc401b80360f721b6c01b06d9066600d81988337006c0cd460f80364c62301c01b13f9180600d952087e3006c1f845e980363f6216fc01b05bd0ca600d832880d3006c034421f8036087a108c01b0421082600d8208879f006c1e745cf80363f4a2cec01b1bbd06c600d81b08b2f006c6cf459580361ae22aec01b0de9155600d93e88a87006c4f2453f8036494229cc01b1cd5084e00d82128a27006c99b44e780363fca25dc01b0b9d122e00d8bdc88c7006c273442d80364a32215c01b1849071e00d81c68853006c98d4421803627c20ebc01b03ad102600d92ce87f7006c76141438036050a1f9c01b23e90f4e00d91aa8753006c4e3439d803646121ccc01b0d4d00b600d802c87271b4c1f9433f9772005c670430384720dca062c0c501920bd600d933722f90ace4658102854f36bc6d8862a844b0a9c112853d0a8a32ea153c5470aa6156c6574225999e154465841fd835e14a20dfc76900c106eea5a8060834b24c403041078fb60202066c1bf037a02a641f8060814b0acc03040839cfa0182015c641032607eca6e402980360864a2f4023803649e409a8399035a0e7200dc02b010600a421483e1014a006c5618a991ac636f432391a7144a17c45758107070245c455782fb134216dc4b98965249e37045a2401b81521a9401484291ac6006c0118dbd0be2025c8d383e1041603345418a15010a223475840cd87c200a42148d63234e020c052853f2bc626a4466820b0036008c6de85f1012e02a40328a11147614e4a1240a9805210a46b18029234e1a3c05283e1010600a434b8893015236f42f880cd04a21c7c2bd8aaf168e2bda066c0290852006c34b868f004617642f8809704a21c7c2bd9155228e3c145f58aa509021e0454f8aa705e20a9a054c3e111261a3c052869d0eea00a454c8a8d150e2a4497893430af502960148643034a0f849ba91a7014a082c0d48659142d029601482b90231) (q (ReplayFast.packedGroup 6 0x42ba46fc6910d3e1dd447f44e3a0de41c43378fc28907020c0a188de88fb11f47769129090244ca23ec47d1dd6120c895447d88fa138a40dc81b10420e6248fc91f0f66297a48fd10f0f6242a2140c2431aaa0a0248cc7af0f6a42b2484d491101a52ea1e0c3c118b11f8e16d87e2920f1804108488982b2570243cc35f07cd1466114851905051e9628985548ecb15dc3b2476790f2435486b87a521951d96112903c84cf1d9410182668bef1cc442c4205871a0c4a0e8c6bb0d7a45220c8c39b0322064e09a8390832304d410285f70c82064c32b81cd03a2397c72d81910ece222247fc21504320292477c3410ea60c4a09fc647002604fc46f42ff8c964a520e9c60f277a00b200dce15026e358c00d82fe819303240e981330399239687c839c91bf07340e8933d07a5234e0b088d291b7183c6e248d383521572277c1c5240213bc0d048cf9ece03c4791436f86de316245cc313068122de01a8d3a916b33fc0088bce8b2f086c2cb48af8aa2042446489a313bd1bc63788c7891570b0c040473b8e761cbc05248a1874e427a44fc2bf05361f9244dc77707a1226615c83d0912701ac016488980da0f4a443c589000d0cb6114832c90fb030c016434782760d1a431c64d1af120461b5883684a314d4112905504a11fe623780e70a591fc609a86528ac317242e285890ac11f7e2df85c300f11e560e691ad008e0f4a0e9c64b0192074a3bbc42b0055074e1e981d2820f041c1584767808a01340c8473f8fbe1f4c15d470787d642d236bc5e725b610d234ac0b729fa029204cc06b013119961bd927c8cc34f2c1fb45dd87b2374a132d37104c9106e09d876687970ae420d424f8796093a17ec69905f90eee1e583ba8b831f0c68345a787c2344229bc21710f90f7610c83dc8a1f064c33041cb81c2072a26ac21b0ff20e62260c3d30c55076e2f581da87e3031c1f8443787c21dda034c21700d1054e29e843102a603e407984c12341106621885dd154626242d3898912ee260c4bd84310c6a212c0768e3e86e310c429b434d9f1210da152c7951111054e0a980ef080d06c617c824105fa2fec29f82330149043e2e082b081cb0f4401581b103f62b7c0728aa9009a04bc20c869681cb0d340d8860b021e0f84072802b07a2013456f81fb0c820dc455082a486e300ac08e850e869b06c4087888100560f44026864103f62b7c55682a5825e04d41a6852909a906c60158135054a182c087888107c2039432081fb15be135c0c9834d06e22dd466281b119d90dc6015812f11020f4426b837109ab00ac1e8804d03f611043ee87e101861a521b8c0bb023a03441b88ac11446153436b437181a2013405d811d0c020dc42a686d716f10dc65aa8cb50a821b5a152c60b021e22041f080e500560f44026811d03f6135c1528371101a577c4c6870f115e27bc3328419025e1c1c26a82108e0f22641bc92491c3e28a226ac0d1009a02ec08e8601160615347fa86d716b90dc6152810f15be00ac0fd8641026a0d341b8802b025e0f4402680bb03f6135c2b384410c021c1c55e4371883200ac09a812f07a2013408e81fb09ae064c39f844101a20dc465984d516a51cfe3ee87e10d2a03441b88abd0a511a56a8882108833030c1e8435789ce0842152c3e101ca19040fd8adf032619941a68357077e0a921abc1fb035207845b2410f87c2039401583d1017604740fd86412a6619d433b83570b8614d48dd80d1021e106434a8b650daf02141c08d8a8d2b07eca99841909ae00ac1e8804d15be114c81982292b6a3f0220cc10f07c2039420c802b023a135c28781470c8207ec1ab8adf16962b7c32081fb290e325431a86750b8646ec06885d9005604740c98381195a06fc43b8803294e2f844c185b51bfd10660fd864109ae00ac1e8804d15be0d5c1a6953308a653140fd86410cea170c8dd835700560f4402684d7284a2864333410f89ae00ac1e881fb0c8219d42e191bb01a22b7c1ab834d290e54cc05d811d0326043c20c8adf195510661b8942516a50dc6302898312f638fc5ac81b1810a3742087cb63193232e47b08cca81cb0f4405d81fb15be06c4628810f01ca3202087c4d718ba220495e89692a662cec633810f18e103960fd81b1035203940f08c7081cb19040fd84d70362317431c8adf18a22a4c20c802b07a2013405d811d0352162c302843108a626244bb91a10186319c108856701ca461c59d9409010a3bda0d8c4d718c200ac1e8804d06e207ec34a80c3153631ac2898211025e06c234ac69507a202ec56f8ff518a91a560fd81a903c231d2305c1a903f607821b8c37103f63214440953318e90dc656f8c55190a0f4405d81fb09ae220495e8969167e31ac0878c608197032c1b842fd8d2a1a2417e903e8b831f6404044d7832608a426b45978d4620a41a0456180f200b226bc2b90d4e0be415d402980d600a2269c81109a63c3407e8f5489a703dc7d4448b8c163f9c7af80f31d551226063837184620aea0eac125000a218c26b8e908007064c00185670f3214c4237852f0c2a189c20982fd098e1cfc23685d30432019c1b881d486ef507c52c4371910e1d74016831107e10d7674980f71d8d04963f8848881334dac1ae809680cf04f4097802c80070a2c11482c105a6039c05887990ace064c10c8003110e1a2423687132aca) (ReplayFast.packedGroup 6 0x4ec00d479582761e5239fc13b0e7d122609d8488819704ec0654189827606224bbc13b1e011a5609d8694836304ec0d8410f8276043a0d2c13b03491b9609d86e48db704ec36d40c582760312041c13b010508be09d822e8e5304ec39441bb827606ea4b5c13b1f990abe09d82ae815304ec0544405827610121e4c13b07910a3609d828c861b04ec186419b8276066a3c1c13b0f050cd609d8334814704ec051432982760ca24b4c13b259910de09d84368ebf04ec3af496782762c6a0ffc13b03fd0ec609d83b0804f04ec013478d82761e3223cc13b08f1258e09d91ac8e5b04ec396496182764c7a4a9c13b160d0aee09d82ba92a304ec71c42498276092238fc13b0e3d24ae09d9000923304ec96a490d8276370a158c13b0561241609d91d487e704ec1f949038276443243bc13b10ed230e09d9112915704ec88c48a382764492445c13b202d21a609d905e810304ec040483d82763eda052c13b0149205609d8fa48f9f04ec88747cb827642a23c7c13b1e711c2e09d8e888dfb04ec772468582763f12341c13b1e5919f609d8ec88c5b04ec7e8460982763b522cfc13b222915ee09d90ee870f04ec86f436f827642c218bc13b2162402479e42e189864fea15bc13b2021075e09d82b109f60292064c13b0191057e0af82170a6e075a13fc21b0681073609d81cd0b3e1b92107c13b1bb1026e07286fc8133336406c8bca80730f844454037827600e4856820f1eee03bc79d82b90276083c7bb8039215a03bc79d827f052a422404f809901e63b9c01b911f04de445c80a809b22461f2c1f085770af655d4288847522121abc12a907300c636a448288c301b6076436e89ad23e226cc178870b25ee0dba13fc13b006e447c01c90ad041e3ddc0778f3b0132029405584eb20ba40540798ee70136448c3e583e11c7638f413f857b08ea12640de800722123e8c44795b510d218b213fc13b007242b41078f7701de0ae479d420f827600dc88f82db027600dc88f809b0132448c3e594d300720ae415b409b8c12026609d83e1007242b401b911f222203f407b80ff1e763ddc7739015014e0b8c882809903f6562c16d8799014a09bc88b89192299026609d8039215a444407e8f3b07c20264178855b0aa60ae462c4099827600dc88f8039215a444407b8f7701fe3b9c171809904d60b6c0524099827643b401c90ad2222448c07b8f7707c200dc88f910507de22443e3911705c241cc1a5897e807304ec01b911f0f1e04ec13f8f3b013241cc01b911f01da3b9c3e7828f059a04ec882826f222e1b74844809b00c6083c4d690f5047624ac4f0867d0d0a1a0c4828e7706460c947d191210072228c18b834b107a205408f83868f9f04ec01b88ab223d1e3e1678f768e43240447a880484ff04ec01b911f0586422404c907305424174167890b1eed096e0c88b72813304ec01b82c9223d00de114813b04b600dc13f80a505761e3c3908ee700d60b5c882890320e61b84856905d036a071415c87cf22121af411188f311fa483c4cb835121da062c04c8475094a356c88b47218276240c3909072920704ec12d827f05a60292390c13b04fe0aec01b872120b9182629a860884ff04ec82e827f1dce00dc12d82c7058241cc04087218ae21c84480427f827609fc13a911684ff04ec82e86b104b60884479813b058e0b0483980b9211100de09d89031dce09fc138813b12063b9c13f89530276096c88889031dce09fc85682bb0f5a09dc82e9117008a00dc9c3847508ed00de09d803684ff04ec876905d12a23e8c01f8961121a04ec12d82d320e64174479920f04fd258609d905d12a23e8c01f896111e6243213fc27f1bf5258609d9207241e096c84480a5058e39fc83949518276096c4818ee7027601ac2d584330149243609d88a920b9240e09d8903215a096c82e82c720e60964160908884b300d405c8258920704ec07f91108e4323d4481425b82763ddc12d87211dce04ec07990ac920704ec4b347218276258c82e89610e42016c03790731b66240447a822322123d8c6eb91168e4304ec4b0890d12c6011412d90ad20ba254488b89030e42025a481c13b12051c8609d88ff008a417405280ab005a042c0b583fb1f4600fc390803f1391258609d825b215a25847bb490d8276096c8568f77121a258607b9110921b04ec4b1825b215a417429a896104c601bc88b86b105721f3c884822311fa265c6ad84751219258609d89631eee417483980631b66240447a813b0a6a088c88484f509322436304857a920711d424c86b11ab644244da804327d5096e09d89691dce258c14890891eee3be4486890304b604ec4b08f7692d301ec09d8f7712c6417477380f522220a448448ef9121a479c4b3cfbf222e3d8c111910892c704ec7bb8f3b12c603b4773496382760aec13a813b01020aec15e813b20ba445c3588f3b007634ec8394961949a41ca18bc31721d9256e36084d492a7097c839495182761f748914099827602624a5c52f0a562f4c2df81b50ce5250609d9012840b0d041a187ff0409067e0cf8bce8c8704ec321493b82761024321440198da30546398b3708022e7225dc5f3267a12ea499c481213115269e7854892630b847e54893808a029c449492d925a458c8b087a721a113ae27584c8925b333486a87a30f62435a494d0a91a0a))) (q (ReplayFast.packedGroup 6 0x146e1f0851a914b0f844524a3787c24e2251ac3e119491d861f08760945f0f84b044a2d87c2423a513c3e11a8128961f08a9694430f8451c4a1987c228d250bc3e1146d082e1f0820a942b0f8460e4a1387c2306a508c3e118c1283e1f08c56941b0f845cc4a0b87c231724ffc3e1182527f61f08c5893f30f8454249f787c2319a4fac3e118c527ce1f08c6a93db0f8459a49e787c22e6a4acc3e118e9252e1f08c1491230f84636488f87c231c2446c3e118d122161f08c7291070f84640483f87c2317a41cc3e116651f661f08b3a8f230f8459c474f87c22cfa33cc3e1111919de1f0888e8c770f84448461f87c22a6a30cc3e11909182e1f08ba08b9f0f845cf458587c22e222b3c3e11739149e1f08ba2898f0f845d2447d87c22c421f3c3e107cd104e1f08c8287970f8463b429d87c231fa12bc3e118f1038640f8398812f038432083e10ace025c3e887bf11060a7400187d5056206f40df80e704ae07a44fd86710b86165c1f891c7068620fc1f340e18ace025c3e887bf110603840738215055a190433885bf0a56189c03387cc84af190412b43b384de09dc1a1827704de471c19d42578ace025c3e886710b7e1e443df829d0d7e1f5400182e71072098412b82b1037a0d0c1a4c4d50675025e04b89f4853b19e433b85bf1831025e3ec8097045227ca04bc0970f821f642b3829d014e54441a4852b0c2a189c1d9866d05be039c03343b38ace025c75f87c1069214ac30f87d9055a544414e86a10e9e002c32b83b306da173c2eb43b387c209f407482dd038611f21a4c0970fb20ab4a88829d0f82159c23685270a7e0d2430c862912950d2629385c50b7e159c32b86410c5619cc0de89ac853b159c04b8ebf0f821f64298852f082611bc23686250c4e54442e885d30b7e0ab435086b90a7e0f2c0de887d0692161419984d50235025e2b384c7008a27b43e0829d0322025a14ec3e1098e27b43e086a10d72135c2b3829d055a1f6423389590a0618ec30581bd13ce221426a89f706760ecc208488587c21f0444283e705f927de40f853e93db27b4263c4c713eb0be4a2a44c78d42159c26b87d90f8202a44fa80490322190404b92a512b24bd403584c702860fca04bc097270e11bc29849f58fb227ce00182b093db0aa4a2a4249849245724f0c8ff0a0202a24e9cf6f01e2432a14cc3e10531120e3238482939708a41c6834292ef0cc48fe48d392d2208c40e8b22895712ac00545978d2208542cb44378c8e4d6c4128e07086e1d7422a447ba08640f423d9032812b0254005487b85a60ac23bbd0831fc51c96a00800a83e7184c45381f30fe51b2e11482828bd30be4114853f0149176e38080b487b70fe415881518d961dd2005c3e102a2329c1ed8ca10322135c5a58c8f0bb6002c65545db87b632840a88777194d0f6e2ed89d307b632b41db8caa87b70f6c2ed89d3156219346558011254604e45a543db8bb6274c55883bf195a17a43268cab07b62d2a2f4c5db0346274c1ec8bd7242e32b4649899d22fe45c464d8725191d176e4e98bab0bb62d2c2f38151194e2ac4469899d1342248c4b9924f10f60f5c2f48c2090f72d2c4e98cab070205446538ab10bd23084418814d1c9257141ac811d100621ea469ccab0bb62d2c2f38151194e4a445a48c8f0a8a27d464a45db9c22326c31785db0cc6267c75b8cab13a6384464d8a2b0bfa32b23bbc0e517550bd617a80c709e119960688208889b199499a43db802204e64bb9275027227b20a8c9d307b632840c88b4b089a05446378c20889b054461089d307b632840c88b4b06f62ac45d581a907a207ec1f480bb0eee030c0638c8f07aa08442a982f1083f0344998810487b7107c5a58135083e2d2c2ad89d305e20544610844d17560f6c8208caa889b06a470886a903ee1b9464d89c101a213c42ed89fe883f274c178815118420dec8b989a9129a0f5c1fb4151883e2eac0d48151195a193455888d2883f0f844e9841f1942054465687a107b2068c178855b13de2d2c90d8c9b0c5e272c1fb8cab1122004421983bc883f274c178841f03222d2c4e981791955107e9318baa82a3274c1df885b02a22eac1f087a124c6354c9d189e1083e15e44da41518346274c1ec83bf05e205442268ca103222d2a4f8c74b006d27be1ec875493db02241e949eb9926077a4f2c2cf05b641fc1d087ca93c70efc2cf478f81f21e3a4f0cca10a8a37e464a49d387c2315206fc6a914b6243406f83fa83f307e40bd49c98572080c4e3c22908660aea43ec0c710f926d61f0859f111e0f8432081fb114926ce0b081a90eba15723bfc38d0efd19ee354867b1219234e3ae88d28fd305343f449b1808a012415d49ad8ffe1fdc1a049a581860a24158420983520822404c3d31011265e13d899385aa0292371c27b05aa0ac206ec0c301ba0a248d243c187c20f042a886e29323264c033498f839607ec1e880e9018e08424c6c2b91c31262e10a82190775262631387cc8267185c31483c2825b04cc09681cb0c1e4ef41fd498781760aea4c1c5d91aba15f2494cf4d1f0e03b4784413b827624a21c4c13b07110a1609d8284923f04ec48f41078276041a46fc13b11bd120e09d8482827f04ec09f497f827657ea17fc13b05fd218e09d886291ff04ec47f497982764a62133c13b04cd1cee09d873a8037) (q (ReplayFast.packedGroup 6 0x19745e481490c9a082c39d86fb05be28e43c6876d05523fc41de81f88df71cec157865d0046082c37d8b7317920524401811d0d8a26fc8198a390eda286c92c83bd2b6a0a847e0473b855e1974011820b0df62dcc5e481490c9a200c09984f124c204743628a39137e40cc3b68a1b24b20ef4ada82a31f811bee1058756855f2f246798cfb0c9a005c51a82b92326080c0d28285055e1d749f746b983060fca2fcc5f91e091aae70b800a897b12f4747456f8ade002a34dc22905751a4e3a189868ad315a4005468988121a221b6c16706da0fca22ac4551fd91a261ce93568c53247c01b46218c3a1f3222aceaf01f23c82103c08d026a023432682070312062c16f862924361aaa103c08d0096504c045864d07220fcc90d820687930be43f387e301490236093804b011a1154994934f079205049c5801f040902363268491093a1a4c093955500964d6c91086890d1a1a4441193570c421a6c35c8299106e023413885d70576030c43e8067022e0d0235cc04b2aaa049c9ad9221071a1a6e411868d0e1a1f12349c40f26b632da345d0c1214e43647d08c4f12ad049e501812714d9186e27996068bf34554240914689eb13d491045f5a326002a2e5c2f9071a25fa2b1c563001516f63bb90bc8b4f1c4c38c81bf12750d261458008867b1c4c38c834906790fbe9278487272a05ca1a6c0d9282e4ebc1a6898107de23346d145758006336a2aac3bf16d5102e7d98e9b01e63d4a18fced3214203e479a42a785f2238a0e6c2b9039909666218cf516d6273c72442518bf2002a0dbc46f081501de11986a1014901a67f8903d0f6a410a004c069014a1cc4399873b0d361a7c349868b05621b6429f859d018e00246aa82a710fa042c2c480770c36001c3158c97123a09448198fc11f1e010c11188f911aa04a441481b684a30ac434f873b00120a9c05287311aaa21f42c4873300d21b64349869b0a7e167403b862b0c8219da03bc65b0cae34245138d0304a20f9c52f400985621a7c349869b014a167429f86d90d1601dc0dc81c904b200242c4831f0cb6480a004c009056201dc0de81c90d3e1a4c34d80a50b3a06e406389a50a7e1cc4399873b03a608942bb8b6e8013096405287330e620ac403b81b9037a031c39d86570c36325c2c480091a3a14dc6c98d991af621146bf425980d201dc158869f014a1cc4399873b05d20bac2d3861b0b12090c43e407785621a7c349869b014a167429f87330e7601dc32081c504b234dc245425980ee0964349869f0d36029429f8641056207142ce86d901d208942bb84fb8cee40f212cc2b100ee071432086930d3e1a6c052853f0db201a41bf407785621a6c05286d900d21cc43998077036a096432b8007192e1beca26834084b301dc158869f0d261a6c052859d0a7e1b6403487310e661cec12c82eb1a6e094427d820b0cb6001c33b8e6689f707dc1f34259814a1ccc39882b100ee06d406389a50d3e1a4c34d859d0a7e1b64034873b0d1609640fb831f0a6e0f9c173431f803e1624ad18659240509660da80c10416196c28988870aa901de15880c7134a1a7c349869b014a167429f86d900d21ccc39d82df035651741e980770cee096203bc2b10d3e1a4c34d80a50b3a14fc36c868b063e01dcace83412b5a20a42fa8a631ec634ca18fc73b04860ba2153c0451aaa0f4a12cc0c703a61d92034c2b105720ac439d89a5018e2a0c34f82b100d2039e0b0889280d32a1415880a500d21b6434f83450e621ccc39d80e704b2007c2c480070cb61964ad14259836a07142de80c710fa236c29b807704b2321c1128e4f0cae388a12cc1b5038a02ec3a18005054e096432b8677063d09660da81c50b7a001c7118dc91cc234742e586bd1cad039e1588a85018e01a434f873b02c221f446d853700ee039c0028fd520723eec12c8fc681cf321c11285f514c501a605286b9014a0ac427d86d90e621ccc39d8d09150e001c03482e91512039c2bb857500722ad2544c69f012d01a615880c7134a01a2543c69f05621cec2c4887d1aaa4eca542c6b901492a0e03482e89503293483849d5a06e40e43d38fe68f1f084c33c470b87320c0e41a830289d7019c1f940ad815a13aa1bbc3771e050abe9b8814124360aba256c4ad0015130632684c08ad715ac00546fd93aa002a341c2db014919f633e86fd0f9603ec34146fd81fe1e3a33ec67d0dfa03f43854a7d85761b1c5294a7b8512019a53bc12f027a14a253ac7d70ced29a616b82b094cf19e44bf4a658dba53a21b2c36506851a1644580b90d09298e971850320b10d961b2834094c30e3498e4a5f8cee44e230bc6170c520b7a52ec0a50d2a21ac31545958c9a06a43ae80830b291ede0048e4b07421eda52dd35b0015296615c82030575295e0ad887c94a70aecad982b08de70efc3794a51811a002a527c11d0f99292e93e933488cf119c0054a49904a361408c8e070a024502522c64d1365290e2fa800a948338a40054a3f85b60b3c1584a3d8d4e080c01c409782c221f2001c0030452025c17c80a488030be43f382db07f10f861f0840090f30f8443c488987c22222378c3e10de109961f082648cbf0f8432f437f87c20dfa157c3e1055d28ee1f0900483870f840e1447f87c211fa195c3e106550d3e1f0834e87070f841c14a3987c24532060c3e10181) (ReplayFast.packedGroup 6 0x23e4018858b0a06487c37d903d0cee216c438903b11461aec40b821b0fde0e721a5c02f04523eec81a86b106963f9c05282b11a3a1b242808051006235ac110903d207223e43e09567243e081ca8883ec869708a40178fd5056e0d440408f1f06960e8480f8119081e3aac07682cb1ebd0fb681e846b0b1608a47dd90350d62216c36c8871094e40ec1ff88170fde0e621a5c351045200bc040903505f2008c1a583bb09fa204427d435185f20aa481b8023206a1e8c81c802f1faa0adc16683a1203d0d2e1148fbb0d620adc382834b00a20aa481b82b90062114c366858b2076217440c858c869700bc1148fbb1faa020478f86c92aee23e446a834b099602d21a5c2291f7600ec018845100aa012c2c58f8d1d560214095428f859a407a017c02f06a20a3c01182f909a617fc16d834a86a310cc0178fbb1e3e0adc7f384d30bfe29a451f82d3203e27a481c8fc707da23cc47a86e1241e24541a882f3200e1eacae9428f805e0a3c14b8fe70bfe40dc137893a86970a5c137838a805f261c7f3829b206e0a547dd8607005e57f447a891506960b6c22789568c0f261c7f3829b052a0d2c16d82d305ae139c81c844f1f8e407c37088e30c0e0d140e1498785820d2e1488f5f1fce122c14a829b1f7640dcafb88f311ea483c48a89871f8e018c5268da9046e40e481a8277200e0d2c16c901e930f0adc12f8263200e24ec8ef495791c60bca49dc7b31a9d247e14d87ed1362086452883d3038e19e23f6c0690fda008a477c7110045238e05282b71f7640dc1f683bf0d6e407cafb88fd138a1d3439182d9207122ce3208a430ce5228e7ea83a71fed113e4ea844f1fda1ecc822489fa092217482647e7874e3fe21c5c38b04971f9c0114097842e092c04b46219eae3f740798ea08c23184431048878c2a2622332c0bb018e030c332935490cf15bc52044a7894e081c00548638c8e05043e648458ad22902410c46b0e71204652185690ce5202e0258452811f023c044864b0d731ae40644265826e0992403c38f0325169e2d3802282af055c52b47e38c9a082c16f47c58dca13c43c8c1a904151db61ce882110ed1d9623385310eaf1e6401146dd8d4e008a347c6cd08ad18be23485d686b720c44ec88491006202c3be83090d1e0d6a2aec2b9006113364a38949249e23240b987570211109e0fb843a86eb119c253429d85f2008a132c6470f99096e233853082f3144c016846927ad008e0bc829d04b633cc32881a906ea008c5b985e7099a31240a6837b05f62be41eb826519d615fc317917f23b24bac4ce899f1342248c3878973249e392408e86e5198633ec41895c51166184c45d880706b21b742138d2c899b05e41ba864d15f626ca1bac17903521db43728afb19fa096c679829d02f21d940fb8b73099a096c0bc81a90ef615dc0b0855d25f21e44679876503ee2dcc2f38677053a031c1188a3f077e1bcc4da8869114615441ba47918eda096c33b829d102a0efc12d86770eda33cc0bc876503ee2dcc2f381a9053a330440795251f5e26842bb924f1c9231243bdc0e925f11db63b68765037a096c679817903ee2dcc2f3829d042a086457a80810e861bca3b6c141025e04f43b2811d02f207dc5b9825b035233cc14e877b0dae1db23bdc25b19e6179c0bc81a9053a33a48bf89a1249e39243b6c55d18911d960bc81a907d205e40d481e104b619dc14e8cf313821d943b68b730bce198c4d0924f0ef6047409e812f1c9231240b291bb0c022b4c57a92c515e11dee3b68b7304b619dc3b281790352078467989c1053a0b7c30a877b237607c47b381450ba605941ea852d189214d41bd8a4b01e645ba3bdc0e902f11db612d86770eca4f640bc476584b633cc2bb903d0aa21514658457380163934254425b84b60a740bc8765035207ec01583d12322327c08e80bb0b86290c29a81ed010a034408088c7249e48e42b9476582f207ec01583d1009a04bc57d869700c200e23abc0bb149d130e26180dc8e77119c296471d8c7244c238dc2d9113d13be0da84ee8aab15543c8471584321f8a1b2c36511dd17ee4e1836e87470e341d141c780c2071a170c64b05c115e63fe881082a718d40a9424f834a093a27ac05109e9074635881d0827f006409f4147828e284213fc21504fd11d623a8578895f11d42fd445188ea114222bc47508ad114e23a8452801712bc00544a7894e002a254c4a900151126224800a8acb15940054497892e002a24cc4990015110e221800a888b1114005449b8936002a249c49300151246248800a891f123c005448d891a002a388c71d0015024e049800a8df71c5400545f18e22002a223c4470015112e225800a8a731c6c00544a18942002a24fc49f00151296252800a892b125400544a38946002a24ec49d0015022e045800a81230244005446b8be2002a234c46b00150ffe234800a810f00fc04343a387ca1dea157c1930a710a1621a85e7029a0dec9744179853a0a140c88b7302f22f2467e83ff19f50a1614e8285179233cc1db8cfa850b05e467e424f8c9a0ae4101828523261b94433887682f305e414e41f988da27320bccbc900462dcc0fc865d19f605e41d182ef045229620fcc63b03f2093c5e4887704060e8c67d424f83f2008c5b98a39179219741058863049e04741de8a1a83f3008c5b982af0bce))))) (q (q (q (ReplayFast.packedGroup 6 0x3acc35d81f10d7e1efc14d802305e215642a9886d292e3b6442d809f2acd07c676381c99dba1ecc01181c18f8e3b8a0bfc7dd1dc505b62b7802282c73dcc0798ee282bf195c1054113a0fe22843e5410f8ff63682062c17f0415014e0748052816702cc062821902c629ea062c10f03f6031444d410f822604f40af80530166373c2898215021e18ea0afc0530166058c1d8842b1b9e019a029c43300a5044e0de842b018b086c23c405380a6031405985c90352196c08981bd009a10ac0e4815f042a1a7c351927105ce05b40dd885882db1a648dc411380a608a415840538166058c2d582190856031405b80b302ca044c2e481a90cb607c40e0862b02da014c21984d3062d014e21982190856226c06280b7016617542e985c90b86014c0238289043d014e0ea85770fae0aec02980dd043d0316059816302ca044c2e4865b018a086c033816d05c1134e269839f09f5031606280b302c60ec4261806689f73df47a244d39ee242840778f3481e31b3c6af839f1ee203c487340c5898606a406281f109a60334059816300cd134e0d480c503e207ec05985d50ba617242e184c3027a0be410f898b0ced031605981e5018a086423c422582761f3c3d588c2816745f46ee813d025e13ec097813d0a4645f40de8ddd0166134c6ee82c1044a2b34040886b0ced02ce097813d0a4645f40e081bd159a37742a380b30a9a085410c80808a9b29dc6ee40b38166089610a852881670b0407485290cee262c2bb81a90cb60eec36c82250f6e02cc3154547825e04f48be84d31bb9150605b94fd07f109b613684aa8a4704f46ee86670763086c10c83b10a460e841cf90848a47086c10c894f076113f69c290f281f73ccc07d8ece863f25141cf831e89f70be4269c0cd0a510e7652185ef08ad0aae0c3818307f60aac1ce44b1873612c222ac09108a912c604a86ca891718fc440886688f70e2c337825288ef290c23385728753000c01141798a26462c1d48a5102f11156045802c889f15bc255443d8ce600bc2ac8a42834b18ec0d2440f8c2a18949ab43ff85b202921f6c251012a065a1cec15b0c5d0d46517930512950d2e0728bb7002e15d215bc4d7007109b62ac85f881f308a407c4253925a1f9401140f98b720ac416985b905620b6c22a80f91f863ecc136825281f316e415882db08aa094c07c8f191e3609b6390857084a708a4158826d1d3a16e416d84550dc23a0c74d89e911e6483c11d805b04a509b62dc822910f5094e2dc85ab09e1071e01780f50a9a155c2a082b9195e156401180c7003e1e6446d40f5818e0ae445980f5038e008415b40f581ea22cc15c802f0046203c2ad8ab713fa094c178827704d63fa47d987a90f5e21b47f68feb1fca1b241039566838f22cc15c8069005e1e8438881c70436085c10a821911fe06ec3e0896b04da0d2c1a882210d623f5c3f3894086a320f47da83a71f610d2e47988f5122a0bcc1df86850c5909b6560855115d1071e06383d3038e22cc33c806884a70ae406388b301ea0adc061848b04da1c4425582530b7e119c24180eb1a3a1b442914253895603dc43282530d060e2a136c2b9018e22cc07a82b7018601a40178023101e156c2a389fd195e0bc4233826d09563fa443287af1fd509b61e9826d0cee3ecc326886d05be3f940a18e4c856f00bc00f846914a2122c03a80f70e22008c2ad8547101e183c65740f7801612ac13e846b140503d645982b901ea03dc017871114a2008c407848b0ab6151c0398075036e32ba07bc0f51166031c15c8069005e1c44011880f0cee156c55b83d3038d03d611494211166031c017828314a221f41e980f71f7a3ecc3da8023123e03d207bc28311660ae4034802f01ee008c407855b10da27f41788fe5040e19da07bc0c728420a0c52883d310fa03d414d8997071503d605281bb03c204bc3294069805e24bc07a8ff101fe03dc07e8eb11ece3c8c02282b90696410c03487ed00460ab43b487eb1f820adc23b893086973fc407f8eb104de09dcaaa8fc112fe40cc11186bd008623ec27f82c7087a1c4440742c78a9a155c4fe40f5853a00bc16385b120921ebc82182751d6203d41678f66858f00bc2ac85530ab624bc2a382c7195e119c154828d17e6233a163c759005e0ae4325843b1e460a3446780830a0e03ec1608eb11fb601ac24883a101d6527c81442b7806211ea147c7590d7e1b0444f402f805e40f202bc8cb020900be0178fd5056e0e841478fe7203e015c166903880af08a47dd8057205600bc11188f31faa02e41628fc6851f0b1c147803904523eec02b902b0d7a010c15b885b044d0b1e14782f100450a3e1148fbb00ae40ac0178fd50f420be4052822311e626541479035207a1f0481c872b2b350a3e114802f05f202943e8903c80af08a401782c700ae027e05285010561015e16382b9013e243c45e82c7099608a47dd802f1faa015c78f409f858e00bc7ea82b7013e140478f809d050e1cac1d0828f2071027e04f9036858f0d2c01782291f7655547558035058e029481b86b722d623cc903809f805e3f5415b8d3f013e0e847af82cb203d0b1e1a586c3045200bc16387d5056201440188710858f0d2caaa8eab005e3f541a882a91e3e03b47af82c71f8e12c4167903886a30d2caaa8eab0d8600bc1148fbb056e0ac440280511a3a) (q (ReplayFast.packedGroup 6 0xb4c0ea4179842e002400a8229123a05e415882d305d60fcc03781d485d708a44d282170486019a0bcc009002a11e40bc82a7837a03d20bcc009002a0ae49108229042e0d2470c824501c1041e1698178802b1b24361838a8013041c24b80750ade008c00480150cde0a9c2198762854f10cc1148009054e041c24b849904f90b7616683fe854f0b244c940158012041c03a856f0046125c24c8229086624b416e80a480130a9c30d801500ea00241e881070ac6004c075856928ae13c43378499045206e41498304854f01d408385690d9215bc24a82a70516168c3ba42a7845200240dcc4330561002608380750ad20a9c32086c90ac615bc32b84950452347414d82a901860c2ca99800905d623640dc91f6854f1b242c18d1d054d0c3670c87cc861734740de81b509de47dc4378e2285d7160c52e8e2285bf0efc4f842bd826e191c9fb81570391046608c879110c50aae7b48eb901da3c9a132c72f19a908e63b58eb101da3d9a062c64704ca082c1e140ad8352218a03ac107092e12641148075018a547405641a586ca1fd4414413f9eca3abc0798fec815b01d40838499092e08a4062827d05aa1e0c056848d027e15dc29986150c4a08e436486cd04a64d5c33b413f820e126411480c5092e567403a8289043204fc0168589034904fe08384990452014409f8488834b01d411480c50f06041c24c849704fa0b4416a85bb2b3a47ac05682890432123424a861b24420f4c10482bb04a61b3414c868d034a4c3c41b85d702ae52dc3f141a58c8619e20b3cfe31d4e03cc7ae40c5815a01d4083848d05f20b0416180c50896111411c842a818b01d416182c1057e0af414882f905120864083848d0932158410482ab0aee03141e98e5900f2082c0b381a506fd03164b186e5018a082c03c83fa8557196429983370c2a0a343e682ab041502b603a82890432041c24b848d093208a4224844305d60c2c2bb80ad05220afc16084f30a660cdc1468265041502b60838499092e08a413e810708860c2c2bb86590452125424c849700ea0a2c223844905d6160c10c848d05a60b4429986030c2a189431380ad04160f0ca1c82df053619dc362840e8617041c2218449088e01d424b849904520be414482eb0432191c185835d2b3a00b2185c2f90536094c21b867885d70b0c16ec2d504f901d60838497093208a4186807505ba15dc32c851f0f3a10ccace9511014a0ac417286c9061601442c1840909810b7617c82dc85cb029468e82b085bb1f0c0524075886601d211cc6270c2a52bc27a87cc815b099470a84bb0472175c3fa839880eb01d492b82e904520ac40528d1d0d920d240838497093212544d2959d048a050c1cc881f23ed01d611482b1014a347436480ad061a041c24b8499092a01d416e827c80eb0ac405380a506920b9c2088075028647dc46c90bd227644fc6b59062815b08a41868107092a0f5417280ad08660d2405282b105d60b9c20889a50d92347403a814323ee236400040ad85ca08a4083849908660c3405282b10f86170468e830b015a15dc00080a30b06196423042e587aa08a41868107092a14042198349014a0ac436487c30b82347418580ad0aee0b9432281f90cb2102440d8ac9037248d2280c3a107aa10cc28044f385f213cc301450184520c340838497092a0d2405282b105d60b9c20889a50d9234740288075123a050c91a88d92102413c84d8d6b21310c2e364830a89e70b04074830d0aed10ae2998576861b0ae42798080854f160ca578346827f1b6c53a8304820f04fc2158501020e08a423484510d420aea083c501013610acacc813f0452041c70a830d00a2030c7b184790d221a8405282a70a4603a41ab81bd23ee16fc51b840f22a1148e0288799066e385410581e0866f189c0d581d2861b140404d842b2b3204fc11482bb0d921f5c018804b00aa0c1427880e90415041e3238501085604fc11486cd0b3211e4018830d066e1cfc08387d72a3a0c12280c2f9027d137e059820a885704fc11482f90f0504fe04d8229053e10cc3c1409b88561b2423c84f3006211442f7813f00960054009822909be026c219937114a5137e33782e089a73d2c7c280ed1e0d11e6028855c885710cc215446980a20ae4229442b84521e0c15d80510062114c3668dfc882b20943474225896a212c34984de8277089409d87b50f5a22aa1c2c385078f0f1c01140f788d2294412180f686bb007c09883f2862f175c087862a85c310cc182415f8cb6057a0e4c41507e507062b2802282ff1f84011417d9d8e1b2c0be8edf03923b6c0e08edd0f4e05fc01141c183923b6c77181c10d96072476d87d30c763b8a0f8c2030ced0726365817d1dbe3b1c3d6802303e20724052835d05a609e40e4c6cb02fa3b7c76e87231d8e1eb407e8e8706ba0a5476081c91d761b8448889990f0d072614a8ec10c120b740e441f18fa23b8a0e4c3a11dad05f60be87c91dc618ec0e0c66f1d4505f60be8ec71db6070401187b31dba0ab475981c9099614042ac886d1db107267638edb0382008c3d98edd0d7e0724771417d9d8e3a1c0be83f905b60b820bec1f102fa3a4a170c0ef1d2507c676380ef1d0d05f63df81f10e5e14940be41c9aace21c40e441f19d8e3a1c07e8eda83933b1c07e8e8703e20ab40e441f19d8e03f47438ee10c12) (ReplayFast.packedGroup 6 0x43c07b412d80d64bf447340b5816a030600e8009049e080c3378960816b00741e88229016a0b8421993b314d2070c4a240b5856e007204ecb5b077e27b200ec22902b604b405a87c5003a062c040815f041602cc060809d14ea0aaa04ec56b0012132c252867720ce3c9c827906b013a1abc183415f803a15ac096818b0cee3f020adc12d0012056c4b08297147a3f020adc0b50f8a00742b5864b0012082c0af81b30166079c06082bf05b2056c15d81870cee0c142528252830f0ce4394415b8406061a096c0b5031604b4105815a825b087400e81cd025a02020e6c0b508761f1405980c103ce06a432d818b003a192c0e6818789d20a4c53a8186839b02d43e280b3043a0afc15d418b803a15ac004863b04cd061e18284a3092605e418b415b803a15ac00484cb10da19dc819412d843a0eec265865b035221b453a80091cba240c84a84f7074e17dc3ff90e480b3019c275809300b102d60048d63026a02d40e6408f8c960624045809103261ae200ec01d07be079423a801d0c96002425f850d0406358c047810d826a165a047c1e50c96002423a84bf0a1a023c292801d1ac612fc09680b5840608a41cd8652811f192c00481e508ea12fc286820314ea007405a83b1011e192c00484bf0a1a0c1415182931caa04341fd805907e50436237815b105e0b2403c40b58c9600240f28475097e14341018a75003a109c6b183e71112072c0fc88070b3a161c41980b50dca06ac08681d3030e0c140c580490fe1061e37281ab003a201c0f28475039612fc32580090a1a07e42ce8587106604340e98d6304060a8c02c818b0fe1043632c8521059a091c18240b5825a061c430401d83ca11d4086820b03521b9405981e9016a011c473801d105d05e66a28d6501de386a00ec01d0e2a1dca086c64b0012079423a84bf0a1a080c53a80b509e2011c473806b1f3a02d40f28475097e192c004850d0046132c151829304ea410c7e08fdb0bb63c8a05ac64b0012079423a84bf0a1a1d0c05a810d02f208e42dc417983ca043432580b5010613c423a852502f20ec44c84179859608a4534410d83ca192c0048475097e07c428640b58c9600240f28475097e14341018a75041606a437280b303d2192c00481e508ea12fc28682030e86008c265800106020c141518293055602d437c917902f23a34762810d1df505e60428554816b132c26981790e0202d47a384811d19079617c80f882f342544998ec48287290c25440f98d4e1a6a07bc06d11cd038e105802e81c341a483e8f831216425a062c8b1000102b62198002813f0bb4174828908420f9a044c5f1004501ce37d8711103600e2029c20714a500563f583c6800705e400182e70012014c1c58411002a0a24176829b045209f4025806b123a13aa029c009002a014c23c82a704520d2400480150006104402982b9214a05e4173829b08f2386437d87111036008c01c876680a7014c0bc800305ce0a241768411001200541148349015a027c24780890b06191c071844308920d7401688db00e6150406285cd0dd2150c07b91b7036647da062c0730b0646fc617861d0189022624f848f011208a415d9457001219f451e831f063209e2044c0090cfa00540568229057618441a388870a5603ac0098c2f2442150ca988a3d0111027e11482bb00a605e400182e705120bb4004801501c2114404f86a70dd65532070c009002a05e400182ed05ce0a2402980ad045210441a48647028218448fb87cd0c4e03dc075852b0dd6038207bc58300e630bca5285431801038e241806b01f102b62df849b013e166c03884f0813f114422b9325282901c62f785f30415014e0bc800305ce0a2417684110012005411483490cb6014c07181a908be1b9417a81e500e2027c24d8479015a114204fc6e5001200541c5829b0f9a193407b877480e31b940048015045201c4910845100a2012c15d87cd068e19343ba809f01ef19e43f5409f801219f411482bb294a123c3e8853f0bae02263fe831e80e3160c32391f70f9a0a6c43e83f105d60e2a001c1790012005411483490006196c4d280890b0638443238071013e0c2c028847908d603dc92b82e90422096c289829b06fe06841c581991b4103de0d481e903c1027e00a9555040e0e2c3ba87eb01ca19e2038c6470b0606a411489a50cb6002421d809f057229644f086e503ce07a415d81d50286166c2768071062d000e001808980120054044830b00a20ae491040898452002400a804b2ac2247422b92210716127452c86a7011200e433840898cee0e12001c179001200541148349134a191c1b2808901ee0ae423c9555040e11ac248838b08060a6c1748d5501d6000ca4f820b0c4e078207bc08906ca012c3238229134a002400a80a906ba00b41e19555006203da1e1c2290576002452c86a7078600e44fd43c384520aec35380090046110c2ac820b0c7640f2044c3650096191c09b83c3015202241f943c38012005423c809486cb05e41b2430b801208a415d830b05610d963238009002a08a41a4827d04f20d9405282b1013e11e423587110b46100a1b2c6470452160c00480150692086416b81d5057211e412d86fb07320d9407a837f837a06d40af8e190fee49c21b2c39507cd0c2e14d82d703a90bae08b94a509a905e6114800902f2014402582178562))) (q (ReplayFast.packedGroup 6 0x83a04dc00f0416292458c8b311f922d92007c01d0cba03940c8867f003a1974007809b002e051a04dc01d0136039432e800f01b228d423f8cff069a0c2a04dc00f01b2139409d400f803a039400781471761003e07284c701b214f425a809b01ca03c41858a43179e18e4007807b11de0a74005831708b610bc114822512e225ec28b87810159003e07280f106162f3c5e6800f0d662efa007c0e501e20c2c5e78bcd0702380c5048a07140a003c4b98ab281e3190404d80e5179a0e0406c853d005e0214078815f0cda2f3c20c8bbf07de076c502919881e300744fd8f05177e202c1b840d9803a03941d4865d01b20d2c5d6409b813603941d48bb70136036632e813b002e0be204dc01d01ca03645da80d90322039458c80d901fa039404d83811799026e0b6809b01b205b429a80e501e2057c0bf8bbf179e054c0ea864e81e306140dc81d5003a05b404280d901fa039432e8bbf033e101c05d80f083ab0efc07e41b98a6a1dfa0c2c16d010a03f406c80e50309026e0a0809a830b2f345cb8381029a379425c8803085e10c46c88bbe81b305b422e80fd01b204ec950898111e2077a09dc01d146903f600e816d032203941d480fd141a283c41c840d141503f607283a90cba03f44f3801713ed03f6072816d01fa505c26340fd803a0644072865d130223c407e9341065503f64be896502da11740c880e508fa17ac04281ef241657542b340fb853a23bc258409b8bde190404d85a081e3007404281bf12a62f345da8bbf023a0e044db40c9803a014422980310d9a5422062c28304f601bc473409d8a9238fa04cc5cf011f00744fe80170795012e0c2838f1171008e114821c803b023c0c88229011e007401181b900960ae406280ad05861a6c352839d070a4a1a011c0c5003a023c31e82b901f614241c4850705260a3404c8a3f05b20cd437180230cda0c640784023811e008c4e4801d00724a1a04cc08f0046272404c80390be9026607d801d0046031415c8509052604ec047863d0a0e12fc0dc80fd0712011c14482191392156406488e704860bb41ea809d05e20efc7b6923f01310276047801d01fa0ae41c481b9008e239c07d80c50a120a4c121827b04320de4144863d0a0e12fc064811d00f6008c04e85eb02e64d2447089e70c164704324409d81fa008c4e4809d08fa1f6406c82fe8373031415c80fb003a06e405685090526085c13e41b98572007451f82c303a9031615c81b8811f03f415c801d06fe192c047820b06520a342838229072628fc7ce88cf05860312047c37f00460ae400e826d045202b451f83b1058607546af808f061e07721d8c2b90ee50e4e056822905720b3416c82b084db0dfc3258023057203ec00e826d0712141c0c1828c86ff008c4e49428865302b407e82b9003a082c325828d0a0d03f61bf80ad045203f415c89c90876109c1e8832928521b7416e437f81fa0ae44e4801d0a121b7444c942881fb08a415c843b01fa109c1e884c303520ca43e2837f008e0e4c38a82cd05610e4e07d801d086600521bfc2b901f60074182829d059a02b413643298572137c3e242ff81f600742ac87051f0104b616780ac819301ac07581a90192239c02382fe819307dc354806b019103fe86c836f10ba435207ec1a908760dfc37240fb8866008c1c2839301f6007432586710b7e21142ac8c9f03220ae434d86bf068e1b9c992812d14dd03ee1c983850046007415c80a901f603f4537806b0f2a0ca41bf8183041503f607f80fd0f5a3a347a7826f147d03ee00e90cb0ab203ec24f808f00d20e241d1c37f04150e4e1c2801d0572357c4e9830f803a0c3a1c2c023139200e2011c29d0572008a1bfc1e901650da616180ac803b0ae400e40f98f4223da011c0f90045014e3d0805286cb1e84a69429f8f420a7a02fc7a100bd0d2e1a5802286bb1e842bb43478f42553219ec3c900450c7e1c98022862f113c011430b8916008a183c5cb00450c0619e802285fb1e8453e42f98aea008a17ac40100450b9e3d08a5285c31e841ed407780ee008a15bc5e900450a9e469802282a31e840a842a58f42237a151c71b0045099e17e8022849f1cfc0114247854a008a072c0e5004506c60d8802284731de4011421d8db6008a0dfc1bf004506ee0dd802284230e8c01142078f42388a0ffc7a103fd080e3c9802283e31e8445241e78f42480a0f2c7a125a1075e8a88022839b1e847ac41a58f4218320c5c7a1285d061e3d0956282f31e84a6041698f42118a0afc8810045043e3ee802281971e5c01140c18e26008a05ac719004500e63d0803880db1e8431d404989ce0e5a010c0210032239a00ec01d0182135c01c801d0ad2064405a84330abe0f4409684d70cae05e47ce866b00da0fe40eb804904de09ac47380f705021bbc47b406d803a15a40c880b50866157c1e8812d1f3a19ac0bc875f09ae195c03682bb019609bc07b82530dde1e7a036c01d0ad2064405a84330abe0f440968f9d0cd613a4004801d018202d42b481910866157c1e8812d02f2192c286871f021e19d40d98d3303560a5c0d2806d02be0f9c0e184fa82bf34cc51989ca80db00742b4855f07a2064405a812d086605e432b806d0ebe135c3cf84730bae05a498583690c6d056e7b790c120ae138c58f90d6821f06442b4865707d21b9427b866b008e) (q (ReplayFast.packedGroup 6 0x5ac007829d11fe21f411481c7021e012452882828137019432681bf24c21e3443b87590266185c19393971ffe25fc1d382911fb50196032809b01420074007804502d604640a08299053a160c11480c701860d2407981a90422078433c8111034203643ab8db91c0e209c40f80e908d6495c14e8349008a05ac0948399003e239c06085ba8253144c3ab81a9053a14a43d2802d0f12090c0db82e904ee0a8a088c9ad10b103ce00e800f008a05ac08c80c3018e050414e86470416291c0f084290c4e06ac0e380fb018b0024acc846b1b7102861df8065008a05ac00780a1041619e43ac40a1803a08a4007804502d604640a0858b042219e440a8869007e22a447c88d50252042c0888789070e0c4c18d868d1c32381a04dc065008a052404d8e9511d224dc02283bf109e4c541ec81a3076a0de4184822902820cea04dc01d03b2011400792171926267449c80a10789019604d806519fd026e032800f19ee026c73a80448137007404d8065008a05ac007857d188230a461d8435133a0a741148c93077e1bcc90b87431726122405289a503521c54056815311de19e4129409b877e026c177838d008a05ac00782110416299a04dc00f053a19e41b74065818a026c03280f302aa011421a899f1d6e28ac61f410784520a744d288ef020e08e20aac045086a26844b9899d12460e042f6814d2a360d6c14240f3808a031404d8381001e522c2c88ce4818b003c67c809b189a007409d8551018a026ca5d80450bda270433189a112e62d140ac86ad19e201142f686631342493c3f9807d135225344ce86510afe107407984b52a2d031600e80450bda270433189a112e6026c1c080c524920bea079c923008a0e040a6883107ae4e642e3409b80ca05b414e838d0a3101960328045070205ac007809b04160e3451d409b8136019600e811d02da01141c085ed02d6003c032817301660f540798cbd19c6310c12c8e49046a2374387860502a903ce00e8045070205b42f689c11806198c0a58085133a267c4d48c2b187a25ec387894d11de28742c983f70b6a10bc07990dd095607046194173803a011400789551382052c4908b9480cb007408e8045070205ac007927f02e6082c19f80650dae2e3a0b9c045023a0e0493f85ed001e02cc1ea83bf045a372c61b416d808a01ec1c08185023a05b40078cf9008a0e0408e8173249e251c0bf80b307aa4a2a0c2c18f030a165c1d98229053a1c3400e804500f606541c086b3197217b40078c37086a08b4379855113520f543a188cd057626c44d280bb26fa08220cac56d0fe5063e0c7800f19f1063e00e8045070217b44e08663134225cc03d924f047e492440187f3139631320c2c01d00f601141c085ed001e061449c89c10cc6244c4d08bbd12e6493c97587f324922e5440189ca830b01140b5800f041601ec1c08065030a10d414289a112e6493c11f85b7249229cc40189cb171d061600e8045001e01ec359833e82ff0074022800f02da49fc19f416d803a01144e08c0282b301141c091d1121216a20aac8ef047104360228085249e121c3f48431187d03160228085249e121c3f4851d02e5026e1f280b280ef19343ae4049853a031c11480c4808b0114024874e808b011404d80490bfa1862022c01d013638440fb8049008a28444ac85511702267c387813508262a8c3554049813601242fe809b0092011409d930307aa07dc0b64049803a0a740868045013606a45ab8a2916f2277c0df864d133a26845bb892312e617940aa8b31291a0f5c1be95c51092200c35686f90eba103c321822901ba215442b821d03760cf40248009037a1b4c3be820500ee0e620aac10d16f2026c3268a291365043600e8b77008a2d5c4ef89a9129a026c9f08211166101de18486d50b76007c1aa835911ce0554ac74045801e2db404d8045026a01dc0fb940680ef07dc486864d028e003c0c7829d14cd011609a809b10ea07dc27880450d52029c708890d0c9a0434035802d0216056440489252606003c18887db06360a7417182d7069201dc33c80ad07323f049568f9503a245ac47c88d502463e3a0afc251026a24920a3c00f04ad026e04d814682a7003c21886791205051e00e800f23c503ee3ab81d281e318d429a81528137026c0a380f102be03ec31983b707b204ec4ef899d133e324c49a8eb70346105c74a83bf109e24f490240fb803a03c409d89df134225cc4ce8c930aa2051c09a800f02fe06fc32680fb00224f9430b9277005e3a540ef880324c2189c0ca80d10b7e09440eb959881f7486c07d417f81e2051c1ec813b116a05b609a800f07be02ec0b682ef0736299a0b6c9df135225341fb93d5115d057e00e8a351ae6051a0a9c4e10862070207dc9df133e1c3c07d8cee828f2f342f280f1026a051c1df80fd0bc5051e00e8bcd028e486c52388b50035051e00e85e51382198c4cf870f003a2ed45df80fb87360cb407d40fd90061a02078c00f0132131c00e8a11003a277c4ce897b0346324c9c1899f001e27cc37884130c3e072c00d895914e2119430c83fb0c9a10a2072c01d0c6618c441f409b8e9e0074007809b169d03663ab80ac81370074007820b053a026c29a85510aae151403480f5169a19e44778765037e0bd204dc00f041600bc04d870d021e0c1a04dc29d001e082c04d867907ce) (ReplayFast.packedGroup 6 0x7401180450c8e200c00f89f9141646044d989fe811b00740d4865b008a00942f380231006007c04689f9141632e4413881f104a039433189a112e646044ff82470732131464b873d056d023602280250046200c00f816b001e277c4d08973011a046444791811bf2252a046c01d00460114046807b010a070423380972b221664477800a812f23bc255408d8046007c046882512b102360128551017601144ef89a9119a042417789a112e6267c0118803003e003c046871d0e861d5c6fc867904a61be420988471429023602280231006007c4418de51bf2284a044cdf9142901d609881bd120d01be4128022804b007c0a34023801e008c00f82568047008c00f804501ca0094042806f0c8e01d4601883b079901d6037822906f205041a1406f803a08a40378023004a02240228085001e007c16385e701ca198c4d0924f12ca01d41bc8343023a05d45ea829d22f501d600e8045010a003c00f82c722de0f340a689ff0862252a037c097003a003c00f8025058e01bc14e90cb0452457483486bb23e60882037c01d004600940448045053a01bc042800f003e0b1c0728075011a08a4127827b06f245bc1e6814d13fe10c4703894a811b007400780252b321d5c012804502d6031c4738097013609bc046409b803a0094022806f00460214007801f058e179c07286631342493c4b2809b0df209dc5ea819c813701142f3801f01ca198c4d488cd01760404068829d04a60a6c1744097801e008c33c408d853a09ac14a828080df01140b5806f04aa097c45f88e6811301940228025003e179c01180e50cc626744bd80891bf24bec0688e3f13e5022600e8241053a0d14007801f004a0b1c022802302d6082c01795990eae19e400f8ff11f961d6c8254065803a007c5084029803e0114293934111190096014801f1042285400f802512b1012600f8618805323bc3864025803e008c30c80450bce039433189a112e6484c2094023837e0a7447f85a70e1a00740df829d11fe169c012864310aa1934022816b00461a2411983410da62694046959d00cd008e00e81bf053a23fc2d38489004a19344b4800f003e01140b58245019602b41258bfd0a6a48a4014802304160f9c04c80af04ce0bb44e0875501760a540689355204a408480e8a0d0ace3ee42188d6a804706fc14e88ff0912103c4b480490cce06fc14e848911fe037428981ed037a008a024c0cb048a06fc14e88ff091200944b4864d0f9a0d040fe829505d100a61ea81c305da02cc0fe4025804a086c014829d0b4e08a4a1a4029805206fc4b4864d0c86215418c87cd004a0d7c1b0821b053a169c13e8295036100a60df89690c9a0c643e6800f008a05ac3f1802506c60d7c0fa821b01cd009610d81bf0c86215c42a864d12d2003c00f804502d60c4caa3875d004a1f8c14e82290b4e1d4419e83790012169436983990b7601ec50a895925da095a00fc04502d6003c024820b04220074022816b001e012410580650c9a06a43ae81bf053a23fc114821d0186144c0de80bb014a216c0448ddd0136007c0d7831105a20b640568349130602841bc831b012e00a42d285a70da60c7c04e89c104721a2429a84930cc601eca81899d22de20ac4bd85b5029a30fc625813b186a3584439899b27910286180827a80530074022816b0092019414e8229043a06f40078089041606fc05280c30c9a06a43ae88ff0a26377404d81af05b202b44c1834905a20c2400f80290532025c477809d04720cf4737807b0946124c95d882b188a05344de409d83821d9204bc29d037e029416888ff008a05ac04288e7012e05f204dc01d008a05ac00780490416019432681a90eba06fc14e88ff045208740618513011206f405d829910fa090c04d8a510f120de413b833d2b3203ec2598625083614d4022800f027604344ba89a101e24cd4672409b803a0a7410e80c3037e23fc326827d0ac21f7c03c80b5033211bc34a862a8113019414e8229043a030c02481bf11fe1934022816b001e082c0d4875d03d21e94032829d0452087402481bd037e029447f804502d6003c10581af05a6022413c809784fa0c6c2d3408980ca08a414e804502d6003c024820b035206fc052821d018619340de875d0e2a02b44c182d3003e034447f80bb00f6239c477833d04f614d41bc8101118e232492789a302f64cd40a68c4480530074022816b001e012410580650c9a06a43ae81bf053a23fc114821d0186144c05d80a507aa07d4068802907ae22b4074813b186a179c6119525013a26a408388cd07f900a60b080290a6e1c0a024c065037e216c0448049006e0a744958229107a1adcafb88fd138a1d3439182dd1115022614e80650dea01840df88ff011204bc199832f00ce103c07d801d00ca08740df88ff001e071c2d3959914a25672044c065037e23fc04d800f0c9a216c93b84f127ca10a40d4831b066202941538089038e18dc08781c320423e2c7dc9023204a26bc8f489aa8113019493b838d0705012604d80650dea292432681bf001e012493b84f10c2e4f941c886230c4e06ac411881d10fa0a746d6838306da025c1018089052a25dc3a088350f1d02261c8881d1046080c14c800f008a05ac19d83cf06d611c437b9551095e0222024c065037e0124057896906720a7410e4049825e026c03281bf008a)))) (q (q (ReplayFast.packedGroup 6 0x1ba035c0bb21a2043c860807b20ae14d4131804520e2276c3c582b2806b415c052828b1ede435435b82bb06de3b3c01a805d00d641c48b588f3241e2a0411d823721ae1b5416c90bd073e0f5c850895b01fe525a035c28b21aa1adc05588ff06de1bb416890bd073e42844ad80ff10ee089c06383d907d60f5c10490a706c22e5202bd0570ac6290c02b80b1232203ac16982db00d641c486b8ecf0ae2240447a8fbf21a2125c11190c080af034429a80a505621d0c05d80a7008a015c4ed40a79486158c15880ef0012029c70d8e1d0df212b42e89191019d03be053806b232203aa01dc009052603bc112803b05aa41c201dc03b0629089600480ef05360a4c79940ef853603bc7a3822311e6483c6d482d51e51088607880251fba427c33790a083bb435c863866f1fd9074e2b181dc829b1b240a6810d0e4905de521856302ed070685187070f9505de23381e880fb045c0d4864d07ae03c4110837d0382251c927807d005606440e9811d02ee28a203ec94712e6250c49181a9004a007c576867b16da133430988a700fa01fc53284330452415a110c64d04420644572867a844333dc0d483d701e207ec01583d100c202ec026822107ee0dec50f869c844300944a488c9020a2c14068839683a703c401281fb00560f4444d8061017601341ea841f072d045e08b83d701e2009422681d30bfa2dda10ec1a9016619943e6411787ae04ec4ef89a9129a267464980f1004a11340e983f706f20d149178b15026a486c114875117760cec3c4880314d6045c1f6421783e200ba07cd0f911ca007c0cd882310ed003e07c800e80a71454007401d801e00740294211803a0c32107c2df001d081e00e8365001d08163b3800e840700748524031803a00c20ffd23f001d07d600e829f001d017e007801d00bd07c6007801d06b907be21e800e83db007440541eb803a11420f4c01d094d079e314800e83cb0d1c00741e1803a15ca093c01d024d077600e847683b7003c00e82fc83af003c00e82e683ab0074170800e83a7410400741d19002003a0a8c00f003a05420e6c00f003a0a920e3c01d12f1006e00e801a83830c8400741bf803a24e20ddc01d23c506e600e867e836f20b400741b1803a2d3a0d3c4f9001d05be0b7800e834b007423f41a1803a0caa0cfc01d03410676007801d040d066648d800e832b2b84007418f801e00740ff418b9372003a0c3c1f1001d061644b800e82ff003c00e81e682fb1e6c007417b91a2003a0bcd297001d05d600e945682e70074501416d803a079400740b7803a02da0b4c01d09910566420800e82ab003c00e81cc82a716bc007414d834a003a0a4c01d0316003a0a3c01d123104ce00e8187001d04c6007801d056904a600e8179001d04860b4800e823f00743c241198772003a088d557001d043e00e9554821b003c00e95ae820f0074a5741019bd2003a07dd479001d03d622c800e81e71bfc00740f185e2003a073c749001d03963a2800e81bb1ec400740d98f4e003a06bc74b001d032e00e8a55001d031600e8a0c8183007450540b58f66003a057c53b001d02862a5800e8137153c00740978aa6003a046c55b001d01be3dc800e80db156400740658e0a003a024c7bb001d00e601c800e808b1ef4007402d803a003c6fc835c805310cc8654025803a003c2a98a348047221c3928a3f0e75007e036800f803a003c022816b003e0234105802d0232008c29a82c7053a03d2011c02d008a05ac007808d0416008c40180250052179c0f081ab0c4e18cca3b899f1d6e213c42f87430dea191c041802f01360a7447f80fa805b0074014808d003e00b45068045004a05ac007820b0046200c2b389bf023a13c405d8a6b0aa200bc0e089e71ac21d1c25a87370872048408f857f144228642f39477133a25ec4cf86330ca2213c2f18d2d1086069c02481eb299e437403e86df0b6616049894049803a011401285e70046200c014801f011a00b42b38a0d14d605ac007820b0aa200bc0e089e7096a51dc4cf8651109e210c0d389bf023a13c405d8d610242047c5108a1901ae0f8c44a829d122e23cc17989ab04523eca016c025008a179c0149477133a324c0b5800f011a082c00f932f03464d0442783d5151e1bd406880d3005a0d444fa81610eae0a74384402d8046200c01280290c6601142f39477133e3adc42f86510e6e16b435a8727099e12f2014c04502d6003c046820b004a008c401801f00ca277c2a88049133a00bc649802d110a29ac0e08028805b009403289df134225cc04b804502d6003c046820b00c2009403280490046200c00f806f142e159c53581610dea23bc016829d14a22982037c025008a01944ef899d192605ac007808d0416154401780490046200c00f8755268225643b08a6b038101260378048813b11ac6ae40978046200c00f80450826460450a408d811a025c00f8412812f00940228023100645fc4d08973003e46041088a14811b007402280250046200c00f800f011a0f0499a89a112e6025c44791810422252a04dc01d001e031204bc01d001e0114012801f07824cd44d08973012e0074007804502d6046405d8023104a06a432d80c3053a08a434a8c970136008c412881f1b41026e00e801f004a0394022800f07824cd44cf896d0046200c39680a5096a1d0c38e888c812f) (q (ReplayFast.packedGroup 6 0xe540db4037827600cc0c8808f08264bdc30f801b12b24fb401b811d0c2d00de09d864d02a6200c00f92248067104c01b84c7027600cc0078618806704ec32680970066095c30f801f0c62227406f89a10e9e00f4026858308d6259c2858a1502ca3c4c3b6819a809b04ec12b86310c9a00cc30f80df0e9e025c44e899f0e1e007c0d4800f12b222ec2ca875d0452071c026807b00fe0004113906700ca3e4c0b8858f002a4b841c68a2c80cb06f41d182aa809b04ec04b82570c9a00cc30f80df0e9e18c444e89a1249e1fcc044403d82762594042816f02b2256201bc13b006619740c881a50826187c3a7802b07a207ec08e804d007a0194042810112b254cc03a8061007100ce019803700560f440fd804d0186187c34e4037806619740d2403384ae04ec0f88097005e04ec01b863103e2025c04e800f03ee277c4d08973249e104c3a7801f142a229c0a587f30b3e03cc0198227045241a201bc6f1006e04ea04ec13b013a003c378861f148a186204ec13b013a023c04d8216813b4e8c263409984a2497a03cc251012a002a03bcd73027501a600f91468017002c00484ac807b158c4594037812e085a016c25103c100560078037002a01e482d802d21ee002401290fa805b49cc00a80771e6e38ac716857b09b600f426886bd044e01a41778293005a421a03cc57b052e421c1d390db064a0c8c1174069a14e00f4034857a80ef15ec15682a91a3a416c85390f7008601a6078893e802b49cc3268e2b1c5a15ec3c690ff00d2498403b80e7214e21340e390f71cc6136426782a10522416c843804307420eb400a8226806f003c01b8069214e43fc0738e2b1c5a15ec04b90fb001243dc73184d9099e0a84148905b210e010c113802d874200b2034d0ff01ba02d406c90fd21f644040fa8207094a058a01bc00f0452416c7158e2d0af6025c87d800903ea43dc02182230d7a089c47d80f109fe429c21f8129052613f431a8f37210e0f54268802d875e0eb400ac96f07ed003e42d800f002a00b433c83bf0af500b6012802d00d233da016c0150702216c33c800f00d200dc03c834f13c600b40d8407990b619e409a82290fe20efc04e859e806f083c00ac06910b619e406b80990cb606a404b80370c8e050400a809d02f2456201bc069079622440bd8099001e057c03483cb1122177c406885b0cf2026404b800f01ae01e401b8133069e272c4278d3480f3025c0d480d721fe45641a7877b03e100de04c81a90cb6216c33c90fb001200dc1e5885b0cf22244099880d220501a60c28413109e01e404d800f10b619e431c80d7113a26744cf8eb714e2217c97b863901ae216c03490491b3a249c00481551c5e0a3c81984d103ca3c8cada81311f8100de3238179006d01e60508639013601e444e899f1d6e216c06b884f0232217c40688030cf206a400a8958814318e404d8079113a267c75b800f01ae216c427811910be200c28d86470282047a03cc9df133e3adc08c8412801f216c03c80030146003c4068412801f0e6c1bc885b000619e403c80a50142003c1c683e0814318e406b83790e72191c0a0846b0142029c04c81a90029029e44e80f5134102961e5888f0e72381c323927b08d610bc1e687d88147213c31c80d710be281c90e825701364a445c0889d0bb21ce44474015828202740a39158801f095c04b838d0e9e003c95382f6801f025c11484330e9e0bdc4d08973249e003c1ea8a1503e6104a007c433039a08a44d283490cf2000c059877d001e092424481f101d20822007c155029205b4189918b01d207c4007801480f303c41bc83bf25ba046201bd4811b2207d423540078d9204340564003800e09cc00386c106660cc40018679006e207c03c834902d901e6052809d07ba081201bc0030662076c18d83330532073400386c1294204cc519882903ca09dc130838d0736161c3fb8489018600dc105819f035e144c233860100f100de2448679039a50e405282db03fa0b5c0e190bd006e036489f40038662076c18d83330532001c36086f910060de4320802b000652840998a33105202940f2827704c20e342c387530fee12240618a4303a6067c06780a30ce619d420585350c420e7c0b382d90322197409f80a701e248ec2718f551d3e1adc45b40a7834202c4293860b0ace161405380c481634d8c47589730b5227dc06084e51105000e320833103b60a6400386c1103e12147b18503036a05e405283dd0005001e00383310866076a003c333000e0cc41cd843301621b1c1a480ca8163030c0638679014a094c05881b50e2a082a058c679017101e603c887c813b07d4004809c800f195c05886c70266032c39887330b06001c07f40b18636043c13881cd0186031c1c68331014a0a2c05881b507a629440b4805f066e0b7401c865f006e44ec06e90bc82d301b401740b1866209c418d8641272e009405881e707160b7401c9139073e439a058c6570cde094c0b480b12b42001a01bc03721d20e7c89e410f8662190432b810f036a10cc13e8179014a0b5423d41798d8e04cc2c1817e821f0cc432080ff0b2e10a4219959c81ff1214004850281df158c39240b9a0923fc406e90428163386c73980dd1cf102ae36380ca814f20c40bc406b814a1d0c8409057017601ec838890b004a432c081806b119a375c4ee88f30172) (ReplayFast.packedGroup 6 0x740108f7f09ba004c494402181d2000200cc13b0176003424b84a508ce0344076801d063a004e132816c8003003429a8563094a125c0098001001e004409d86f901e219e40df863101f6268c4eb80450e861374100831d20660974134820b20f6419c0b58ad080030044006856300261be4078801d00023ccc791820b026a221c00c82c105963cac1d08f448033119c00c8532803b00342b18678802710cc0078013001a12942b18679037e22d4a1c401982760044007800d01e2158c29a87810092276c90e89df19f1004e008813b001e02ec00680f10ac614d4068810507ea23144f58bc2801b01cc009800d003200f432080390df9004e09d8011002601cc0068019007a22cc06386410dfa02ec233809701e205dc37c802104b61cec3c08625098a01244ed84331196042403d814303a608a400e8070804304ec008800d003201cc01e81770df2004c45981bd0176025c07880d1020a23344ee8049008a1e043a18725081e00841c8827311fd0086008813b001a025c00c8073007a03c437c80130176034408288cd13ba01243c08725098a019452184670cb200840568142804304ec00886c1012e03c4449827704ea0bac0e082d70061004e008813b012e004c01080f121960034011825b0e76221c16680b2804703a4009402180260f4400f4013802204ec00c800d08ce025c078803d0c821bf4009888701de1ceca4f82cf13ca1dda009c00d003200f452184670042004c016800d14a1008609d8011001a006401e8a4308ce025c0788659004219340bb8023095209d437d853904de383c05482b10812472402c40238042006401e800d02ee4dc40114021827600640068467012e00bc1058021008e01540a140218276003400c8097005e082c5218467004200b60a081e0804304ec04b802f001a00641058a4300420dd40a689c6804309d4137853903ad0066006846704a2006404a84a880330044007813b001a09440c8846701e20064010803f01760144101802d03d201ec9ec88af178500fe010800d08ce01e4011c173001a1b0c08380228043003409b822900460044007813b017600342248e151c2209440c880f1003200845238bc3000622bc03d82bc8043296c006c02100ee012c063800d08d2105470a400d802204ec01081351ac6006403b804b045217f40c8816b012e03c40178069177210c47d590bf20ca0aa401f9145135623e446a8123001a0132034c011027600846b1804b0176064404b80f10c6203ec1fa88af1346034403d89d700fe10c4034407f8022008409a80770bfa03c400c839b27a62eec298878103a1012e03b80210cb20f7c09a921b110e25441a9807f011207ac34686cd00960d0a044c07f00ee19340108135110e1fe409a839b0bc2064c1f9407f804204d444380770c9a085411887f907e501de010801900fe04ec0108097003201dc0fb802e80ef004409d800f017606440788a47178622bc03d815700ee269c5de407f8276003c0c88097084a2f0c31880fb134201dc5de8e151ac6200c2178111179501de09d800f03222f0c09a80fd14d501d61ea821c8043004409d809701e2008403a80e9088200a633c802880eb003c0108019162e04ec0078011012e021400280f108662f2c1c081ff04ee428a010c13b012e00bc09d801100e600f404b80f10cb208a42198e0f219619b403a8717071a058401081c1080a236c07b842d05b901d60e183e7216901ce008813b012e03c407484410866007c865407191fe01cc28740658b8a2d0a00dc01b1e61006611480188063004409d809701e2044a00cc06500ea00640a081748033019403a86c900e20aa444380770a5e1cec296872f021a00c40f585bf08da006440d91f680ef01c4096806480eb04ec0088097005e01d404081bd00e20194056812d05920b741ec9079226a42347bd90611f5a3e9a03ac07106d20192038c13b0022019404b802f01e2076400e83d9216a0b74056401d802204ec04b80f10d9201c414d801d1d9a049416d80ac80e3004409d86c9012e03c432c82e50562191c03881bd036a26340ce887121950196008813b012e00bc078865508661f2c85f905308461af4106804300ca01d483f82b1017606f47cf822311e623e447d920711aa13fc1ec81a3075e078c06980d5050e053c25b8e9511d223b442188c9087e073c09540758276004404b80f100ea0f6485a4075802204ec00780f1012e0a6c79884d109b61cd48298043041a1af42118e0d0f9619540d18a6904463db447988f901aa487c0a78e9511d2324c4af899d0756214442980fb213e1a1c00b86d51026432436384d480cb04ec008809701e210cc85f905300860834211802f00360aec86288ff018e06f47cf89ab11e60f640d190b503c60b7406a810b11b5013609d80e5037a0a447d592652125003e09d809700220efc008800f01e210cc327400f801e04ea01ec13b012e038a01bc2af037a065a019c9df0275006e09d91832189004601b865d003e04ec209803701361794a92899f00660044318801b034619543a78755005e1d646ce83a5074200244af8fdb206613442678f230536412201bc03303b2069200dc4130066064400d808f0bca066450a813b082600cc97b8098803700dc09d841300660644047809b0c6222744d08965133e1c3c97b800f144a006c03b88851426))) (q (q (ReplayFast.packedGroup 6 0x5611189cb000200140228871064a01e43378fb2802700040028025008a360c860822f00820c940ad4011801a002431b83e6801f000410d821904fe23fc43885fa801b0114006821b043203344b5400d8006001408e8045004a0024007804b001a0c9c7f783e706ce0c8c27189a500ce016c11b890111ea16348298fb30cde415a006c0050532001c0008045004a193c08e800f06f2002400883a707ce4dc409e90f90ee2041c0098015001a07bc707907f016e06f40d9862b10d6006a00ac00500020a64022866f0cd201846c3896b08420a2c38540138002001c002829907ce0de4865808b1c3642040cd866b05ae0b4416c809f0605003e001800907aa011404e807b00171c5c1f34009801610cc004838d0385002e0058005004a01142198fde8017000c0268bcd007e10cc004c005008a00942de4007800a18fc00040058002001c00281bb00fa3112003c001000619340228025000a015405280a1000e013404d8a7f00ea2e5a003c001014a312c002c007000a05941f28001000601140d4864d1bba02cc06887cd0176062a003c003000200143268007009a2b944d94007803e0e3400a4005800a082c004400582d6000e0018007000a2c62003c001000e001403e8b30800f498c6fc801f02ca07c41f280250b3e01148658ddd058222c2002c0030002064400285fd1789001600081910c9a02340228013000e057409a838f01f220d4500824d06e600140058325003e08ba005c01f001500160b08135032207c40fa81cb04a20012005d0cb057e0b2c07040078002004c0058191014a486c5c7839b001e07d404b8006801f000412881350c9a003c3e681ad035611543c482310391004e000800b100e0294518400b8bfa0002003c00d1719000e001800700160004019899d1926023c068803f13522534326804510fe00641bc81930026058407c824d002e02ec007887d014601ec3ef4017826a0f7c443809103f2336a009c033133a324c0448145000204d414c864d086608a41cd868106921e240c9881d0426162409c81211a620634a52400f808a02ec06380c302ae028c03d80368017000c0ec820b00060026022801f08663fc2003c00303b206ea002c4550455000e0c881d90cba06e2000c00303221974003801d00061904000806d010a003c0058009045200140f684330bde063c0de80c8801710cc009800f008a000c000806d001601c46f94013801e000c32086570bde34cc0de81b3033a271a007c0030c8207bc004800f1b6e002a007c0030c8207bc0048045000201c42198fe48017001c001865d0026005c0174007808a000c0c886410002498c0fd802b01660f540c3805f131e014404a802c800700040fa804500da00a2000c003000e0114320800103f600ac2198083008e073434b8357022a25aa000c00300f6001c02280250c820084000804f00160134528809300460f4c00784cd0031008e0108001000e002c0268045004a10cc4c24001800e19740008017006a0084001807b008a069a001c4330005008600381910cba007601180170041000e01c8229000e290c3208671001219d402280251d9e430482b80570d7a0c147b781bd00ba360c1bb80871fde000c85340078cf2001c01d8031000207c4114801d007a191c22380ad05ba0da481e807f010206d40de8003042100f60f8803d06d2020410182c900a500f60f883690102080c02982cf01c1001e003803b800207c400e8031045241a42cf8e691cca0bbc8a3803b0e860aa41498f49212e01cc02c8065075e0eb44ae822313a223cc686806e807700040f8801d006208a483491470086167c7348e6505de456404c807700d200f41489097044623cc907920711620ebc1d6895d118a274401d807b058a040c7cd907c80770bbc25586f9058a012473f907c8063000400e804503e219e4865401d811a00ec0184001803a000200ac01502750046110801080fb01f400840a5822e0042007c00f0bba0042051c8af027502864f78010813b1984008409b832a004204ccb0d0275025e0be813a812b14140084091a5ee04ea047c1df0021022e1de8010802f005c09d40899d2a004203fc905002101e6704813a80ef137409d4073817a04ea038c431027501a6267813a80cb134409d405989b604ea02ac631027501460078a22809f003c523404d87020042025c37b002101160788010807f0f64008403d89b204ea01dc0af027500d60078cd88063003c668402f801e33b2016c00f14f1008e0078b168043003c5ba401987ee0042009c00f1779002e0078bca800310cc008813b001603a4006800903b2004c00080f108ce1444799820121a23dbc05e80bf04ca0754055815121b2415c11e803b11e614cc460888701b602cc03182d120e1002e008800f001a158c0098679001200040788467039610cc0e68ff10416094400581890116024422a818303020f4c08d868b064a076a009c011001a002421980bb000203c42b186792182006403d8012803304ec007801101e222bc67c4013802219e407880131fe206f47d040138d96000c11490d906ee415a000c433002200342b1801301e2000433c8f32800300440e680010352003425084a501e2158c233865901d219e470d9439038a26ec0b68035009e030c14a85130412087c2fd94a50af1004e09d80190176003424b84a508ce) (ReplayFast.packedGroup 2 0x34007802500120f9c1a2835f06ce4dc420284e3000e0b8c0058063046e240447a8015002e049c1724017800a011401292b48017001402280250edd001e00383e702c20ba4013860f01d635540054013800a0044022800d004a002416884e307ce21e41a282d905ae02b40ee86e111ae240447a8013256a)) (q (ReplayFast.packedGroup 1 0x6a49d08a7e800710cc0038013002201140068009004a0f9c00280010006360c1af83671fbe08bc0b883251d9e01ac1584007800a00040098011008a) (ReplayFast.packedGroup 0 0x800500060f4406381fb00c200ac097869700020014001807d03f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42671 : (runProg 6 (evenMask 217) (s42671,get4 s42671 0) p42671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h63 h64 h78 h84 h87 h90 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2942,(R Z7353 u16 16),(R u1 Z3 1)⟩,⟨Z813,Z3874,Z813,Z813⟩,⟨Z1661,(R Z5499 u22 22),Z1661,Z1661⟩,⟨(R u45 Z2301 45),(R Z6448 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u8 Z154 8),Z3304,(R Z7577 u64 64),(R u8 Z154 8)⟩,⟨(R u84 Z1040 84),(R (R Z4512 u63 63) u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1853,(R Z5786 u124 124),Z1853,Z1853⟩,⟨(R u49 Z2496 49),Z6713,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3500,(R Z7767 u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1238 84),(R Z4724 u124 124),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1988,Z5903,Z1988,Z1988⟩,⟨Z2640,Z6871,Z2640,Z2640⟩⟩,⟨⟨Z596,Z3688,Z596,Z596⟩,⟨Z1432,(R Z5217 u22 22),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2787,Z7158,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2989,(R Z7372 u16 16),(R u65 Z26 65)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4112 u124 124),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1678,(R (R Z5679 u63 63) u127 127),Z1678,Z1678⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3324,(R Z7642 u64 64),(R u1 Z207 1)⟩,⟨Z1133,Z4598,Z1133,Z1133⟩,⟨Z1880,(R (R Z5810 u63 63) u127 127),Z1880,Z1880⟩,⟨(R u113 Z2518 113),(R Z6768 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z474,Z3559,Z7792,Z474⟩,⟨(R u90 Z1340 90),(R Z4961 u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2028,Z6020,Z2028,Z2028⟩,⟨Z2681,(R Z6929 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u45 Z633 45),Z3760,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u29 Z1468 29),(R Z5274 u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2203,Z6296,Z2203,Z2203⟩,⟨Z2840,(R Z7237 u64 64),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3073 u64 64),(R Z7389 u16 16),(R u1 Z44 1)⟩,⟨(R u87 (R u84 Z967 84) 87),Z4236,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1756,(R Z5699 u124 124),Z1756,Z1756⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6597 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3382,(R Z7672 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1177 87),Z4642,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1924 109),Z5833,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2550 113),Z6808,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3613,(R Z7817 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1358 90),Z5022,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u8 Z2056 8),Z6092,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2731,Z7011,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z710 78),Z3813,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5304 u124 124),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2229 107),Z6364,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2868,(R (R Z7306 u16 16) u64 64),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3180 u64 64),Z7462,(R u1 Z92 1)⟩,⟨(R u84 Z1024 84),(R (R (R Z4365 u22 22) u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u43 Z1801 43),(R (R Z5767 u63 63) u127 127),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2457 u16 16),Z6662,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u87 Z342 87),Z3436,Z7708,(R u87 Z342 87)⟩,⟨(R u87 Z1193 87),(R (R Z4692 u63 63) u127 127),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1965,(R Z5854 u124 124),Z1965,Z1965⟩,⟨(R u49 Z2588 49),Z6846,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3652,(R Z7845 u64 64),(R u107 Z554 107)⟩,⟨Z1388,Z5043,Z1388,Z1388⟩,⟨Z2078,Z6156,Z2078,Z2078⟩,⟨Z2771,(R Z7063 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R Z749 u16 16),Z3842,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(R Z5467 u22 22),Z1604,Z1604⟩,⟨(R u43 Z2246 43),Z6416,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2886,(R Z7334 u16 16),Z2886,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2952,(R Z7358 u16 16),(R u1 Z9 1)⟩,⟨Z822,Z3879,Z822,Z822⟩,⟨Z1665,(R (R Z5503 u22 22) u124 124),Z1665,Z1665⟩,⟨(R u45 Z2309 45),Z6466,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z3311 u124 124) u127 127),Z7601,(R u84 Z175 84)⟩,⟨(R u87 Z1071 87),Z4566,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1862,Z5791,Z1862,Z1862⟩,⟨(R u113 Z2506 113),Z6722,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3517,Z7778,(R (R u8 Z379 8) u16 16)⟩,⟨Z1254,(R (R (R Z4728 u63 63) u124 124) u127 127),Z1254,Z1254⟩,⟨Z1992,Z5976,Z1992,Z1992⟩,⟨(R Z2651 u20 20),(R Z6880 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z605,Z3712,Z605,Z605⟩,⟨(R (R Z1439 u20 20) u26 26),Z5248,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2810 u23 23),(R Z7176 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2993 u124 124),(R (R Z7376 u16 16) u64 64),(R u65 Z30 65)⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R Z4118 u63 63) u127 127),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5684 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2327 109),Z6560,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3328,Z7654,(R u65 Z225 65)⟩,⟨Z1137,(R Z4610 u124 124),Z1137,Z1137⟩,⟨Z1885,(R Z5814 u124 124),Z1885,Z1885⟩,⟨Z2522,(R Z6772 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3578,Z7797,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1344 90),Z4996,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2038,(R Z6040 u16 16),Z2038,Z2038⟩,⟨(R u49 Z2688 49),(R Z6958 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3764,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1472 29),Z5283,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u43 Z2213 43),Z6312,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2846,(R Z7271 u64 64),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3077 u64 64),(R (R Z7394 u16 16) u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z971 84),Z4248,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1772,(R (R Z5704 u63 63) u127 127),Z1772,Z1772⟩,⟨(R u109 Z2363 109),Z6604,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u78 Z291 78),Z3395,Z7676,(R u78 Z291 78)⟩,⟨(R u87 Z1181 87),(R (R Z4647 u63 63) u127 127),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1939,(R (R Z5837 u63 63) u127 127),Z1939,Z1939⟩,⟨(R u113 Z2554 113),Z6820,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3617,Z7825,(R u43 Z519 43)⟩,⟨Z1362,(R Z5026 u124 124),Z1362,Z1362⟩,⟨Z2060,(R Z6108 u16 16),Z2060,Z2060⟩,⟨Z2746,(R Z7026 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u78 Z715 78),Z3821,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1560,(R (R Z5309 u63 63) u127 127),Z1560,Z1560⟩,⟨(R u107 Z2234 107),Z6378,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2872,(R Z7316 u16 16),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3185,(R Z7478 u64 64),(R u1 Z104 1)⟩,⟨(R u84 Z1028 84),Z4478,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u107 Z1818 107),Z5772,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2478,(R Z6671 u64 64),Z2478,Z2478⟩⟩,⟨⟨(R u87 Z346 87),Z3462,(R Z7729 u64 64),(R u87 Z346 87)⟩,⟨(R u87 Z1197 87),Z4702,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1972,Z5858,Z1972,Z1972⟩,⟨(R u113 Z2603 113),(R Z6855 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z559,Z3658,(R Z7851 u64 64),Z559⟩,⟨Z1398,(R Z5048 u124 124),Z1398,Z1398⟩,⟨Z2086,Z6182,Z2086,Z2086⟩,⟨Z2775,(R Z7081 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z758,Z3849,Z758,Z758⟩,⟨Z1625,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1625,Z1625⟩,⟨(R u43 Z2250 43),Z6424,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2890,(R Z7338 u16 16),Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2963,(R Z7364 u16 16),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4056,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1669,Z5663,Z1669,Z1669⟩,⟨(R u109 Z2313 109),Z6472,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,(R (R Z3315 u124 124) u127 127),(R Z7611 u64 64),Z182⟩,⟨Z1124,Z4576,Z1124,Z1124⟩,⟨Z1867,Z5797,Z1867,Z1867⟩,⟨(R u113 Z2510 113),Z6736,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3525,Z7783,(R u1 Z414 1)⟩,⟨(R u90 Z1290 90),Z4927,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z1996,Z5996,Z1996,Z1996⟩,⟨Z2660,Z6892,Z2660,Z2660⟩⟩,⟨⟨Z612,Z3719,Z612,Z612⟩,⟨(R u84 Z1444 84),Z5253,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2176,(R Z6264 u16 16),Z2176,Z2176⟩,⟨Z2816,Z7188,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u43 Z3009 43),(R Z7380 u16 16),(R u1 Z36 1)⟩,⟨(R u90 Z926 90),Z4206,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1742,Z5688,Z1742,Z1742⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3341,(R Z7659 u64 64),(R u65 Z232 65)⟩,⟨Z1142,(R (R Z4618 u63 63) u127 127),Z1142,Z1142⟩,⟨Z1889,Z5819,Z1889,Z1889⟩,⟨(R u49 Z2526 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3585,(R Z7802 u64 64),(R u78 Z492 78)⟩,⟨(R u90 Z1348 90),(R (R Z5001 u63 63) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2047,Z6052,Z2047,Z2047⟩,⟨(R u113 Z2712 113),Z6976,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3774,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1477 29),(R Z5289 u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 Z2218 43),Z6328,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2853,(R Z7294 u16 16),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 (R u29 Z3124 29) 45),Z7426,(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),(R Z4324 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1778,(R Z5758 u124 124),Z1778,Z1778⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6616,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z300,Z3413,(R Z7681 u64 64),Z300⟩,⟨(R u87 Z1185 87),Z4676,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1950,Z5845,Z1950,Z1950⟩,⟨(R u113 Z2558 113),Z6833,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3632,Z7833,(R u43 Z530 43)⟩,⟨Z1371,Z5032,Z1371,Z1371⟩,⟨(R u8 Z2064 8),Z6120,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2759 u22 22),(R Z7036 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u78 Z720 78),Z3826,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5445 u22 22),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u107 Z2238 107),Z6392,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2877,(R Z7323 u16 16),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3195,(R Z7511 u64 64),(R u65 Z118 65)⟩,⟨(R u84 Z1032 84),Z4497,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u107 Z1830 107),(R Z5776 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2482,Z6684,Z2482,Z2482⟩⟩,⟨⟨(R u8 Z357 8),Z3467,Z7741,(R u8 Z357 8)⟩,⟨(R u8 Z1221 8),(R Z4710 u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1979,(R (R Z5862 u63 63) u127 127),Z1979,Z1979⟩,⟨(R u113 Z2614 113),Z6859,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z579,Z3671,Z579,Z579⟩,⟨Z1408,Z5052,Z1408,Z1408⟩,⟨Z2096,Z6208,Z2096,Z2096⟩,⟨Z2779,(R Z7127 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z774,Z3860,Z774,Z774⟩,⟨Z1636,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1636,Z1636⟩,⟨(R u107 Z2270 107),Z6432,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u49 Z2902 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2972 u26 26),(R Z7368 u16 16),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4090,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1673,Z5668,Z1673,Z1673⟩,⟨(R u109 Z2317 109),Z6488,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3320,(R Z7626 u64 64),Z194⟩,⟨Z1129,Z4584,Z1129,Z1129⟩,⟨Z1876,(R Z5804 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2514 113),Z6758,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3550,Z7788,(R u65 Z449 65)⟩,⟨(R u90 Z1336 90),(R (R Z4936 u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2018,Z6007,Z2018,Z2018⟩,⟨(R u84 Z2667 84),(R Z6917 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z616,Z3739,Z616,Z616⟩,⟨(R u90 Z1451 90),Z5269,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2195,(R Z6282 u16 16),Z2195,Z2195⟩,⟨(R u87 Z2823 87),Z7206,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3056,(R Z7385 u16 16),(R u1 Z40 1)⟩,⟨(R (R Z958 u20 20) u23 23),Z4215,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1748,Z5694,Z1748,Z1748⟩,⟨(R u45 Z2337 45),Z6584,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z244,Z3372,Z7663,Z244⟩,⟨Z1146,Z4632,Z1146,Z1146⟩,⟨(R u45 Z1899 45),(R (R Z5827 u63 63) u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2530 49),(R Z6792 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3593,(R Z7807 u64 64),(R u90 Z499 90)⟩,⟨(R u90 Z1353 90),Z5016,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2051,Z6072,Z2051,Z2051⟩,⟨(R u113 Z2719 113),Z7003,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z702 78),Z3799,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u29 Z1491 29),Z5298,(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨(R u43 Z2225 43),(R Z6348 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2864 u64 64),(R Z7299 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3153 u93 93) u127 127),Z7447,Z87⟩,⟨(R u84 Z1020 84),(R (R Z4357 u22 22) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1782,Z5763,Z1782,Z1782⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6640,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3420,(R Z7687 u64 64),(R u8 Z309 8)⟩,⟨(R u87 Z1189 87),Z4688,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1960,(R Z5850 u124 124),Z1960,Z1960⟩,⟨(R u49 Z2577 49),Z6841,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3639,(R Z7839 u64 64),(R u107 Z545 107)⟩,⟨Z1383,(R Z5039 u124 124),Z1383,Z1383⟩,⟨(R u8 Z2068 8),Z6140,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2764,(R Z7058 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z724,Z3830,Z724,Z724⟩,⟨(R u29 Z1575 29),(R Z5450 u22 22),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z2881,(R Z7330 u16 16),Z2881,Z2881⟩⟩⟩,⟨⟨⟨Z139,Z3207,Z7540,Z139⟩,⟨(R u84 Z1036 84),Z4506,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1847,(R (R Z5782 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2486,(R Z6698 u64 64),Z2486,Z2486⟩⟩,⟨⟨(R u8 Z365 8),Z3493,Z7755,(R u8 Z365 8)⟩,⟨(R u87 Z1231 87),(R (R Z4717 u63 63) u127 127),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z1984,(R (R Z5868 u63 63) u127 127),Z1984,Z1984⟩,⟨Z2628,Z6867,Z2628,Z2628⟩⟩,⟨⟨Z589,Z3677,Z589,Z589⟩,⟨Z1413,(R (R Z5056 u63 63) u127 127),Z1413,Z1413⟩,⟨(R Z2100 u72 72),(R Z6232 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2783,(R Z7144 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z806 78),Z3864,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5494 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u107 Z2277 107),Z6440,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u113 Z2928 113),(R Z7348 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2946,(R Z7354 u16 16),(R u1 Z4 1)⟩,⟨(R u78 Z815 78),Z3875,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1662,(R (R Z5500 u22 22) u124 124),Z1662,Z1662⟩,⟨(R u45 Z2303 45),Z6456,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z156,Z3305,Z7584,Z156⟩,⟨(R u84 Z1041 84),Z4556,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1856,(R (R (R Z5787 u63 63) u124 124) u127 127),Z1856,Z1856⟩,⟨(R u49 Z2499 49),(R Z6715 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z376 8),Z3501,(R Z7768 u64 64),(R u8 Z376 8)⟩,⟨(R u84 Z1240 84),(R (R (R Z4725 u63 63) u124 124) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1989,Z5956,Z1989,Z1989⟩,⟨Z2642,Z6872,Z2642,Z2642⟩⟩,⟨⟨Z602,Z3707,Z602,Z602⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5218 u22 22),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2790,(R Z7162 u64 64),Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 Z2990 90),(R Z7373 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z4114,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5680,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2324 109),Z6536,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3325,Z7646,(R u1 Z211 1)⟩,⟨Z1134,Z4600,Z1134,Z1134⟩,⟨Z1881,(R Z5811 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2519 113),(R Z6769 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3572,(R Z7793 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),(R Z4962 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2029,Z6024,Z2029,Z2029⟩,⟨(R u49 Z2682 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3761,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),Z5275,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2204,Z6298,Z2204,Z2204⟩,⟨Z2841,Z7261,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3074 u64 64),(R (R Z7391 u16 16) u64 64),(R u1 Z45 1)⟩,⟨(R u87 (R u84 Z968 84) 87),Z4240,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1768,Z5700,Z1768,Z1768⟩,⟨(R u109 Z2360 109),(R Z6598 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u78 Z281 78),Z3388,Z7673,(R u78 Z281 78)⟩,⟨(R u87 Z1178 87),Z4644,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1925 109),(R (R Z5834 u63 63) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2551 113),Z6812,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3614,Z7818,(R u90 Z505 90)⟩,⟨(R u90 Z1359 90),Z5023,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2057,Z6096,Z2057,Z2057⟩,⟨Z2734,Z7013,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z711 78),Z3816,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u90 Z1556 90),Z5305,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u107 Z2230 107),Z6368,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2869,(R Z7308 u16 16),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3181 u64 64),(R Z7467 u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),(R (R (R Z4366 u22 22) u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z1802 43),Z5768,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6664,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z343 87),Z3437,(R Z7711 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1194 87),Z4696,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1966,Z5855,Z1966,Z1966⟩,⟨(R u49 Z2590 49),(R Z6847 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3653,(R Z7847 u64 64),(R u107 Z556 107)⟩,⟨Z1389,(R Z5044 u124 124),Z1389,Z1389⟩,⟨Z2080,Z6160,Z2080,Z2080⟩,⟨Z2772,(R Z7064 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z750,Z3843,Z750,Z750⟩,⟨(R u87 Z1606 87),(R (R (R Z5472 u22 22) u63 63) u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u43 Z2247 43),Z6418,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2887,(R Z7335 u16 16),Z2887,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2957,(R Z7359 u16 16),(R u1 Z11 1)⟩,⟨(R Z828 u72 72),Z3881,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1666,(R (R (R Z5505 u22 22) u63 63) u127 127),Z1666,Z1666⟩,⟨(R u45 Z2310 45),Z6468,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z176,(R (R Z3312 u124 124) u127 127),(R Z7604 u64 64),Z176⟩,⟨(R u87 Z1072 87),Z4568,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1863,Z5792,Z1863,Z1863⟩,⟨(R u113 Z2507 113),Z6725,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3519,Z7780,Z406⟩,⟨(R Z1278 u26 26),(R (R Z4730 u63 63) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1993,Z5978,Z1993,Z1993⟩,⟨(R Z2652 u20 20),(R Z6883 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z608,Z3713,Z608,Z608⟩,⟨(R u90 Z1440 90),Z5249,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2155,(R Z6252 u16 16),Z2155,Z2155⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7180 u16 16),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2999,(R Z7377 u16 16),(R u65 Z32 65)⟩,⟨(R u84 Z922 84),(R (R Z4119 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5685,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2328 109),(R Z6565 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3335,Z7655,(R u65 Z226 65)⟩,⟨Z1138,(R Z4612 u124 124),Z1138,Z1138⟩,⟨Z1886,(R (R (R Z5815 u63 63) u124 124) u127 127),Z1886,Z1886⟩,⟨(R u49 Z2523 49),(R Z6773 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3581,Z7798,(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1345 90),Z4997,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2043,Z6044,Z2043,Z2043⟩,⟨(R u49 Z2694 49),(R Z6970 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3765,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5284 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u43 Z2214 43),Z6316,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2847,Z7272,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3078 u64 64),(R (R Z7396 u16 16) u64 64),(R u65 Z65 65)⟩,⟨(R u87 Z979 87),(R (R Z4250 u63 63) u127 127),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1773,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1773,Z1773⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6606,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z292,Z3397,(R Z7677 u64 64),Z292⟩,⟨(R u87 Z1182 87),(R (R Z4648 u63 63) u127 127),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1943,(R Z5840 u124 124),Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6821,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3618,(R Z7826 u64 64),(R u43 Z521 43)⟩,⟨Z1365,(R (R Z5028 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2061,Z6112,Z2061,Z2061⟩,⟨Z2748,(R Z7030 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z717 78),Z3823,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u78 Z1561 78),(R Z5310 u124 124),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u107 Z2235 107),Z6380,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2874,(R (R Z7319 u16 16) u64 64),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3186,(R Z7482 u64 64),(R u65 Z115 65)⟩,⟨(R u84 Z1029 84),Z4480,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u107 Z1819 107),(R (R Z5773 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2479,(R Z6672 u64 64),Z2479,Z2479⟩⟩,⟨⟨(R Z348 u72 72),Z3463,Z7735,(R Z348 u72 72)⟩,⟨(R u87 Z1198 87),Z4704,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1973,(R (R Z5859 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u113 Z2604 113),Z6856,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z565,Z3660,Z565,Z565⟩,⟨Z1399,Z5049,Z1399,Z1399⟩,⟨Z2087,Z6184,Z2087,Z2087⟩,⟨Z2776,Z7109,Z2776,Z2776⟩⟩,⟨⟨Z767,Z3854,Z767,Z767⟩,⟨Z1626,(R Z5483 u22 22),Z1626,Z1626⟩,⟨(R u43 Z2251 43),Z6426,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2891,(R Z7339 u16 16),Z2891,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2968 u26 26),(R Z7365 u16 16),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4064 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1670,Z5664,Z1670,Z1670⟩,⟨(R u109 Z2314 109),Z6476,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u84 Z183 84),(R Z3316 u124 124),Z7612,(R u84 Z183 84)⟩,⟨Z1125,(R Z4578 u124 124),Z1125,Z1125⟩,⟨Z1870,Z5798,Z1870,Z1870⟩,⟨(R u113 Z2511 113),Z6738,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3545,Z7784,(R u65 Z434 65)⟩,⟨(R Z1306 u93 93),Z4932,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2006,Z6000,Z2006,Z2006⟩,⟨(R u84 Z2661 84),Z6895,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,⟨Z1445,(R Z5255 u124 124),Z1445,Z1445⟩,⟨Z2177,(R Z6266 u16 16),Z2177,Z2177⟩,⟨(R u87 Z2817 87),(R Z7201 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z3041 107),(R (R Z7382 u16 16) u64 64),(R u1 Z37 1)⟩,⟨(R u90 Z927 90),Z4208,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1744,Z5691,Z1744,Z1744⟩,⟨(R u45 Z2332 45),Z6576,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3351,Z7660,(R u65 Z233 65)⟩,⟨Z1143,(R (R Z4620 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1890,(R Z5820 u124 124),Z1890,Z1890⟩,⟨(R u49 Z2527 49),Z6783,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3586,Z7803,(R u78 Z496 78)⟩,⟨(R u90 Z1349 90),Z5013,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2048,Z6056,Z2048,Z2048⟩,⟨(R u113 Z2713 113),(R Z6981 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z698 78),Z3793,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u29 Z1481 29),Z5290,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u43 Z2222 43),Z6332,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2856,(R Z7295 u16 16),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 (R u29 Z3125 29) 45),Z7428,(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R Z4354 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1779,Z5759,Z1779,Z1779⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6620,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u8 Z302 8),Z3415,Z7682,(R u8 Z302 8)⟩,⟨(R u87 Z1186 87),Z4678,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1955,(R (R Z5846 u63 63) u127 127),Z1955,Z1955⟩,⟨Z2574,(R Z6838 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u43 Z531 43),Z3633,Z7834,(R u43 Z531 43)⟩,⟨Z1377,(R Z5033 u124 124),Z1377,Z1377⟩,⟨(R u8 Z2065 8),Z6124,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2760 u22 22),(R Z7053 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u78 Z721 78),Z3827,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u78 Z1565 78),(R Z5446 u22 22),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u107 Z2239 107),(R Z6400 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2878,(R Z7324 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3199,Z7535,(R u65 Z125 65)⟩,⟨(R u84 Z1033 84),Z4498,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨Z2483,(R Z6686 u64 64),Z2483,Z2483⟩⟩,⟨⟨(R u8 Z359 8),Z3488,(R Z7747 u64 64),(R u8 Z359 8)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z4712 u124 124),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z1981,(R (R Z5865 u63 63) u127 127),Z1981,Z1981⟩,⟨(R u113 Z2616 113),Z6860,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3672,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1410,(R (R Z5053 u63 63) u127 127),Z1410,Z1410⟩,⟨(R Z2097 u72 72),Z6212,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2780,(R Z7136 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z775,Z3861,Z775,Z775⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5489 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u107 Z2272 107),Z6434,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2916,(R Z7344 u16 16),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2978,(R (R Z7369 u16 16) u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4092,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1674,Z5670,Z1674,Z1674⟩,⟨(R u109 Z2320 109),(R Z6490 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3321,(R Z7631 u64 64),(R u1 Z195 1)⟩,⟨Z1130,(R (R Z4586 u63 63) u127 127),Z1130,Z1130⟩,⟨Z1877,(R (R Z5806 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u113 Z2515 113),(R Z6764 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3553,Z7789,Z455⟩,⟨(R u90 Z1337 90),(R Z4954 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2020,Z6008,Z2020,Z2020⟩,⟨(R u84 Z2670 84),(R Z6918 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z617,Z3756,Z617,Z617⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5270,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2196,(R Z6284 u16 16),Z2196,Z2196⟩,⟨(R u87 Z2829 87),Z7209,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3061,(R Z7386 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z4220,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1749,(R Z5695 u124 124),Z1749,Z1749⟩,⟨(R u109 Z2356 109),Z6586,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3375,Z7664,Z247⟩,⟨Z1147,Z4636,Z1147,Z1147⟩,⟨(R u45 Z1904 45),Z5828,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2531 49),Z6796,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3598,(R Z7811 u64 64),(R u90 Z501 90)⟩,⟨(R u90 Z1354 90),(R Z5018 u124 124),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2052,Z6076,Z2052,Z2052⟩,⟨(R u113 Z2720 113),Z7005,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z705 78),Z3800,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u29 Z1492 29),(R Z5300 u124 124),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u107 Z2226 107),Z6350,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2865 u64 64),(R Z7301 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3158,(R Z7452 u64 64),Z88⟩,⟨(R u84 Z1021 84),(R (R Z4358 u22 22) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1784,Z5764,Z1784,Z1784⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6648,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z326 u23 23),Z3432,(R Z7696 u64 64),(R Z326 u23 23)⟩,⟨(R u87 Z1190 87),(R (R Z4689 u63 63) u127 127),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1961,(R (R (R Z5851 u63 63) u124 124) u127 127),Z1961,Z1961⟩,⟨(R u49 Z2578 49),Z6842,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3641,(R Z7841 u64 64),(R u107 Z547 107)⟩,⟨Z1384,Z5040,Z1384,Z1384⟩,⟨(R u8 Z2069 8),Z6144,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2768,(R Z7059 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R Z746 u16 16),Z3831,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,(R (R Z5451 u22 22) u124 124),Z1578,Z1578⟩,⟨(R u43 Z2243 43),Z6410,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2882,(R (R Z7331 u16 16) u64 64),Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z141,Z3208,(R Z7551 u64 64),Z141⟩,⟨(R u84 Z1037 84),Z4508,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1849,(R Z5783 u124 124),Z1849,Z1849⟩,⟨(R u49 Z2490 49),(R Z6700 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3495,(R Z7758 u64 64),(R u8 Z366 8)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (R Z4718 u63 63) u127 127),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z1985,(R (R (R Z5870 u63 63) u124 124) u127 127),Z1985,Z1985⟩,⟨Z2633,(R Z6868 u64 64),Z2633,Z2633⟩⟩,⟨⟨(R Z590 u16 16),Z3680,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,(R Z5210 u22 22),Z1419,Z1419⟩,⟨(R Z2101 u72 72),(R Z6234 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2784,Z7146,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z807 78),Z3866,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1657,(R Z5495 u22 22),Z1657,Z1657⟩,⟨(R Z2294 u124 124),Z6442,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u113 Z2930 113),(R Z7349 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2947,(R Z7355 u16 16),(R u1 Z5 1)⟩,⟨(R u78 Z816 78),Z3876,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1663,(R Z5501 u22 22),Z1663,Z1663⟩,⟨(R u45 Z2306 45),Z6460,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3306,(R Z7587 u64 64),(R u8 Z159 8)⟩,⟨Z1042,Z4558,Z1042,Z1042⟩,⟨Z1858,(R (R Z5788 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u49 Z2500 49),Z6719,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3505,Z7772,(R (R u8 Z377 8) u16 16)⟩,⟨Z1242,(R (R (R Z4726 u63 63) u124 124) u127 127),Z1242,Z1242⟩,⟨Z1990,Z5960,Z1990,Z1990⟩,⟨Z2645,(R Z6873 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z603,Z3708,Z603,Z603⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z5219 u22 22) u124 124),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2793,(R Z7166 u64 64),Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z2991 90),(R Z7374 u16 16),(R u65 Z28 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z4116,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5681,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2325 109),Z6540,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3326,Z7648,(R u1 Z213 1)⟩,⟨Z1135,Z4604,Z1135,Z1135⟩,⟨Z1882,Z5812,Z1882,Z1882⟩,⟨(R u113 Z2520 113),(R Z6770 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3574,(R Z7795 u64 64),(R Z481 u14 14)⟩,⟨(R u90 Z1342 90),(R (R Z4963 u22 22) u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2032,Z6032,Z2032,Z2032⟩,⟨(R u49 Z2686 49),Z6938,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3762,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2206,Z6300,Z2206,Z2206⟩,⟨Z2843,(R Z7264 u64 64),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3075 u64 64),(R Z7392 u16 16),(R u65 Z62 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z4244 u124 124),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1770,(R (R Z5701 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u109 Z2361 109),(R Z6599 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u78 Z282 78),Z3392,Z7674,(R u78 Z282 78)⟩,⟨(R u87 Z1179 87),(R (R Z4645 u63 63) u127 127),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1930 109),(R Z5835 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2552 113),(R Z6817 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3615,Z7819,Z512⟩,⟨Z1360,Z5024,Z1360,Z1360⟩,⟨(R u8 Z2058 8),(R Z6098 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2737,(R Z7015 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u78 Z712 78),Z3817,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R Z5306 u63 63) u127 127),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u107 Z2232 107),Z6372,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2870,(R Z7311 u16 16),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3182 u64 64),Z7468,(R u1 Z101 1)⟩,⟨(R u84 Z1026 84),(R (R (R Z4367 u22 22) u63 63) u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1807,Z5769,Z1807,Z1807⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6669 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z344,Z3439,(R Z7717 u64 64),Z344⟩,⟨(R u87 Z1195 87),(R Z4698 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1967,(R (R Z5856 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u49 Z2591 49),Z6850,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3654,(R Z7848 u64 64),(R u107 Z557 107)⟩,⟨Z1390,(R (R Z5046 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2081,(R Z6166 u64 64),Z2081,Z2081⟩,⟨Z2773,(R Z7065 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z755,Z3847,Z755,Z755⟩,⟨(R u87 Z1615 87),(R Z5473 u22 22),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u43 Z2248 43),Z6420,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2888,(R Z7336 u16 16),Z2888,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2958,(R (R Z7361 u16 16) u64 64),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1667,(R (R (R (R Z5507 u22 22) u63 63) u124 124) u127 127),Z1667,Z1667⟩,⟨(R u45 Z2311 45),Z6469,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z3313 u124 124) u127 127),Z7606,(R u84 Z177 84)⟩,⟨(R Z1093 u93 93),Z4572,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1864,Z5794,Z1864,Z1864⟩,⟨(R u113 Z2508 113),(R Z6730 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3521,(R Z7781 u64 64),(R u1 Z408 1)⟩,⟨(R u90 Z1283 90),(R (R Z4732 u63 63) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1994,Z5980,Z1994,Z1994⟩,⟨(R Z2653 u20 20),(R Z6885 u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z609,Z3715,Z609,Z609⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5251,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2174,(R Z6256 u16 16),Z2174,Z2174⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z7182 u16 16),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z3002 43),(R Z7378 u16 16),(R u65 Z34 65)⟩,⟨(R u90 (R u84 Z923 84) 90),(R (R Z4120 u63 63) u127 127),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5686 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2329,(R Z6567 u64 64),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3337,Z7656,(R u65 Z227 65)⟩,⟨Z1140,Z4614,Z1140,Z1140⟩,⟨Z1887,(R (R Z5816 u63 63) u127 127),Z1887,Z1887⟩,⟨(R u49 Z2524 49),(R Z6775 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3582,Z7799,(R u78 Z486 78)⟩,⟨(R u90 Z1346 90),Z4998,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨(R u49 Z2700 49),Z6973,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3767,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1474 29),Z5285,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u43 Z2216 43),Z6320,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2850,(R Z7277 u64 64),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3105,(R (R Z7397 u16 16) u64 64),(R u65 Z66 65)⟩,⟨(R u87 Z980 87),(R (R Z4251 u63 63) u127 127),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1774,(R (R Z5707 u63 63) u127 127),Z1774,Z1774⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6608,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u78 Z293 78),Z3399,Z7678,(R u78 Z293 78)⟩,⟨(R u87 Z1183 87),(R (R Z4669 u63 63) u127 127),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1946,(R (R Z5842 u63 63) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2556 113),Z6823,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3619,(R Z7829 u64 64),(R u43 Z522 43)⟩,⟨Z1368,Z5029,Z1368,Z1368⟩,⟨(R u8 Z2062 8),Z6116,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2756 u22 22),(R Z7033 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u78 Z718 78),Z3824,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R (R Z5311 u63 63) u124 124) u127 127),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u107 Z2236 107),Z6384,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2875,(R Z7320 u16 16),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3188,(R Z7488 u64 64),(R u65 Z116 65)⟩,⟨(R u84 Z1030 84),Z4484,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u107 Z1827 107),Z5774,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2480,Z6676,Z2480,Z2480⟩⟩,⟨⟨(R u8 Z354 8),Z3464,Z7737,(R u8 Z354 8)⟩,⟨(R u87 Z1199 87),(R (R Z4706 u63 63) u127 127),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1975,(R Z5860 u124 124),Z1975,Z1975⟩,⟨(R u113 Z2605 113),Z6857,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z568,Z3668,Z568,Z568⟩,⟨Z1401,(R (R Z5050 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2089,Z6188,Z2089,Z2089⟩,⟨Z2777,Z7112,Z2777,Z2777⟩⟩,⟨⟨Z772,Z3858,Z772,Z772⟩,⟨Z1627,(R Z5484 u22 22),Z1627,Z1627⟩,⟨(R u43 Z2252 43),Z6428,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2892,(R Z7340 u16 16),Z2892,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2970 u26 26),(R Z7366 u16 16),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4084,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1671,Z5666,Z1671,Z1671⟩,⟨(R u109 Z2315 109),Z6480,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3317,(R Z7617 u64 64),(R u84 Z187 84)⟩,⟨Z1127,(R Z4580 u124 124),Z1127,Z1127⟩,⟨Z1874,(R (R Z5801 u63 63) u127 127),Z1874,Z1874⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3546,(R Z7786 u64 64),(R u65 Z440 65)⟩,⟨(R u90 Z1334 90),(R Z4934 u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2008,Z6005,Z2008,Z2008⟩,⟨(R u84 Z2664 84),(R Z6900 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z614,Z3735,Z614,Z614⟩,⟨(R u84 Z1447 84),Z5256,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2178,(R Z6270 u16 16),Z2178,Z2178⟩,⟨Z2819,Z7203,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3045 107),(R Z7383 u16 16),(R u1 Z38 1)⟩,⟨Z936,Z4213,Z936,Z936⟩,⟨Z1745,(R (R Z5692 u63 63) u127 127),Z1745,Z1745⟩,⟨(R u45 Z2334 45),Z6578,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3357,Z7661,(R u65 Z237 65)⟩,⟨Z1144,Z4628,Z1144,Z1144⟩,⟨(R u45 Z1892 45),Z5821,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2528 49),Z6785,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3589,Z7804,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1350 90),Z5014,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2049,Z6064,Z2049,Z2049⟩,⟨(R u113 Z2714 113),(R Z6991 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z699 78),Z3794,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u29 Z1489 29),(R (R Z5291 u63 63) u127 127),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u43 Z2223 43),Z6336,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2859,(R Z7296 u16 16),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3137 109),Z7430,(R u65 Z70 65)⟩,⟨(R u84 Z1018 84),(R Z4355 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1780,(R (R Z5760 u63 63) u127 127),Z1780,Z1780⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6628 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u8 Z305 8),Z3417,(R Z7684 u64 64),(R u8 Z305 8)⟩,⟨(R u87 Z1187 87),Z4680,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1956,(R Z5847 u124 124),Z1956,Z1956⟩,⟨Z2575,Z6839,Z2575,Z2575⟩⟩,⟨⟨(R u43 Z532 43),Z3635,(R Z7836 u64 64),(R u43 Z532 43)⟩,⟨Z1381,Z5034,Z1381,Z1381⟩,⟨Z2066,Z6132,Z2066,Z2066⟩,⟨Z2762,(R Z7056 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z722 78),Z3828,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1572,(R Z5447 u22 22),Z1572,Z1572⟩,⟨(R u107 Z2240 107),Z6402,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2879,(R Z7326 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3202,(R Z7538 u64 64),(R u65 Z126 65)⟩,⟨(R u84 Z1034 84),Z4500,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,(R (R Z5778 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2484,Z6692,Z2484,Z2484⟩⟩,⟨⟨(R u8 Z360 8),Z3489,Z7748,(R u8 Z360 8)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z4714,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z1982,(R Z5866 u124 124),Z1982,Z1982⟩,⟨(R u113 Z2617 113),(R Z6862 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3674,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1411,(R Z5054 u124 124),Z1411,Z1411⟩,⟨(R Z2098 u72 72),Z6216,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2781,Z7139,Z2781,Z2781⟩⟩,⟨⟨Z776,Z3862,Z776,Z776⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5491 u22 22) u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u107 Z2273 107),Z6436,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u113 Z2921 113),(R Z7345 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z2979 90),(R Z7370 u16 16),(R u65 Z24 65)⟩,⟨Z883,Z4100,Z883,Z883⟩,⟨Z1675,(R (R Z5671 u63 63) u127 127),Z1675,Z1675⟩,⟨(R u109 Z2321 109),(R Z6492 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3322,(R Z7632 u64 64),(R u1 Z200 1)⟩,⟨Z1131,(R (R Z4588 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1878,Z5807,Z1878,Z1878⟩,⟨(R u113 Z2516 113),(R Z6765 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3555,(R Z7790 u64 64),Z459⟩,⟨(R u90 Z1338 90),(R Z4958 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2021,Z6012,Z2021,Z2021⟩,⟨(R u84 Z2673 84),(R Z6920 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,⟨(R u84 Z1456 84),Z5271,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2201,(R (R Z6289 u16 16) u64 64),Z2201,Z2201⟩,⟨(R u87 Z2832 87),(R Z7214 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3067,(R (R Z7387 u16 16) u64 64),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),Z4224,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨(R u109 Z2357 109),Z6588,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3378,(R Z7666 u64 64),(R u8 Z251 8)⟩,⟨(R u87 Z1175 87),(R Z4638 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1913,Z5830,Z1913,Z1913⟩,⟨(R u49 Z2532 49),Z6798,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3599,(R Z7814 u64 64),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1355 90),Z5019,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u8 Z2053 8),Z6080,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u113 Z2725 113),(R Z7008 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z708 78),Z3810,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1519,Z5301,Z1519,Z1519⟩,⟨(R u107 Z2227 107),Z6352,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2866 u64 64),(R Z7302 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3176,Z7457,(R u1 Z89 1)⟩,⟨(R u84 Z1022 84),(R (R Z4359 u22 22) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u43 Z1789 43),(R Z5765 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2435,(R Z6650 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u87 Z340 87),Z3433,Z7701,(R u87 Z340 87)⟩,⟨(R u87 Z1191 87),(R (R Z4690 u63 63) u127 127),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1962,(R (R Z5852 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u49 Z2579 49),Z6844,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3649,(R Z7842 u64 64),(R u107 Z548 107)⟩,⟨Z1385,(R (R Z5041 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2076,Z6148,Z2076,Z2076⟩,⟨Z2769,(R Z7060 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z747 u16 16),Z3832,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1584 29),(R Z5452 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u43 Z2244 43),Z6412,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2883,(R Z7332 u16 16),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3209,(R Z7556 u64 64),(R u8 Z146 8)⟩,⟨(R u84 Z1038 84),(R (R Z4509 u63 63) u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1850,Z5784,Z1850,Z1850⟩,⟨(R u49 Z2491 49),(R Z6708 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3496,(R Z7762 u64 64),(R u8 Z369 8)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R (R Z4720 u63 63) u127 127),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z1986,(R (R Z5871 u63 63) u127 127),Z1986,Z1986⟩,⟨Z2636,Z6869,Z2636,Z2636⟩⟩,⟨⟨(R Z591 u16 16),Z3683,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1420,(R Z5213 u22 22),Z1420,Z1420⟩,⟨Z2102,(R Z6236 u16 16),Z2102,Z2102⟩,⟨Z2785,(R Z7151 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z809,Z3868,Z809,Z809⟩,⟨Z1658,(R (R Z5496 u22 22) u124 124),Z1658,Z1658⟩,⟨(R u45 Z2299 45),Z6444,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2934 113),(R Z7351 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2949,(R Z7356 u16 16),(R u1 Z8 1)⟩,⟨(R u78 Z819 78),Z3878,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1664,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1664,Z1664⟩,⟨(R u45 Z2308 45),Z6464,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3310,(R Z7596 u64 64),(R Z165 u20 20)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4560,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1859,Z5789,Z1859,Z1859⟩,⟨(R u49 Z2505 49),Z6721,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3506,(R Z7775 u64 64),(R (R u8 Z378 8) u16 16)⟩,⟨(R u84 Z1245 84),(R (R (R Z4727 u63 63) u124 124) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1991,Z5964,Z1991,Z1991⟩,⟨(R Z2650 u20 20),(R Z6877 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z604,Z3710,Z604,Z604⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R (R Z5221 u22 22) u63 63) u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6246 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z7169 u64 64),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u90 Z2992 90),(R Z7375 u16 16),(R u65 Z29 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z4117 u63 63) u127 127),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5682,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2326 109),Z6548,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3327,(R Z7651 u64 64),(R u65 Z221 65)⟩,⟨Z1136,Z4608,Z1136,Z1136⟩,⟨Z1884,(R (R Z5813 u63 63) u127 127),Z1884,Z1884⟩,⟨(R u113 Z2521 113),(R Z6771 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3575,(R Z7796 u64 64),(R Z483 u26 26)⟩,⟨(R u90 Z1343 90),(R (R (R Z4965 u22 22) u63 63) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2035,Z6036,Z2035,Z2035⟩,⟨(R u49 Z2687 49),(R Z6945 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3763,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1471 29),(R Z5282 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u43 Z2212 43),Z6304,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2844,Z7266,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3076,(R Z7393 u16 16),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z4246,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1771,Z5703,Z1771,Z1771⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6600 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u78 Z290 78),Z3394,Z7675,(R u78 Z290 78)⟩,⟨(R u87 Z1180 87),(R (R Z4646 u63 63) u127 127),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1931 109),(R (R (R Z5836 u63 63) u124 124) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2553 113),Z6819,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3616,(R Z7822 u64 64),(R u43 Z516 43)⟩,⟨Z1361,Z5025,Z1361,Z1361⟩,⟨(R u8 Z2059 8),(R Z6100 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2742,(R Z7021 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z714 78),Z3818,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u78 Z1559 78),Z5308,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2233 107),Z6376,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2871,(R Z7314 u16 16),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3184 u64 64),(R Z7473 u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z4368 u22 22) u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u107 Z1815 107),(R Z5771 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6670 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z345 87),Z3460,(R Z7722 u64 64),(R u87 Z345 87)⟩,⟨(R u87 Z1196 87),(R Z4700 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1969,(R Z5857 u124 124),Z1969,Z1969⟩,⟨(R u113 Z2602 113),Z6852,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3656,(R Z7850 u64 64),(R u107 Z558 107)⟩,⟨Z1397,Z5047,Z1397,Z1397⟩,⟨Z2083,(R Z6168 u64 64),Z2083,Z2083⟩,⟨Z2774,(R (R Z7067 u16 16) u64 64),Z2774,Z2774⟩⟩,⟨⟨Z756,Z3848,Z756,Z756⟩,⟨(R (R Z1621 u93 93) u127 127),(R (R Z5478 u22 22) u124 124),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u43 Z2249 43),Z6422,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2889,(R Z7337 u16 16),Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2960,(R Z7362 u16 16),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z3970 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1668,(R (R (R Z5508 u22 22) u63 63) u127 127),Z1668,Z1668⟩,⟨(R u45 Z2312 45),Z6470,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3314 u127 127),Z7608,(R u84 Z181 84)⟩,⟨Z1122,Z4574,Z1122,Z1122⟩,⟨Z1866,(R (R Z5795 u63 63) u127 127),Z1866,Z1866⟩,⟨(R u113 Z2509 113),(R Z6732 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3524,Z7782,(R u1 Z411 1)⟩,⟨(R u90 Z1284 90),(R Z4922 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1995,Z5984,Z1995,Z1995⟩,⟨(R Z2654 u20 20),Z6889,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z611,Z3716,Z611,Z611⟩,⟨(R u90 Z1442 90),Z5252,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2175,(R Z6260 u16 16),Z2175,Z2175⟩,⟨(R (R Z2813 u23 23) u63 63),(R (R Z7187 u16 16) u64 64),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨Z35,(R u43 Z3007 43),(R Z7379 u16 16),Z35⟩,⟨(R u90 (R u84 Z924 84) 90),(R Z4196 u22 22),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1731,Z5687,Z1731,Z1731⟩,⟨(R u45 Z2330 45),(R Z6568 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3339,Z7657,(R u65 Z231 65)⟩,⟨Z1141,Z4616,Z1141,Z1141⟩,⟨Z1888,Z5818,Z1888,Z1888⟩,⟨(R u49 Z2525 49),(R Z6776 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3583,Z7800,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1347 90),(R Z4999 u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2046,Z6050,Z2046,Z2046⟩,⟨(R u113 Z2708 113),Z6974,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3773,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1475 29),Z5288,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u43 Z2217 43),Z6326,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2852,(R Z7282 u64 64),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3115 29) 45),(R Z7422 u64 64),(R u65 Z67 65)⟩,⟨Z982,(R (R Z4252 u63 63) u127 127),Z982,Z982⟩,⟨Z1775,Z5755,Z1775,Z1775⟩,⟨Z2382,Z6612,Z2382,Z2382⟩⟩,⟨⟨(R Z296 u72 72),Z3412,Z7679,(R Z296 u72 72)⟩,⟨(R u87 Z1184 87),(R (R Z4672 u63 63) u127 127),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1949,Z5843,Z1949,Z1949⟩,⟨(R u113 Z2557 113),(R Z6828 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3620,(R Z7832 u64 64),(R u43 Z525 43)⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨Z2063,Z6118,Z2063,Z2063⟩,⟨(R Z2757 u22 22),(R Z7035 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 Z719 78),Z3825,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u90 Z1563 90),(R (R Z5312 u63 63) u127 127),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u107 Z2237 107),Z6388,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2876,(R Z7321 u16 16),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3189,Z7506,(R u65 Z117 65)⟩,⟨(R u84 Z1031 84),Z4496,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1828 107),Z5775,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2481,Z6680,Z2481,Z2481⟩⟩,⟨⟨(R u8 Z356 8),Z3465,(R Z7740 u64 64),(R u8 Z356 8)⟩,⟨Z1201,(R (R Z4708 u63 63) u127 127),Z1201,Z1201⟩,⟨Z1976,(R (R (R Z5861 u63 63) u124 124) u127 127),Z1976,Z1976⟩,⟨(R u113 Z2612 113),Z6858,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z573,Z3670,Z573,Z573⟩,⟨Z1407,(R Z5051 u124 124),Z1407,Z1407⟩,⟨Z2092,Z6204,Z2092,Z2092⟩,⟨Z2778,(R Z7117 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z773,Z3859,Z773,Z773⟩,⟨Z1630,(R (R Z5485 u22 22) u124 124),Z1630,Z1630⟩,⟨(R u107 Z2269 107),Z6430,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2893,(R Z7341 u16 16),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2971 u26 26),(R Z7367 u16 16),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4088,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1672,Z5667,Z1672,Z1672⟩,⟨(R u109 Z2316 109),Z6484,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3318,(R Z7622 u64 64),(R Z189 u72 72)⟩,⟨Z1128,Z4582,Z1128,Z1128⟩,⟨Z1875,Z5803,Z1875,Z1875⟩,⟨(R u113 Z2513 113),(R Z6747 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3547,Z7787,(R u65 Z446 65)⟩,⟨(R u90 Z1335 90),Z4935,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2017,Z6006,Z2017,Z2017⟩,⟨Z2666,Z6909,Z2666,Z2666⟩⟩,⟨⟨Z615,Z3737,Z615,Z615⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5257 u63 63) u127 127),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2179,(R Z6272 u16 16),Z2179,Z2179⟩,⟨(R u87 Z2820 87),Z7205,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3047 u124 124) u127 127),(R Z7384 u16 16),(R u1 Z39 1)⟩,⟨(R (R Z957 u20 20) u23 23),Z4214,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1746,Z5693,Z1746,Z1746⟩,⟨(R u45 Z2335 45),Z6580,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3359,Z7662,(R u65 Z239 65)⟩,⟨Z1145,Z4630,Z1145,Z1145⟩,⟨(R u45 Z1898 45),(R (R Z5822 u63 63) u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2529 49),Z6787,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z498 78),Z3591,Z7805,(R u78 Z498 78)⟩,⟨(R u90 Z1351 90),Z5015,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2050,Z6070,Z2050,Z2050⟩,⟨(R u113 Z2718 113),(R Z7000 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z700 78),Z3795,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u29 Z1490 29),(R (R Z5297 u63 63) u127 127),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u43 Z2224 43),Z6340,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2861 u64 64),(R Z7298 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z3139 109),(R Z7433 u64 64),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),(R Z4356 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1781,Z5761,Z1781,Z1781⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6630,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u8 Z307 8),Z3418,(R Z7686 u64 64),(R u8 Z307 8)⟩,⟨(R u87 Z1188 87),(R Z4684 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1959,(R (R Z5849 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u49 Z2576 49),Z6840,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3637,Z7837,(R u107 Z542 107)⟩,⟨Z1382,(R (R Z5035 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u8 Z2067 8),Z6136,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2763,(R Z7057 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z723 78),Z3829,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u29 Z1573 29),(R Z5449 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u107 Z2241 107),Z6404,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2880,(R Z7327 u16 16),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3206,Z7539,(R u65 Z127 65)⟩,⟨(R u84 Z1035 84),(R Z4504 u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1840,(R Z5780 u124 124),Z1840,Z1840⟩,⟨Z2485,Z6696,Z2485,Z2485⟩⟩,⟨⟨(R u8 Z363 8),Z3491,(R Z7753 u64 64),(R u8 Z363 8)⟩,⟨(R u87 Z1229 87),Z4716,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1983,(R (R (R Z5867 u63 63) u124 124) u127 127),Z1983,Z1983⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨(R Z588 u16 16),Z3675,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1412,(R (R (R Z5055 u63 63) u124 124) u127 127),Z1412,Z1412⟩,⟨(R Z2099 u72 72),Z6220,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2782,Z7141,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z804 78),Z3863,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5493 u22 22) u63 63) u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u107 Z2275 107),Z6438,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u113 Z2924 113),(R Z7347 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z2982 90),(R Z7371 u16 16),(R u65 Z25 65)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4110 u124 124),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1677,Z5676,Z1677,Z1677⟩,⟨(R u109 Z2322 109),Z6508,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3323,Z7637,(R u1 Z206 1)⟩,⟨Z1132,Z4592,Z1132,Z1132⟩,⟨Z1879,Z5809,Z1879,Z1879⟩,⟨(R u113 Z2517 113),(R Z6767 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z463,Z3557,Z7791,Z463⟩,⟨(R u90 Z1339 90),(R Z4960 u22 22),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2025,Z6016,Z2025,Z2025⟩,⟨(R Z2675 u124 124),(R Z6926 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u45 Z631 45),Z3759,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u29 Z1467 29),Z5272,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨Z2202,(R (R Z6292 u16 16) u64 64),Z2202,Z2202⟩,⟨(R Z2834 u127 127),Z7232,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3068,(R Z7388 u16 16),(R u1 Z43 1)⟩,⟨(R Z962 u23 23),Z4232,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1755,(R (R Z5697 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u109 Z2358 109),Z6592,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z260 8),Z3380,Z7667,(R u8 Z260 8)⟩,⟨(R u87 Z1176 87),(R Z4640 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u109 Z1918 109),(R (R Z5831 u63 63) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2549 113),Z6800,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3601,(R Z7816 u64 64),(R u78 Z503 78)⟩,⟨(R u90 Z1356 90),(R (R Z5020 u63 63) u127 127),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2054,Z6084,Z2054,Z2054⟩,⟨(R u113 Z2726 113),Z7009,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z709 78),Z3811,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u29 Z1523 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u107 Z2228 107),Z6356,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2867,(R Z7303 u16 16),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3179 u64 64),(R Z7460 u64 64),(R u1 Z91 1)⟩,⟨(R u84 Z1023 84),(R (R Z4360 u22 22) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u43 Z1792 43),Z5766,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2456 u64 64),Z6660,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z341,Z3434,(R Z7704 u64 64),Z341⟩,⟨(R u87 Z1192 87),(R (R Z4691 u63 63) u127 127),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1964,Z5853,Z1964,Z1964⟩,⟨(R u49 Z2587 49),Z6845,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3651,Z7843,(R u107 Z551 107)⟩,⟨Z1387,Z5042,Z1387,Z1387⟩,⟨Z2077,Z6152,Z2077,Z2077⟩,⟨Z2770,(R Z7062 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z748 u16 16),Z3833,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1603 87),(R (R (R Z5453 u22 22) u63 63) u127 127),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u43 Z2245 43),Z6414,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2885,(R Z7333 u16 16),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3210,Z7572,(R u8 Z152 8)⟩,⟨(R u84 Z1039 84),(R (R Z4510 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1851,(R (R Z5785 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u49 Z2495 49),(R Z6712 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3498,(R Z7765 u64 64),(R u8 Z372 8)⟩,⟨(R u87 Z1236 87),(R Z4722 u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1987,(R (R (R Z5872 u63 63) u124 124) u127 127),Z1987,Z1987⟩,⟨Z2639,Z6870,Z2639,Z2639⟩⟩,⟨⟨Z592,Z3684,Z592,Z592⟩,⟨Z1423,(R Z5214 u22 22),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6238 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2786,(R Z7157 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z810,Z3873,Z810,Z810⟩,⟨Z1660,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1660,Z1660⟩,⟨(R u45 Z2300 45),(R Z6446 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2937 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42671 ok42671)
