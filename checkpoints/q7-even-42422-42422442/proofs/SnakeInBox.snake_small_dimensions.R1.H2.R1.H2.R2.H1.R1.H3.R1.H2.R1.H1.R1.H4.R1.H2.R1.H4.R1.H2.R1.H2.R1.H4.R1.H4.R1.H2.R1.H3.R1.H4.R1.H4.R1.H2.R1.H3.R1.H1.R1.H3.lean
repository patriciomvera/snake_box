import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s15820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 950373881590972452) (lf 57349) (lf 57349)) (node (lf 12013838485) (lf 8560226103384309628990) (lf 12013838485) (lf 12013838485)) (lf 1876069) (lf 3391835)) (node (node (lf 1171471) (lf 1071931485487333384) (lf 1171471) (lf 1171471)) (lf 1614019) (lf 1135037413930598572) (lf 113262784528448)) (node (node (lf 1315075282931302404) (lf 882786895388966932) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1712209) (lf 16577880243) (lf 113254932774936)) (node (node (lf 1062946280693907620) (lf 7674728333653995716650) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 761931) (lf 70926084087873) (lf 1080966172667019322))) (node (node (node (lf 1335435) (lf 1098994318964588586) (lf 1335435) (lf 1335435)) (node (lf 105015911276715) (lf 9445804950002544263272) (lf 105015911276715) (lf 105015911276715)) (lf 16443547845) (lf 3457393)) (node (node (lf 663567) (lf 9445777875628221857800) (lf 663567) (lf 663567)) (lf 13893181639) (lf 1080995317913600174) (lf 1008922877850550356)) (node (node (lf 1035923583015338118) (lf 8707655926492527198244) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 123709085573321) (lf 13872528070710259417176) (lf 95661806960670)) (node (node (lf 61027123585063) (lf 1153018270220517424) (lf 61027123585063) (lf 61027123585063)) (lf 2056347) (lf 3178789) (lf 8456339520))) (node (node (node (lf 13221666949) (lf 1153044112905076798) (lf 13221666949) (lf 13221666949)) (lf 1423205656265465900) (lf 1080992019110461640) (lf 3383707)) (node (node (lf 14295408773) (lf 792711603769704462) (lf 14295408773) (lf 14295408773)) (lf 114912455598217) (lf 70926084186161) (lf 5100519448)) (node (node (lf 90067113590792198824411146) (lf 8781713118765142343716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 102762974726248130400632900) (lf 114852675792889672121417788) (lf 116553870213150)) (node (node (lf 105015105904783) (lf 9003074054247129382960) (lf 105015105904783) (lf 105015105904783)) (lf 1843423) (lf 3522863) (lf 1080973869248512072))) (node (node (node (lf 13490004101) (lf 6494019600652427411464) (lf 13490004101) (lf 13490004101)) (lf 69823216672799) (lf 62129722662989) (lf 107214866432030)) (node (node (lf 253977) (lf 8707800029585975410702) (lf 253977) (lf 253977)) (lf 12249124497688531386436) (lf 132507057856689) (lf 95665967710232)) (node (node (lf 59926672416811) (lf 8560081977201117233194) (lf 59926672416811) (lf 59926672416811)) (lf 2023641) (lf 70927023841377) (lf 131949851967518)) (node (node (lf 4362477613) (lf 1071964470836232252) (lf 4362477613) (lf 4362477613)) (lf 106994141370981130044981282) (lf 3424585) (lf 116007604027400)))) (node (node (node (node (lf 155659) (lf 950352991003951142) (lf 155659) (lf 155659)) (node (lf 2007189) (lf 9445777905315035807806) (lf 2007189) (lf 2007189)) (lf 7047258149) (lf 3473761)) (node (node (lf 81605370723245044522893318) (lf 7674701293364533772296) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 46734412161093) (lf 69826572574767) (lf 131954482479168)) (node (node (lf 10773348923200854310916) (lf 747687702123823140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5436465225) (lf 13724936103172250681444) (lf 138546787221528)) (node (node (lf 26941189349391) (lf 8781713122063677227050) (lf 26941189349391) (lf 26941189349391)) (lf 1810643) (lf 141304157569248) (lf 1080966173606936634))) (node (node (node (lf 1089541) (lf 1004407182319927344) (lf 1089541) (lf 1089541)) (lf 138001260109995) (lf 7449927719) (lf 3309941)) (node (node (lf 5436219401) (lf 6272631653468280750094) (lf 5436219401) (lf 5436219401)) (lf 13893165191) (lf 62129856946281) (lf 1135030264486920288)) (node (node (lf 1368201) (lf 936838887815741476) (lf 1368201) (lf 1368201)) (lf 123159329751240) (lf 16980599027) (lf 102258474139678)) (node (node (lf 105015240155307) (lf 8781505959779352690736) (lf 105015240155307) (lf 105015240155307)) (lf 6241820749) (lf 3309861) (lf 116556688949312))) (node (node (node (lf 2617434119) (lf 8781289765007005958152) (lf 2617434119) (lf 2617434119)) (lf 35738356244511) (lf 7181262891) (lf 3506559)) (node (node (lf 3959676955) (lf 9002803819577788989454) (lf 3959676955) (lf 3959676955)) (lf 8560226109437932765320) (lf 111225898279995991998988336) (lf 131948911771672)) (node (node (lf 90068884532267569981440010) (lf 7010555472807673069606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9003002018649834406084) (lf 1153060609606975724) (lf 138546787123230)) (node (node (lf 131404458746023) (lf 8560145031993947045938) (lf 131404458746023) (lf 131404458746023)) (lf 141302345474257) (lf 3195187) (lf 1080987063388209228))) (node (node (node (lf 1171595) (lf 8707628889501600137224) (lf 1171595) (lf 1171595)) (lf 1564858) (lf 110016824881924623630630956) (lf 13086752798)) (node (node (lf 6510092319) (lf 9003074035555431710734) (lf 6510092319) (lf 6510092319)) (lf 100948774286038799349235726) (lf 141303419314353) (lf 102259682131992)) (node (node (lf 33538393350181) (lf 855777391849996330) (lf 33538393350181) (lf 33538393350181)) (lf 9076798002143725928598) (lf 70927023808577) (lf 927837185984954414)) (node (node (lf 11879702701) (lf 1071971067906097212) (lf 11879702701) (lf 11879702701)) (lf 1876163) (lf 3457357) (lf 1004417075240370184)))) (node (node (node (node (lf 1204357) (lf 116009885728810) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 9445669822222513602628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7852564517) (lf 3178857)) (node (node (lf 113259295359110) (lf 9445588724443871952904) (lf 113259295359110) (lf 113259295359110)) (lf 1026937276696404162) (lf 132507192090831) (lf 954873085252239432)) (node (node (lf 15369347237) (lf 7674611236765148987428) (lf 15369347237) (lf 15369347237)) (lf 53331750395977) (lf 16980549845) (lf 1080987063388209176)) (node (node (lf 61026184060967) (lf 8707664940288851722288) (lf 61026184060967) (lf 61026184060967)) (lf 1827019) (lf 3318163) (lf 1080973869248479296))) (node (node (node (lf 4630683653) (lf 122608297689148) (lf 4630683653) (lf 4630683653)) (lf 1126004372998013082) (lf 1908841) (lf 3424633)) (node (node (lf 1220629) (lf 8707601871202370748430) (lf 1220629) (lf 1220629)) (lf 57729259970569) (lf 70926084202601) (lf 138551552344184)) (node (node (lf 15637815461) (lf 1153011673150750756) (lf 15637815461) (lf 15637815461)) (lf 696403) (lf 16846250171) (lf 131948911968286)) (node (node (lf 97318524477583) (lf 8560226095687728234544) (lf 97318524477583) (lf 97318524477583)) (lf 16980386013) (lf 3227943) (lf 123153758814272))) (node (node (node (lf 10134610055) (lf 6272631650169745866760) (lf 10134610055) (lf 10134610055)) (lf 35738356146207) (lf 15906726059) (lf 13086752792)) (node (node (lf 1269899) (lf 1071934784022216718) (lf 1269899) (lf 1269899)) (lf 1663051) (lf 132507192107217) (lf 94562295316504)) (node (node (lf 6862972516324592599178) (lf 936839987327369254) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 729159) (lf 1153060609204256988) (lf 123151745384478)) (node (node (lf 8781442908838841073806) (lf 9445795913116475555890) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1153045214564942032) (lf 3424567) (lf 1135030259722158176))) (node (node (node (lf 10403045515) (lf 9002803816279254106120) (lf 10403045515) (lf 10403045515)) (lf 4362592317) (lf 139104396091621) (lf 13087211550)) (node (node (lf 303139) (lf 8781388850795878055956) (lf 303139) (lf 303139)) (lf 113813078204559) (lf 8892402629997261095088) (lf 113254932676632)) (node (node (lf 97318390292645) (lf 1062942977796046890) (lf 97318390292645) (lf 97318390292645)) (lf 5973385241) (lf 70926889590897) (lf 95665967857710)) (node (node (lf 1466419) (lf 1153049056546455612) (lf 1466419) (lf 1466419)) (lf 1892547) (lf 3440975) (lf 950352989795991572)))) (node (node (node (node (lf 1204359) (lf 1004417077522071594) (lf 1204359) (lf 1204359)) (node (lf 33539064487979) (lf 8781713142954398154832) (lf 33539064487979) (lf 33539064487979)) (lf 15638241477) (lf 3285391)) (node (node (lf 122889) (lf 8707800026287440527368) (lf 122889) (lf 122889)) (lf 1630279) (lf 132507191861423) (lf 123158389325900)) (node (node (lf 10847144912192639614982) (lf 792723698397610020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 7583965261) (lf 8523800631) (lf 138546921832472)) (node (node (lf 25841409253391) (lf 1044931877553012784) (lf 25841409253391) (lf 25841409253391)) (lf 2056403) (lf 3178773) (lf 123151745384512))) (node (node (node (lf 13221568645) (lf 127557509644348) (lf 13221568645) (lf 13221568645)) (lf 68723570860077) (lf 16175145191) (lf 3391869)) (node (node (lf 1220755) (lf 765690006005432334) (lf 1220755) (lf 1220755)) (lf 99135754527527676485861384) (lf 62129856716849) (lf 3624124440)) (node (node (lf 1908913) (lf 7674728330355460833316) (lf 1908913) (lf 1908913)) (lf 1728659) (lf 70926889558077) (lf 102263037575198)) (node (node (lf 131403519221903) (lf 8707908134668730171440) (lf 131403519221903) (lf 131403519221903)) (lf 794719) (lf 3162411) (lf 138546787582016))) (node (node (node (lf 1122313) (lf 7674584199774221926408) (lf 1122313) (lf 1122313)) (lf 69823216705591) (lf 16846250155) (lf 13087211544)) (node (node (lf 1269909) (lf 8560145012202737745934) (lf 1269909) (lf 1269909)) (lf 1053955576127045770) (lf 141303419363505) (lf 95661806960664)) (node (node (lf 8633913991695749628042) (lf 8707718977986822127654) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 581655) (lf 115457138711701987074490430) (lf 8456339486)) (node (node (lf 1450033) (lf 1153025966801928252) (lf 1450033) (lf 1450033)) (lf 942181) (lf 3547567) (lf 131949852033136))) (node (node (node (lf 13624500363) (lf 882780298319200264) (lf 13624500363) (lf 13624500363)) (lf 70922862567473) (lf 1135039063399416036) (lf 1080971124630487086)) (node (node (lf 1368227) (lf 8781415872393642328084) (lf 1368227) (lf 1368227)) (lf 8191291231262545068174) (lf 7852679219) (lf 8053587992)) (node (node (lf 15906218155) (lf 7674701312056231444522) (lf 15906218155) (lf 15906218155)) (lf 8120901657) (lf 70926889394241) (lf 102258876825654)) (node (node (lf 16308986035) (lf 1153052355081388092) (lf 16308986035) (lf 16308986035)) (lf 1990851) (lf 3375445) (lf 950356289404665892))))) (node (node (node (node (node (lf 90117) (lf 1004417077119418404) (lf 90117) (lf 90117)) (node (lf 16443138197) (lf 9445669818923978719294) (lf 16443138197) (lf 16443138197)) (lf 7315726437) (lf 3318163)) (node (node (lf 3154370575) (lf 1098953083654209544) (lf 3154370575) (lf 3154370575)) (lf 1630403) (lf 1135039063399366828) (lf 116561319460928)) (node (node (lf 1315106069726666786) (lf 1044916484390223892) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 44535523156041) (lf 2007157) (lf 116553870311448)) (node (node (lf 1433647) (lf 8560226092389193351210) (lf 1433647) (lf 1433647)) (lf 1007691) (lf 141304224686305) (lf 102262634971194))) (node (node (node (lf 1597579) (lf 1153037514493132842) (lf 1597579) (lf 1597579)) (node (lf 138001528610995) (lf 9445831971600308535400) (lf 138001528610995) (lf 138001528610995)) (lf 15369543845) (lf 3482023)) (node (node (lf 5436219407) (lf 9445795890026731372552) (lf 5436219407) (lf 5436219407)) (lf 15503794375) (lf 1080995317645164718) (lf 1080980471888609364)) (node (node (lf 1450151) (lf 9445525689442251440164) (lf 1450151) (lf 1450151)) (lf 132505178595529) (lf 8523849851) (lf 954858784151683102)) (node (node (lf 61026049777679) (lf 7674701315354766327856) (lf 61026049777679) (lf 61026049777679)) (lf 9224371956932425629850) (lf 3195173) (lf 1080977167783411776))) (node (node (node (lf 13221798021) (lf 639585917903945736) (lf 13221798021) (lf 13221798021)) (lf 1564735) (lf 7449976939) (lf 3408255)) (node (node (lf 3691192343) (lf 7010555459613533536270) (lf 3691192343) (lf 3691192343)) (lf 128106595131529) (lf 62129722499121) (lf 113254932398104)) (node (node (lf 90068884532267570048622626) (lf 9445795905419894161444) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 102762089264516544363790356) (lf 141304224768237) (lf 123151745286174)) (node (node (lf 131404458746027) (lf 9445795912016963928112) (lf 131404458746027) (lf 131404458746027)) (lf 1827023) (lf 3178801) (lf 8855365006862502707272))) (node (node (node (lf 109960357789828) (lf 765686707470549000) (lf 109960357789828) (lf 109960357789828)) (lf 69823216607263) (lf 68727060930637) (lf 4295254046)) (node (node (lf 4362330137) (lf 8707908115977032499214) (lf 4362330137) (lf 4362330137)) (lf 12249124504285802504266) (lf 141303419347153) (lf 4295409688)) (node (node (lf 33538124898341) (lf 8707655929791062081578) (lf 33538124898341) (lf 33538124898341)) (lf 1777815) (lf 70927023841345) (lf 95661807026222)) (node (node (lf 7583703085) (lf 1098986069003108412) (lf 7583703085) (lf 7583703085)) (lf 1892581) (lf 3457353) (lf 936823494854443016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116009617293350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443023509) (lf 8781713133058793504830) (lf 16443023509) (lf 16443023509)) (lf 7315693637) (lf 3490145)) (node (node (lf 113811198697611) (lf 8560145008904202862600) (lf 113811198697611) (lf 113811198697611)) (lf 46734412128261) (lf 62129856700463) (lf 13087211584)) (node (node (lf 1417381) (lf 6494019616045590200356) (lf 1417381) (lf 1417381)) (lf 62128917192783) (lf 13724936101522781798484) (lf 8456339480)) (node (node (lf 61026184060971) (lf 9445795908718429044778) (lf 61026184060971) (lf 61026184060971)) (lf 1810635) (lf 17248944352) (lf 109956263641152))) (node (node (node (lf 2483101701) (lf 950373882396278832) (lf 2483101701) (lf 2483101701)) (lf 855786745484361882) (lf 16040927463) (lf 3252619)) (node (node (lf 663601) (lf 738668408241160206) (lf 663601) (lf 663601)) (lf 1646665) (lf 70926084202605) (lf 123158389571680)) (node (node (lf 1908903) (lf 1044925280483246116) (lf 1908903) (lf 1908903)) (lf 131955422773448) (lf 16980599019) (lf 4295409694)) (node (node (lf 97318524510351) (lf 9445588746434104508464) (lf 97318524510351) (lf 97318524510351)) (lf 8389369941) (lf 3326245) (lf 1080987063388209216))) (node (node (node (lf 9597689991) (lf 9002650693891923230728) (lf 9597689991) (lf 9597689991)) (lf 69823350956091) (lf 16040960235) (lf 10938990616)) (node (node (lf 3959644179) (lf 882783596854083598) (lf 3959644179) (lf 3959644179)) (lf 8560262138234951729288) (lf 111225898279995991730552880) (lf 8053309464)) (node (node (lf 102816082665643) (lf 7674638259462424887334) (lf 102816082665643) (lf 102816082665643)) (lf 8117540287063797563540) (lf 1153060609606975708) (lf 8456241182)) (node (node (lf 131403384938639) (lf 8707718984583891894322) (lf 131403384938639) (lf 131403384938639)) (lf 9445746397716005191888) (lf 3227955) (lf 8855446074954330406990))) (node (node (node (lf 1269899) (lf 792708305234821128) (lf 1269899) (lf 1269899)) (lf 12819316910) (lf 139104396091627) (lf 113262784528414)) (node (node (lf 532505) (lf 6272631656766815633428) (lf 532505) (lf 532505)) (lf 100949364644900102929465358) (lf 132506789224625) (lf 954865381221548056)) (node (node (lf 59926672416805) (lf 882798990016872490) (lf 59926672416805) (lf 59926672416805)) (lf 6510288981) (lf 70927023743073) (lf 1080959575597252654)) (node (node (lf 16174686383) (lf 1062977062656868412) (lf 16174686383) (lf 16174686383)) (lf 1876131) (lf 3490125) (lf 950349690858405902)))) (node (node (node (node (lf 1335429) (lf 122606955495466) (lf 1335429) (lf 1335429)) (node (lf 1531963) (lf 9445831951809099235396) (lf 1531963) (lf 1531963)) (lf 6778560549) (lf 3342697)) (node (node (lf 927837190347636870) (lf 7674728314962298044424) (lf 927837190347636870) (lf 927837190347636870)) (lf 954873085387358340) (lf 132507192090799) (lf 109964249989192)) (node (node (lf 10846928735012479320070) (lf 8560054952304818077732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 62127843418185) (lf 1135041812513980628) (lf 131949449314328)) (node (node (lf 34637904994319) (lf 855780690384879664) (lf 34637904994319) (lf 34637904994319)) (lf 2056415) (lf 3514795) (lf 109959216431168))) (node (node (node (lf 4630814725) (lf 116011630624828) (lf 4630814725) (lf 4630814725)) (lf 1126002723126591642) (lf 66527500738633) (lf 3449251)) (node (node (lf 1243006692703223812) (lf 8781388847497343172622) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 57729796874249) (lf 62129856913489) (lf 13087260792)) (node (node (lf 1351817) (lf 7231979450987862016036) (lf 1351817) (lf 1351817)) (lf 1745107) (lf 1135045111048913082) (lf 8456159262)) (node (node (lf 131403519221927) (lf 8707800048277673082928) (lf 131403519221927) (lf 131403519221927)) (lf 1843421) (lf 3260711) (lf 131949449314368))) (node (node (node (lf 11208351879) (lf 6493992579054663139336) (lf 11208351879) (lf 11208351879)) (lf 69823350956079) (lf 16846282987) (lf 109964249595928)) (node (node (lf 1532059) (lf 1098956382189092878) (lf 1532059) (lf 1532059)) (lf 5302231115) (lf 132507192107185) (lf 94563100622872)) (node (node (lf 8633913991695816810658) (lf 1062940778772791334) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 974937) (lf 115457138711704186634747998) (lf 131948912148510)) (node (node (lf 8781505959783715651726) (lf 882809985133166652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1153045214564909264) (lf 3244349) (lf 123153759010912))) (node (node (node (lf 11476787339) (lf 801715504489578504) (lf 11476787339) (lf 11476787339)) (lf 70922862583869) (lf 132507057823917) (lf 138551552344094)) (node (node (lf 319523) (lf 747678906030800916) (lf 319523) (lf 319523)) (lf 131405532717199) (lf 9445818464106941382832) (lf 116553870213144)) (node (node (lf 11879686315) (lf 1071950177185005610) (lf 11879686315) (lf 11879686315)) (lf 8120967257) (lf 70926889590881) (lf 927837189206294574)) (node (node (lf 11289920815357227327522) (lf 1071986461069115452) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1990891) (lf 3457359) (lf 950350791846445092)))) (node (node (node (node (lf 1335431) (lf 1044951123436044330) (lf 1335431) (lf 1335431)) (node (lf 33539064422427) (lf 9445831958406169002064) (lf 33539064422427) (lf 33539064422427)) (lf 16443613413) (lf 3375473)) (node (node (lf 3288457225) (lf 8781587002582412951560) (lf 3288457225) (lf 3288457225)) (lf 5302198343) (lf 131407143362735) (lf 131954482479180)) (node (node (lf 88859811120685952352403462) (lf 7010555471708161441828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510223433) (lf 70926621122665) (lf 94562295316510)) (node (node (lf 61026049810471) (lf 1062946276330930224) (lf 61026049810471) (lf 61026049810471)) (lf 1728667) (lf 3277077) (lf 131948912148544))) (node (node (node (lf 1220741) (lf 129756532932668) (lf 1220741) (lf 1220741)) (lf 68723839311917) (lf 15638257865) (lf 3416479)) (node (node (lf 14295408787) (lf 7010528438015769264142) (lf 14295408787) (lf 14295408787)) (lf 110514274869385) (lf 70926084186217) (lf 102258473943064)) (node (node (lf 15637815433) (lf 8560226089090658467876) (lf 15637815433) (lf 15637815433)) (lf 1744981) (lf 70926889492541) (lf 109955995140126)) (node (node (lf 105015105904807) (lf 8781695110963702595632) (lf 105015105904807) (lf 105015105904807)) (lf 778319) (lf 3195179) (lf 8456699968))) (node (node (node (lf 4899151881) (lf 8707601867903835865096) (lf 4899151881) (lf 4899151881)) (lf 34638576082975) (lf 15772246187) (lf 138551552344088)) (node (node (lf 1810581) (lf 8707718964792682594318) (lf 1810581) (lf 1810581)) (lf 59928820162629) (lf 132507191877809) (lf 95662612267032)) (node (node (lf 1417261) (lf 792726996932493354) (lf 1417261) (lf 1417261)) (lf 1777875) (lf 2105473) (lf 113258154016798)) (node (node (lf 4362477615) (lf 936856480001851452) (lf 4362477615) (lf 4362477615)) (lf 876647) (lf 3195205) (lf 1135039055949430896))) (node (node (node (lf 1417355) (lf 936823494652952584) (lf 1417355) (lf 1417355)) (lf 8657575997) (lf 9298240007368016167084) (lf 1080966176089964602)) (node (node (lf 1400995) (lf 792714902304587796) (lf 1400995) (lf 1400995)) (lf 8781650092566125297806) (lf 16577896691) (lf 138546787123224)) (node (node (lf 11879686309) (lf 8560145027595900534826) (lf 11879686309) (lf 11879686309)) (lf 15101272277) (lf 70926621089889) (lf 102263037575222)) (node (node (lf 1089973376418857106) (lf 7674728344649111994430) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1990819) (lf 3391829) (lf 1004399484933111844))))) (node (node (node (node (node (lf 155653) (lf 1062965521542905892) (lf 155653) (lf 155653)) (node (lf 1351829) (lf 8707908142365311565886) (lf 1351829) (lf 1351829)) (lf 7852597349) (lf 3375457)) (node (node (lf 5301854223) (lf 1152996279987961864) (lf 5301854223) (lf 5301854223)) (lf 1663171) (lf 1957999) (lf 123158389325888)) (node (node (lf 10773348923200854310916) (lf 1071938082557100052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 62127843434573) (lf 66528306159701) (lf 131948912148504)) (node (node (lf 26941189349415) (lf 8707800044979138199594) (lf 26941189349415) (lf 26941189349415)) (lf 104576584825608356753915930) (lf 17249042672) (lf 102263037624378))) (node (node (node (lf 1597587) (lf 116010288382000) (lf 1597587) (lf 1597587)) (node (lf 105015911211163) (lf 9445804952201567518828) (lf 105015911211163) (lf 105015911211163)) (lf 7449944167) (lf 3506545)) (node (node (lf 401417) (lf 9445831918823750402056) (lf 401417) (lf 401417)) (lf 13490512007) (lf 1076488969238724782) (lf 116561319805012)) (node (node (lf 11879637129) (lf 855774093315112996) (lf 11879637129) (lf 11879637129)) (lf 132506252353743) (lf 8389615675) (lf 1135002771930857502)) (node (node (lf 91277957943850287122137102) (lf 8560145030894435418160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510321741) (lf 3227941) (lf 113258154016832))) (node (node (node (lf 2617319431) (lf 7010402333927667777544) (lf 2617319431) (lf 2617319431)) (lf 35738356244535) (lf 7315742763) (lf 3441023)) (node (node (lf 1677893641) (lf 7674638246268285353998) (lf 1677893641) (lf 1677893641)) (lf 8560262142083443769540) (lf 70926084153393) (lf 116553869934616)) (node (node (lf 90068884478223274941366282) (lf 765703200144965670) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 102762974726248130400632852) (lf 141304224719085) (lf 131948912050206)) (node (node (lf 131403384971407) (lf 9445804919216218685488) (lf 131403384971407) (lf 131403384971407)) (lf 1843297) (lf 3211569) (lf 1008919572671742028))) (node (node (node (lf 1138699) (lf 7010528434717234380808) (lf 1138699) (lf 1138699)) (lf 12819316910) (lf 68727060930605) (lf 10939269150)) (node (node (lf 532511) (lf 8781695092272004923406) (lf 532511) (lf 532511)) (lf 12249124504285802504260) (lf 141303419347121) (lf 102258876825624)) (node (node (lf 59926403964965) (lf 9445525692740786323498) (lf 59926403964965) (lf 59926403964965)) (lf 1728711) (lf 70927023808625) (lf 837765196658720814)) (node (node (lf 7583834161) (lf 1044949469739221052) (lf 7583834161) (lf 7583834161)) (lf 1925349) (lf 3375437) (lf 950373879711924232)))) (node (node (node (node (lf 1106053) (lf 950356289807319082) (lf 1106053) (lf 1106053)) (node (lf 134152365310100) (lf 9445795919713545322558) (lf 134152365310100) (lf 134152365310100)) (lf 7315693605) (lf 3514795)) (node (node (lf 113811198697607) (lf 8707718961494147710984) (lf 113811198697607) (lf 113811198697607)) (lf 97926681079912863791333380) (lf 69826438094895) (lf 138551552344128)) (node (node (lf 1351813) (lf 765702100633337892) (lf 1351813) (lf 1351813)) (lf 6510223439) (lf 16980549875) (lf 113257751363608)) (node (node (lf 34637904994343) (lf 801737494722134064) (lf 34637904994343) (lf 34637904994343)) (lf 2056413) (lf 141304157569248) (lf 954873077803057216))) (node (node (node (lf 4630585349) (lf 1004417077924724784) (lf 4630585349) (lf 4630585349)) (lf 1126004372998078634) (lf 15638257831) (lf 3375481)) (node (node (lf 1204243) (lf 7010501416418004992014) (lf 1204243) (lf 1204243)) (lf 57729796874309) (lf 62129856946257) (lf 131954482544752)) (node (node (lf 1450149) (lf 1062939679261163556) (lf 1450149) (lf 1450149)) (lf 131956429430990) (lf 16980598971) (lf 5100716062)) (node (node (lf 131403519221931) (lf 8707746005082144538672) (lf 131403519221931) (lf 131403519221931)) (lf 8389369933) (lf 3162407) (lf 123153356161088))) (node (node (node (lf 11208302727) (lf 666607515668217864) (lf 11208302727) (lf 11208302727)) (lf 35738356211743) (lf 16846266603) (lf 13086474264)) (node (node (lf 3959644171) (lf 1044913185855340558) (lf 3959644171) (lf 3959644171)) (lf 8560262142083443769480) (lf 111225898279994892218925104) (lf 138546786844696)) (node (node (lf 129204361732267) (lf 855775192826740774) (lf 129204361732267) (lf 129204361732267)) (lf 9003002018649834406036) (lf 1153060609606910172) (lf 1080973869248479262)) (node (node (lf 131404458745999) (lf 9445588747533616136242) (lf 131404458745999) (lf 131404458745999)) (lf 1013431976714764496) (lf 3277107) (lf 1080987063925211232))) (node (node (node (lf 1400971) (lf 7674638242969750470664) (lf 1400971) (lf 1400971)) (lf 1564846) (lf 132507057873069) (lf 116561319460894)) (node (node (lf 794649) (lf 6493992585651732906004) (lf 794649) (lf 794649)) (lf 131405666967755) (lf 141303419117745) (lf 109955995140120)) (node (node (lf 59927477755949) (lf 936842186350624810) (lf 59927477755949) (lf 59927477755949)) (lf 5973385289) (lf 70927023743041) (lf 95665565204526)) (node (node (lf 16174686381) (lf 1071984262045827132) (lf 16174686381) (lf 16174686381)) (lf 1925351) (lf 3359055) (lf 950352989393338382)))) (node (node (node (node (lf 1597573) (lf 950367284923760682) (lf 1597573) (lf 1597573)) (node (lf 34638710399027) (lf 8707908152260916215888) (lf 34638710399027) (lf 34638710399027)) (lf 15906709733) (lf 3244397)) (node (node (lf 113261375774858) (lf 8560172030501967134728) (lf 113261375774858) (lf 113261375774858)) (lf 1026930679425286276) (lf 132507192058063) (lf 1135017070347386952)) (node (node (lf 10847144912193109418018) (lf 8707628904894762926116) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 5436448841) (lf 8523817079) (lf 138546787581976)) (node (node (lf 61027123601455) (lf 882802288551755824) (lf 61027123601455) (lf 61027123601455)) (lf 1826971) (lf 3293449) (lf 1135017065582231616))) (node (node (node (lf 1122437) (lf 116012436029500) (lf 1122437) (lf 1122437)) (lf 35738222026797) (lf 66528037642313) (lf 3187075)) (node (node (lf 1243039678052057092) (lf 747675607495917582) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 99135754527527676485877828) (lf 62129856913457) (lf 94560953024536)) (node (node (lf 15637717129) (lf 8560145024297365651492) (lf 15637717129) (lf 15637717129)) (lf 1728707) (lf 2072701) (lf 102258876825630)) (node (node (lf 105015240155279) (lf 8781587024572645507120) (lf 105015240155279) (lf 105015240155279)) (lf 1810645) (lf 3309863) (lf 1135039055815114816))) (node (node (node (lf 13355835527) (lf 738665109706276872) (lf 13355835527) (lf 13355835527)) (lf 69823350956063) (lf 16040943819) (lf 116561319460888)) (node (node (lf 12550627475) (lf 7231979438893234110478) (lf 12550627475) (lf 12550627475)) (lf 15772278987) (lf 141303419363561) (lf 94566053412888)) (node (node (lf 8633859947400709554314) (lf 1071947978161750054) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 680007) (lf 115457138711704186634616894) (lf 8053686302)) (node (node (lf 8781505959783715618958) (lf 1044939574134423612) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 843877) (lf 3277117) (lf 1135030259856408672))) (node (node (node (lf 13624270987) (lf 7674647250169005228040) (lf 13624270987) (lf 13624270987)) (lf 4362592305) (lf 139104396091565) (lf 13087260702)) (node (node (lf 352291) (lf 6494019607249497178132) (lf 352291) (lf 352291)) (lf 131405532684431) (lf 9445818463007429755056) (lf 123151745286168)) (node (node (lf 130304007577771) (lf 1153014971685634090) (lf 130304007577771) (lf 130304007577771)) (lf 8120901705) (lf 70926889590849) (lf 95665968316462)) (node (node (lf 11289920813158002606098) (lf 1153051255569743932) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925315) (lf 3490127) (lf 950352990869733412)))) (node (node (node (node (lf 1597575) (lf 1062965521945559082) (lf 1597575) (lf 1597575)) (node (lf 67624059232299) (lf 8781713156148537688168) (lf 67624059232299) (lf 67624059232299)) (lf 15906676933) (lf 3408241)) (node (node (lf 5435940873) (lf 9002947931467330224136) (lf 5435940873) (lf 5435940873)) (lf 6912860231) (lf 1080995317913796814) (lf 13087211596)) (node (node (lf 11745419399) (lf 7674638258362913259556) (lf 11745419399) (lf 11745419399)) (lf 7583965257) (lf 113643749955258445950943320) (lf 95661135872030)) (node (node (lf 61027123585067) (lf 1071953475719888944) (lf 61027123585067) (lf 61027123585067)) (lf 2056395) (lf 3293461) (lf 8053686336))) (node (node (node (lf 1351813) (lf 130856044576828) (lf 1351813) (lf 1351813)) (lf 1423172670715281452) (lf 16175145189) (lf 3506557)) (node (node (lf 1220741) (lf 8560054940210190172174) (lf 1220741) (lf 1220741)) (lf 119311039013061) (lf 62129722695761) (lf 4295213080)) (node (node (lf 1908873) (lf 8707800041680603316260) (lf 1908873) (lf 1908873)) (lf 64327672045589) (lf 68727329366077) (lf 5100797982)) (node (node (lf 96218744414351) (lf 9445777897618454413360) (lf 96218744414351) (lf 96218744414351)) (lf 1040479) (lf 3244331) (lf 138546921832512))) (node (node (node (lf 9740205143286557491204) (lf 747672308961034248) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 69823216705583) (lf 1941613) (lf 10939187230)) (node (node (lf 14765211796) (lf 8781505941087655018510) (lf 14765211796) (lf 14765211796)) (lf 100344827939109294114947140) (lf 141303419347177) (lf 927837185984806936)) (node (node (lf 26941055131685) (lf 7010555475006696325162) (lf 26941055131685) (lf 26941055131685)) (lf 1827033) (lf 70927023841401) (lf 116556688949278)) (node (node (lf 62126769446959) (lf 1044942872669356092) (lf 62126769446959) (lf 62126769446959)) (lf 942183) (lf 3342661) (lf 138546921832568))) (node (node (node (lf 1417349) (lf 1044909887320457224) (lf 1417349) (lf 1417349)) (lf 8657575985) (lf 1080994218402152620) (lf 109964249595968)) (node (node (lf 1466531) (lf 7674638249566820237332) (lf 1466531) (lf 1466531)) (lf 8781650092566125265038) (lf 16846332147) (lf 8456241176)) (node (node (lf 15906250925) (lf 8707718980185845383210) (lf 15906250925) (lf 15906250925)) (lf 14564368585) (lf 70926621089857) (lf 131948912050230)) (node (node (lf 1466517) (lf 8560172060188781084734) (lf 1466517) (lf 1466517)) (lf 1597603) (lf 3473749) (lf 116009483075620))))) (node (node (node (node (node (lf 90119) (lf 1071972720797663268) (lf 90119) (lf 90119)) (node (lf 2007205) (lf 8781695118660283990078) (lf 2007205) (lf 2007205)) (lf 7047258181) (lf 3408225)) (node (node (lf 5301985295) (lf 7231979435594699227144) (lf 5301985295) (lf 5301985295)) (lf 1613893) (lf 69826572574799) (lf 131952334995520)) (node (node (lf 1315106069256880132) (lf 9445588731040941719572) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 5436465229) (lf 68727597867093) (lf 8053686296)) (node (node (lf 34637904994347) (lf 8707908131370195288106) (lf 34637904994347) (lf 34637904994347)) (lf 1827037) (lf 17249042656) (lf 1008908577555447866))) (node (node (node (lf 7158066364012550996100) (lf 122607358148656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 138001528610987) (lf 9445831973799331790956) (lf 138001528610987) (lf 138001528610987)) (lf 7047274535) (lf 3277173)) (node (node (lf 663561) (lf 666610814203101198) (lf 663561) (lf 663561)) (lf 15503843527) (lf 1974385) (lf 123158389522528)) (node (node (lf 15637815463) (lf 882795691481989156) (lf 15637815463) (lf 15637815463)) (lf 132506252353737) (lf 8523833403) (lf 95665967710238)) (node (node (lf 97318524510375) (lf 8707718983484380266544) (lf 97318524510375) (lf 97318524510375)) (lf 8389402717) (lf 3260709) (lf 116556286296128))) (node (node (node (lf 2617368583) (lf 7674485120582419595272) (lf 2617368583) (lf 2617368583)) (lf 35738356244527) (lf 7449960491) (lf 3473791)) (node (node (lf 1269787) (lf 8707655914397899292686) (lf 1269787) (lf 1269787)) (lf 7969930299079227113608) (lf 62129454063665) (lf 123151745007640)) (node (node (lf 90068884532266470469812234) (lf 792724797909237798) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 134704470204565) (lf 141304224653533) (lf 8053587998)) (node (node (lf 105015105872015) (lf 1062947375842558002) (lf 105015105872015) (lf 105015105872015)) (lf 106390194929471084095537232) (lf 3244337) (lf 1080977167783411788))) (node (node (node (lf 2885804043) (lf 7674611221371986198536) (lf 2885804043) (lf 2885804043)) (lf 12819316910) (lf 62129722466349) (lf 4496818206)) (node (node (lf 794655) (lf 8781713106670514438158) (lf 794655) (lf 794655)) (lf 100949364644900102929465414) (lf 132507057660081) (lf 900822184887795736)) (node (node (lf 59927477723179) (lf 8707664936990316838954) (lf 59927477723179) (lf 59927477723179)) (lf 2023623) (lf 70927023808609) (lf 95662612414510)) (node (node (lf 11216124835161333678124) (lf 1062963868517138492) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1990885) (lf 3391821) (lf 936823495659749384)))) (node (node (node (node (lf 1138821) (lf 1004399485335765034) (lf 1138821) (lf 1138821)) (node (lf 34638307680295) (lf 8707800059272789360708) (lf 34638307680295) (lf 34638307680295)) (lf 7852564549) (lf 3309923)) (node (node (lf 95667109314694) (lf 8781505937789120135176) (lf 95667109314694) (lf 95667109314694)) (lf 97926681115941660810297348) (lf 110621361578709332567834670) (lf 13087260736)) (node (node (lf 1876133) (lf 7010528450110397169700) (lf 1876133) (lf 1876133)) (lf 7583965263) (lf 16980549861) (lf 116556688949272)) (node (node (lf 26941189316623) (lf 8560090987698906873904) (lf 26941189316623) (lf 26941189316623)) (lf 1810587) (lf 3293443) (lf 1008916274136809536))) (node (node (node (lf 2483200005) (lf 1153044111965552688) (lf 2483200005) (lf 2483200005)) (lf 1126004372998078618) (lf 16040911015) (lf 3408249)) (node (node (lf 3422724115) (lf 7674584203072756809742) (lf 3422724115) (lf 3422724115)) (lf 44535120437257) (lf 62129856946225) (lf 1135039060579942512)) (node (node (lf 11879620745) (lf 1071946878650122276) (lf 11879620745) (lf 11879620745)) (lf 131956429430984) (lf 16846315707) (lf 116553870131230)) (node (node (lf 105015240155303) (lf 9445615768031868780592) (lf 105015240155303) (lf 105015240155303)) (lf 15101305045) (lf 3211559) (lf 1135030259721961536))) (node (node (node (lf 13355786375) (lf 7674512142180183867400) (lf 13355786375) (lf 13355786375)) (lf 69823350956087) (lf 15906726091) (lf 107214866432024)) (node (node (lf 1269907) (lf 1062927584633257998) (lf 1269907) (lf 1269907)) (lf 8560262142083443753096) (lf 141303419363565) (lf 8455962648)) (node (node (lf 102816082649227) (lf 882796790993616934) (lf 102816082649227) (lf 102816082649227)) (lf 9003002017000365523092) (lf 1139548161054703836) (lf 116553870311454)) (node (node (lf 8781505959783715651750) (lf 8707908135768241799218) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1153045214564942040) (lf 3408183) (lf 1080987064327864416))) (node (node (node (lf 1663115) (lf 8707655911099364409352) (lf 1663115) (lf 1663115)) (lf 35738356260913) (lf 139104127639725) (lf 123158389325854)) (node (node (lf 794689) (lf 738671706776043540) (lf 794689) (lf 794689)) (lf 131405666967695) (lf 9445818464107210014896) (lf 5100797976)) (node (node (lf 59927477723173) (lf 1044928579018129450) (lf 59927477723173) (lf 59927477723173)) (lf 8120901717) (lf 70927023611969) (lf 1135002771931004974)) (node (node (lf 131953275027628) (lf 1099005860212703292) (lf 131953275027628) (lf 131953275027628)) (lf 1990887) (lf 3408207) (lf 116008006680590)))) (node (node (node (node (lf 1138823) (lf 950373881993625642) (lf 1138823) (lf 1138823)) (node (lf 34638710399019) (lf 8781695128555888640080) (lf 34638710399019) (lf 34638710399019)) (lf 16443580645) (lf 3162479)) (node (node (lf 113261375774854) (lf 8560226073697495678984) (lf 113261375774854) (lf 113261375774854)) (lf 1026937276495052932) (lf 132507192058031) (lf 109964250038344)) (node (node (lf 10847144907794593103878) (lf 9445498667844487168036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6510223437) (lf 8121147447) (lf 8456699928)) (node (node (lf 34637770743847) (lf 936845484885508144) (lf 34637770743847) (lf 34637770743847)) (lf 1728715) (lf 3293455) (lf 109959619084352))) (node (node (node (lf 10000343173) (lf 122609505796156) (lf 10000343173) (lf 10000343173)) (lf 68723839311931) (lf 13282160193960349040712) (lf 3219847)) (node (node (lf 1243039678253408260) (lf 6494019603950962294798) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 99135164195684672269221896) (lf 70926084202545) (lf 95660598870040)) (node (node (lf 1450121) (lf 8707718976887310499876) (lf 1450121) (lf 1450121)) (lf 1990867) (lf 70926889558125) (lf 1080966172666970142)) (node (node (lf 131404458762415) (lf 9445669811227397324848) (lf 131404458762415) (lf 131404458762415)) (lf 2072797) (lf 3326247) (lf 131949851967552))) (node (node (node (lf 7305658333200028598407) (lf 7010501413119470108680) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 34638576148511) (lf 16040943787) (lf 131954482479128)) (node (node (lf 12550627467) (lf 7674701296663068655630) (lf 12550627467) (lf 12550627467)) (lf 13893197963) (lf 132507192074417) (lf 94566456066072)) (node (node (lf 8633913990596238000266) (lf 1098969576328626214) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 974919) (lf 115457138711704186097745982) (lf 138546787221534)) (node (node (lf 8781505959233624260750) (lf 1062953972912341052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 876645) (lf 3350935) (lf 1135039055815180400))) (node (node (node (lf 11476885643) (lf 855758700152324104) (lf 11476885643) (lf 11476885643)) (lf 4362575921) (lf 139104127590573) (lf 107214061174830)) (node (node (lf 1351843) (lf 765693304540315668) (lf 1351843) (lf 1351843)) (lf 8781650092566125297862) (lf 1990771) (lf 131948912050200)) (node (node (lf 11611234469) (lf 7231979454286396899370) (lf 11611234469) (lf 11611234469)) (lf 5973286937) (lf 70926889525313) (lf 1135002772065714222)) (node (node (lf 12550824083) (lf 1099009158747635772) (lf 12550824083) (lf 12550824083)) (lf 1925283) (lf 3539279) (lf 1004396186398179364)))) (node (node (node (node (lf 1204363) (lf 1071972721200316458) (lf 1204363) (lf 1204363)) (node (lf 34638576115755) (lf 9445795942803289505896) (lf 34638576115755) (lf 34638576115755)) (lf 15906676901) (lf 3441009)) (node (node (lf 401423) (lf 9445669789237164769288) (lf 401423) (lf 401423)) (lf 5302181895) (lf 1080995317913796782) (lf 13087260748)) (node (node (lf 15503581351) (lf 8560081973902582349860) (lf 15503581351) (lf 15503581351)) (lf 7584096337) (lf 13872528070710259515480) (lf 837765192095219742)) (node (node (lf 61026049810447) (lf 1098975073886765104) (lf 61026049810447) (lf 61026049810447)) (lf 1663131) (lf 3490079) (lf 138546787221568))) (node (node (node (lf 1613957) (lf 140752454680636) (lf 1613957) (lf 1613957)) (lf 1423205656064114732) (lf 16175145161) (lf 3359103)) (node (node (lf 1745045) (lf 8707628892800135020558) (lf 1745045) (lf 1745045)) (lf 128107132035269) (lf 62129722695729) (lf 109955994861592)) (node (node (lf 1044931881714614408) (lf 8707908128071660404772) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 64327135043605) (lf 114852675792889672658288700) (lf 113254932676638)) (node (node (lf 131403384971431) (lf 8781713125362212110384) (lf 131403384971431) (lf 131403384971431)) (lf 778271) (lf 3260715) (lf 927851479636213832))) (node (node (node (lf 13490004103) (lf 7674593206973476683784) (lf 13490004103) (lf 13490004103)) (lf 69823216705567) (lf 62129722712141) (lf 13086670878)) (node (node (lf 86441664369572064459407374) (lf 9445588727742406836238) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12249052440094493458500) (lf 132507057856721) (lf 95665565057048)) (node (node (lf 33538393350187) (lf 7674638261661448142890) (lf 33538393350187) (lf 33538393350187)) (lf 1777863) (lf 70927023841393) (lf 1080987063388209182)) (node (node (lf 7583703087) (lf 1062957271447273532) (lf 7583703087) (lf 7583703087)) (lf 942187) (lf 3408201) (lf 950352988990685192))) (node (node (node (lf 11543855236) (lf 1062924286098374664) (lf 11543855236) (lf 11543855236)) (lf 565315) (lf 1135039063399415980) (lf 13086851136)) (node (node (lf 1351717) (lf 8707655917696434176020) (lf 1351717) (lf 1351717)) (lf 8781650092016033906830) (lf 16443662515) (lf 1080973869248479256)) (node (node (lf 15906218149) (lf 9445588743135569625130) (lf 15906218149) (lf 15906218149)) (lf 15101272265) (lf 70926620958785) (lf 8456241206)) (node (node (lf 2007219) (lf 9445615775728450175038) (lf 2007219) (lf 2007219)) (lf 8929278100447367282850) (lf 3359067) (lf 122606552842276))))))
set_option maxRecDepth 524288 in
private def p15820 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x88410e886684430a3c1f28296843b0cfc44987c310b203c4208802f0212169431585d30c2a087420c841d112e226429e823f04f2085c44d8889036e099a10ec33f11260cec0128011052d06563e1885901e207fc44e841103fa213c01781090b4a18ac30a887b00920f9c1f983f909ee087409c88970a36227c0ca833d1132088429a817d08f508860fe884f03fe22741f384f70f8621640788411005e04242d386190c4e088219ec7c310b203c4208802f0212169c30c86270a7a142c19d833f112600fc14b428f82e6055a13cc4a9088506563e188590822129c26c84e503290886285833f08d1087627b83f307ce1f0c42c80f1082200bc08485a70c32189c28485350a7214f444f889909ca11e20cac89b113214f4221418d84fe0cfc147404990da01240c68213032a060c1108867043a15243e18859085e10b444d8897081209e2110c86d009206340ca81830f8621640df81bb1136222443d8169088a12d40958896832b084c07e87c310b20874090812b085e225c44d8409096a09e4433822110f622240b48195088909e63e1885901e205740c5844704f2050a10ec2130f862164029884710f608742d085a50c6a18ac2dc85d3067a219c0c4806714d90cf63e1885902d229f213cc5bd0c561694081418d809221b407e87c310b203c40c6833d04f2112453c815910ce17141f784ff024222740298411108e019c081887b0b4218d42dc8a6d042e16422e2c33d01fa112453c818d03f6006443d8121025610bc44b889b096a11142c8c2671111112607e83ed07e6048400c81fa84f3012413c811d0b2109e64368049067a063407e87c310b203c41f6842f085a29e444d8897089212d42048867020621ec22285a1111218d40e385b9108e019c13c459190da01240c6812b0892219c2a4c87b0f8621640ae80fd043a168431a85b904f2019c4238a33038e226c444819d888e0672224c89710da01240c687c310b206fc0dd889b111212d443d8169088b087413783478b4629940f3433d831a03f400b801f00ca07ec1f7887b024208742d086350b7209e4036886684f31f0c42c816901e205145368447042e152444d418d81fa060c0c68017003e04841f781fa831b060c07e818d0242006402981fb108e0fcc0c48a44831b060c1f6842f02b2226c0c58866809321b407e885f0092060c0c78a4903220634423889b111201cc22b822102b1012643680490c6a168443d821d8f8621640b4811503fe227210dc41b0f8621640148033005e224c4278281068e0a5a08ac0f10822040a024c85f10da07c407e87c310b203c42d685b903fa07fc427887b113a00bc0b481010b46169431b862b0b8a18545418a2d10ce29fc10e82170436222422280490a6a14e444f8115113610a42238a74822b1f0c42c816904f21612024c7c310b203c401781010b4e186431384110fce1f8c2c8814507b60f7c2248115022e142428580490a2e0cf410883850b9e18ec30045918f86216420880f1000e045c1ee84270a16225c19f841508d3224c01f8590888b1f0c42c841110da05a407888990a7a1114234814500ce29ec4234a2d8f862164078886d10f605a401781010b4a18ac30a8411145a115c2288a6f08d128b643d87c310b203c44368169005e04042d2862b0ba61854208806d02ae05640bc88990a7a11a40e1888904de0902234c899113628b4221c44308d12a0e3e1885901e221b40b4884f005e04042d2862b0ba6217c1098a7f14fa219a540c16910f529fe2dc85ad028605041ed8007022d29f61098221111209bc11e4a7b839a099a53cc7c310b2056c0ae815710cd29de2d2862b0ba608f2536c0f102ba0502522c15910cd0da61be836881af03c420481088083010452240d581ae035401347c3821629b43e14a7581ea16b42dc8117000e0512539c89b039a211a538c447113529be29e889894db01a4423812d013e21b2535c62b0ba529a60798183022a045c107804711120704423462988b20e8a2c8c33b067e299c44945518a1602d42c886288a930724444438d8a920e342a8405580aa0da2533c281052d299631b85c494c718d42d64279894e133c13c81e694c311e452fc44d089e0e8a52ec1e70b5a18d42e1427984f2227a52dc5af14b318dc2dd41b5836a07ba52bc2810086108c14a459d8502010c21182968b2316442ce4a558c6a16e2529c5af0c6e1722528c37d149f0ed41a647c3807a01fa3e0c62b0b49120e22d807902ad11fe1d7837b0799025e23f83e50905025604a8017012d1efe52787bf0f820c1c3e147bf86320c3c3df4a4f863a0c5418487c6949b01142138116949701e41d145e38c46178a524c85f10da06144334a39878628e2523c22103f60fcc0ac452f84660b3e298852f07fd0466213811885930b3c1af82c8948b0a041a38421052d290e1408423017e0a5a22ac1830106290a229c45508a60e8a521c6b7010e1b0a068c0cf01a2009a303c607148318ec2fd4a3f85a60b7a2fac2d705fd164e2c985f4947b14b451dc14b046128e615082fc946f0a841e0832105f128d6296854e8947115c0ac44a189460fb4250422d82a20554069845908b60e8a115c22d074208aa519c1cb024111de237847707fd28c61bc851e945f12cc25689ea945b226c44c84af10d928ae035806f0745067607a819d042e050a514c0f10209) (q (ReplayFast.packedGroup 6 0x16f631985e08b7711c42dd459f8762167a2ddc46b07fd16e61e083b10b060f3a2d9c5210c5a16c632083bd0c7e155219ec3c10679146629383bd04b214642aa434386620d0a2d6c3c1079d163e26686310c66187a005c00b0c06163a2d2c6410bd916461de85150b21083e07d820e8b3f160c1ed45918912132c2ac81f30c35152631186208a7f143c2a7451b8bb21702285c3231471134e28f850b0c711116269851e818302e422240bb818202ea285c63b0c5d1426198850706890d36288834c89ef0bbc04a44d3948218ba23fc33314a111ee19882890681072629181c888d300d403f444984120372216c0d303290f7e0f9862c87bb0ccc52743db87820c9c1bf83ca87b302c406e43d58c8e0d2631185f2867b0ec41e74297866e0e8a111c3330445084610886330ba109be2318a26817702ec013423f86660d32110c33306910876306860a843712142654113822617ea107c45102a907d630281f38c8218fa0e4c3bd0a3209842aa41a785420b320cec63b0c71050e15c81418bf6046e31d85de822718ec32141098c1a167a083c5230a7d04161e0847e820300cc08240298312235a002c7c310b200144368a8102020724444800510da21ec137802914ed02d620a847c805307244448029028621d2002c1c91112060c01488750f8621640788109113a104427c80b5043e219c0d581a7035a211c42f889b008e083c214811b0b5a16bc31a86370b4217240fa8005020d02d6110811310ce00a443a8109113a13e43e18859039222240c180f1041e07cc2e686190b6616fc05a88470372226c2238429043502d60338047016a0522089c02910ea042444e84f90f8621640e48889030603c40d581a7035a211c42f889b041e011c21481f314a6046a084c7c310b2044c0848401081a102444c889709c205040ba845108f9050608981090392222401488750f862164433821f043a211c0d8885f0282083c2de862b033905060e48889005221d410f8183028106761ec80f1033908760e4821d0f86216408981090812225c040812703ad0876089810907aa07244448183005221d43e1885901e206b40d981b910ce217c423821f041e011c033811b14b60522089c1c91112060c01488750f86216407883db0226217c107821d113606b40dc8867108e087c023811b0b5e18dc2dd8141828221ea10ec02910ea0724444814303061f0c42c80f10226217c1ed802910ea0724444820f088e219c0d58847008e046c2d786370b920f7c0f94113834e06cc538886682130724444802910ea0424089820f10be06cc44d8425024e225a089c1c91112060c01488750f862164078821d113606b40d981b910ce217c423821f008e019c0a485bd0c5616c4089421d87ba07244448183005221d43e1885901e210a442f81a70362219c423821f00ce05242de862b033b172c0f94143842a21ea084c2970f86216443d8109005e0824427411981e2041a084c1c9111200a443a87c310b203c4084816310ce06ac0d3884710be011c107819d0231042601488750f8621640e48889042a060c07881090b4218d42d685b902860cf4433885f0356083c10e88468437046c003814883931f0c42c80f1047e217c0d781bb0392071c43688671136211c0ae842d043508fe43d844910ce1f0c42c8163089208fc4334449805221d43e188590352070c436889b085229a42d686350b422a04080423f8202168431a87c310b208fc0248a72888b00ec013444388a201b40bc8156885f014c047442d8b7a18ac2d2810080ef01dc1d143d7801a01fa0cec19d0b590cf60c181a70282219a19dca6b0b4909e60dc81ee847f111c11f421b888e067c0338144822b084c13241018f86216407881008093011c0cc80f1022a045c1ea83db0206012413c411581e216b42d786350c6e16842dd810307ae09e2080c103022a0404206889d04362262147c6190ba909e60338199028908fe0cd842914e908a6078810084470ebc1a6419d8c6a168408341418f8621640b180f1033a050444d80670372211a05ac3db023500a63e188590052226405a816f10f502d601488990f8621640ff889d082202d410980f110f614f411f87c3051e2162024ca550b4100a605a804901a600a2024c0b500921f0c42c80f1045214b4111887b10ce22240fe81ff02c6213c44e802f082204242d086350b72067444d84d304cf05f404b4029809205f407e802908a2099c036815484cf114402487c310b203c40c181a7035a06ac42f889b108e10a402381eb08fa100420e88930066041c08b814794c61682014c7c310b2219c014816310f500a60a3802910ce02d410980490462099c13c85a10c6a16e40f787c310b203c40c181b714e2050a13cc04904f20a5e09c889684cf1f0c42c80f109c2134c44b889b04f2111c2d086350b72050c0cd8220828f01fc0328867016a084c02487c310b203c443d816304ce025c27084d3112e226c22381470b7a18ac2d28279051f00bc0fe884e84f31f0c06b885884cf01fc3f287e9076e28aa11fc1090b4a18ac2e9823e8443048c42f4195876e037205ac04901fa1f0c42c887b016a058c0b78867113201b4228828e816b07fc44e81fd109e21ec02480fd032a02d40fd421d808e046a05ac7c310b203c4208802f0212169c30c859b01fa02b405a80250022007c19d833f1126) (ReplayFast.packedGroup 6 0xd2e1d7834a8c1301cc22b8608892f125c3bd881302d21fda3bdc15f0ef5125e41387fb02c6203a006c00d002e01fa13ec27d092d1ffe01f878f883a299a3bfc799062a1e3a24bc3c1092e1d0c07686bc892f039c07086f48927125c24983fe8e5320640b1883687270f0c1e0832c841f01b4107438781fa03ec119427d8efe1ca41ca839307820e1c22480dd04fa00ec0fe858b0b0e08cc2a7806d149103ce0798a4c8eff1ca41ca8393070e03743bf81fd04da08ba3c2c14702311dfe1ca8393070e03740fe822f035208ca3bdc15d0ffd1ca6134872884fb09f413b827b105d09f6413827d107d1ca6394824510611ca61ca839307820e1c122872904f621042c3858b09ca11242a7415180da05423bcc5950b511d961f6847c84af013402581d0848b09143b28a9304ae1d2a3b2c2450e561dfc12f87788e3f1c7c38ec76304b7096c38e47638ec61c7e547871e8ec71c7439a82630f091c7638e87708e7302143b4471d8e721c84127871c8e73095413087628e3f1ce43b282550e3d1ce6124824b0e4d1cce0a381a28e5320a413b8830848b091412a824d849e092c3944245848a1dec1248732848b09141268738952b052c1194a9384c2096439a4a91808a2a1a12bc2570f09096e12d825d0e952a3e1298251048e1ce23eac57f0aea1f52546c0b901b92a2e22380f49513109421b41a3808e068c543c429022d0d462538350950b01a4048432985560ca23b9c0850ee52a0e03984a28b6f10dc2eb85b69503012c048460b84160372304c1c502a90d4e28a85650aa50d4622584788617125415382f685cf1574305421d8616121c10e855306a60d5c1dc860905cd08763238649069208741738351077129fe0368158858700e420c82c3052929f6155844092c31074210838c923f247c4b7892b02ba266248fc91f02be05a4489491f923e058c4b04a7b818a017248dc95d1236058c4c94a7994f229ec49b816d124929ee0b4816b13ad29e648d89a702de264a53bca77043e08544b74a7793aa08644bd4a75875e0dec2d6484f858a04f4163451f81f203dc09f438387060b9a171c2d3090e0b8c427855287bf1574291851f07be154a539c2d7004d29c622782d88fcf00ec3f348f590c2031447a4a6f80d2024a516c319145929b608c84370bae16aa2d8c5270b6114661db85190a950bae16982ea94d711d42a64a698a5a08ba532c52508c61502529c3f308f929460ae816b02d225c23afc16302ca266a1e3c435078d07d60fa83b8868b0ea41a241cd839a0be23aec313028507360e682f68e1f1c3c3ae47118e2203843af4a4f82c605a44b2433b8206090619d8240949311d403f45b18b620ee21a1c28906851c3e070870e8b8b148c2e28554948f0a2442c4a45864a0f42107c179041d11161b785070756111228cc3a101b9145e28b83df0a310846108864494870d7c1e5487590ea0b12302c50f071916c62d886049467003c0314a3180e6009a516c46305c5289e27383ca91af0c9424c84f2913b0e2c1e5489b80da055243ac03914cd21b61af82f68bbb17742d5485f876616b2174c08505d121661d48a3f0c1a0d02427c5c10c911fa62f282e28fcf00fc1a5436786ce0b323f1c2a105ed1f0e01f82928b7f0edc10dc5bf0329026e06880dc8103020404d821b05fd1c6e1c480dc8c130d2430446d1859a190620c863f807e299a31dc44b08f918e61bd834c82870a241d481430685111622283448c6f00ec30b46358da2038438d4633817e0d2a318c03f0529185630a86468c5b0b9c1ea85528c5701a403f4627876618961bf83cc8c47012c03146218ae2148c30cc5150c31187e22e82e48c33121c2a94617945601fa2c8c37b0b210b5616a849105ed18561a482ea8c27148c28a85528c1f0fbc2894141857205041a04453806a01fc00b806285e7114c17982d885d30a6c17446078c0e0d02306c5e90bf9164e2c986248c17145429185548c07118c264460188420a522ffc3b307990f8606980dc8017002c1f045fb88320a522f9c5f30a3917d621a82b88be70d5c15a45ed85a60b9a2f5c419052116461d783ca878f15942c8422d81f608b2146c03d1485051607e8a468203104c080411781e6045a07ac0f50289052607a814884ff09fc146410381e2040a174c3bb05d10d16198834486830cc41a043b987720f1a2aac3bd0aa9037e1df80de8aaf0ef42ab4553877a154a173c3bb05cd0bae1dd82ea8bb718dc2ed45a38c6e168a2f4c6230bd1179e31986308bab18ec2ea45e18c76179a1c2c6410709175e2eb86128bbb175c2ee45978c06165a2cac6030b29166e30c859a8bb318d430b43e18c1e0f821c2c5ff0709175630083848ab30ef42ac45178a2e28c22e9c3c30be9128e07d84a285230a04148412181f204820a8c0fb02a10f461e083d0879b0f041e643cb87820f2a1a7c333069d0d2e199834a85b30a1416c429385020a4a14ac28105290be61e182f887a70f041e9415981f605620a9c0fb02a5055e07d815682ab03ec0aa42fb87860bea17bc3c305ed0bf61e182fc85ff0f0c17f45d18f8621620fdc0fd03f5110e07d8442890703ec24145cf87660f3e1e0837f079d17361d983c106fe0c9c1e645cb801e02422e4c289056d17161ef851e869b0ed419980bf0699170630685ea82370a6c51f82b70236179a2dfc3a10a9d))) (q (ReplayFast.packedGroup 6 0x1a1435485750d4d1406399811889f713ec280820c805f10440178118822f102408c4007822e001c07a483f86fe0f2a41ac0eb107d1f3e05780b28ebf1d7c37ac6bd01ce1bd2151c2a305950086011801500fd004e010801300fd1f3625a84bf1449160641a87cd0ada16043e947cd8f9a15bc3ec47ab8afe1edc2b387aa8aff15a42be857f0f9d20d641a87ac938f06042a78a350a560562407c403084e0acc25e84368bb7101c079827f84fe176c2d7445988b2055a047c2f705f60aa4047415388b2054a2bcc3b7101d1586075863482ab116c0aa45418ac215e42a042eb860a0baa417c577105d01d61cf8074906f0db441b456b88b6294a0a0c36d0281046e181811a843b15ac10e482f875a20ba474c22f0466070413645418f7215bc3ee45238a4615021c1c55906ae0e0a2abc5230aad20d63dd856b0f6515863dd85610f711bae00e80230506023c17c453f807e14fa2fac2890be90d0e01e83428dd320d40b18816861710fc162408b81162a5a14bc3c306160ffc16782968a7f299c3c7853e870f034c1c346e18056103408c45b38a2a16ca1a7c6eb0dd1094612882550dc1086e05f8511069e086a15bc29b06060ada110c41d08360882371c10b0296060236ec6450bce1472284c2e70226142232ec04b004d18e628382de8293067c0a4462f871628da2ccc5990165185e1d983e085b328ac16c45098756142216fc31305bd178e069814e8a1f0a2428742df87520a2421a82de8a1f0dbc1d48340868705dc54f42e582b6185a086c10d0216185a16fc3750bc5020604088e88393020c0e442618a1e14341ff408181ca02020e4c0850db9020607086fd01c2072428a80810de2021418386390de60b7c376859f0dee197413086e285bf0ea418382d305120ba416f85ee810303841d98a1701c218e437981c9147e1bdc18c8515076610d404086e50a5a0a241d4836f085a02c41a185fd148217a431782e5138e1472040c25f0101285e50b86ec947f167c2c183250dda164418a86f305121f0c50841958162140c0ca46398c7207222f9c37f06420f2a2f1c3410bfa29042f1862f0be5072607281c89053116c16c4621860e28fa30ac2870c65072607086fb15761bdc18c81c90de20b4c04286fd0c42121c30a41c99052072255dc5cd0393038437d83ad0dda0dd437e82230de60a2428383410bf207cc0e486e285d30c5416982e894d70dfc1508321058d21d62c18a6a844702fc1d9837b0fce088a2efc32105420dfc43a858e832b177c2f081948bab1264278435586aa1752555c15d1261292e525822c91d303843af86f48cbf047409f453384da08c2269c9c1013e23a21dfc3e315550ae61fc83f5050a14ca15ac0690096023a040c289062610d41b783bf0192149c26986430c8a191c324865f0b7a152408482d1056a0ae414c83590102037a55cc45102b11bae14486ea852325841484aa58a5a034c11883b707c200ec5524ab7819e07ea55ac069011d0d3e1da834f08fe2a8c318460187d60fdc23e422386f6088c300834a956717841704ab181b20e8a557c4210c61294e03c815887030f9c52942e185c20e041724aad955a10741d1853108f117ee15f85fa8a130dbc2844aad883a113c23c4aab87da11e2554c17f012d2a9e1f283f30a252a960b98a9e95432a8454e49cb876a081c4e5435d86ba0e8a551c41b083a0d3a550c3e707e611e254fc06d00fd272e23f89ca953b106c289496592ea25940b4891685ff0aa417f4a9b830214ac53f4a99876a0e8a54bc08d004d0b7e2f082de952b060403f4a9388da0ffa303c03d021601fa1dcc7ab01ce1d12188c3110512181c1dc4a3b85f60bfc150832e9397295c1a7450586fa0d32005c505001516c612f85b0938f1174281854e813701f404d45938632122c17585930c050bae24582ea8b1f0dfc19081a68a43163c290496781a614b454a496385a60a6c31648bf924215544b148b18e92038437d46a181a628ea10fc8cf1162058c45f4217842e25f44e5821913ad085e10b8971042a259a10bc21f042e271a074c6a101d219b2547c995133e0cfc47d4a73859a0b1c532c41914cd197e19883a90ba9050e18984350285197624383d58ab20f54175461f8116174a2dfc65d0cbe009a0cac61f0b7d03060608194949b0ed4524c0d3147b02fc06e462d8a2a149c243862c829f10b401d814e942f0dfc19083cc829f14b451e8231029e01fa11fc3b3047d210607286cc847f0dec05f823e907f039435a483787520d0a3afc0e501de1b1a1efc51507bd1d761b6875c80eb0e2c03a414386da050a2aac15d0ebd04062b4855481e303c4080434b86f60d2a2aac5270496134a1c1c4870706155a269c5150aa90da617e82fb055229ca179c33306d101d603a82f2820f14542698106906320c42bc85730d1520c6346857f0d610876293821c905f08dc53242e3860a0b8a414c37f064217fa1d7c37b075e0882413c2810c670dec1d786328a6714cc1d1421b876e02fc288821a903328544d884af142d204e28a85b087430e842a64225844a0e8a407c52d0a991fee1db8285066a1fde069852d07451ace3fb857f0ade1aca3fbc68b0ace1a3a352c3ff0d4a1fdc2b586b307fd1fde1ff86850ada1aaa352c57b0aca1aaa34fc67f05121a0a34bc69f0d2e0a24352477b85ae0be2301c3190c05) (q (ReplayFast.packedGroup 6 0x57c0b689148cab24840b3890a8c6b154c528816f117d183e0368609888611642a645d785ee16de304849902aa0be21b6c3a906d90d3e1a786e68b5700cc2098500892712640108492831f063c4a24313862627a21f1c3e30c1d132630d84c88743138c1d045418b0a0f4221bc75f086e03b423dc0e10e8510de075875e884f0edc51a441187c61d9219ac86d07990bc6110847884f71edc3da855d0f6509de2b482f08483062c5454037806e1fd4114c205082103fe2538aa8806f08a409b84370fe208a401b83330412208440884271036102413d815b01fe0d941ad880d030219ac3ff8277048214d429c882308f61fb43118335109e0fac1fb84f789c611e223dc09f101910de0588410807300e43c74427827a08a2208c39b0e3508a6114865c8713064454842298fbe00ac13d813903d2048c114881b101216ac21385d70712205c4078410871300ac11485ab0bae102413d817d103a0e2421b84a90132207c27b87ec845309ec0ad8228882305f440e439991b204621c4c3330cc109ee13d8671082218d41cc87df005604e440d8389023216ac2eb847b0c6a048c404813910360e643ef8671082200ac08c85a114c603cc0c181ee88f7129c3324399826e18d21c4c42702462022112c47b044a15043d6427b9022208c2db86710a0618d41cc83890a7219542a5827b0cda099a13dc3990712152c411827b08f61ee2338c82107360e24224466d87120d6c2728a268c6b2034408816904ee18d2335c33300661ffc40a4665886e13b415988168cc30aac15887c3102919763ef80a510190cd601a8335067201a432e465b8caa20140b387f48cab05bc0b1881c86bb0d6c1ae464f8eb21e82324c333153111ee3c482250ace15743d7436d86da11ea2b7c2f10fb215dc3ee42f18ac615b43eb422787860d9417883a2844b1e242b785690ac61f420cdc225069103d6223819b1522296c07a4225844e08921d3c3a7137612ec4df43a7895612c44dc41f5874e0dcc0fa86128a1f141c28745f580b622520efc2b11131076e0ed868903be19da0edc1e503b619e2120c2411451024e03482ef00a6024a2f6c3130be9164e2b285ec881f077c2c9430b8aca0c2a057c40f015d18b626287cc86230e941884031881e00c2309c55d0c25171614285c480eb0e5c03a407980f220a20aac07902a917d61b785f48c33159431645ed860a258a2c9c0870b25171637580208b7f0ec443a45b1817e272a1efc3b514cd0d6606288fc8693071454140e78e921d042838746819307a4371402581021a62010c021004a032407383490d1a1a3c2ae836a86a70ec429688748043009407280210faa0092010c7b100410d2607280248043009401080e10c9d039e07380248397141c1ef40e983961a42012c6750192009400a801d004616fc1a480210cc219a4074867304fa1fea074c24f0cde159c1b985c5149a03a21a4c0210cc20d243d886728693209c06486690cda0dbc2ba8015004a008c00e86750b8a093c2df40c981921962185c5270c310c2632a85070cb50ae635185070d5d072e2838694821325b44af81691221008601080df81d6039432640c981c219c2042c5070d05008601086890cd61a2c34784870a4e0d4c32383490c92042418781cb06b219a4064825f010a037a0e5c5ed0cfd008634582130cd6005419a801d06160f040e583b30cfa0dd418485b10cca008415c84750b72160c33f838d06f6140c341869f10b116c6070865086d7020433f430b8d161a3c34286b306e60c3428a867f074a16c433441cb85020a0c1bf83270615024e0e5809286230dac18847d581ce1a123e9c68501ce19a216ec53d05b91a0606982688cd71a04072866a8f630f043fd43a18a8a11e21c7c38f07411e963d2848b0ee11e263d885410fa5092612487888f631f543de85730f6110162398a9287970ec41e543bb880a0ac4018438587760b4c1c287e88c7315c431c46d790d61b5604f884287af01a41eb8a6e8da715742e24357890e0d5a2d9c4350b651ad641a86348b4b016c1d486d6878f0c7412983c6870707cc2d28487061e0e0a321c32702090d561aa86428ac3158436983c50b6e1b5404086b491b3051c07941938ab616b20c3c1870312064c4bd418791b2061c45e414180b605024adc947118206644ad47e386461f8a36bc289023505061d481408bb70ecc1e845b78c6a16dc07586d48b6f18d42b480eb0dad1296047809488cf0be4252418d884a10dc3088a63033603ca016c427056200b420585db01e6119c2db40318062063223fc03f052a11fc53340b589c202d22a8c3f3090113e6155806288fb025c23e83b70a5628aa057c33f006202bc27c85508eb303943ac45c58a0e14542e2477d8ab629d2398c3750a0e291a214c77d01ca1cc2003c429088e066c003486793020ac44334939856224e20abc41508f101de241845100ee055a4f4c28905c124c63cd874501021eca418c0e50ce11eae4d289a90952269a332c6690cca034216cc2d9074501c603880908c0b13b40f745558aaa28bc4f284a913cd15564f489ed097a27ca2a9c55314a215544ad4553923224b40b0890c82830c54144814088e311c430243578b4a07cc2f683570aa50f1e0ee83c68e6727d4498816512e916060dc82ef094115fe0ad847c8af716042bf87ab0af615943d846a99062) (ReplayFast.packedGroup 6 0x3bc00a801d076617cc03183e907e2021422080df022609ec0ed80e900b604d445082b90d6103a60778021004a0ecc2f980df01d21a4a09ac11303b6016c09a41db81be0c2432c41358226008401280ef002a00741d985f300c6021406f83f507d2221429e84791145044e010802501de005400e83b30be6018c1f483f1010a110401183f901be144c1408a23114a284c15883fc81df037c2c2808580420094192828309321712011c02301be1a32011c023010a1a2a011c67f01de076c08983e901be0fd423c802500420a0400a8285004629ac1908a370bbe0a0c0dc81c5026a2a520edc3e901be0fd40778479004a0fe4289802105021a24089846314d6177c0ed813b1381044e34586830cfa18e434440ef804a00841928283090a03bc34586830d1e19f430981130a1d03be2e6802581be008414286a9004a03bc346868b0d0619fc28383110cfa09bc3f18587090a07d2137c0df01de1a3434586830a0e19fc35483f907d2144c1fa84790b1a09bc34441f5804a037c35483f907d2144c010828114260dac50d81f506461a5a1b5c317004903be077802581be1aa401242b981be10d4074427b81be0ae435640df8bea13241e2827b01be0dac34545f58cd203ac32643fd81d6194a012c6a7004a19ba13dc3fd0ab600841db8a4504f50ff61fe869b0d3a15f433f43fd8ab600841fa83f907fa0fc41f486570d4a0ec42f984410bea15f441845f5802a007403182810d161a0c33e8651086a0a242fa46578cae03ac3444717855a222a264c7d301ca03bc337419992ba25240cc88c2898f0ed451e437386e6204a25ec1d9098e12e2259c7330966250c0b389168967058c0b7898a895b12cc4d889b9095a26ea259c4c9097a12cc4df44c9899226ca25cc8190972130c50e44c7896a131c50c44b7896e130450e46dd82ce22a2284c6cb0a121b12314c0d3046105663148158870b12f44cc42e78a2a141c36e82e686630cc41c2419f92ba26a40cf88c286df08544c741cb86de072a36dc0810db5111628a855d08891c2638487168daf0dfc53944c9895226d21abc30506ad1226253848886a70d4c26446d386721b5a201c4030da50976125825c8e2723fc4d6833f13811afe18d83170f15157e07586be8a47157c291456d8df215b438945718afa15c238ac3250bb517261bb805b062a17222b8c5710aca1ef22b6c57d0ada1c5a2b1c5630e2e15d438c45638ad2158c38a470b8f2e15943c943ab87561e8a12fc25f0e291c1e07187068e131b3c040870a84bf1b34040870884bb097c12e87208ef31de43dd448989121e9233cc6790e7916ce1ba85b28d83039436046c981ca1b22291c4630a451ec607280eb0d911ebe07286ba8f5b03ac36647a3875a0d523c7c0eb0d851e2607586c48f0303843a347798e9602043d046958d2a1af23b9c0eb0d9d1dae07588408ed303ac07286ca8e6f1cdc17e47658f260c543ce473785f60d7c1c583cc820f0eac283836f020d171e39b85c68ec3014c55a4753883e05fc24041d384d2074a373c17902ed1b5e1db80cf0745171e4f2887b0562276a234c0171465062e1db87f682ef01b423440038316079c2e385c30f822954001415182ee054236ac6d70daa1b9a197c2ab065d1d3e05389e6830b06144ad474393d612ac4f644b1896212ec4f94739925e05944b947378e6e277415988788e6f0ab4157887c8d0b1a144f5473190aa21fc0b28862831f063c4f346b38132028400246ab92d224940b289d6831306244a94685925605944b7456f9156059445c44a580e61292233c92702ca25aa0c7c96d02ca24a20c4c90902ca25120c2c1891172061445a41898312063a1a4c34908ae15ac233427b8d661aac34285690d4d0156048873100a909de13d82770ade15d43ed45a586e21692398c0510121181e0348606800f295400341918712064452e46d5814a1b5238dc2ab06551c160c88a868e07027c46746eb85560a52054c0a913cd0b3e07d82cf08b11b9e04c88c0885f01b40de842e848306b422b824084ff104c0198045055e09fc543424182e6226a001c241000628a2371c3c5086d0eee01785dd07751b4e2548a888c631074318407f82b601fa336c37f0cd91a8e36083150d7d1a7e34f80830e711a7e39f80870e411a6607280e10d2b1bbc04086f88d231b0436282890d7d19e607086ee8a470eb429146778e7a118c3a442498cf219dc12487b68cf31d143b0824b0e6d19de12a825f0f0119d638280e10ea518a62b586288aa3056c51a854f08b2154a1f3c3e70aa119ce041877286170c14185448d80b6225a244c48d0912121c3b4448d8f4612343b543d5891a0c1c04383d48ae70c94082405d805601743bc85fa8233104c08c436985060da20fac57303e919c61b786d28bf700ac06b4391807e17ea03ac39100e911f603d847c8b03136c2c0430386061cc2110c33304422982264c4750b7e07b454d4383861e121c1c184c88c5f18bc2f94561883a0b221dec3530ac10c2e29383bd061519b619083d28cbb28ec1964655873a0e7c11743558e9e0384381430b86160b4c1aa86188213042432e81630ca9197632e89288cd721ac0b188608ccb23ec0ae88f68cc314b4119465d8212057c48e465592da05744cb463592ca18d455589a08c6b293c0af892285070a0c14282f70041154e2a986350caa)))) (q (q (ReplayFast.packedGroup 6 0x541b443ff807a11ba1fdc52d07fd0f2e398845502de058c434422f8406036411740fd81fa0fec1e542c58ffe0b12222c739088911ce1db857908e5127e35f877e8927238c46681671179115e22b844b0109120e025802688ef156c2ed4169804a009a0a9c43d02d2054a23ac48308ee11d4062815382a6214a241c4830926031433244938cd605760ae8862890723bc062885488ef05a40b188f488eb23b40af88ea861f0c3c1da8a5e88db151c04b42a785f20bec15384d9093d116e49d816f1429114e1ec86aa843f087c2b7816f08a5063e0c7845b02ce05bc488445b930a058c49e445590a2059c42d44538dba087a222c98913e6058c4a043fd8ce61d6c04387268303056c06e401d8762007200fc1810d09004600f801100fd0f6e0b4890e87b30f640b38163126d0f66487816f12f9007600e854c86e7124c27740e38a96038c1c6407980f229c40424313906e1834189436d81ba0d5601d83e885cf159c1b942dd8aba0b9a140c5650b65097e53f8084832f03e40cb408b81f6022a12ac55107f9000e0ae8002849f0a242f285f905ba0db2126c5fd0bd2089e14483a90c41038e2948280817f02fc2b48768817f02fc53a80e5017e0ecc1ed80eb0d46038c14886911422089c29686bb049609a44ff422787f215340f084e7135d038e3b5876901ca02fc1d983db01d6089c11186c4817f0f142ad80e30ed202042c187ad04aa1da412f80e3078a156c040824d049e1cbc05f861684bf1da412680d307660f642224227844e1ae2126c0e30ab60f143b48081049a095607185830ab60f143b485cd0102088c3d686710f11038e22983550b06038c3aa87570ce2093c39640e388a60d542c1855b078a1c1c12a867101c6097a229c643044510f63358852820f1574083442b88aa072435b43cb8a2608321dec65b006e20ec0b287fc86931e8418a879682ab0d5418a878c82931e7c18a879480e705240398021064a0f0407d83b302aa0d241ce839f08b601d42b583bd041e0f2c0fc88e8879713c421c8482877b05241e08325004201cc1d9815502e5072e0e5877486930f041928021029201cc1d9815502e60d221c5c47505ed0d261928021029201cc1d982b5068610bc0478a4509aa04fa0aac155045a0d9422942d5864a1cda0a4c149050b0d7c19285fe82930c9417c838b02920f320e5c72701021d620a4c32505fa12140108149078a0dec16a828503961da216ac32505aa156c1bd82f9071600842b58149078a0f84058834901d61c221a4c25301ca1dac075850885ab0c9423b82f88397038c393872503961c8a142c6b70dbe158c36d414980420c942c183cb02920d7c24a834908da0ef2113c24f0ce10086192849900421cda018c5dd006105ae05e80b9004d0236046816b0972214a0b5c16b02da2152046c86f10b605a443f4021893200841d9808d064a070403980fb087210f414284bd044e0bdc16a834f0856195225ec3b3073e0cd2046c1ab00420d0c0de808c897305bc43544ad864a13742ed408d82ee04fa010c08d076603ec03e80210135120e14181db087a13c2010c0b9004112060fd820c88ef0e2c522447586be17fa215c1f903b5052617e82fb06be2272033c44700ce05220cbc06900a6009a045c42b011500a64bc8029032d0c5e23a831706321c4223ac799063e1e6a15cc52d0c51075e0eb82b9134e057c4be42b982da0ae20ebc9d712d205844c941979346252c0cb895e83ab12b425e84bf097105d636486f680ef07540eb807702e9056e0ad863688e7056c304401d82b600721f3c15b07cd11be0ad862a836b056c0da400d82b600320bbc15b02ed0a160ad828486a70d4c35a446d82b616da22cc15b0c1d114e0ad85d68823056c208407782b601da141c2830d690f5e0ad83d6816b056c05a444182b618ea13cc15b04f110160ad860487ff056c22c43fd938e1ad20aac15b02a9004e0ad80128193032435a43f98b7e1ad21fac15b14950e060ad838087e3056c30043e982b62a7a1c3c9670d69026e04d86b486d7056c229434f82b6120a0fac1f50d690c8e23786b482ff05fc35a417b82f61ad20bec17d0d6905e60bc86b480fb01f435a417182e21ad20bac1750d6905ce0b986b4829b053435a410b82161ad20f7c15b03dd0c4623686b483db07b435a409782b6025a187c15b09010c3623986b48223044435a422d82b608b20f4c1e90d69052e0a586b48463034c216852d046229a41078203084d0c2637f879101c61d32183c037060e057c0ae87fc860f20940b187f8859f253443b89d313aa00b44eb421984320d3a15cc16712b9001e5318006852f036c558408b88ae076a00ac01501150a1600a82ce850700542024281802a16ea130c01504c109ee00a82968177005405d40c1802a030204dc0150135035600a80d481a30054068426f802a14ba0fac01508ed076e00a83fe804f00540134181830224fc0b18986830305bc0b3891282a7057c42841359002200c1d14113826a044c183830d0f9104d61878319063e1f12089c7cb062e1f1a077c4750d6903a61ae83cc81bf0fdc1f583cd09ee16b2042c1810aa61ad203dc52d070d009603d86b480471a8435a4021802a03ec518401d8a5a054a00ac015104e132200ac023010a005400e85770aea1ab200ec015010a008c06f86b10afa1aba00ac021004a) (q (ReplayFast.packedGroup 6 0xc9408681eb023e08a41e080d307ea14ca08fc39d0a620be41538a42821b043419282d509b20f42086c10900360c94278849909ea156c0a8810b078a072c13581d682130f043038109072e0e740864109864a0bec17c84d51485028e21e815302ba215200dc4ad0035014e2e3826b00a613da00dc3250036176a029c1cb04e61c7201cc4a505f5006e2c184cf09ca006c2c783250c6200e402981090ea6113c1c540538042083a01cc3250036163c267828505ee0e7c272817f0a3e00e40bc830d0c62014c051828280a7163c13a832500a5028e09f811f0ec1014e1f780a304de014a051c3ef03f2014e09f80530242071c12284f680730c94267873680370c9401a801b099e00a400d84cf00720c3419281050bbd00e601a836b08de142a00dc01b07d60c3400884830c5e0daa014c0630c460aa417e401b864a16442ef80390dce0dac077831102fa0c942798495006a16442ef82750c46018c094801b03b600a40fc81b88053235c1e2826b0052072c3b182ad048e096a014c8d7064a00a415689ab11be028c5014029833200a40c342ad896e02fc3bb85750ee900a60148199055a028c46a42b38796063c159801e864708ec000410982120b2413a40fd87d603dc07e430f80b609d2184ca7713910bbe231800084eb09d4072855e84ef02fc0ba41818a5a034c1e083b7030109d639d80e10dd905a603e81688433138c04b41098212247c15981530b8d079e0698ab6837f0f9c20d830f153906f60df80848373034c137416d851226520afc01700fd056e457816f11c1051e448888d0a7621da09dc00113e212a44fc412589621d0a08cc119098621ba08cc16702da2182078c3a708f1035e4638167116d02a64f2898302c624ea050c07b0cf608d43434093848608ac38f405987d200ec216404986d607b2000c04913361c0c02c800113e60bbc024899b00d22a0409d4059861201260af8049000227cc2c0827909b2056a024c05912a600044f9809310fe01244f380a1119e06e415a404982f600044f9824112e202a44678049125902a602581b905de29ba049c00113e6029c04c89e70b02233a02cc00113e6049443f80a901260162054c1250e9e21fa000c00110fe02a4052899a800304cc00040a9800200f4054887f0132233c034807f02f502a6097800184320004054876112a502a60008323043202a415a887e815304644cd80a9125a0e240a3827680030c8c08c8085133602a410c892d090a060c0de81c112a6275c13a80010b5e298c2d185c301e2079c4ef8391096900064cd8275014a21fc2428705000204f44f584b5068e035a191c119010a266c0bb813b814a21fa08cc119027621fc0548219125a0c8c13b81730b4225c4003812312a50c8e0f78437064a0f5a08cc92d027621fc01580a90432060c0d88953152216bc2d1827702320bce01f846e827704ec10c82f300d200d403f42f3925a102408185a1024a254c00382f2815302a443f8137061313244f342f382e625c2054c0a9133604e4496802b13ce12144f58555081210941598a6c823304644ef42778bf603c44f5839113bd08660af8703133504ee09d89ea82bf016409b887e80b30164467809910fd056e2ed843681d3295c2ce836105e502260a0827680ef125c183815a80e30cdc18380fb08a2076a032c91b02be0f6a023c3b707e61134235845108960c8c023839b072a033c06980d9001a0b9401a803d007e019410d808903de10dc0fd82450272048c10680770a8a01c433680e9028205d4184805b097a21dc0b1885681d307ec1068545048a276448389ff12fe22444e680c50431022622883b7008e0e6c1ca844d06460b9401a803d01b211d403280d308d605d40f18245123501963408047876e037401d844d089e0d74074832308961144235839302b601fc237864906ca00dc11480650ba619743ff830706560f142d681ef0ab6060c09a833502c6201c3f987eb008e068c2d785b514b2165c03382350ef224c434a848701c2022219ac7fd10661fbc41e85ab101504d60938125059503a62278323089a0edc21b80e9026a00f41e083b7079a0d6c17240e981b203a209ac135076e112c2278437066a11ac31387be826b1134227843707821b4c19183f3076e04d406981fb086e176c2a2820c826b113c228844d026a1ba43948a5e844b08942c38634896f1dbc3b6855d0ee112be01d807e890700d40348482874f0e9c26284b688f311e45108a1f095e26f223cc62d138612a425f89c486cf0fac1fb847905fd0d861b083668a5323fc47d816f11d9146601f83e887fb02fc1fe450f91e223e40b189048a13139c27285908a0f24e42e844f789ee22244fd82b1140113de27b8887056627f227bc2af0e2d1376263859c8987057c434438589ba130c1c244dd93ca12fc4cb44c98156266a25ac99b13d612d44f943738f560dcc25f84af140d0dce50284b5141509760f58372845f09b41174141894e05042b680eb0f020506253855b0ae215942be857b0762050421a83cf0f2d05062b2864f0afa13243d484a70af6156c37e85cf04ba1c2c28181408993129c3be857a84bb15942be84a70af6156c37e85710b9e146438580b100b61d720e5c76304b6091c12e81ca897b25dc43282b112f50bfe07b80fb0109005600a82ff004d12e606e87e701a111562c1838c86d3) (ReplayFast.packedGroup 6 0xbc20a80b6805f028c01789e1011e054403380f7020609d405b806f0836143c01889f6805f022c091802f011e028c0338151016e106c4418381012e21e4019841310ba029c2808842814f00440458535014621e40da846f057200ec42680af03f621ca017c08f014600bc07b806702a2022c079841303de049c0c180a7005605ec4a840f3814e276a017c08f02a2019c051808b03de051405b81830836041c4ee802f120200ec2378099119500be4f1802f0b42298c0798123129d041e033808f011605140a880b7083607bc0c1802b029202c4083803113de045c2d08a6301e6048c4ab410782a202dc04b817f1546106c0a280a300b60ac408386f301ca1b120a4c145029209d41588903007611bc087414981160514051815100de240c05b840103de060c0158099114e06c41cc88f280df004400683f1028a00ec013846f00de19741bf85cf05960d940aa4031806200ba047c0670146022c00083cb088a059404789750292101408481830056000420681b102f606220a4c00102ca022c05183cb011e25d44b580f712da13a416d812703de06240c1827e811f156c21b81490302023c13a4149800212ac21b855b029209d419381710211052602d814909d605d2033c92f00ce02b609c808a80cf028c49381990002102c4868855011603dc00f82b1084a12a413a818d1212100c3088a550bb202b422381ef030606c40d78429091e087c229825900cd0666051892710aa066407b892b056209d404c800d11562a1419084368333029c0a2892882f71e1454841518146022c27384e101ed028e01f8013001a034426e803f08de0fa405183cb0213026410f40a38ffe107404580b70a1210da045c08b014610740bd80b681570b2c13a40a3814602aa059c0690036003404840a3811602cc0a280a30212265413a80ad011605144cc891910d6025c023857f0836267c0a8807f00760eec47d415180d21b520a2c41509be02de2bf8047012d02ce045803d083e01fc13e80b309be08a423e40b3811609f401e807f083e028c084882504ea11f4056c327086d022e0a8808d014a0214045842f0da9022e0428519033209d4084808d128e01b41aa827500b623ec48c802b010a000437085a10b4e298c2cd80b70f9e02cc547898d015a105c27f808b133a2a440c181a1028a29e20ccc08d128e011400089190056021403682ab00fe00ec47d86e10b52165453d418192d60abc4b6417f876210da0b0c7e110660ac441c40a383c607840bd80a50fc205841dc8097008e06042bf8443083e028a0bdc4370036003454286d482c300040468161007a0fa44314171801a0ecc0ba805b150a17cc13a415d85121bca090c18303de10dc00d8327026a0f5c13a81211085054e0a9810e82ab086423683930a860b920a9c4a91102255401689e082a30ffc36a410990d604244cc414992de0ac44b5413580360ff434f4121919a0ac4465411f86ca0ccc1624107823e240a055c0ab020d047e4ee833f13dd04460ba86ef08c61bea087c87d01322332084c2b11329041e4cb80a710d502ae05580a510f5040e44089e1056227b207bc2c90b8e09d206ac6fb04721b92047c37f07a501e6082859c806f15142c1803700220e042404073810a01e42a183a2806f0ecc1e080d300e60dfc01b808f070e09b4534408f83fa10b201bc42d007614b410982e507d211bc1b28333045200dc03a82b90a7e0c1c0db8135066a058c40387eb0fe6068c52d806680e7034c1d9842d007614b41e0807305ca0fa403f835b06ca01d433082b9079a16e4100832b060e06dc30f407584da08c2039c42d01a6018c213817903fa1982031c0d3076e03742968203070e08ba02fc05f04e90146150827480730f3c13a402988ca0c8a010c37f04e9007641f82748037006c2e6827480370aac00d807300421e0437c401b803a014400d804901090086155801d06d60aac00e805100360c941e281ed00fa021403186230052041401082a9090a0d4c17c82d1021e19e423b877901021d243a083ab020e184c0f9824e803b014400d832507820f140478073004200e424880f70766035403a81030d2a04242ad86fb003a0d4a081c2750866016c081810f862a19e2081c5d1113221ec0b781030676169c29d828f113e08f426c810d8426097a03ac2750eca1be43b687bb0e8e016c04182630fca211c44480750335035604780f704ea15cc039832501aa1e743b286f90f4e016c14488970bd6224a06ac08f004203dc13a857300360c941e2810d01aa160c2bc829100a5035608680f704ea15cc047802100e60c941e280d50292123437d40d584ea0dd4084805b112e055418a83490e7a03543b3410d80720c9426a85da82131a542ae86fc81ef15cc19282a106fe1b44535403987660c94047802100720e742b5839f01ba1cdc0fe88e8811f0c940828325011e1f0c01f82a10dad023e028801b010a0c9453582750e2a13a426c82b314d609d4028801b010a07ac19283c5004a023c029839d073e14ca028c3b300a1035613182dc80a303dc00d832507820f1408480d5021a043c0bd84f1092201d417a8ab5056a01442c780e904ea014c069811104f5043e0f585d4821b0ffc06ac109064a03dc00d810d023e13c4248810b007a003403f80d505ae043c13d411f821a0c940f5811f024205c406985328243))) (q (q (ReplayFast.packedGroup 6 0xe32008c385000100360068177005d00360068011010a04cc017400d805e1b9c006803b00a50036009802f006a003406883b701ba01fc00880770a8610dc2e78468805f00441db8047086e00cc0248543005e01dc01b402f805e012602380488067011c00883b700661534042806d07f500ce023801f00220edc03084590065018601d83b70a5a152c20d80b680b300ec2c540478076007c008834307fe014c08c80a5008d014e20f80b68093004404540478132035a01dc08f086d00e61f7850d01c500c624d8368805b05d43d880e10e890046016806d007611cc0bb801f002201fc1a1803f007200c427481ef0356001404c815a807300b403683b707f600ec2a7850308e6156c0bb801f008e0d3c05783c5007203ac07087790e8e1cd428b872a808f0164016403b805a00be036802f088500b621b83c100760edc0168047016a0124029803506d601fc1bf811f1456150c1e94053808e02d401d801100a618c42cf806080a7007c05482c904ea219c0b185068093011c05a83c1078a0edc114812f007a027420f82e504ea295c05b852d03d6014a016c03b0022063c06280d5025e027413a8a57005a007a01dc4370166012427380b7083a1044023803b0656127409b806e81b71e0434a403b876e012427380b3007603a405b814500fe11bc20e841f03de0c842e9827506d6036a074c35f06ca05542d640db803e06dc15c8245097a058c49a89330562215a059c04909ce02dc20d841f07020edc10681e701b9028614684230b3a144423f40498142156c024812d001a02cc06d8a85043e026409b83ca81b70f14190827506d6007c1e5805b0132087c0da83d904e21a52059c0a10092162a050c437009202cc050803f12c20a5415e885e8167173c1b540a1876e0e341c780a10c1612ca050c01f076e1534295838d028205d40508261016604c421d830f079502ce059805b04ea0dfc15140b3825a0f2a024c1eb09da13ac2bc838d086e167c059813504ea2abc38f826b0092211424982b111a903564c18a1502ce2792062c131031d00460088275062a0c6c062849f01ca1d42062c01104ea0c5418e808f0ce9027609882c90a0a1672030c57f016a1582008c01103de167c21b401186020edc0f580110c4a044a008c3010022018418080d5018a0a840f583b7013a06d415c824908a500460f5801080c30c0406a81eb01b600461f882a1002202dc20a841d05920184241877b00fd036e18f83190602031415083b70022004c04e82f3090606d400f8a6b062e0ae411a8786813b0ef41e1830105f2087c1ce809d05ca00d41e540d5835606b451c40c585420f0c062812f026203a41b181a6818b04bc09882c8815f13b4202832d035606b451d40ad864209d2053c14d000d023e04780bf0ee60394047c0a7011e17342dc837b04ea006c05680af01c21bc2057c2e90bde178407082270de502b613a86bd0e82169439f40a78cf202fc3ac408f8b9a088c2e682750036023c05680a70d9a1b0c36583030d89029e07280a6815b1b0433c40a784ea1bbc45886f30de20c0c37c408f8b9a09d400d808d81c203ac3a3873d0e921cfc181874080e30f1434a80bf0e11019603280a501322322032c84b013e21c2019c269048a0192017c4af085900ae0f6810b04bd00660f580ef021610e4046826080131e0c11c87b8800f001c0948457001200ca003c02f07ee0fb41f980850506011c1f2808f01b2036c015801900e200ac1fb83ed07e60214017807d004a0a0c2278457002a065c089832d000d01c60158085089e1134047802f001201f422b83c1052e0ce403840a38d660294462408f811e0ecc21b401980320ce454283c314c1023e06e80cf005e01f40048457005601c60cb803384d2073a017c009010a011c226844f08ae0fdc1f683e500e2125c14b843707660374047802f08ea00ca047c03504ae0342015c00908ae074a004c02b010a011c069800907660892015c08507ca0fb41fb81b9008e113c22b83f30506009401583b30b1207dc2bd807d02d2005412b832d0226227c2bd832d022602944db402b87da0fdc1f281b903fa0f82004c085089a113c1f683e500e2125c1d14007810a11342278457000a0294416882b136a257c48e894b052e00ac07a800706b223f40048598811b02140a6808b886e019e006808500da0bfc0b583b3078a03741f080d1006a007c04680a50a52031401984730ab600e634a82350f5d00ce06a823b108100b64338167005900c6164827508b600b40b78506805b077c507401f803e04b4045401f8146022c018801f0366049c07b84db03dd007e00f808b0062090426b802d079609e4084402d882a110200fc08b0062090405180f709b616040f781b7003e025c208844b057212741768437146e0f1413a802d00b6091443b402d82ea050434a8769086a043a00fc0a301ee022c0908031048200041e5801f031200b42334031811600bc0568039006200cc0d581ee8073048c04540318116028c05680f7005e0484018803303de06a401c84430bc6025a01cc0330072162c019808b014603dc0f781a9059e000401c83c900ce0db4069824880cf028c0a94039886e00e4092813a80730ecc0ba805b007100ce04580a301ee01b40f5843707820ecc193822d02c209d2018c0a310f22154440885d0b56210a017c08f02a2) (ReplayFast.packedGroup 6 0x9c465808d020e05743774027886e156c53a83b3003a006c0468107013e1bbc0b686f2802f000c007807d086e0ecc2ad801d0036025436a84f9009a042c06a801700c204cc224818502f2000403c8537133e027c46940178ab610dc1d9801d0006006c04a86d5001e042c06a807d09f2013401285ad06c60d7c1ad8017030a04ca00bc437076600b2001c00f086e156c00b8003015e00bc02482ff0a5600640154003886e006c0138095002e003c1d9800300c203e422481fd04da03bc0bc80790a7614e42694003801e042c21b801b004e025400b807d076600942ad801d14ea02a42d6836306be0d6c2ed8115022600b4042806f00ee04cc03c819f046e061c02088d5115a237445d8407000500b621b83c10ab603ec05380a1026203c4068813d0256015a013c017001e10dc2ad85db004e01dc08580c9013200b40928079038a14ec4d3809f11b5009e007810b002e003c03e8437076600942ad801d006a03c40bc802704ae13e2013c51f0cbe009a01ac00f002e01f421b83b3004a156c2d6836306be176c09e806f02560bfc042810f004e015c0e0855b024a01e429d8237028e269c505819112b1009e0688a8d004d005e071800f886e0ecc2ad85ad06b6176c00e83c1006a007c00b808302460194007803d045a040a032c4370ab60ecc03f806b00da03741028102802f156c21b83b3003a16b4006813f11620d6c29c823900c2037405e807f002e01a427c806501ee082c033413f801a041e3b4857500f1002611c8107001104ee12886b704a61b3a093c9cf042a281201dc03b015502262538088805b049c01641198426046200cc0190059045e253871a81d3045c0744037806e03a209ac4a714f9007600e802c80c7018c074407180e200b2015c213005600b203ac07501d10026109800882670ab401641318426056205ac0b5005904a62538366817f02fc0164097894e025a057c0af005900be017802c81ab0354016407b80f603a2092c2130489047625385408227084c38f4111884e03a2084c4a702ad03e61f080e881e7185c07440d9894e0efa06bc0e9094e2ab2069c4a7154103162538266818303140744023804603a205dc42d01d1029e10984428147053c07440a18426128a043c52d01d1020e273802c80ef13440164073894e1272037c4df0059018606980e880bb07e40744053894e1612025c1f701d1011e1098268808b012c2e584f88083021c041873e807f00cc082400583d200fc00281cf006601040bc80f2808300cc3208105086d00160028033008218fa002c03f006601040128005024a0b0c03080f302f2074412b8091039a0e7c2634005807e0ed401980410086029c09f8005010a04940238053069a0bc2002c0330082070409280d700a604140028113014500fe01f802501f200cc0208a67008a047405d4045806601045338125008e03e408e80c08083107420c80f28067010c050806f00ee10dc019802d0082011403980d9010a052c09f81bb00b903660f4804080e701040f480430082011403980a100ee01bc09f4099836e070c0424073836606f202ec24506e501262bc80e8808b028421b83b3083a010405680330782012402187ff02f205f40128a75000e01cc1d080d907b901060508437076601040248192808310dc1d980a1006600b4056806f00860094022812902121284244826d00820f8404a871f013101061d9804104aa025402e809991ba02644474109825201140508437015a00cc04a802d094201e409980e10392044408488e6825301140508049086e0ecc2d68025006600b405683c1078a010c5388131157205f4094807301b20f742a280790d3204ce390873d081e1cfa039c33300e60882098c0d30ffe0ccc0c58220825f08dc1774045814210dc019802d015a01dc0378043025a128402280eb085501761218aa50e3d011604a81e501d6039436186b705d6122c2fb88e5109222cc468851b00ba09c402281a4825b03ac360412783d6049a094c7ff0109049e2688084814302a41da8a490252028419481270086009409283e507d60c3412f803f0932131c00ac39f019e0052094c1ed024f02841974125807e1baa054c03f0151028601f80a90dd6108411f40798ed622c2021c59d0846010c375804701420f7c21b8079006616142d6407980f210da091c1eb0059048637880e10e7d047e019802c800b044c19680048233099438f84a306e5045e1018036811f16e4016403980420cf200cc3b10b0602bc05a803908e2006412e405180420144047401b803600b2087c14b01d1032606480e882131bc424586d8820f1d24040879e820712cc04481eb003a006c04a821f0856016c1e58035806a057c27c4089801a022207bc00d04fa06fa078c0f109de00b207ac3b300420f32079c1d509e200b2077c22b01d10076019801c81d303a4077873481d3038407440ef81d603a635d80e50dc9038e0f6802c81af014417e408f813a29940474019801a0062060c3b5097102ce05980c08013003400440d5801a0d4a062c00d070d02de00681f4816b02bc22a4097801a025a059c00d004902be00680ee81530aac149409d859a09d2047c2c704e901de15f827480df0b0413a4061857609d2029c43f04e9012615e8274808f0df413a403b854a09d201bc14b046500ce1938274805f00341fc40138a06)) (q (ReplayFast.packedGroup 6 0x145401086450c8e179c2a480130d8e007417340138006000418080190d9603dc008803506ea006c28e8013004d005600a800d801a000a005c13b001500261ea8008804b025400440218202002a00fc2d3001100761d28008803701bc0054017808a0022003c0eb00150016125800a8003007c00080790012002c002804100de00340f48007001a01ec06080c900ba012c00d8031016d001e0928047134500160058019086e03ac00583c50d6e1b2c00e80d30e11000e03c80018016002429a8049002e10dc1e080010056000c02083b3000a01840038033136620ac05740078012002c01780010122001c029401981ca002a003c009000a014421b400580160004001802b030608dc12381151325000e004800b086e0ecc01780010122012400b817d0226000c07280eb01f21b0c01d86330d89000e0058437002e00cc08280a901e900060048041007e00240058007000607640028113086e0ecc0248001005e03e413880e501d61b3c31980e3009e00ec361400580160024017801700920a1c00282e1090a178430e807e800700240058113002e043c0248535010a010c0378003040a16c4389804e800f14d400384370766035a003c03f009a002c21b83b3004200f400b80330a6a009402a810f01f2029405080df000e031401b8437076603e405c801880ab00240058437015a0eb403b863d0b820424169805381ca1e3a00cc00b086e0ecc00b8535014205e406f8018809b041c0058009002e00cc037804d009e0a24029823702fa2652029c00b001210dc00b803300a301340278049007603cc21b404f801603943c4404d8c6610da01ec00b002e00cc29a80bd086e1214039844b08360ebc01e804d0e1e0024005802f00de01fc30e819d0c3607cc2ab827101dd00f621b80ad00790136004800b090a00bc024828900de01fc559861c807f002c07580e50d6d00ee00480b101f60042005c00b0dfa03843a54037807605aa00ac021002900a600483a505a60202005c00b0dea002c1e280f70d29007e0088436802b027401980aa80271174009400b80161e04014843700120ecc0708a750b5a1d243a080d50041002e0048437078a03dc10d83b7008200541d4801f06e2004401f80e10a2a199c331873f05a600dc29380d9013e03c403880c7019a032c14f829d0bca17e4032806901ba1884058828b00160d1201bc0f7086e0f14006801f002200fc28a80e10e7e01ac030808700ea028c01b872b048607c406182110ab100fe07b80da803f002410d80f7086e005402083c500b6036c00482890752023c05a8195017d00560708740802302b407a400f8a4e039a004c12d0cf1000e0018139086e081c104827d0006105c1e283b300122a9c05383e30a26022c081813d066e13ec27e807d004a0084028805505b203e436a83cd0b5a031c180855b00f21a64292823707561d04076873f06621cf2004c0030c660e440824003841210dc1e28207001e025c0338003026e0024079400f801e00fc053400f83fe007c09b80f301fe009403e82070112014c1cf80cf01a2120c01f804f00be003c08380150132013401481250126282402b89aa801f004417c8079011a08dc007405387661122026c05300da01340008991042a269a029c09b00a6049c000409b934a0dbc4cc40938002274410a8a0c803f007c07940898216021200fc1ff040e0ecc1e2803f154e029c07e809b003e05cc0f48093022a0c2410b8079009204b402686990e79007e32f810c8013007c11a8008807f00fc3194051815a0142001c0890005044e0978002821704640014109945a000a083c117000500460088002820704d400140ff8252000a07dc313000503de0a08002812f025c00140f186ae000a077c523000503b633b800281cf0a0400140e38706000a06cc30b0005035e08e800281ab18e400140d3878e000a062c109000502fe2f68002817b036400140b585be000a057c0d70005029e0698002814b03fc00140a1818a000a04fc619000502562c980028123103c001408f8286000a041c5210005020610e800280ff180c0014077905e000a039c351000501c6171800280df0794001406d898a000a035c487000501a6230800280cb117c0014057897e000a029c4c10005013625d80028093118c0014045860a000a020c319000500f60398002806b10d4001402f8aee000a016c4cb000500ae0ee80028053014c0014027899a000a00ec57d0005005e00180970051000e00e8003004e11ec00b402781da005a00ec0eb002d006e006807c8033095c0b440178ebe000e00183c5002e1a5413b8708802f0f14001869901d61d1c1bc8019003600841bd801680330ecc00c83cc8037006c00e873f017e1d6a00ec0e100360f1400186c30e0202043864019803a006405f86cf01d6006200ec0e5003319e400d8121023e006417486bd06ee005c1bd805b011e1d241d68615023500662f885bd023e0a6c00c86bd06ee016c2e482b70c2a1d0200cc00301c201c200bc73d0e820ea4144824d0682140c05a80e6801f1bbc35e86f1075a0ba42f785e10c420a1c144834b0de5000e00780e30006003c21b83b30ab6007453a80a9002e009c05782ff0031009e21b83b3004a156c2ed801d0036042c01380450122197c0378085019207040928993014a21da013c4370ab629d41d9801d0036) (ReplayFast.packedGroup 3 0x7001a000c00d801900021b0c0028061010e03dc36780090046090c07180bb08ba03a4088400980321b2c367851500021b0c07b86b700160022000c0190d9e0034001800500321b2c28a8001060203dc00d86e30d8e004401a8375010611740318110800b006436580130d9e01640028015001e004200ac00d0006006436586cf0042191c2a4801300b203dc32586c3002e007c04f806b004a0a6400d802d086201f400a805f01a202ca009c0190026001436740138006006436580130d861b3c014802500721b1a009c0190d9e000418080190d96)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15820 : (runProg 6 (evenMask 217) (s15820,get4 s15820 0) p15820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h79 h84 h90 h92 h94 h102 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u84 Z1441 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1450 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1453 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1454 84) 90) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1341 90),Z7803,(R u90 Z1341 90),(R u90 Z1341 90)⟩,Z2522,Z3735⟩,⟨⟨Z300,(R Z6853 u94 94),Z300,Z300⟩,(R u113 (R u65 Z1714 65) 113),(R Z2785 u102 102),(R Z4564 u96 96)⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z7258 u94 94),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,Z2049,(R u113 Z2934 113),(R (R Z5029 u76 76) u102 102)⟩,⟨⟨(R Z1143 u94 94),Z7612,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u45 Z2299 45),Z3284,(R Z5713 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6442,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1503,Z7847,Z1503,Z1503⟩,(R u113 Z2556 113),Z3829⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z6877,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,(R u107 Z1815 107),(R Z2837 u127 127),Z4676⟩,⟨⟨(R Z988 u91 91),Z7430,(R Z988 u91 91),(R Z988 u91 91)⟩,Z2080,(R Z3077 u28 28),(R (R Z5225 u79 79) u96 96)⟩,⟨⟨Z1166,(R Z7659 u94 94),Z1166,Z1166⟩,(R u109 Z2327 109),Z3488,(R (R (R Z5767 u96 96) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6628,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1545 u14 14) u26 26),(R Z2675 u124 124),Z3881⟩,⟨⟨(R u90 Z505 90),(R Z7109 u94 94),(R u90 Z505 90),(R u90 Z505 90)⟩,Z1876,Z2855,(R (R (R Z4929 u76 76) u79 79) u102 102)⟩,⟨⟨Z1063,Z7483,Z1063,Z1063⟩,Z2176,Z3182,(R (R Z5271 u79 79) u96 96)⟩,⟨⟨Z1188,Z7683,Z1188,Z1188⟩,(R u109 (R u107 Z2409 107) 109),Z3543,(R Z5792 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6806,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1591,Z2746,(R Z4212 u79 79)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z7159,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R Z1966 u6 6),Z2879,(R (R Z4978 u76 76) u127 127)⟩,⟨⟨Z1099,Z7573,Z1099,Z1099⟩,(R u107 Z2229 107),Z3267,(R (R Z5309 u79 79) u127 127)⟩,⟨⟨(R u8 Z1215 8),(R Z7779 u94 94),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u49 Z2505 49),Z3654,(R Z5994 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6350,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z7811,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u49 Z2526 49),Z3761⟩,⟨⟨Z326,Z6857,Z326,Z326⟩,Z1742,Z2796,(R Z4576 u96 96)⟩,⟨⟨(R Z908 u26 26),(R Z7402 u94 94),(R Z908 u26 26),(R Z908 u26 26)⟩,(R u8 Z2056 8),(R Z2968 u26 26),(R (R Z5034 u76 76) u102 102)⟩,⟨⟨Z1151,Z7627,Z1151,Z1151⟩,(R u109 Z2314 109),(R (R Z3314 u96 96) u127 127),(R Z5749 u127 127)⟩⟩,⟨⟨⟨Z35,Z6464,Z35,Z35⟩,Z1510,(R u49 Z2588 49),Z3848⟩,⟨⟨(R u8 Z372 8),Z7069,(R u8 Z372 8),(R u8 Z372 8)⟩,(R u107 Z1828 107),Z2841,Z4704⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z7455 u94 94),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(R (R Z2097 u72 72) u102 102),(R u109 Z3137 109),(R (R Z5247 u79 79) u91 91)⟩,⟨⟨Z1176,Z7664,Z1176,Z1176⟩,(R u45 Z2334 45),Z3495,(R (R Z5778 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6745,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1575,(R u49 Z2700 49),Z3885⟩,⟨⟨(R u45 Z634 45),Z7116,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1886,Z2864,(R (R Z4933 u76 76) u79 79)⟩,⟨⟨Z1068,Z7504,Z1068,Z1068⟩,Z2202,(R Z3206 u94 94),(R (R Z5275 u79 79) u96 96)⟩,⟨⟨Z1192,Z7707,Z1192,Z1192⟩,Z2475,Z3555,(R Z5828 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z6814,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R (R (R (R Z1621 u79 79) u91 91) u96 96) u127 127),Z2756,(R (R Z4216 u79 79) u96 96)⟩,⟨⟨(R u16 Z787 16),Z7168,(R u16 Z787 16),(R u16 Z787 16)⟩,Z2018,Z2884,(R (R Z5004 u76 76) u102 102)⟩,⟨⟨Z1106,(R Z7597 u94 94),Z1106,Z1106⟩,(R u107 Z2241 107),Z3271,(R Z5544 u96 96)⟩,⟨⟨(R u84 Z1228 84),(R Z7784 u94 94),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u113 Z2509 113),Z3675,Z6008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6414 u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1383 u28 28),Z7822,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2531 49),Z3793⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z6862,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,(R Z1778 u102 102),Z2816,Z4600⟩,⟨⟨(R u90 Z927 90),Z7417,(R u90 Z927 90),(R u90 Z927 90)⟩,Z2060,(R u90 Z2991 90),(R Z5047 u76 76)⟩,⟨⟨Z1155,Z7639,Z1155,Z1155⟩,(R u109 Z2319 109),Z3326,(R Z5757 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6572 u94 94),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1516 u94 94),Z2628,Z3860⟩,⟨⟨Z459,Z7078,Z459,Z459⟩,Z1853,Z2845,(R Z4724 u124 124)⟩,⟨⟨(R u84 Z1028 84),(R Z7460 u94 94),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u45 (R u43 Z2103 43) 45),(R u109 Z3151 109),(R (R Z5254 u79 79) u91 91)⟩,⟨⟨Z1180,Z7673,Z1180,Z1180⟩,(R u109 Z2358 109),Z3501,(R (R Z5782 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6780,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1580,(R u113 Z2714 113),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z7142 u94 94),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1890,Z2869,(R (R Z4956 u76 76) u96 96)⟩,⟨⟨Z1089,(R Z7533 u94 94),Z1089,Z1089⟩,(R u43 Z2212 43),(R Z3210 u94 94),(R (R Z5287 u79 79) u102 102)⟩,⟨⟨Z1197,Z7729,Z1197,Z1197⟩,(R Z2485 u80 80),Z3575,(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6827,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u16 Z1628 16),Z2771,(R (R Z4244 u79 79) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7199,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2035,Z2889,(R (R Z5014 u76 76) u96 96)⟩,⟨⟨Z1122,(R Z7601 u94 94),Z1122,Z1122⟩,(R u43 Z2246 43),Z3275,(R (R Z5550 u96 96) u127 127)⟩,⟨⟨Z1254,(R Z7790 u94 94),Z1254,Z1254⟩,(R u113 Z2513 113),Z3683,Z6182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1471,Z7837,Z1471,Z1471⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z6870,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,Z1784,Z2823,(R Z4632 u102 102)⟩,⟨⟨(R Z960 u20 20),(R Z7425 u94 94),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u8 Z2065 8),(R u43 Z3018 43),(R (R Z5056 u76 76) u127 127)⟩,⟨⟨Z1160,(R Z7655 u94 94),Z1160,Z1160⟩,(R u109 Z2323 109),Z3412,(R (R Z5763 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6582 u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1528,(R u84 Z2661 84),Z3874⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z7098 u94 94),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,Z1863,Z2850,(R (R (R Z4925 u76 76) u79 79) u91 91)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),Z7468,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,(R u109 (R u107 Z2141 107) 109),Z3171,(R (R Z5267 u79 79) u127 127)⟩,⟨⟨Z1184,Z7678,Z1184,Z1184⟩,(R u45 (R u43 Z2383 43) 45),Z3517,(R (R Z5786 u96 96) u124 124)⟩⟩,⟨⟨⟨Z141,Z6787,Z141,Z141⟩,Z1585,(R u113 Z2725 113),(R (R Z4112 u76 76) u124 124)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z7147,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,(R Z1939 u102 102),Z2875,(R (R Z4969 u76 76) u96 96)⟩,⟨⟨Z1094,Z7542,Z1094,Z1094⟩,(R u43 Z2223 43),Z3236,(R (R (R Z5291 u79 79) u102 102) u127 127)⟩,⟨⟨Z1201,(R Z7775 u94 94),Z1201,Z1201⟩,(R u49 Z2492 49),Z3620,(R (R Z5870 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6849 u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1640,(R Z2781 u102 102),Z4408⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7224,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2044,(R u49 Z2902 49),(R (R (R Z5018 u76 76) u96 96) u124 124)⟩,⟨⟨(R u70 Z1131 70),Z7606,(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u43 Z2252 43),Z3280,(R (R Z5653 u91 91) u96 96)⟩,⟨⟨(R u90 Z1287 90),(R Z7795 u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u113 Z2518 113),Z3707,Z6302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6328,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1343 90),Z7807,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u49 Z2523 49),Z3756⟩,⟨⟨(R u8 Z308 8),(R Z6854 u94 94),(R u8 Z308 8),(R u8 Z308 8)⟩,(R u113 (R u65 Z1720 65) 113),(R Z2786 u102 102),(R Z4568 u96 96)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z7260 u94 94),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,Z2050,Z2946,(R (R Z5030 u76 76) u102 102)⟩,⟨⟨Z1148,Z7618,Z1148,Z1148⟩,(R u45 Z2309 45),Z3304,(R (R Z5714 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6446,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1505,Z7848,Z1505,Z1505⟩,(R u113 Z2558 113),Z3830⟩,⟨⟨(R u8 Z363 8),Z6880,(R u8 Z363 8),(R u8 Z363 8)⟩,(R u107 Z1818 107),(R Z2838 u127 127),Z4680⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z7433,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,Z2081,(R u45 Z3108 45),(R Z5229 u79 79)⟩,⟨⟨Z1167,Z7661,Z1167,Z1167⟩,(R u109 Z2328 109),Z3489,(R Z5770 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6739 u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1572,(R u49 Z2682 49),Z3882⟩,⟨⟨(R u43 Z522 43),Z7110,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1879,Z2856,(R (R Z4930 u76 76) u79 79)⟩,⟨⟨Z1064,Z7485,Z1064,Z1064⟩,Z2177,Z3186,(R (R Z5272 u79 79) u96 96)⟩,⟨⟨Z1189,Z7684,Z1189,Z1189⟩,(R u109 (R u107 Z2419 107) 109),Z3545,Z5798⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z6809 u94 94),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1592,Z2748,(R (R Z4213 u79 79) u96 96)⟩,⟨⟨(R u16 Z783 16),Z7163,(R u16 Z783 16),(R u16 Z783 16)⟩,(R Z1967 u6 6),Z2880,(R (R (R Z4992 u76 76) u91 91) u96 96)⟩,⟨⟨Z1100,Z7574,Z1100,Z1100⟩,(R u107 Z2230 107),Z3268,(R (R Z5522 u91 91) u96 96)⟩,⟨⟨(R u8 Z1217 8),(R Z7780 u94 94),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u113 Z2506 113),Z3656,Z6005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6366 u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1353 90),Z7812,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u49 Z2528 49),Z3762⟩,⟨⟨Z342,Z6858,Z342,Z342⟩,Z1749,Z2797,(R (R Z4580 u96 96) u124 124)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z7411,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,Z2057,(R Z2971 u26 26),(R (R (R Z5035 u76 76) u102 102) u127 127)⟩,⟨⟨Z1152,Z7629,Z1152,Z1152⟩,(R u109 Z2315 109),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z5753 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6470,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1513 u94 94),(R u113 Z2602 113),Z3854⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z7073 u94 94),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,Z1837,Z2842,(R Z4708 u127 127)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z7456 u94 94),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(R (R Z2098 u72 72) u102 102),(R u109 Z3139 109),(R (R (R Z5248 u79 79) u91 91) u96 96)⟩,⟨⟨Z1177,Z7666,Z1177,Z1177⟩,(R u45 Z2335 45),Z3496,(R Z5779 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6746,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1576,(R u113 Z2708 113),(R (R Z4054 u76 76) u79 79)⟩,⟨⟨(R u45 Z637 45),(R Z7138 u94 94),(R u45 Z637 45),(R u45 Z637 45)⟩,Z1887,Z2865,(R (R (R Z4934 u76 76) u79 79) u124 124)⟩,⟨⟨Z1070,Z7506,Z1070,Z1070⟩,Z2203,(R Z3207 u94 94),(R (R (R Z5276 u79 79) u96 96) u127 127)⟩,⟨⟨Z1193,Z7708,Z1193,Z1193⟩,Z2482,Z3557,Z5843⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z6820 u94 94),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,(R (R (R Z1622 u79 79) u96 96) u127 127),Z2762,(R Z4228 u79 79)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z7189,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,Z2020,Z2885,(R Z5006 u76 76)⟩,⟨⟨Z1108,(R Z7598 u94 94),Z1108,Z1108⟩,(R u43 Z2243 43),Z3272,(R Z5547 u96 96)⟩,⟨⟨(R u84 Z1234 84),(R Z7787 u94 94),(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R u113 Z2510 113),Z3677,Z6110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6416 u94 94),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1466,Z7832,Z1466,Z1466⟩,(R u49 Z2532 49),Z3800⟩,⟨⟨(R Z349 u72 72),Z6863,(R Z349 u72 72),(R Z349 u72 72)⟩,(R Z1779 u102 102),Z2817,(R Z4612 u124 124)⟩,⟨⟨(R Z957 u20 20),Z7418,(R Z957 u20 20),(R Z957 u20 20)⟩,Z2061,(R Z2993 u124 124),(R (R Z5051 u76 76) u124 124)⟩,⟨⟨Z1156,(R Z7652 u94 94),Z1156,Z1156⟩,(R u109 Z2320 109),Z3337,(R (R Z5758 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6574 u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1517 u94 94),Z2642,Z3861⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z7079,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1856,Z2846,(R (R Z4728 u124 124) u127 127)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z7461,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(R u109 (R u107 Z2129 107) 109),(R Z3153 u127 127),(R (R (R Z5257 u79 79) u91 91) u127 127)⟩,⟨⟨Z1181,Z7674,Z1181,Z1181⟩,(R u109 (R u78 Z2359 78) 109),Z3503,(R (R Z5783 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6781,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1581,(R u113 Z2718 113),(R Z4088 u76 76)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z7143 u94 94),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u45 Z1892 45),Z2870,(R (R Z4958 u76 76) u102 102)⟩,⟨⟨Z1090,(R Z7535 u94 94),Z1090,Z1090⟩,(R u43 Z2213 43),Z3232,(R (R Z5288 u79 79) u102 102)⟩,⟨⟨Z1198,(R Z7769 u94 94),Z1198,Z1198⟩,(R Z2486 u80 80),Z3601,(R (R Z5867 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6830 u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1629,Z2773,(R Z4248 u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7206 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2038,Z2891,(R (R Z5015 u76 76) u96 96)⟩,⟨⟨(R u70 Z1124 70),(R Z7602 u94 94),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u43 Z2248 43),Z3276,(R Z5571 u127 127)⟩,⟨⟨(R Z1276 u26 26),(R Z7791 u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u113 Z2515 113),Z3684,Z6294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6430,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1474,Z7842,Z1474,Z1474⟩,(R u113 Z2553 113),Z3826⟩,⟨⟨(R u8 Z359 8),Z6871,(R u8 Z359 8),(R u8 Z359 8)⟩,(R u43 Z1789 43),Z2832,(R Z4636 u102 102)⟩,⟨⟨Z962,Z7426,Z962,Z962⟩,(R u8 Z2067 8),Z3063,(R (R Z5212 u79 79) u96 96)⟩,⟨⟨Z1161,(R Z7656 u94 94),Z1161,Z1161⟩,(R u109 Z2324 109),Z3417,(R (R Z5764 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z6586 u94 94),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1534,(R u84 Z2664 84),Z3875⟩,⟨⟨(R u78 Z492 78),Z7099,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1867,Z2851,(R (R Z4926 u76 76) u79 79)⟩,⟨⟨(R u84 Z1034 84),Z7474,(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2155,Z3173,(R (R Z5268 u79 79) u96 96)⟩,⟨⟨Z1185,Z7679,Z1185,Z1185⟩,(R u45 (R u43 Z2393 43) 45),Z3519,(R (R (R Z5787 u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6789,(R u8 Z159 8),(R u8 Z159 8)⟩,Z1586,(R u113 Z2726 113),(R Z4116 u76 76)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z7148,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,Z1955,Z2876,(R (R Z4971 u76 76) u102 102)⟩,⟨⟨Z1095,(R Z7569 u94 94),Z1095,Z1095⟩,(R u107 Z2226 107),Z3264,(R (R Z5297 u79 79) u127 127)⟩,⟨⟨(R u8 Z1209 8),(R Z7776 u94 94),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u49 Z2495 49),Z3633,(R Z5871 u127 127)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z6850 u94 94),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,(R u16 Z1641 16),Z2782,Z4538⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7229 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2046,(R u113 Z2921 113),(R (R Z5019 u76 76) u96 96)⟩,⟨⟨(R u70 Z1133 70),Z7607,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u107 Z2269 107),Z3281,(R (R Z5662 u91 91) u127 127)⟩,⟨⟨(R Z1306 u91 91),Z7797,(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u113 Z2519 113),Z3708,Z6304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6334,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z7808,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u49 Z2524 49),Z3758⟩,⟨⟨(R u8 Z309 8),(R Z6855 u94 94),(R u8 Z309 8),(R u8 Z309 8)⟩,(R u113 (R u65 Z1723 65) 113),Z2787,(R Z4572 u96 96)⟩,⟨⟨(R Z906 u20 20),(R Z7262 u94 94),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2052,Z2949,(R (R Z5032 u76 76) u102 102)⟩,⟨⟨Z1149,Z7619,Z1149,Z1149⟩,(R u45 Z2312 45),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z5716 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6458 u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1506,Z7850,Z1506,Z1506⟩,(R u49 Z2576 49),Z3831⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z6883,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,(R u107 Z1819 107),(R Z2839 u127 127),(R Z4692 u127 127)⟩,⟨⟨(R u84 Z1021 84),(R Z7453 u94 94),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2083,(R u45 Z3115 45),(R Z5233 u79 79)⟩,⟨⟨Z1173,Z7662,Z1173,Z1173⟩,(R u45 Z2331 45),Z3491,(R (R Z5773 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6740,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1573,(R u49 Z2688 49),Z3883⟩,⟨⟨(R u16 Z576 16),Z7112,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1884,Z2858,(R (R Z4931 u76 76) u79 79)⟩,⟨⟨Z1065,(R Z7492 u94 94),Z1065,Z1065⟩,Z2178,Z3195,(R (R Z5273 u79 79) u96 96)⟩,⟨⟨Z1190,Z7686,Z1190,Z1190⟩,Z2435,Z3546,(R Z5818 u102 102)⟩⟩,⟨⟨⟨Z194,Z6810,Z194,Z194⟩,(R (R (R Z1619 u79 79) u91 91) u96 96),Z2749,(R (R Z4214 u79 79) u96 96)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z7164,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R Z1969 u6 6),Z2881,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z1102,Z7577,Z1102,Z1102⟩,(R u107 Z2232 107),Z3269,(R Z5541 u127 127)⟩,⟨⟨(R u8 Z1221 8),(R Z7782 u94 94),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u113 Z2507 113),Z3671,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6402,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z7814,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u49 Z2529 49),Z3763⟩,⟨⟨Z345,Z6859,Z345,Z345⟩,Z1754,Z2807,(R Z4584 u96 96)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z7414 u94 94),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,(R u8 Z2058 8),(R u90 Z2979 90),(R (R Z5039 u76 76) u124 124)⟩,⟨⟨Z1153,(R Z7634 u94 94),Z1153,Z1153⟩,(R u109 Z2316 109),(R (R Z3316 u96 96) u124 124),(R Z5755 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6472,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1514 u94 94),(R u113 Z2605 113),Z3858⟩,⟨⟨Z406,Z7074,Z406,Z406⟩,Z1849,Z2843,(R Z4712 u124 124)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R Z7457 u94 94),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R (R Z2099 u72 72) u102 102),(R u109 Z3141 109),(R (R (R Z5250 u79 79) u91 91) u102 102)⟩,⟨⟨Z1178,Z7669,Z1178,Z1178⟩,(R u45 Z2337 45),Z3498,(R (R Z5780 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6755 u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1578,(R u113 Z2712 113),(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R u45 Z638 45),(R Z7140 u94 94),(R u45 Z638 45),(R u45 Z638 45)⟩,Z1888,Z2866,(R (R Z4935 u76 76) u79 79)⟩,⟨⟨Z1072,(R Z7531 u94 94),Z1072,Z1072⟩,Z2204,(R Z3208 u94 94),(R Z5281 u79 79)⟩,⟨⟨Z1194,Z7711,Z1194,Z1194⟩,(R Z2483 u80 80),Z3559,(R Z5863 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z6823,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R (R (R (R Z1623 u79 79) u91 91) u96 96) u127 127),Z2764,(R Z4232 u79 79)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z7190,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,Z2025,Z2886,(R (R Z5012 u76 76) u96 96)⟩,⟨⟨Z1110,(R Z7599 u94 94),Z1110,Z1110⟩,(R u43 Z2244 43),Z3273,(R (R Z5548 u96 96) u124 124)⟩,⟨⟨(R u84 Z1240 84),(R Z7788 u94 94),(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u113 Z2511 113),Z3680,Z6118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1467,Z7833,Z1467,Z1467⟩,(R u113 Z2549 113),Z3813⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z6864,(R (R Z350 u72 72) u79 79),(R (R Z350 u72 72) u79 79)⟩,(R Z1780 u102 102),Z2819,Z4616⟩,⟨⟨(R Z958 u20 20),Z7419,(R Z958 u20 20),(R Z958 u20 20)⟩,(R u8 Z2062 8),(R u43 Z3005 43),(R (R Z5054 u76 76) u124 124)⟩,⟨⟨Z1157,(R Z7653 u94 94),Z1157,Z1157⟩,(R u109 Z2321 109),Z3357,(R Z5759 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z6578 u94 94),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1521,Z2645,Z3866⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z7086 u94 94),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1858,Z2847,(R (R Z4922 u76 76) u79 79)⟩,⟨⟨(R u84 Z1031 84),Z7463,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u109 (R u107 Z2139 107) 109),Z3158,(R (R Z5258 u79 79) u96 96)⟩,⟨⟨Z1182,Z7675,Z1182,Z1182⟩,(R u109 (R u78 Z2362 78) 109),Z3505,(R Z5784 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6784 u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1582,(R u113 Z2719 113),(R Z4100 u76 76)⟩,⟨⟨(R u109 Z663 109),Z7145,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u109 Z1930 109),Z2871,(R (R Z4963 u76 76) u124 124)⟩,⟨⟨Z1091,(R Z7536 u94 94),Z1091,Z1091⟩,(R u43 Z2216 43),Z3234,(R (R (R Z5289 u79 79) u102 102) u124 124)⟩,⟨⟨Z1199,(R Z7771 u94 94),Z1199,Z1199⟩,(R u49 Z2490 49),Z3602,(R Z5868 u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6833,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u16 Z1633 16),Z2775,(R (R Z4252 u79 79) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7215,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2041,Z2892,(R (R Z5016 u76 76) u96 96)⟩,⟨⟨Z1125,(R Z7604 u94 94),Z1125,Z1125⟩,(R u43 Z2250 43),Z3277,(R (R Z5585 u124 124) u127 127)⟩,⟨⟨(R Z1278 u26 26),(R Z7793 u94 94),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u113 Z2516 113),Z3686,Z6298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1475,Z7843,Z1475,Z1475⟩,(R u113 Z2554 113),Z3827⟩,⟨⟨(R u8 Z360 8),Z6872,(R u8 Z360 8),(R u8 Z360 8)⟩,(R u43 Z1801 43),(R Z2834 u127 127),(R (R Z4640 u102 102) u124 124)⟩,⟨⟨(R u84 Z968 84),Z7428,(R u84 Z968 84),(R u84 Z968 84)⟩,(R u8 Z2068 8),Z3073,(R (R Z5223 u79 79) u91 91)⟩,⟨⟨Z1163,(R Z7657 u94 94),Z1163,Z1163⟩,(R u109 Z2325 109),Z3418,(R (R (R Z5765 u96 96) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z6590 u94 94),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1540 u14 14) u26 26),(R u84 Z2667 84),Z3878⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z7102,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,Z1874,Z2852,(R (R (R Z4927 u76 76) u79 79) u96 96)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),Z7475,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,Z2174,Z3176,(R (R (R Z5269 u79 79) u96 96) u102 102)⟩,⟨⟨Z1186,Z7681,Z1186,Z1186⟩,(R u45 (R u43 Z2394 43) 45),Z3521,(R (R Z5788 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z6797 u94 94),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1587,Z2734,(R (R Z4206 u79 79) u91 91)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z7149,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,Z1964,Z2877,(R Z4972 u76 76)⟩,⟨⟨Z1096,Z7570,Z1096,Z1096⟩,(R u107 Z2227 107),Z3265,(R (R Z5302 u79 79) u127 127)⟩,⟨⟨Z1210,(R Z7777 u94 94),Z1210,Z1210⟩,(R u49 Z2496 49),Z3641,(R (R Z5872 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R Z6851 u94 94),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,(R u16 Z1645 16),(R Z2783 u102 102),(R Z4556 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7232,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2047,(R u113 Z2924 113),(R (R (R Z5020 u76 76) u96 96) u127 127)⟩,⟨⟨(R u70 Z1137 70),Z7608,(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u107 Z2270 107),Z3282,(R (R Z5668 u91 91) u96 96)⟩,⟨⟨(R u92 (R u90 Z1336 90) 92),Z7798,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u113 Z2520 113),Z3712,(R Z6314 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6338,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z7809,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u49 Z2525 49),Z3759⟩,⟨⟨(R u8 Z310 8),Z6856,(R u8 Z310 8),(R u8 Z310 8)⟩,Z1731,Z2795,(R Z4574 u96 96)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z7271,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,(R u8 Z2053 8),Z2958,(R (R (R Z5033 u76 76) u102 102) u124 124)⟩,⟨⟨Z1150,Z7623,Z1150,Z1150⟩,(R u109 Z2313 109),(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z5727 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6460 u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1507,Z7851,Z1507,Z1507⟩,(R u49 Z2579 49),Z3847⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z7044 u94 94),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,(R u107 Z1827 107),Z2840,(R Z4700 u124 124)⟩,⟨⟨(R u84 Z1022 84),(R Z7454 u94 94),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2092,(R u45 Z3121 45),(R (R Z5234 u79 79) u127 127)⟩,⟨⟨Z1175,Z7663,Z1175,Z1175⟩,(R u45 Z2332 45),Z3493,(R (R Z5776 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6742,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1574,(R u49 Z2694 49),Z3884⟩,⟨⟨Z618,Z7114,Z618,Z618⟩,Z1885,Z2859,(R (R Z4932 u76 76) u79 79)⟩,⟨⟨Z1067,(R Z7503 u94 94),Z1067,Z1067⟩,Z2201,Z3198,(R (R (R Z5274 u79 79) u96 96) u124 124)⟩,⟨⟨Z1191,(R Z7701 u94 94),Z1191,Z1191⟩,Z2456,Z3547,(R Z5819 u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6812,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1620 u91 91) u96 96) u127 127),Z2750,(R (R Z4215 u79 79) u96 96)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z7167,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,Z2017,Z2882,(R Z5003 u76 76)⟩,⟨⟨Z1104,Z7584,Z1104,Z1104⟩,(R u107 Z2238 107),Z3270,(R (R Z5543 u96 96) u102 102)⟩,⟨⟨(R Z1223 u20 20),(R Z7783 u94 94),(R Z1223 u20 20),(R Z1223 u20 20)⟩,(R u113 Z2508 113),Z3672,Z6007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6404,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1371,Z7819,Z1371,Z1371⟩,(R u49 Z2530 49),Z3773⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6860,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1755,Z2809,(R (R Z4588 u96 96) u127 127)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z7415,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R u8 Z2059 8),(R u90 Z2990 90),(R (R Z5046 u76 76) u127 127)⟩,⟨⟨Z1154,Z7638,Z1154,Z1154⟩,(R u109 Z2317 109),Z3325,(R Z5756 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6492,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1515 u94 94),(R u113 Z2614 113),Z3859⟩,⟨⟨(R u1 Z414 1),Z7076,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1850,Z2844,Z4716⟩,⟨⟨(R u84 Z1027 84),(R Z7458 u94 94),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R (R Z2101 u72 72) u102 102),(R u109 Z3150 109),(R (R Z5252 u79 79) u91 91)⟩,⟨⟨Z1179,Z7672,Z1179,Z1179⟩,(R u109 Z2356 109),Z3500,(R Z5781 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6758,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1579,(R u113 Z2713 113),(R Z4080 u76 76)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z7141 u94 94),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1889,Z2868,(R (R (R Z4936 u76 76) u79 79) u127 127)⟩,⟨⟨Z1082,(R Z7532 u94 94),Z1082,Z1082⟩,Z2206,(R Z3209 u94 94),(R (R Z5286 u79 79) u102 102)⟩,⟨⟨Z1196,Z7723,Z1196,Z1196⟩,(R Z2484 u80 80),Z3574,(R Z5865 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z6825,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1627,Z2769,(R Z4236 u79 79)⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z7193 u94 94),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,Z2032,Z2888,(R (R (R Z5013 u76 76) u96 96) u102 102)⟩,⟨⟨Z1113,(R Z7600 u94 94),Z1113,Z1113⟩,(R u43 Z2245 43),Z3274,(R Z5549 u96 96)⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R Z7789 u94 94),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,(R u113 Z2512 113),Z3682,(R Z6134 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6426,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1468,Z7834,Z1468,Z1468⟩,(R u113 Z2550 113),Z3818⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z6869,(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,(R Z1782 u102 102),Z2820,(R Z4620 u127 127)⟩,⟨⟨(R Z959 u20 20),Z7422,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u8 Z2064 8),(R u43 Z3009 43),(R (R (R Z5055 u76 76) u124 124) u127 127)⟩,⟨⟨Z1159,(R Z7654 u94 94),Z1159,Z1159⟩,(R u109 Z2322 109),Z3388,(R (R Z5760 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6580 u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1523,(R Z2651 u20 20),Z3868⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z7095,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,Z1859,Z2849,(R (R Z4923 u76 76) u79 79)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),Z7464,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,(R u109 (R u107 Z2140 107) 109),Z3169,(R Z5264 u79 79)⟩,⟨⟨Z1183,Z7677,Z1183,Z1183⟩,(R u109 (R u78 Z2365 78) 109),Z3506,(R (R Z5785 u96 96) u127 127)⟩⟩,⟨⟨⟨Z139,Z6785,Z139,Z139⟩,Z1584,(R u113 Z2720 113),(R Z4108 u76 76)⟩,⟨⟨(R u109 Z664 109),Z7146,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u109 Z1931 109),Z2873,(R (R Z4965 u76 76) u127 127)⟩,⟨⟨Z1093,(R Z7537 u94 94),Z1093,Z1093⟩,(R u43 Z2222 43),Z3235,(R (R Z5290 u79 79) u102 102)⟩,⟨⟨Z1200,(R Z7772 u94 94),Z1200,Z1200⟩,(R u49 Z2491 49),Z3613,(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6848 u94 94),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u16 Z1639 16),Z2778,(R Z4384 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7218 u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2043,Z2893,(R (R Z5017 u76 76) u96 96)⟩,⟨⟨(R u70 Z1127 70),Z7605,(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u43 Z2251 43),Z3279,(R Z5586 u127 127)⟩,⟨⟨(R u90 Z1286 90),(R Z7794 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u113 Z2517 113),Z3688,Z6300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6438,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1477,Z7845,Z1477,Z1477⟩,(R u113 Z2555 113),Z3828⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z6873,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,(R u43 Z1802 43),(R Z2835 u127 127),(R (R Z4648 u102 102) u127 127)⟩,⟨⟨(R u84 Z969 84),Z7429,(R u84 Z969 84),(R u84 Z969 84)⟩,(R u8 Z2069 8),(R Z3075 u28 28),(R Z5224 u79 79)⟩,⟨⟨Z1164,(R Z7658 u94 94),Z1164,Z1164⟩,(R u109 Z2326 109),Z3465,(R (R Z5766 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z6600 u94 94),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1544 u14 14) u26 26),(R u84 Z2673 84),Z3880⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z7103,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z1875,Z2853,(R (R Z4928 u76 76) u79 79)⟩,⟨⟨(R u84 Z1038 84),Z7479,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z2175,Z3181,(R (R Z5270 u79 79) u96 96)⟩,⟨⟨Z1187,Z7682,Z1187,Z1187⟩,(R u45 (R u43 Z2395 43) 45),Z3522,(R Z5789 u102 102)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z6800,(R u84 Z177 84),(R u84 Z177 84)⟩,Z1588,Z2737,(R (R Z4208 u79 79) u91 91)⟩,⟨⟨Z750,Z7151,Z750,Z750⟩,(R Z1965 u6 6),Z2878,(R (R Z4976 u76 76) u124 124)⟩,⟨⟨Z1097,Z7572,Z1097,Z1097⟩,(R u107 Z2228 107),Z3266,(R Z5303 u79 79)⟩,⟨⟨(R u8 Z1211 8),(R Z7778 u94 94),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u49 Z2499 49),Z3653,Z5978⟩⟩,⟨⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z6852 u94 94),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,(R u49 (R u1 Z1688 1) 49),(R Z2784 u102 102),(R (R Z4560 u96 96) u102 102)⟩,⟨⟨Z883,Z7234,Z883,Z883⟩,Z2048,(R u113 Z2928 113),(R Z5025 u76 76)⟩,⟨⟨(R u70 Z1140 70),Z7611,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u107 Z2273 107),Z3283,(R (R (R Z5671 u91 91) u96 96) u127 127)⟩,⟨⟨(R u92 (R u90 Z1337 90) 92),Z7802,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u113 Z2521 113),Z3733,(R Z6316 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15820 ok15820)
