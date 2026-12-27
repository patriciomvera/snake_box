import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564758318907584) (lf 57349) (lf 57349)) (node (lf 127005875298439) (lf 7527136360068471586846) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027620231151800) (lf 116012436029488) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826975) (lf 855781796473192498) (lf 1826975) (lf 1826975))) (node (node (lf 900812294652502150) (lf 3359031) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941055082509) (lf 113261241024556) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 6936723444023752441864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 1153029267752779812) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295408787) (lf 3228009) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 8265060179407863906358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843434569) (lf 17181179916) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291535) (lf 936853181466918960) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12550627475) (lf 131951596797976) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (node (lf 2023647) (lf 828740400520232974) (lf 2023647) (lf 2023647)) (node (lf 7852679253) (lf 1153049060707205182) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 100066832859176) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 140751649882174) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397715736690848) (lf 1062953976402378814) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 5167489029) (lf 3350935) (lf 5167489029) (lf 5167489029)) (node (lf 129754989961386) (lf 123157785346106) (lf 129754989961386) (lf 129754989961386)) (node (lf 59928551710733) (lf 1153019370268934152) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608430249) (lf 8560118003799113007142) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671546515) (lf 3506545) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 109963645616186) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178595533) (lf 936842186350477324) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718443) (lf 140753326932016) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960982613777399822) (lf 9371810764144247308312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211743) (lf 140752454746120) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 1153035863346249742) (lf 14564368585) (lf 14564368585)) (lf 17114783927))) (node (node (node (lf 2617319431) (lf 3522841) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 9371783751342576058408) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503777927) (lf 6789041405042750504968) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 6789149506826970382372) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435940877) (lf 3244363) (lf 5435940877) (lf 5435940877)) (node (lf 130854635782286) (lf 139651399532616) (lf 130854635782286) (lf 130854635782286)) (node (lf 990906280989769924) (lf 1153029265873731592) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449960491) (lf 1071950177184907306) (lf 7449960491) (lf 7449960491))) (node (node (lf 84122774184073) (lf 3408255) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107875993) (lf 7600977398250670227520) (lf 101717107875993) (lf 101717107875993)) (node (lf 1745107) (lf 846777889042399244) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 8781505964177399201848) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12953329817) (lf 7084306415907579953182) (lf 12953329817) (lf 12953329817)) (node (lf 17114341567) (lf 116010826072120) (lf 17114341567) (lf 17114341567)) (node (lf 1827037) (lf 855774099891798052) (lf 1827037) (lf 1827037)) (lf 16846315707))) (node (node (node (lf 1677795333) (lf 3227943) (lf 1677795333) (lf 1677795333)) (node (lf 129205167038635) (lf 139649252048936) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 936836692550746120) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 1062939679261065252) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422740499) (lf 3539291) (lf 3422740499) (lf 3422740499)) (node (lf 133603213631667) (lf 131956428636256) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858267791) (lf 765693303332175884) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873069) (lf 846777889042399280) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161576596) (lf 6862945483724127797272) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 123158724870216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729159) (lf 936856480001851404) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 8707746011679214305340) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 125355601207428) (lf 1294366) (lf 125355601207428) (lf 125355601207428)) (node (lf 35738356228145) (lf 116009885630506) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321749) (lf 855777398426681386) (lf 6510321749) (lf 6510321749)) (lf 140204578889967)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 9371810767442782191646) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 17181696048) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 936849888300892216) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1812045835) (lf 3211577) (lf 1812045835) (lf 1812045835)) (node (lf 59926672416781) (lf 112162400469046) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443753096) (lf 1153012773199069192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 8707908128071660404772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408773) (lf 3244397) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395977) (lf 846766893925957644) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541540430) (lf 1044942872669356080) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12684894357) (lf 8264961083723387158552) (lf 12684894357) (lf 12684894357)) (node (lf 173727132655674) (lf 116009215262728) (lf 173727132655674) (lf 173727132655674)) (node (lf 9076798002143725928598) (lf 1062927584633159694) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443654372) (lf 8707908152260916215888) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 112161460944936) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276696404100) (lf 639585914816921608) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 876647) (lf 1044942876427747396) (lf 876647) (lf 876647))) (node (node (lf 2080497671) (lf 3473729) (lf 2080497671) (lf 2080497671)) (node (lf 11476983951) (lf 109964048269376) (lf 11476983951) (lf 11476983951)) (node (lf 51132458639373) (lf 7674674271766769500168) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789159081) (lf 1153024869840420902) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12282159239) (lf 3252619) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 112162668904506) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085556937) (lf 140748897206284) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 1153024870645727282) (lf 16040911055) (lf 16040911055))) (node (node (lf 105014166282391) (lf 9371846792941266337816) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705591) (lf 14160363532) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564270233) (lf 1062937482922655764) (lf 14564270233) (lf 14564270233)) (lf 7986815033))) (node (node (node (lf 4765048839) (lf 3440927) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 8855301938875533361192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874311) (lf 8707502788712033533960) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 1153012775078117412) (lf 7852630117) (lf 7852630117))) (node (node (lf 3288440841) (lf 3440975) (lf 3288440841) (lf 3288440841)) (node (lf 7583703085) (lf 131955086458956) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472298815684) (lf 9002947931467330224136) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726059) (lf 7010609518202224869418) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462601) (lf 3539327) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897432) (lf 8265069192104676802624) (lf 105565532897432) (lf 105565532897432)) (node (lf 64327135043605) (lf 1062950674377408524) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 8560226100085774745656) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1008911880453079192) (lf 9371702681051725103134) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200551866551) (lf 17181696160) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810587) (lf 140748495519780) (lf 1810587) (lf 1810587)) (lf 69827243663423))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1098966279136378888) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 7010591500505180471332) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3440993) (lf 12013723795) (lf 12013723795)) (node (lf 133053390700723) (lf 139654083887216) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405532684431) (lf 90170691190796) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 1044936275599491120) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269787) (lf 8855193843688383250456) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 8855365009061525962828) (lf 103916399648939) (lf 103916399648939)) (node (lf 778263) (lf 140751447654412) (lf 778263) (lf 778263)) (node (lf 1990771) (lf 8781587031169715273788) (lf 1990771) (lf 1990771))) (node (node (lf 1324114369164148775) (lf 8264961087021922041886) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1441187619047669808) (lf 950362886877184042) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 101165807632432) (lf 15101305037) (lf 15101305037)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 9371864810638310735902) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565910847266820) (lf 140749837066296) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 141302345441489) (lf 140749837697080) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5033287691) (lf 3506491) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723149) (lf 131953610063926) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893214411) (lf 828737101985349640) (lf 13893214411) (lf 13893214411)) (node (lf 7047258185) (lf 828753594659766310) (lf 7047258185) (lf 7047258185))) (node (node (lf 3691192343) (lf 3211631) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223437) (lf 765703198936973324) (lf 6510223437) (lf 6510223437)) (node (lf 16175194347) (lf 1062963868517138480) (lf 16175194347) (lf 16175194347))) (node (node (lf 120957017735316) (lf 7527109335172172431384) (lf 120957017735316) (lf 120957017735316)) (node (lf 12953559227) (lf 950352988990685192) (lf 12953559227) (lf 12953559227)) (node (lf 729173) (lf 7674674275065304383502) (lf 729173) (lf 729173)) (node (lf 2023543) (lf 1153051260938453072) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 131952670539816) (lf 92919941079177) (lf 92919941079177)) (node (lf 6912811079) (lf 828737101985054728) (lf 6912811079) (lf 6912811079)) (node (lf 1892581) (lf 1071971071261786192) (lf 1892581) (lf 1892581))) (node (node (lf 13892706443) (lf 3178821) (lf 13892706443) (lf 13892706443)) (node (lf 16040419471) (lf 131954281152576) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114947084) (lf 7231970428395444469768) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1049465172316979368) (lf 1153051258119880742) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759285257) (lf 3473785) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655849) (lf 116560715481146) (lf 3825655849) (lf 3825655849)) (node (lf 1008921229322191048) (lf 107756703318028) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946281) (lf 1153049059901898802) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140627843104910) (lf 112160387203096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405495) (lf 17181597708) (lf 106115691405495) (lf 106115691405495)) (node (lf 761883) (lf 140747420860436) (lf 761883) (lf 761883)) (lf 1693418338862694456))) (node (node (node (lf 13355786375) (lf 3178789) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965354539) (lf 109962437656616) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535120437257) (lf 747685508200841224) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 7674611236765148987428) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023082331226124) (lf 3391829) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 7583834161) (lf 123159127523406) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929465414) (lf 87970459795468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 1153024870108856362) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715094446217) (lf 6862900447727854010392) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 131954281152576) (lf 1531963) (lf 1531963)) (node (lf 119311307415701) (lf 936852081955274764) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 1153049060304551992) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10773348923201055662084) (lf 102265185058846) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12819292319) (lf 1004403882979688484) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 936839992696242214) (lf 1728715) (lf 1728715)) (lf 14093884494345342271550))) (node (node (node (lf 92919001325701) (lf 3178801) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 6789140484234552836104) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 7010609514903689986084) (lf 7449927719) (lf 7449927719))) (node (node (lf 46730922074131) (lf 3539297) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125265038) (lf 101165807632396) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855504637150434525356) (lf 855787287454646320) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10404224882845061103626) (lf 8855211858086892765208) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 138001528610987) (lf 9371954907919625748556) (lf 138001528610987) (lf 138001528610987)) (node (lf 103367511432038938879508502) (lf 87970460073998) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 1153049060572987452) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282306727) (lf 7379535385880762466334) (lf 12282306727) (lf 12282306727)) (node (lf 106115691389089) (lf 950373881993625642) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810637) (lf 114359947362352) (lf 1810637) (lf 1810637)) (lf 141304358904033)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 9371954882630858309662) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 140751649865788) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191888) (lf 140750106132540) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476885643) (lf 3277117) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 109963645616186) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 1044909887320358920) (lf 13893197963) (lf 13893197963)) (node (lf 7047028777) (lf 1062940778772693030) (lf 7047028777) (lf 7047028777))) (node (node (lf 10268893331) (lf 3375473) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322675) (lf 9371810782835944980538) (lf 135802505322675) (lf 135802505322675)) (node (lf 7583965257) (lf 93461709930508) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 1071984262045827120) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120958896832660) (lf 9371783742546483036184) (lf 120958896832660) (lf 120958896832660)) (node (lf 1564735) (lf 936823495659749384) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 7674701296663068655630) (lf 729161) (lf 729161)) (node (lf 8523800631) (lf 1153051262549065832) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 100066832859176) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 1062924286097981448) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 140753058922600) (lf 1990887) (lf 1990887))) (node (node (lf 13892837519) (lf 3342661) (lf 13892837519) (lf 13892837519)) (node (lf 16040583311) (lf 116561655005256) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323589) (lf 1153024867827154952) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 882798990016774186) (lf 7449976939) (lf 7449976939))) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 131953878499386) (lf 3825541145) (lf 3825541145)) (node (lf 1080987069898653896) (lf 130849266073612) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913457) (lf 8707709980683172020280) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12953329823) (lf 9371954879332323426328) (lf 12953329823) (lf 12953329823)) (node (lf 12953575607) (lf 950352989795991572) (lf 12953575607) (lf 12953575607)) (node (lf 1007691) (lf 747687708834709540) (lf 1007691) (lf 1007691)) (lf 8523833403))) (node (node (node (lf 11208417415) (lf 3309861) (lf 11208417415) (lf 11208417415)) (node (lf 12550774955) (lf 113260972589096) (lf 12550774955) (lf 12550774955)) (node (lf 99135164195684672269221896) (lf 828750301493657608) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 846766893926055972) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3473751) (lf 1543675923) (lf 1543675923)) (node (lf 1378164162030911539) (lf 123159530176596) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 100949364644899552838074382) (lf 855761998686830604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144620) (lf 1153029268155433002) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 119309428072601) (lf 86871619387416) (lf 119309428072601) (lf 119309428072601)) (node (lf 33539064487963) (lf 112163608428616) (lf 33539064487963) (lf 33539064487963)) (node (lf 8117540287063797563540) (lf 1098981670956531724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 7674701321951836094524) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 125905692598437) (lf 113260301500446) (lf 125905692598437) (lf 125905692598437)) (node (lf 9371810785588751548574) (lf 950352991003951142) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1663131) (lf 93469226172458) (lf 1663131) (lf 1663131)) (lf 141304358985919))) (node (node (node (lf 756688309476966532) (lf 3195187) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124898317) (lf 109962706092076) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311039013001) (lf 8707601867903835865096) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 8781496945983028166692) (lf 16577798375) (lf 16577798375))) (node (node (lf 1243039678052057092) (lf 3309923) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 65424767508519) (lf 9371783759039157452854) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750412365) (lf 114359947362316) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1062952873400696880) (lf 1957999) (lf 1957999))) (node (node (lf 1532059) (lf 109961363914776) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029098) (lf 8855446074954330406990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777815) (lf 140748226936846) (lf 1777815) (lf 1777815)) (node (lf 16577880243) (lf 1153052359107919932) (lf 16577880243) (lf 16577880243))) (node (node (lf 127004935774343) (lf 8264979101420431556638) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197728441) (lf 1098994318964588586) (lf 141300197728441) (lf 141300197728441)) (node (lf 778271) (lf 134151156957232) (lf 778271) (lf 778271)) (lf 141304291786976))))) (node (node (node (node (node (lf 90117) (lf 141303352131776) (lf 90117) (lf 90117)) (node (lf 1035927981128999046) (lf 7600923336363444011038) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1153027620231151776) (lf 122609505796144) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843297) (lf 846777895753318456) (lf 1843297) (lf 1843297))) (node (node (lf 900812294652502148) (lf 3424567) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926672416805) (lf 102266795671606) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 7674593206973476683784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 8560226089090658467876) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876933) (lf 3342697) (lf 10268876933) (lf 10268876933)) (node (lf 93696104703966975552176150) (lf 112162400469046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5436465225) (lf 747687700647411724) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541573222) (lf 1062953972912341040) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12550627467) (lf 1245208) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 131956428636256) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023623) (lf 846754799298150414) (lf 2023623) (lf 2023623)) (node (lf 7852564565) (lf 1153052359242137662) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 102265856147496) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276964864197) (lf 140751649931332) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 843877) (lf 1071961175657136190) (lf 843877) (lf 843877))) (node (node (lf 5167751181) (lf 3375425) (lf 5167751181) (lf 5167751181)) (node (lf 1062952877763674276) (lf 131953878499386) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 6936804508817045258248) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 8707691956389057855526) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12282159251) (lf 3228021) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 9371846811632964010042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573321) (lf 1044928579017981964) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 140753461166128) (lf 16040943823) (lf 16040943823))) (node (node (lf 10551960982613777367054) (lf 7822320290746845429784) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956087) (lf 116009885581324) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 1153051256509267982) (lf 14564368537) (lf 14564368537)) (lf 16577781943))) (node (node (node (lf 2617368583) (lf 3244315) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 7379562412976084877352) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035941177416278150) (lf 6936615357632695353352) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7852597349) (lf 6936723459416915230756) (lf 7852597349) (lf 7852597349))) (node (node (lf 3288457225) (lf 3391821) (lf 3288457225) (lf 3288457225)) (node (lf 130854635749518) (lf 113263388508236) (lf 130854635749518) (lf 130854635749518)) (node (lf 1062963875027697860) (lf 8560226073697495678984) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040960235) (lf 140748897255466) (lf 16040960235) (lf 16040960235))) (node (node (lf 101715094462613) (lf 3441023) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288604825) (lf 8265060184905422045248) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990867) (lf 855785088431357964) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 1153025970560024632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15100813465) (lf 7379454321087469649950) (lf 15100813465) (lf 15100813465)) (node (lf 140200686117023) (lf 122608164274236) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810643) (lf 936838893184614436) (lf 1810643) (lf 1810643)) (lf 16846250171))) (node (node (node (lf 2751668233) (lf 3260711) (lf 2751668233) (lf 2751668233)) (node (lf 12550758539) (lf 100067101294636) (lf 12550758539) (lf 12550758539)) (node (lf 128106595147973) (lf 1044923083607834632) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1071946878650023972) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3318163) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 1835104) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967695) (lf 81367081844748) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 855785088431358000) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7969822186296669536392) (lf 7084306412609045069848) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94905178115550791936065562) (lf 131954818023496) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 974937) (lf 1062957271447273484) (lf 974937) (lf 974937)) (node (lf 1153054011731837136) (lf 1153029269363392572) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 125355869642884) (lf 139648580960286) (lf 125355869642884) (lf 125355869642884)) (node (lf 35738222010417) (lf 122606955397162) (lf 35738222010417) (lf 35738222010417)) (node (lf 6510321741) (lf 936842191719497770) (lf 6510321741) (lf 6510321741)) (lf 140204578889919)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 8855337962174994251806) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 140751649783858) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 1044936279357980728) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885787659) (lf 3277113) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 113261912113206) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 765686706665242632) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1153049058962374692) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 3309933) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843418185) (lf 936838887815544844) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584176538450182222) (lf 1062957271447273520) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14832378005) (lf 8855256894083166552088) (lf 14832378005) (lf 14832378005)) (node (lf 173726931304492) (lf 122606285029384) (lf 173726931304492) (lf 173726931304492)) (node (lf 1777753) (lf 140747018207246) (lf 1777753) (lf 1777753)) (node (lf 16443654356) (lf 8781695128555888640080) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 113260972589096) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276964839556) (lf 87970057125896) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 942183) (lf 140750643003460) (lf 942183) (lf 942183))) (node (node (lf 5301854223) (lf 3506497) (lf 5301854223) (lf 5301854223)) (node (lf 16040419495) (lf 112163071557696) (lf 16040419495) (lf 16040419495)) (node (lf 59928551661581) (lf 8560117987306438590472) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 8560226090190170095654) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6715326495144419672198) (lf 3375481) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 9371864826031473524794) (lf 35737953558553) (lf 35737953558553)) (node (lf 132505178579145) (lf 97859890708492) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 1153025970157371442) (lf 17114718415) (lf 17114718415))) (node (node (lf 105014166282383) (lf 7600977376260437671960) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705567) (lf 14965669900) (lf 69823216705567) (lf 69823216705567)) (node (lf 761939) (lf 765693303735009300) (lf 761939) (lf 761939)) (lf 7852597337))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 9371810772940340330536) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120453641) (lf 1152999579059339272) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 765702099828031524) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435924489) (lf 3457359) (lf 5435924489) (lf 5435924489)) (node (lf 4362477609) (lf 1671244) (lf 4362477609) (lf 4362477609)) (node (lf 1695823) (lf 1153035862943596552) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 7674692304856976687146) (lf 16846282987) (lf 16846282987))) (node (node (lf 88520954912905) (lf 6198817661073102192664) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717040758936) (lf 113262583201856) (lf 101717040758936) (lf 101717040758936)) (node (lf 102762974726248130400632900) (lf 140749836845068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 8707800052675719594040) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1351717) (lf 94568603549726) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 1004393987374891044) (lf 12819325087) (lf 12819325087)) (node (lf 1827019) (lf 91270202916902) (lf 1827019) (lf 1827019)) (lf 14093884496544902529118))) (node (node (node (lf 92919001325703) (lf 3244331) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131685) (lf 131952938975276) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 140748226887688) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 7674674287159932289060) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013756563) (lf 3473761) (lf 12013756563) (lf 12013756563)) (node (lf 133053122240658) (lf 2080894) (lf 133053122240658) (lf 133053122240658)) (node (lf 8781650092566125297862) (lf 91270202834956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 1062950674377408560) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080595987) (lf 92369177608216) (lf 2080595987) (lf 2080595987)) (node (lf 103916399583387) (lf 113263388508236) (lf 103916399583387) (lf 103916399583387)) (node (lf 974919) (lf 1099008059235991564) (lf 974919) (lf 974919)) (node (lf 8255348851) (lf 1153035866433257532) (lf 8255348851) (lf 8255348851))) (node (node (lf 1324114368224616454) (lf 100066161770526) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1441187618913452080) (lf 1004406082405629994) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843421) (lf 103364830920752) (lf 1843421) (lf 1843421)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 113260301500446) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940565911115702276) (lf 140751649833016) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123709622460577) (lf 855787294031331388) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403045515) (lf 3178813) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059301) (lf 1490998) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772262603) (lf 846751500763267080) (lf 15772262603) (lf 15772262603)) (node (lf 7584161865) (lf 846767993437683750) (lf 7584161865) (lf 7584161865))) (node (node (lf 2080563219) (lf 3244399) (lf 2080563219) (lf 2080563219)) (node (lf 135802505339063) (lf 7527136375461634375738) (lf 135802505339063) (lf 135802505339063)) (node (lf 7583965261) (lf 91262686642188) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 1071971067906097200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 990895282853200020) (lf 8264979098121896673304) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12685107373) (lf 122604673695752) (lf 12685107373) (lf 12685107373)) (node (lf 6510288969) (lf 7674692289463813898254) (lf 6510288969) (lf 6510288969)) (node (lf 1040503) (lf 1153052360450097232) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 1376296) (lf 128104447402149) (lf 128104447402149)) (node (lf 6912860231) (lf 846751500762972168) (lf 6912860231) (lf 6912860231)) (node (lf 1925349) (lf 140751448309840) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3195205) (lf 10671480967) (lf 10671480967)) (node (lf 12819161231) (lf 1572928) (lf 12819161231) (lf 12819161231)) (node (lf 114912724082885) (lf 7674692286165279014920) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110232232) (lf 828755793683021866) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 8855446063959214129210) (lf 3825655833) (lf 3825655833)) (node (lf 1080978823360118984) (lf 114354578391052) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946257) (lf 1153052358436831282) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140627843072142) (lf 113259898847256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 17181696012) (lf 12953575611) (lf 12953575611)) (node (lf 680011) (lf 8707709960891962720276) (lf 680011) (lf 680011)) (lf 1693418338057388088))) (node (node (node (lf 10134610055) (lf 3195173) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966025822218) (lf 9371846801737359360040) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 57729259970569) (lf 765699906710355976) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 8707628904894762926116) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023082331226120) (lf 3473749) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11216124835161333661736) (lf 131955220676686) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100948774286038799349235726) (lf 738668406630367244) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 8707718980185845383210) (lf 15772246187) (lf 15772246187))) (node (node (lf 119309428007061) (lf 7084261376612771282968) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638710399027) (lf 139650862661696) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704738771093) (lf 1044938474622779404) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 8781713129760258621496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1315106069458231300) (lf 105563719991326) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 17114325175) (lf 950362886474530852) (lf 17114325175) (lf 17114325175)) (node (lf 2056403) (lf 1044926383753330726) (lf 2056403) (lf 2056403)) (lf 115457101795695841518534718))) (node (node (node (lf 110511187370117) (lf 3211569) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538124898341) (lf 7527172396562072010796) (lf 33538124898341) (lf 33538124898341)) (node (lf 119310502109321) (lf 6936714436824497684488) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 7674692301558441803812) (lf 7986798631) (lf 7986798631))) (node (node (lf 46730922074117) (lf 3162467) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638441930803) (lf 8264979114614571089974) (lf 34638441930803) (lf 34638441930803)) (node (lf 8781650092016033906830) (lf 103364830920716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218401956012) (lf 882808885621522480) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1302683) (lf 100065759117336) (lf 1302683) (lf 1302683)) (node (lf 102816351084699) (lf 131955086458956) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777875) (lf 828750301896310798) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 8781713131959281877052) (lf 16846332147) (lf 16846332147))) (node (node (lf 11342766215) (lf 7527109338470707314718) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744825) (lf 1044951123436044330) (lf 141300197744825) (lf 141300197744825)) (node (lf 794719) (lf 127554087092272) (lf 794719) (lf 794719)) (lf 141304358904001)))) (node (node (node (node (lf 80273610948740) (lf 3547567) (lf 80273610948740) (lf 80273610948740)) (node (lf 31339370061861) (lf 131951999451166) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 140750105600060) (lf 125908377215173) (lf 125908377215173)) (node (lf 8302034753247350751392) (lf 882809991307231294) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624500363) (lf 3211583) (lf 13624500363) (lf 13624500363)) (node (lf 103365704237220) (lf 112162668904506) (lf 103365704237220) (lf 103365704237220)) (node (lf 1053955576194228362) (lf 1062924286098276360) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 108807456308923179341512744) (lf 140748628820006) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671562903) (lf 3441009) (lf 10671562903) (lf 10671562903)) (node (lf 7010591510958326464662) (lf 7527172404258653405242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7584096337) (lf 828755793682972684) (lf 7584096337) (lf 7584096337)) (node (lf 17114734831) (lf 140753058463792) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302559) (lf 7379562404179991855128) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 1004417075240370184) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 1153025967741452302) (lf 5973286937) (lf 5973286937)) (node (lf 17114783987) (lf 1153052362060709992) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 7084387486198430908456) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 140746615259144) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 1071986464424575084) (lf 1990891) (lf 1990891))) (node (node (lf 927828394254614662) (lf 3408201) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 104465014505614) (lf 123158724870216) (lf 104465014505614) (lf 104465014505614)) (node (lf 130306960662733) (lf 7674701293364533772296) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742763) (lf 936842186350526506) (lf 7315742763) (lf 7315742763))) (node (node (lf 10330573028832560988168) (lf 3416479) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511056563710617518104) (lf 139650460008506) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 696403) (lf 134148203610124) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 1153024871048380472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15100813471) (lf 131951596797976) (lf 15100813471) (lf 15100813471)) (node (lf 106115691372703) (lf 116009886548010) (lf 106115691372703) (lf 106115691372703)) (node (lf 614427) (lf 90170691289124) (lf 614427) (lf 614427)) (lf 17114816755))) (node (node (node (lf 13356032135) (lf 3326245) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 116559507521576) (lf 11611234443) (lf 11611234443)) (node (lf 99135754491495030974873608) (lf 846764700003172360) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241445) (lf 855774093315014692) (lf 15638241445) (lf 15638241445))) (node (node (lf 1812111379) (lf 3490135) (lf 1812111379) (lf 1812111379)) (node (lf 1378164161762451474) (lf 131955623329876) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 114912858300615) (lf 936826793187459084) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016382146554406048989228) (lf 8707800044979138199594) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119309428007049) (lf 9371657641756916432920) (lf 119309428007049) (lf 119309428007049)) (node (lf 67624059232307) (lf 8855365006862502707272) (lf 67624059232307) (lf 67624059232307)) (node (lf 9003002018649834406036) (lf 140750105313292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347153) (lf 8707718990081450033212) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 94569275629700) (lf 116558836432926) (lf 94569275629700) (lf 94569275629700)) (node (lf 1581121) (lf 122606686961702) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 801734202898137130) (lf 2056347) (lf 2056347)) (lf 141304358953199))) (node (node (node (lf 900803497552822404) (lf 3227955) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59927477723179) (lf 7600977387255553949740) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 1153011673687425032) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1153024869706203172) (lf 15638257863) (lf 15638257863))) (node (node (lf 1243039678253408260) (lf 3342691) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638307680295) (lf 7527136373262611120182) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843434573) (lf 127554087092236) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 1071960072789655600) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671579283) (lf 112160387203096) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029082) (lf 131955220676686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728711) (lf 738668407435853838) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 1153055657642852412) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282290311) (lf 102265185058846) (lf 12282290311) (lf 12282290311)) (node (lf 141300197728417) (lf 122607894986800) (lf 141300197728417) (lf 141300197728417)) (node (lf 1843423) (lf 17181179952) (lf 1843423) (lf 1843423)) (lf 141304291786944))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 8265006123018195828766) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119008) (lf 127558314950704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517712) (lf 855785095008075832) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3506487) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 105565330604086) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262138234951729288) (lf 8560036922513145774088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 8707800041680603316260) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295441557) (lf 3178861) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 8855364996966898057270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223439) (lf 765702099425329164) (lf 6510223439) (lf 6510223439)) (node (lf 13503521126143666995278) (lf 140750239547440) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10805797013) (lf 139648178307096) (lf 10805797013) (lf 10805797013)) (node (lf 1423172670715281452) (lf 139653010145376) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1630359) (lf 936826793187737614) (lf 1630359) (lf 1630359)) (node (lf 1675403390463279188) (lf 1153055657777070142) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 105564391079976) (lf 57727112224777) (lf 57727112224777)) (node (lf 954875284611965060) (lf 140752455336016) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 876645) (lf 1098982773421408318) (lf 876645) (lf 876645))) (node (node (lf 9887797121270128132100) (lf 3408193) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 129754989961380) (lf 1523770) (lf 129754989961380) (lf 129754989961380)) (node (lf 44535388872717) (lf 7010591485112017682440) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 8560136018197622521894) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671546503) (lf 3277173) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 7600977394952135344186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178595529) (lf 1062942977795899404) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 140753863868464) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 86441664369572064459407374) (lf 8855337958876459368472) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 122606955347980) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 747685509006147604) (lf 15101272265) (lf 15101272265)) (lf 1144050111280365750))) (node (node (node (lf 4764852231) (lf 3359007) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468516) (lf 7527136365566029725736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 7010402333927667777544) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 7674593222366639472676) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435940873) (lf 3359055) (lf 5435940873) (lf 5435940873)) (node (lf 3288703017) (lf 116561923440716) (lf 3288703017) (lf 3288703017)) (node (lf 1062970472298815690) (lf 8707800026287440527368) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846266603) (lf 1153019372550635562) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520954929289) (lf 3473791) (lf 88520954929289) (lf 88520954929289)) (node (lf 864792845495894168) (lf 112163071557696) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728659) (lf 936849882931986444) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 8560172056890246201400) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15101075617) (lf 8855193846986918133790) (lf 15101075617) (lf 15101075617)) (node (lf 12819325111) (lf 129756533358700) (lf 12819325111) (lf 12819325111)) (node (lf 1810635) (lf 1044925284241702948) (lf 1810635) (lf 1810635)) (lf 1144052310303654074))) (node (node (node (lf 4899151881) (lf 3326247) (lf 4899151881) (lf 4899151881)) (node (lf 15772115115) (lf 102266124582956) (lf 15772115115) (lf 15772115115)) (node (lf 110514274869385) (lf 1062937482117349384) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 140748494602276) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403094675) (lf 3375457) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 139653010145376) (lf 133603213598867) (lf 133603213598867)) (node (lf 113813078204559) (lf 846758097832804364) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823949) (lf 882806686598234160) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969822190145161576584) (lf 7379454317788934766616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105016045559987) (lf 139651399532616) (lf 105016045559987) (lf 105016045559987)) (node (lf 729111) (lf 1044949469739221004) (lf 729111) (lf 729111)) (node (lf 1153054011731804368) (lf 8560226102284798001212) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1368103) (lf 6863008537417445982238) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 950357389318963242) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 1062942981286101034) (lf 6241820749) (lf 6241820749)) (lf 140204578824383)))) (node (node (node (node (lf 1161938600137375748) (lf 3260675) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727112241189) (lf 109961766567966) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412128261) (lf 855785089840693304) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 1062950677867495480) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5033271307) (lf 3359035) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723173) (lf 116560447045686) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 6936741458422261956616) (lf 5302231115) (lf 5302231115)) (node (lf 7047274569) (lf 1153051257985663012) (lf 7047274569) (lf 7047274569))) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 9371954895824997842998) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436448841) (lf 1062939679260966924) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735787) (lf 140750642249776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14832607381) (lf 100065759117336) (lf 14832607381) (lf 14832607381)) (node (lf 173727132655660) (lf 1004392885984198664) (lf 173727132655660) (lf 173727132655660)) (node (lf 6510288981) (lf 1153019370671587342) (lf 6510288981) (lf 6510288981)) (node (lf 134706416615636) (lf 1153049061915164752) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 116559507521576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 765686706262343688) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1044949473497514064) (lf 942187) (lf 942187))) (node (node (lf 10671480971) (lf 3522881) (lf 10671480971) (lf 10671480971)) (node (lf 12819193999) (lf 113262583201856) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947140) (lf 8707691939896383438856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461608) (lf 1153035864956862502) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 8855364999165921312826) (lf 4362543159) (lf 4362543159)) (node (lf 132506252353741) (lf 101158828245004) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 1153029268692303922) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8191075032088930599054) (lf 8265060162915189489688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 116011093688332) (lf 69823216672799) (lf 69823216672799)) (node (lf 761931) (lf 846758097833033748) (lf 761931) (lf 761931)) (lf 7852597305))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 7527172394363048755240) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 7674512142180183867400) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 6936741473815424745508) (lf 7315693605) (lf 7315693605))) (node (node (lf 5436219405) (lf 3490127) (lf 5436219405) (lf 5436219405)) (node (lf 62126769446953) (lf 139651667968076) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028331806735) (lf 1153049057083326472) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 8560136020396645777450) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715631349909) (lf 86871619387416) (lf 101715631349909) (lf 101715631349909)) (node (lf 864792845495894168) (lf 9371873836529263165504) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 102762089264516544363790356) (lf 855787287454646284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 8781587028970692018232) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1315075283132653572) (lf 8855211861385427648542) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 17114325179) (lf 950352990869733412) (lf 17114325179) (lf 17114325179)) (node (lf 2056415) (lf 828753601639153702) (lf 2056415) (lf 2056415)) (lf 14093884496544902398014))) (node (node (node (lf 110511187370119) (lf 3260715) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350187) (lf 1409068) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035269) (lf 6125057697579801018376) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 8560118002699601379364) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133053390676114) (lf 7084387493895012302902) (lf 133053390676114) (lf 133053390676114)) (node (lf 8191291231262545068174) (lf 93469226123276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994218402152652) (lf 1071957873766367280) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080595979) (lf 9371702677753190219800) (lf 2080595979) (lf 2080595979)) (node (lf 105015911276715) (lf 8855446073854818779212) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 140753326931980) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 8707908141265799938108) (lf 7852679219) (lf 7852679219))) (node (node (lf 10847144912192706764806) (lf 9371765731446508404766) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115691421881) (lf 950363986388828202) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832804045) (lf 104464342564912) (lf 14832804045) (lf 14832804045)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 9371900839435329765406) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747322053) (lf 950373883201585212) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441441) (lf 936852087324147772) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476787339) (lf 3195197) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 882780298319101960) (lf 13758980235) (lf 13758980235)) (node (lf 7584161833) (lf 936839987327270950) (lf 7584161833) (lf 7584161833))) (node (node (lf 2080563207) (lf 3285391) (lf 2080563207) (lf 2080563207)) (node (lf 101717107859607) (lf 8265006138411358617658) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192777) (lf 846767993437601804) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 140751447654448) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120958896832666) (lf 8855274908481676066840) (lf 120958896832666) (lf 120958896832666)) (node (lf 12953559213) (lf 936823494854443016) (lf 12953559213) (lf 12953559213)) (node (lf 794713) (lf 8707709957593427836942) (lf 794713) (lf 794713)) (node (lf 974903) (lf 1153055658985029712) (lf 974903) (lf 974903)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 139649252048936) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302181895) (lf 855758700151930888) (lf 5302181895) (lf 5302181895)) (node (lf 1990885) (lf 1062977066146562152) (lf 1990885) (lf 1990885))) (node (node (lf 113810124955783) (lf 3227973) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040583335) (lf 139650862661696) (lf 16040583335) (lf 16040583335)) (node (lf 130306155323595) (lf 8560136001704948105224) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080992018976014504) (lf 846770192460939306) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10330573011789929414664) (lf 3539321) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543145) (lf 123157785346106) (lf 4362543145) (lf 4362543145)) (node (lf 1080987069898670284) (lf 127550328537100) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946225) (lf 7010609525898806263864) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140077751713934) (lf 8265096191712208519192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 950352989393338382) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007699) (lf 1153024868632461332) (lf 1007699) (lf 1007699)) (lf 1693417238545760312))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380184383498) (lf 8265060171711282511912) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 57729796874249) (lf 87970057420808) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1153014974101405732) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023082331209736) (lf 3359063) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1466419) (lf 1687630) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 78068546912268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1153025969620500522) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 7379409281792660979736) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638710399019) (lf 7600977402648716738632) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704470204565) (lf 1062952873400696844) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363537) (lf 1153051259327840312) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1315106069726666756) (lf 109961766567966) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 140200551833759) (lf 1044957720103157796) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728667) (lf 1062940782262845478) (lf 1728667) (lf 1728667)) (lf 141304358985975))) (node (node (node (lf 110512261111941) (lf 3326257) (lf 110512261111941) (lf 110512261111941)) (node (lf 24741897609229) (lf 7600959372857044434988) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 7674584199774221926408) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 8560136017098110894116) (lf 6912794663) (lf 6912794663))) (node (node (lf 1243006692703223812) (lf 3195235) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772796967) (lf 8855274924974350483510) (lf 31339772796967) (lf 31339772796967)) (node (lf 1712209) (lf 104464342564876) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 936852081955274800) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269907) (lf 102264782405656) (lf 1269907) (lf 1269907)) (node (lf 138001260109995) (lf 139651667968076) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777863) (lf 936836692953399310) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 9003074060844199149628) (lf 16443662515) (lf 16443662515))) (node (node (lf 15503532199) (lf 7600896314765679738910) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 1062965521945559082) (lf 141300197744801) (lf 141300197744801)) (node (lf 778319) (lf 129753110380592) (lf 778319) (lf 778319)) (lf 141304358772929)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 139648580960286) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 140752455172156) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191840) (lf 936853186835775550) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 909820593553129611) (lf 3244351) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1062952877763674276) (lf 113262180548666) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 140746615554056) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 6936804525309719674918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268893319) (lf 3457393) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 8265042167208377647162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912858317001) (lf 846770192460890124) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 1071986461069115440) (lf 16175194319) (lf 16175194319))) (node (node (lf 10551960965571011592206) (lf 7527136356769936703512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244511) (lf 140746615840776) (lf 35738356244511) (lf 35738356244511)) (node (lf 729113) (lf 1153029266276384782) (lf 729113) (lf 729113)) (node (lf 16577880247) (lf 1153052362329145452) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 882795696851320965) (lf 3473689) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 128105521160357) (lf 8855274917277769089064) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503843527) (lf 720654014831771656) (lf 15503843527) (lf 15503843527)) (node (lf 133056612319460) (lf 140753864228980) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1006739465) (lf 3424585) (lf 1006739465) (lf 1006739465)) (node (lf 130854635782310) (lf 131954818023496) (lf 130854635782310) (lf 130854635782310)) (node (lf 130306960629957) (lf 1153025967338799112) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255299691) (lf 1044928579018031146) (lf 8255299691) (lf 8255299691))) (node (node (lf 10330573028832560971784) (lf 3359103) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719529) (lf 7527172407557188288576) (lf 106115288719529) (lf 106115288719529)) (node (lf 942163) (lf 17180262412) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 7674701319752812838968) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 106113677910169) (lf 139648178307096) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117047) (lf 122606956314666) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007643) (lf 828752502127525924) (lf 1007643) (lf 1007643)) (lf 17114816747))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 123156577386536) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485877768) (lf 855771899257929736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 936838887815643172) (lf 16443613413) (lf 16443613413))) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 1378164162030886930) (lf 1736788) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 114912858300559) (lf 1062927584632881164) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429720636300764741676) (lf 1153035865225297962) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576115755) (lf 113263120072776) (lf 34638576115755) (lf 34638576115755)) (node (lf 9002984002601856041108) (lf 936853181466918924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419314385) (lf 1153025970828460092) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 125355869667493) (lf 123155906297886) (lf 125355869667493) (lf 125355869667493)) (node (lf 35738356260921) (lf 1044957720237375526) (lf 35738356260921) (lf 35738356260921)) (node (lf 9224371956932425629850) (lf 828755800662409258) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358953151))) (node (node (node (lf 900812293645844612) (lf 3277107) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403964941) (lf 8265060173910305767468) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 747672308155727880) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 8707718976887310499876) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876947) (lf 3178857) (lf 10268876947) (lf 10268876947)) (node (lf 30239992635415) (lf 9371810780636921724982) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465229) (lf 129753110380556) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574799) (lf 1098981670956531760) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671579275) (lf 113259898847256) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150619963546) (lf 139651802185806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023635) (lf 8707601871202370748430) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 8707746012778725933118) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15503646887) (lf 9371783745845017919518) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695649) (lf 116011093688368) (lf 141300197695649) (lf 141300197695649)) (node (lf 1827023) (lf 828760198708920370) (lf 1827023) (lf 1827023)) (lf 141304291655872))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 105563719991326) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620096901280) (lf 17181597744) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 12986944728738600517712) (lf 882806692772347960) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3178809) (lf 1006739467) (lf 1006739467)) (node (lf 59927477755949) (lf 109963377180726) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769480) (lf 8707610875103090622472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 1153035864822644772) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 3195245) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091763) (lf 113261912113206) (lf 105015777091763) (lf 105015777091763)) (node (lf 7583965263) (lf 90163174998028) (lf 7583965263) (lf 7583965263)) (node (lf 13503584177088541573198) (lf 936856480001851440) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12684845205) (lf 7527091320773662916632) (lf 12684845205) (lf 12684845205)) (node (lf 1423172670715281452) (lf 139654083887216) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2023575) (lf 1044913185855242254) (lf 2023575) (lf 2023575)) (node (lf 134706416615636) (lf 1153035866970128452) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 109962437656616) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026932878649892996) (lf 140753059438696) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 942181) (lf 140750240350270) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 3440961) (lf 1171471) (lf 1171471)) (node (lf 12819194023) (lf 139650460008506) (lf 12819194023) (lf 12819194023)) (node (lf 59928820162573) (lf 7231952413996934955016) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 8707709970787567370278) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282224791) (lf 3309941) (lf 12282224791) (lf 12282224791)) (node (lf 1515577) (lf 8265060181606887161914) (lf 1515577) (lf 1515577)) (node (lf 132506252353743) (lf 1071950177184858124) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 7010591508201761865778) (lf 17114718439) (lf 17114718439))) (node (node (lf 88521357582479) (lf 109961363914776) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148511) (lf 5570428940) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272217) (lf 87970862727188) (lf 15101272217) (lf 15101272217)) (lf 7986913337))) (node (node (node (lf 2617434119) (lf 3408159) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 8265006128515753967656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 7674485120582419595272) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 8560036937906308562980) (lf 7047258149) (lf 7047258149))) (node (node (lf 5436219407) (lf 3408207) (lf 5436219407) (lf 5436219407)) (node (lf 4362477613) (lf 123158993305676) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472097464516) (lf 8781587002582412951560) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 8707691958588081111082) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715631349911) (lf 3506559) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565532897448) (lf 9371864829330008408128) (lf 105565532897448) (lf 105565532897448)) (node (lf 1744981) (lf 1044936275599491084) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 1153029269094957112) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 123708011454617) (lf 92369580261406) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911309471) (lf 134154579869812) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056413) (lf 1062939682751217700) (lf 2056413) (lf 2056413)) (lf 2089087))) (node (node (node (lf 4899282953) (lf 3162411) (lf 4899282953) (lf 4899282953)) (node (lf 1053944578930204810) (lf 105564659515436) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128107132035271) (lf 1071944681372106760) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 6936804524210208047140) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3408225) (lf 12013707411) (lf 12013707411)) (node (lf 102266796662930) (lf 1966192) (lf 102266796662930) (lf 102266796662930)) (node (lf 131405532717199) (lf 1062930883167813644) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 936849882931986480) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969822190145161560200) (lf 7527028270378879615000) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105016045559979) (lf 8265069198701746569292) (lf 105016045559979) (lf 105016045559979)) (node (lf 679959) (lf 1062963868517138444) (lf 679959) (lf 679959)) (node (lf 1153054011597586640) (lf 8707800054874742849596) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1324087979945549830) (lf 7084369466302363254814) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1441187619047702576) (lf 950360687853895722) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 97867272699952) (lf 15101305045) (lf 15101305045)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 9371846796239801221150) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940561512800755716) (lf 1044957721445335096) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 141302345474209) (lf 1071957877122252856) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 2885804043) (lf 3391803) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328513094859710474) (lf 7674611221371986198536) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 62129454227529) (lf 765703199339659302) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2080579607) (lf 3162479) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192781) (lf 140748494503948) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 1044949469739221040) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 103364831690900) (lf 7084387477402337886232) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115557187757) (lf 1004393985495842824) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973385289) (lf 7010591488410552565774) (lf 5973385289) (lf 5973385289)) (node (lf 16443539668) (lf 8781713142954398154832) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 123156577386536) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302198343) (lf 74770012012552) (lf 5302198343) (lf 5302198343)) (node (lf 1594336947366314084) (lf 1062963872007028816) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 113810124955787) (lf 3547567) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040583339) (lf 123158187999296) (lf 16040583339) (lf 16040583339)) (node (lf 100344237589254090412032012) (lf 1153022668803866632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 1153049059096592422) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 31337759301641) (lf 3449251) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 113262180548666) (lf 31339772715033) (lf 31339772715033)) (node (lf 132506252353737) (lf 103358119936012) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1153035865762168882) (lf 1974385) (lf 1974385))) (node (node (lf 8191210140627843104918) (lf 8855355973274968883224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732696719620923932726) (lf 122608163454988) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007709) (lf 1062930883168043028) (lf 1007709) (lf 1007709)) (lf 1693418338862825560))) (node (node (node (lf 11208302727) (lf 3522847) (lf 11208302727) (lf 11208302727)) (node (lf 1342104577746755594) (lf 7822320299542938452008) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 57729796874309) (lf 738678308946083848) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 7010528450110397169700) (lf 7852564549) (lf 7852564549))) (node (node (lf 5436219401) (lf 3539279) (lf 5436219401) (lf 5436219401)) (node (lf 7583703081) (lf 116562057658446) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 1153051256106614792) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 8707709972986590625834) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307817394325) (lf 6715326495137909162008) (lf 119307817394325) (lf 119307817394325)) (node (lf 105565532782744) (lf 9371954901322555981888) (lf 105565532782744) (lf 105565532782744)) (node (lf 102762974726248130400632852) (lf 882808885621522444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 8707908139066776682552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1315106069726691365) (lf 100066161770526) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 140200551866527) (lf 122606552743972) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826971) (lf 882796797167697958) (lf 1826971) (lf 1826971)) (lf 14093884496544365527102))) (node (node (node (lf 110512261111943) (lf 3326251) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131661) (lf 139649520484396) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 738665108900970504) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1153022670682914852) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 1089973376620322962) (lf 7527109351664846848054) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8781650092566125297806) (lf 10737811468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 140749836845104) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3959676955) (lf 94568200896536) (lf 3959676955) (lf 3959676955)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 140753461166092) (lf 974871) (lf 974871)) (node (lf 7986896947) (lf 8781695117560772362300) (lf 7986896947) (lf 7986896947))) (node (node (lf 1324114369164140550) (lf 7084387480700872769566) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 141300197744829) (lf 950367284923760682) (lf 141300197744829) (lf 141300197744829)) (node (lf 1810645) (lf 107762877497392) (lf 1810645) (lf 1810645)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 123155906297886) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840344261) (lf 140750105501756) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345375905) (lf 1062952876890751036) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624270987) (lf 3244349) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884139) (lf 105565599039546) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772278987) (lf 936823494652854280) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 1044926379994775590) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691241495) (lf 3342703) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 105565599039546) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223433) (lf 1062940778772611084) (lf 6510223433) (lf 6510223433)) (node (lf 16175194343) (lf 1062977062656868400) (lf 16175194343) (lf 16175194343))) (node (node (lf 120958896783508) (lf 102264782405656) (lf 120958896783508) (lf 120958896783508)) (node (lf 105565801365676) (lf 950373879711924232) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510288921) (lf 1153024868229808142) (lf 6510288921) (lf 6510288921)) (node (lf 8523800691) (lf 8781713156148537688168) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 7084369471799921393704) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893181639) (lf 936823494652559368) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 1071984265401319528) (lf 1925351) (lf 1925351))) (node (node (lf 13892706439) (lf 3293509) (lf 13892706439) (lf 13892706439)) (node (lf 16040386703) (lf 113263120072776) (lf 16040386703) (lf 16040386703)) (node (lf 130305886871749) (lf 8707709954294892953608) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 855777391849898026) (lf 1925227) (lf 1925227))) (node (node (lf 10330573028832560988180) (lf 3187075) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 9371954898024021098554) (lf 4362543129) (lf 4362543129)) (node (lf 1080987069898670280) (lf 129749620228108) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913489) (lf 8560136028093227171896) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805829785) (lf 123155503644696) (lf 10805829785) (lf 10805829785)) (node (lf 140200686117051) (lf 140751649488910) (lf 140200686117051) (lf 140200686117051)) (node (lf 679963) (lf 1153025968144105492) (lf 679963) (lf 679963)) (lf 2056315))) (node (node (node (lf 13355835527) (lf 3260709) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965346314) (lf 112161460944936) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 99135754527527676485877828) (lf 801728703729385480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 828752495148138532) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (node (lf 1378133375436873746) (lf 139651802185806) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 100949364644900102929432590) (lf 846754799297871884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 8707746001783609655338) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119307817394313) (lf 8264852997332330070040) (lf 119307817394313) (lf 119307817394313)) (node (lf 33539064487979) (lf 8855355999663247949896) (lf 33539064487979) (lf 33539064487979)) (node (lf 9003002018649834406084) (lf 1071960072789655564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 1153052358839484472) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95119098552453) (lf 112160789856286) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325151) (lf 140752454975524) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 1071947981517602854) (lf 2056395) (lf 2056395)) (lf 141304358985967))) (node (node (node (lf 110512261243017) (lf 3162419) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 8265042159511796252716) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 8560027915313891016712) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 8707709969688055742500) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981044251920580612) (lf 3228003) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930791) (lf 102266795671606) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523156041) (lf 107762877497356) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994217999302828) (lf 1044938474622779440) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1269899) (lf 105563317338136) (lf 1269899) (lf 1269899)) (node (lf 7010609527555859234970) (lf 116562057658446) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023641) (lf 1044923084010487822) (lf 2023641) (lf 2023641)) (node (lf 16846348531) (lf 1153051259596275772) (lf 16846348531) (lf 16846348531))) (node (node (lf 127005875314855) (lf 7822257243650597011486) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557171361) (lf 1071972721200316458) (lf 106115557171361) (lf 106115557171361)) (node (lf 1040479) (lf 130852622024752) (lf 1040479) (lf 1040479)) (lf 141303419248833)))) (node (node (node (node (lf 872488965) (lf 3178765) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 94569274638376) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 950373883335802942) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 1044939577892864062) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5167489035) (lf 3277119) (lf 5167489035) (lf 5167489035)) (node (lf 129753983303844) (lf 116560715481146) (lf 129753983303844) (lf 129753983303844)) (node (lf 42336231399437) (lf 7674647250169005228040) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 7674674288259443916838) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282175639) (lf 3482023) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 8855337977568157040698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085573325) (lf 882798990016725004) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 1099008059235991600) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10551960982613777399830) (lf 8265006119719660945432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 140751649439752) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272277) (lf 8560226076996030562318) (lf 15101272277) (lf 15101272277)) (lf 17114783975))) (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 102265856147496) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 639585917098639368) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 747687701318516772) (lf 1876069) (lf 1876069))) (node (node (lf 3288457229) (lf 3457353) (lf 3288457229) (lf 3288457229)) (node (lf 130853293572238) (lf 1638472) (lf 130853293572238) (lf 130853293572238)) (node (lf 8707854109071898132676) (lf 7674728314962298044424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960523) (lf 1062942977795948586) (lf 7449960523) (lf 7449960523))) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719513) (lf 9371846814931498893376) (lf 106115288719513) (lf 106115288719513)) (node (lf 679955) (lf 140749434142732) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 8560145035292481929272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 123705863954585) (lf 92369580261406) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 14161281072) (lf 12953575583) (lf 12953575583)) (node (lf 104576584825608356753915930) (lf 846766900637040676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816699))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 131952670539816) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 882793497022201864) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 1044925280483147812) (lf 15906676933) (lf 15906676933))) (node (node (lf 1812127763) (lf 3391835) (lf 1812127763) (lf 1812127763)) (node (lf 102816619585683) (lf 139652204838996) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967751) (lf 140747017928716) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873101) (lf 140749434142768) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7969714099905612644488) (lf 6715371531134182948888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665754) (lf 116561655005256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002017000365523092) (lf 140750239547404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 8560172059089269456956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1026915284316102788) (lf 131951999451166) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35738356260913) (lf 140751649685542) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810525) (lf 846770199171924010) (lf 1810525) (lf 1810525)) (lf 141304358887615))) (node (node (node (lf 7379454317793297612932) (lf 3309875) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350181) (lf 8265069181109560524844) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 6789149491433807593480) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 1153025969217847332) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235091) (lf 3211625) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258023) (lf 109963377180726) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750412361) (lf 130852622024716) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 140750105313328) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12550660251) (lf 123155503644696) (lf 12550660251) (lf 12550660251)) (node (lf 9224218816401005428890) (lf 131955623329876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728663) (lf 1153011674090078222) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 1153035866567475262) (lf 2007157) (lf 2007157))) (node (node (lf 15503515783) (lf 7379562407478526738462) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118368) (lf 122608163455024) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2089183) (lf 846774597218435122) (lf 2089183) (lf 2089183)) (lf 1157564758318907584))))))
set_option maxRecDepth 524288 in
private def p30675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc66587570f5a330a1b3cc9709520d9c61b476b8eae332a1b3c2691f46313406d8205192e09bc64786c903c641dc8348267193e0d441b380dd197602fc62382b10552331c641867105f6416225ec4bd096e177206dc0db04d2077406d9075192d12a66628289186d036e83c8cc9211a32cc825908f0026007401d8037186e32fc06d8c4c871b24dc43b40db8a92193c6548c9717322e5406d838d07160f7c1a88cbb0952249c06e8c9f060e0b9a254c7690eda327c18382ea81b715243278897101620cc45a892301f203ec20884130f0a036406d859b0952127c3b585bf11c2427e09d881b9036210284ec2af198d426e2eb84c4924f1e1407c8811124d424e3c2849d21251b6635c866b0db218bc482893711e5425632d81e0a11f41ec0f0865b1986120c5198699157d412e84790791992332c3d68cc30eae2e5c64b90791992426c01b8c4d007632fc2a487ad1986423c330904b041e4254641504b806e00ec8258a2ca137423c84cc66103c1425e1598c46a12b19f435650938a8e15242158cbea123015c2c4508fa0f6325c8468cb307c641e46648cc5211e30dc65f9091189a00dc0f05091895600a43248549071a104c81a8896a1130ad465d49078db20b4c8448906a11f325c32d8cc3045228ca846d0791992325c83d8cbf0c9e423432d86611986331439f8c37098612ac5348293191e421e35d9086a11b41e4664907b197e193c0ee81e105260a6400e8037191e30dc6628c4d01161aec255854904a6104c4338937116141e63329079211a32cc14981dca11b41e48418295211a096461b8cc520f632fc26184ab1535423683c8c370cca325c1a881e1002640cc845cc9f06a632ec1569016a11324e443950838cca077283cc66503ba323c8448cc50d76199483c907b186e32fc04584ab0c96420a844cc8f0cca0a64659908906a20d5c64f903300260782844cc37053232cc6478c97112642241ed83e307be288c6548cbb078a0d1a844cc37053232cc64b82cb1125421e04584ab210542160739032a1071b6c482880710ce094a840ccc720ff0ae4623507d991e0814117823d1906330c33781e9121b418412948139026243280fc93710b9095604584ab203e095283dc03b0cce078283cccc5192e1cbc39f8fa9198619dc35648619016218247dd0730d7621bc317881311f541de1348c970022078c83acc370cc20a246624fed8db612742558fed197d13a602b84e90d02110a813d027191d41ce35d8250a0e31bb4837c6c50d8e1772832d065192d41b6169906b90ba24dc4385069986e004464b8285051232cc6628369106d419e332877503c6004c1755065986e418e045826f049d418642f905f927221a282ec0dd05ad224e0458279070a093c8248892a0b712ac534505985ae21e4404885f03d1415e824881ea0ab00ec3338426a0a718ec37750518fbe2002827c03b0cce10a241bc6c904cd20464088836a09b196c0ee504b8bde157a824c93710cd1bc636486f0a08f3314822c66103c5410e42f893910f1410600482da899315e419144c389921714261503f8b52121a81ecfeb032d208e4718822a077168481cc5ef0ab540de4109035925222d2819c77505d940c601d866703bd40be484902d92522152815c64d00560752814c6d30136099a813c36919654096332877505da004c0f15023901623dc3175021855a406280fc6db10ce24dc482501d86ca406e17382e9002618d40f15019986e405e05f8c468def179c2cf861a8de71bcc31986f6a02b010c0f55011904e2d6e49f884496af1dd43c64b55a0222d545ab84fd16b52d56289850716a9257e19a832d066e257a809c17502f20bb2808c5190a1a140c5b4500f8082403633781eaa0170924121865b0d5540260bb809b0bb9401e04b85dc94171e4c3d983e9138b24b449788a68c2717ec30a86130fce175c2754819938a270c34a8a0a902f24c44998817103222fc41f845d0ada04e2802c91f117d271634c869313891ad63ae86b38d6a18c435950038bf615042cf8588a003084c1038c769fff042c0c84ffd8bf6147c24884ec9ff705cc0d64ff98bfa3f627fbc47108c616227facff50e861d047a74ff59dd21cf47754ff38d961cb27f8c5890bba1ddc31e87bd0f493fbe3e187c10c7912260bd81b502fb05f400d4483891215d42414fed8aaa198c21546cd8cce078a365c6cd0d9617727f5c17502ee006a7f4c5a902c93f9e4738fe5927623427f1c17d01393f8624684ae9fbf12642794fdd8bfe16243ea85dc8fc717fc2c487e30bb9233640c88cc8ad315bc2b487cc9fb717f421b84910a3a13b27ecc43709e13f5e3df87ea9fab17ec29485e90c313f4e24884be9fa3316462882f518ad3f3e2ff87a10f7e1fbc158837c9f9b1efc7e5c77b05d93f2663e8c91042e32627e3c5f90b3a043c19b81a31f8b04ec7e1c845127e20e27e0c5f902de1ee40d08fbf8f9a0de642688ef128d059e3d1863c82bb059c2bc815c86d70dac04c826686ef0de42ed837682f704840bd81b49f7b076435382449f77195c3554fb982fe06ba7dbc59d06661ec27dac1b71f5d3ece1d08fac9f6317cc2c685e10c113ebe0b981ae9f5b045c0cf4fab8bc614442574fa9998e331439a8c969f4f17cc28d85970c193e962f185f30a2218162cb86049f4700dc0f14fa186aa09427cfc0e705d5) (ReplayFast.packedGroup 6 0x32a41b98c83191e0d9c06d820505f232ec17b81e910be2024434870b20ca0d546598299186e331404586bb04a51c2e06d82051952320c17c8cbb05ee325c1f08373191e0bfc0f4885d100e0d9c43882d30e5e217c40488691162092432d81e3057a007401d80370cee30dc65f8c4d2016022c831844504a60d44312902508221524664467386ce1c2c53342f985f232a41b38673120e299a47bc85d10ce221e0f5881d800e094a385c3b90766406a339cc9707b60f8c6598365072d0be617f8ca906e6320c647836701b6081464b8673198e1b0440e81e903d6405417882f9000e00fc623825310ce21a4403880910e2244438583db07c632cc630829906ca06ac7d483d90f8e1c0a385cc4706e6323c66386c101b60e640248367040a325c1698fa90532332c6598c3718c206ac1fa80bb13a6132c3858fc1112520761b98c8f198e1b041b3885f101221a440ac66904a5202e1f182d285ff32a464182ff05ee32ec3388675998e19ce64b82b920310bfe1b98c8f05fe19a60458c368c930ae465d42ff81b6320c3388cc70c520dcc6478367040a094c434880910be079c0218c47057232ec6418373191e036c10283670c52094c434880910be079c0238043007e219c403888710e20bfc64f864903ae19c466386730cea19a4124865b0d1632a40248c9717322e541f082d306761674630857111aa235c40e88151232232426b8ccb0e8a1b5415083fb00362ab454282e30e4618f2324cc830ce2331c33486290c46036c124865b19520dcc6478367040a325c405801d007600dc61b8fed197e313404582b905fe094c65d8c9f10ce0f84403887111620b4c397900b088a10442a3854916ae3322313d07f1975012647b86490c4e327c02480190022320c06d8205047a330c0f1866f0c6a07a480bc2f105d523de02480111017036c124865b03c51926024808500220dcc64783670c91189e024808500220dcc64783670c4e192642f880910d2094c35d90468c4f021417f804900220dcc6418c8f06ce036c1028c9703d207ac80a82f105ea0bec0048c47195232ec056823d0572330c66387390d82094c433886910d6201c404880b10e2244443d82d30e060f6c3e383d906a20b743b681e30cca332217fc3731906323c1b380db040a18a4315866f04a6330c434886b047a20244058ca910be21ec17f4049810a320c06d82050c92327c44d886910d62024405885f10f60124315866f198608f465482ff85ea0bf682081e680930dcc0428649193e226c435880b10f621a4404891110be219c40388fd10e2320c647836701b6081464b8b99172a07a40f5901505e20bd417d82ff05fa00240248c47195232ec056823d0572330c66387390d821c0c16987c707b60f641a882dd0c4e1db434d85990ae21ec446a893f1255226e1b98c8f06ce419412983570d7632cc14c8cc48c930dcc32482a11136192465980db03b2021400c83731906323c1b38205172e2e6c61b88fb03d240541788c4705ce0bac04983510f820df431d87690eea093c15c8cc910d6331c40586c111ee18bc321864f198632fc25e90550d521bb247dc373191e0d9c64b885f101221a4832825306aa1b0465d8cc70572405a44dc649196602141b98c83191e0d9c06d8205192e18a433486710cde094c6638cc310ce21a411e8807101232a4438889b07c60b4c39788fb198a1b0c61b80bf188e02c415c872d19761f1c1aa82f7075d23ee1b986490daa0a82324c0db010a00641b98c83191e0d9c1028c9717322e5414c8cc50d76094c4338869100e2024443885f0c920bc483e81e903ce32a433886750ce6010c0238cc7188e02c415c8cbb07c20cec2ce8ccb18c215c41fd88d7155a205446484d68c930a6466280db06e6320c6478367192e0b9c1758351071e0d943b487751976332432488fb0cde330c11e8ca907c20bdc54250598d82331a825cc6107f6332a483d04b18c120ce402800c86e7241c82c865b1fda0ac41568cbb06e61cbc7d486c90ddd0dce06d90590466320c1b98ca906ce081464b83e110654166483837319520d9c06d8cc304920a9c0f88cbb14c60bcc64f90670f5a3322825c3f51995241e64b837319520a4c65983e3052a0d9c06d82051fda0ac415482ad1f52320c65d883385a641ac3c246d98f0a010c65d883303d50dce64b8373186e0ac480b437381b608f46618c97198e1ce41b9835106ce1b6453587610cc21b240f188e18022099a36ccc97198e0dcc14982951966331461b908b01b608f46618c970e721ae4320835106ce23841ef86d919761da418382e891c3036c11e8cc30c820d9c1028907192d0dce06d904b1fda08f46618c97198e1ce41568cbb06e60a5412c876115450dce06d823d1986325c8258cc70e72238464f836714ca29ac1b483730ec21d94659866107be078c533803707fa063a825c2b11fd9408633086ee9fdb311c64b80bf186d248e0d58c6091c3036c1178c8311c20bec65d9021192d238647080db047a330c1178c830cde0d9c1028c9705b2417416b86270c5a1db46268009199200dc0f6866503c6217414a8807198a30dc482873f1fd9238606d8205045e320c11e8cc30cde21e4404885f116b07a40f582fb008632ec1568c4686cf325c83a8c9706ce32cc1428c36906719c484e478585ee07a40f386710086331c1588c468953)) (q (ReplayFast.packedGroup 6 0x31821b6c275186d0d9e33c863c81d710ec00d40d78a921042054cc97009231d4054820719060814184821f198619f4101805900b6005c5cb8b9b05d618d43bc8589069616a435840a9992e012463a836d061202a41a8889b191e09ac06b80eb040608dc4038cc306ce1da433a8851126e219c47986490dba023c3138cc68ceb01240e78c7486cf012463a826b1f3e0d9c6268cc700560adc0e88c4710a2023c49b8867049d03ae0248c750c721a0c33e8cc71986191c1b340d786a201540758c470eea035c6644367809231d413586c104a221ac494885503a200ac7cf8c4c81d70c2400b82ea81af012463a865104d6023c127886b125221540e740a986da0c2406b83670151035e1b683090c720ba2054cc9706da0c240248c751736080c11b8cc30c8e226c647826b0cea32cc17482e70ed2035c07580e901ce313401581cd10a224dc402886711e61b7466382b5056e32ec0da8c47011e192400688b10152332c1fc89d291630e741cd89ce8dbb1b04335862e8ceb012463a826b0dba214449b88670cea023c62382b70566331c65d86c11f41226e1b6887985523fb233ac04918ea09fc12986490d820d548448cc686db325c0248c7506da24dc4288815100e19d40e84807809231d43288cc90eea201a40ac04918ea20261408c36900f18fc3c446dd809231d413f86b7809231d40e6804918ea19d60138c3686e719440e7436d9906325c1b9836c8953331c1c3c6710d8223da1b9c86710ba0bc41b981e70c5219c40038043198e311c2548253070d12a60248c7504d60e1e1588c8e86db320c64b804918ea12a417382eb0c6a18ec3ba8cc90d6e012463a865106a2219c33a8c8f06da0da465d8cb307be073c4298855127224a4439889705a60e1c3978cc504b21bba33ac86710ba09441278629000e07aa1c3c35120e6323c1b68369197632cc1ef83868953219c64b804918ea006400980d701d6039c626802b095219d417486350c761da43bd8775199219440e9885510ae24a448a8909106a2494403804918ea19444048cc521261b72404c04918ea00ac5cb8b9b01f2151c2a48cbf097a10aa403c04918ea09a41358267191d19d60248c750cea1ade13f826b204d19d61a8804918ea31340158251191e0db41b48cbb19660f7c33981cc8953012463a80e7189a00ac433885d1906325c312862903d207ac0038043188e12a41a88649191e0db41b48cbb196609fc1ef81d30ce72154334c929112e0e12324c26b049d12a60738c4d01d203ac00c8c9705d218d43bd8779095233140248c75005618940e9885512522084429893910e61adc5cd8649191e1b041358cc7049e0ae465d835507360e9c1d48cb30cd20fe41fb87e9035e278a334c9d31f6a0d22324c04918ea00ac1568267197609a414b8c3719660f7c05282d3093a1cbc37644a98d761ae464782b1198d0dce0248c7505e20c24641820703d10d9e00b82e685b716842c440db80b6080a024cc9701b608141b38373191e012411782331952330c16d8cb307c612a465d835520ca219c403887105a61ce46638c37017e189e15b8c4685b7036c16d80490466330c1178ca906e6323c1b38205192e0a646628c370d761cfc045825310ce201c43882d307c202fc84b8cba85b701241b98c8f05b61b0466382b71fd90b6e06d8049045e32a464b84a919760f8416d8cb306ce412c53344a980920acc7f642ff9252240217cc6c30ddd06060c1818100350b6e64b80db009208bc65483e307020dcc647836714ce0b6c64f835714ca0ecc1bb42db992e036c024822f19520f8c1198cc306e6323c1b382050ce632ec1aa825103e2219c8338807199221c416987390e7e331c66286610d8612a2024c2f91966325c17f8c6107be32ec06d820506ce0dcc6478c8305b608f4661866f0cea012461b808b04a621a4404885f122207ac80a803f188e06ac3138cc70e721c1426580ba8c4f320c06d82db047a330c337820506e6323c1b38675186e022c12988691012217c80a8c47192e0be465982ff07be192217fc2f91966036c102836706e6323c64182db047a330c337867511ee201c4388c9705a61ce46638c37017e0bfc31342f986ce0b6c33482f90e16299a334c0db040a0d9c1b98c8f19060b6c11e8cc30cde19d447b8807120a23f464b8299198a30dc39f8641210e1a6c36d8cbf088a127482a42f985f20b6c3348307203919a616d837306ce19d464780db192e32ec15e88150cd241f240ac3a314de1c6c1688a6a8ceb0dcc64786b70d761b046628cc70cc219d4665874d0ddd1c2e1fc8cca8ceb0dcc64786c1198e1aec6628c8301b60b6c11e8cc30cde081414c8cb3186e022c17f8cbb0572311c47d901485ff0dcc6478c9706aa0f7c44942f99906036c16d823d198619bc1b98c8f040a327c17c88691012217c0f4901505f6311c65d82ff193e320c06d820505b608f4661866f05f221a4404885f03d20bec65d9015188e07ac01f89110092325c15c8cc70e721c14265892301750be664180db05b608f4661866f06e6323c1b3820505f20d7465d881506e6323c360867485ff0ae482c42f984a2093c3168007001607ac82182dc85b7320c06d82051952092432d82ff05f2327c17a81e910be202443488790e160dcc64783671f46313406e82db0c5a2052385c373191e19a444d42f985fe) (ReplayFast.packedGroup 6 0x3fac0c8503b8a8240ea845c3c107fd223e49d888e910324fc44050898bd605cc300811b0b4e3ebc30e83ef032922ee2f788baa10f1c8483f5081920224aa46ac93f11aa15c283fc79b0f3e18f281cc541207141f62de88b4a0f31dfc3d850778bf614bc2d28618a0eb0e6c1eb8e04915b22bc45648d1914620e41f2813707022342834c9451197247c465506780ca04ea832c5f30f2a1ee41d487cd120e18227dcc601079e3ee282ec59920b31a4c3d950258bf606ec81248899fde2222825c3b107220ffa1ddc1730775411e2a185dc91130f141bd837d05c22222820c0650009409e7f58194a04b049c1e88faea03b02b400d501b8ad6117280cc5e90a5a186280ac56d02690ed630083b51f7121de43b810f11e2067c427c8af109d220e4978882a01704dc7fbc8e91fdb24bc41d4fb58bd632fa334c669033d23b645188ab127e23bc42288ed033e16c4304485d8746217447d462d8c5a24f27d4c71909d5332608883a719913e862ff83c31f5d248e49188449993165c2f9816f1732067a663c7bd0f7618f2484c5430f761df2426c84d12120f9a662c5ff0f7e0f3c3f7455b8a8217b42ad4cbf8a82156a64fc5f1032d155e20a8556991f19543774c839c0a0f8c6f64c7581de04da626c5410aad311e47788ec9737039c1734b999f8604da5cbc10f10292e562ff83d70e361fb2041c43b0b110206040800f010529ae37c8748924b1c84393863c8e271c6c3f3470d8e1a1c4c31e476f8bee1dba491c93f11c90eee30083bb024e06ba3b7c60911ca24fc422893d0edd242647788aa920f2394480c93f127923ee2fb879907461f32468c0ef032522ee0828192916b17dc3cc83ad0f992226132863c90fb0f1c0938fb890f307f419248778b2e1822433c7cd10bb24f449f88a307c9215608180fd0035207621b8486902b17e41ce816f033d202622f88d1127622ea3b7c19f0ade1f323b5c3cd0fd11bde05580d28d6f23bc426467391da23bc499466987ca1926422862d927e228a313c11f0f420c7a17dc5fb0ded0b5e01781d0856b16842f78558846f17b420a855881c30cdc2ce813a81b71a1c342858881531efc3d087e880171a1c06d4005809231d464b8809103a325c0548c9f009231d417d8c83000a330c10f86b710a224dc433887701c20b7400586490569038664b804918ea0014661821f0d6e214449b886705f6320c40e862d0c4d00160248c7505ae001431f865903aa00bc65f400585ae20740708c4d046e0012313c251056b205464740058152327c0248c75056a0b7400281d50ca6194465f889f19910ad60548c9f0ed21db43c48cc8846f325c15a8cbb0c4e32cc1ef881d0cd221ea070c2d705f6320c0708ca9046e19f40248c75205633143b586ac85af0ad465d8c970c4e32cc1ef881d0ce5038615a8cbb192e189c65983df0d1620740548c9f009231d4179821b0d6e21444298937127221dc44482d920ba0b5c19d876f0eda03842ce87af026a20fe499870b91de20fa313c81d192e0ad465d80a9193e012463a870b19520bcc10d86b710a224dc43b905d0c4d1c2e0548c9f0e1633243b6804918ea194417d8c83046e207443c82370cfa02a464f804918ea2e5c5cd82f1062a0c5c16c885510fa32fc48a802f11691c2e17d8c83046e19f440e80a9193e012463a8b9717361c2c1a38315062e215465f802f11f6037442e8c4c90f31c2c1a3485d856a2e6c665867d07f221e217dcc97009231d410380a9193e0ad465d82fb103a1adc428893710ba21dc0f3800905ad23ee33e80a9193e012463a8b9717360bc418a831705ae215443e8cbf122a194c45ac85703a9227e33185550f1d21e611b8657068e0d3c356878f0f120c5c0a687510dee1dcc3f787fc90d319543564785997602a464f835d191e21e43c248558cb23fdc358481d992e0ad465d80a9193e0d746478785102b0aa480c4785856a32ec0548c9f06ba323c64b804918ea320c17d82070f0a311c1588cc70ce207a442e893710a230dc0248c75040e0a0435b4785992e012463a8c83040e02a464f82b519760bec02181e710ba24dc42888150d6d1b6613486ee89530d7413b9072870f18e43c4436d8c761e2215ac2b5040a012463a8c970436081c6548c83061e332c1f98346856b012463a836d19060a9c15a82b3192e323c6638c4704d621a4435892910aa1ada1b6c36d070e323c0248c750d6e073c4288c47126e0ae4254436d870e323c024836d18e90e1e0548c9f009231d41578c97198e19c445a885d126e214440486b68153012463a80a91952325c10d88fb113e214449b885d1202320c3c28cbb070e323c15686d9188d0e1e3c28cbb1202320c47d889f10a224dc0548ca9009231d464b821b070e073c84047859202320c47d889f10a224dc433885d015232a40248c75192e086c17b878503d2079c64786291039240647d889f10a224dc4338c97186e02fc62382b70552331c64786c1116d23ee40a8c96913f02a4654804918ea325c10d86b690db227c48a886c916f022c12948698d8222da0e7c04310d207ac3118629039e201c45b486990ba217c49b893910a221a40e78625116d23de02985888c2715d42bb86129133245444c48b7811e094a458c10b113717bc0ca4807a0922142402c77b05d51b7647188b68d07407c42846758cba1e22313cc4d0312))) (q (q (ReplayFast.packedGroup 6 0x49c3d083d5063d44ae2cd877f0abe102422f912b08b1453e0fb87a30d11453601a807aa2971e841ea87eea0f341e465f514982de44228a3c04b00f54516087890f8156243a8a1c8cb1095020e0298082a283124c31e513f89a244f62dc87caa27716f43e65139907241f65ad89011f5b41f47d6491f8b3e247a89bc63d226b125c38784eaa2671e4c3e55131878a3dfa41fd11f107e431a897c03100f544b642488c9121d24ee49d85dca25715b43d6813aa25341fc3f351278f7244963c987cca1a31dfc86844e78d96139c24d50c78666431a891c43709d9448624a84c0a23f0444199813aa23b10bc269511b8d12331a46bc8d711fd446601a8424a0371a4c80d51178cba1bba88ac4930bb9245e09489169fcf2394304454b9fce152a889c9070c1124862a68fe511ce181a466c8cd12413eee32b83871f7542362f5908ca15f10bc85751118242006a887c5791ff5443633184268f1f1244275478b8f1e18d43c5510b8bd6186a884c7b9074e3efa46cc5bb09a5203e40788d8a20f1964213510583e20b0a87ec1f1064543ee87e87aea01f237c80790fb08121dfc2af510383e20922418c83310614406880813a8d9b00ec36651019fda43a287fc6730c1943f62b58456a1f71a4c3da50e991d2183285ac19d21132d6c832c8e50c19403e45e88df0d26115c2b587b2a00300e42134fc183e20c6a49fc4b50bb924ee24a801a927310dc23f4937806200d42ac492f825224b60288588923f179c30c49178246006a48ac32f2169243e2fa90e884ab192c12a48ed8be623b240bc59b102d122630084888edf05bc3b749038b2a419247cc1c1211123d61d58fc0915f149445742d78ca60b5a479c211200123be10c900e834317e40d0460d8be61832269c5f509a5153e29d854e8a9714ec2a5460b8be6182a3e6c5f70f9906962fc81a4833b17e40ce41a38bf2068a3e7c5f70f9d1f2e2fb87ca8fa717dc3e944d98bea136226bc5f509ad13462fa84d089ab17d426a480d91de203246bc93911ad22ce49c88b2912b24e444a48539272214a416c91f1059210e497884291bf24bc49648c192762302461c93b118516fe49f85be911b24fc44648a19142245a46ec8a1120522e645088b8911724544454835922a20d2317c9370c5d20ce49b883291b724dc487462f91e618ba46cc8f90c5d235e47a862e8b7f23742df48c191be16fa2b8c8d90ae1210e46b8570901b236c2b8448f9182123a0b8c84302e10036406800ca1f31e4c859c7b902de42ca87bc66f03d943d608b819f8bf2067a303c5f30c0d155e2d085ed0aad43ce0b981b7023606ba3e8c5f70fa13ede3ca8fb69f6717e47d94fd98a4a3f627d0c1b91f410ad62a082b49ff718047fd4b578cca2d5a7ebc5ff1fad3f7e2fe8fde8efb150c3be40ed8a8a03b230fc5fb0c3d18762fd861c8c3717ec30d46198bf618622afc5410abd15662a085588abb15042ae44ed8bfa13b2310c5fb0c4113be2fe84ee89d717f427544f18bfa13c2279c5fd09e51fbe2ff87ee8fcf17fc3f347eb8bfe1faa0d9c60103653ebe3008fae835b18040d641af8c0206ba0d8c60103611fa62ff87e88fdb17fc3f650dd8b4a4372858c3c721610eee0dc83ba92131e6c4844fd58b4a3f520bdc60102f543c600d88550232057a877c035098143b60778190a1d7049c1e881b58c0206d2874c19d0b76134a873c017021518162cb85f302763fdc302509f8b2e427c7d850e58922131284fd09f11e1438e31c86aca1c3044418250df8bfa10dc2c4476b8bfe1daa86ec5fb0bd214a430d50198bf6406286dc65b0d5d43662ff87bf0ed522fe48f856b117e1172304c5f30c11435e2ce833900d21a6486ac13b107e1eca869c5f9021e067a316c62d07d143460778cbe908b159442250cf91460f9a45ec92f117943361a28f3a907720ec49788a707c93f6638e8fd8a12f17dc84b4a7d89ee29f284bc7b9212d43163d9892b127b24fc2fb893d0f9924a62ff871b21891c4e2ff871290f724a443d50cb8ce61eca864c7b90bee0ea43cc87cc8edf16543dc83ab0edd431e3ca87b2a187180486150c587ae1faa861c3d7035d3f6630080b91fb1153629d854ca12717e484948458bf20fa445188a7127e24bc422892d033e15bc3d950b7885e1172852c2cf1e35238e1d28793066a17e4087859d216e429243fc87f101f0034471880e90ef17e443b50c1821e04da84ec06302753eb62fc83ad1f593ea62ff909c919f05740af811f068d22be21b8fa8905f22bc41748c5927e231209ec6770e5904ce09e85650265210642085f509aa22bc46750bf9fda229a2abc5410aad08de2a08236a17b23c445683ea923b247c48e50bb8416324285cce2707be38627e4ce97045a3f2285bc93f114624ac41c83e90f6608ac09d50b582220c0c10c813a8cd317e43344649873a043c1f2864910293f3e1e4817f1f9e42c2859c3ab1f7f17dc7df431d8b3a0c72433c5f710cd42c6300812702fe06d2857c69308b942b62c28583063d02a63d085ff015142ae24885dc81530f2405487bf214e1fba854c34f0645429e38d8802a14b211449e819f0b7a1f3218ec137107e1ec218dc31b0b0e0c7280dd01b0f5d3efe7df819ea147041408f85a302c142862e385c906f521f6300887ca13b0f2405450978f260e7c4335093833e423e32483e8a11b) (ReplayFast.packedGroup 6 0x2baa937c69b11ba216a936c1730be2064a935c343130549a617f869aa4cf15e42c284849c9f0a0c72751dfa3be3eda8b3c5e10b1a459a932c725081d498e0b9818e824304847d7526184b20a8292fc4e30a69459e2889166a4bb13e492dc48d09a90c763bf831c936b07144da525984b20dda92bc5d70fd54956088810f139d44460929110934716442cc89a2a4270ecc201480d901a1eca907c5e9242515c68028570a4072ba43498ac08c4316942978620a2131674032911e936b04e42f5920f19921e5492a89b507f21fd40c98169221126d609c920f199249542f5861d0aee26d41f6819102d2176c3f48aeb13c2045c901510993c2442457552558bd60dcc55252538bb60642926c3c10fd9483e2f5817303260fe49074cc9867a2a4a4dac5eb03310dce0bc8391032504e61b981c502710dce19e8a93136a0dcc07789e106860c9c5718aa51992260a2c5c3c1080504e609c87f5068617ac30e858b136a0dcc077833d064e27845528a93130605bc1d38b99822e2e6487a49b5868604e41b99241078606e40b981b11f42161c090810b006e26d4928924d14d9494613382b1249f1ef43f7524da4960fe45ca8ae722e70b246fd49b5872a0a6c0ca85c705621fba09cc9b5067a0dcc1a180ef064e2b74552923f0b2214ec0e28aeb1526260c2fb90c9022225044a18fe511be3fb442187b3027210b4345805f089a2afc86e85a5159612142f29172a47f1e543c98b10936b0dcc552833d068603bc19389b515ba2b8c29d85f30bc22a4c3ca898302222bac3dc83a921923e7c4a0894309ea3f9446f8fed108615343d98139089a1024345805f154f120c55f49d193a248fc54a49d193a22a9c1d389e293a30ea41d689d0a47f48fc541524ba496493c9268eb505163462927c26b050209fc68e524d84e609d4697524ba496396468382791c95492e9258d05050a3932925c26f04da3422924c0e30255439e00790e6a48f00dc922c66503c5442608b9108a48705cc0ca524180220064085523f8756273a4dac595136948f60878b9921a548ee01c842aa47316bc30449b58b2216744da447788ee119c2c452378cf619e42c45235821605d40ca5231a46213b2919c5e10a9d48c615c84eaa45f19943c652038f264422805c26b05ad3e7e901860686e70dcc1a1839102f203bc19e8327032a17ac2f8898315262b2c571859d0222402c7d24e7f822204da1b9cf9f07220d4419e83db040a0fc41fe81b90f1648bc6af8f5d1f0a3c141428385112e40b41b98e7f0476032465e522f93c22a4c1d68aeaa45b384c1f98e18a457102c2a646738f6219cc30352278f261e545864f9f86860e440bc833d076e1efc904837d1f3e039c3bc810b0fd21fbc01883fd0e560ac40d89226a453167446f8fed0f6615bc09b522793c22b540558c3ca44b1efc90487e924471de47cf408f811e093a910c5270c3d487e2d885af1f7d48761d9921b84b20df290cc25906fd0986130863ca42f0fe430e521582220c72909c52d0c3d48462d2861ca41f18741f68579035d420684090c8a0bf417c4394c3d99a230f40648d70a41b0e8408b88ed07c9482e03b8341023e3fa2904c17923910ad620e81090569481e27885750c3147b68f6847ea40b204c36d5203927a2392900cfc322f547fe008807aa3fb025400d448fa046123a810c6c9204147ee293871d0ec947e63d091e8a3ef1c6c3f551f58b8a186284ec339213947ce83e88e4a3e3148427751ef9f3e065a8f6c035085547ae19e8400a3d31c6c3f651e7a3aa18228f2c7f323c70edc8f0c71b1fad477e3398fb0a3bb102426051db8e3213aa1bcc3790fa147662c381b4a3af0194349883ea3ab0e9c0b788e516b643d28e9c88511061adc4a18faca3a305e40cb4075849201bc03a801aa39f03bc0cb46a78d421a9c31e51cd80c60ce430251cb8dba103a8e3c011238d47263df837aa387018c8e1833912661c2c09d51c78be240f28e2c2b70645470e19c86950f6945d6055917509a947060ce8169032d46fe2dd84b0a37b09941be51bb815606728b2c16f22c946e624985f1098146de10e8eeea36b103c0ea87259172216a38fc7250e3e18f28d9c4430b11452608b9148a36302ac88e51a391be22f442187b308ba043419391a2901b203449951af8812131a8bed17d033946b621f80b71ff946ae24a84c6a353311c30451a78ee61e228d2c7bf0fdd468e02f8164a34310dc27550fb80d604740af455b8bda156c2ac877f081243ea8cfc8df117a43ea8cec48d0b7d466e2bb858702bd46662c38160a32f176426251958bc21634284840b1241464e214865f098946460da918f815a02cc00d490f885e243a7e9c5211fa546363aa87eea3170f243f7518983e601728c3c9230c0d29ae05380c314d613ca8c2c72b09e5460e333842aa303161c0b2517f919623aa8bec56d09a545ee1d3816f21e945e608e90f0a2ef135c26a856d22eb16ec0ce5173881215328b8c4090efe31328b7c58309e545b61ea81aea2d7105449c4841821e02ac42081369013102c2f288090a9945a605588f4a2cf402c30351658756434a8b1c77b1f3d458626890690f95457e7f6912ca2bb17ac0ca51238a4a448a8adc52f0bd6169430d515982e6049c1e881aea2af10bc0559153225945563959104a2a722f422e501588be11742a49014a2a3)) (q (ReplayFast.packedGroup 6 0x15b43038923033d467e2cc8693233d4a766978e59051e3be294dc0350cb211d421352999e963b9c39f8f48a52f38ec6fb873f1c6d4a560828558a5274a4c7368e47042a31da949d2930412088464252939956082c7504c7d888a1aaa513ca310d26289a545ca8b043e084c1158c6c95172a2c112820d18f94a3e94792911dfd2a2e5458c6ea52339941458d3ca51f490c73d82811ab5490e13f82851a1d09ce1398e551a520a2c7684273a48609e41398d0ea487490c73d4e73a51e39cc13a8d50a51f09e41398d0a9ca33b2c690828b1ca139369478e4d1a3a09dc6844e4d84fa3932947cd551cee09d4767528da51a09e41458e52a51b34941398d0ca517052c03c4e71a5164a3473e82871ce14a3613f82831eb54a2e72d8f03051a3bc2944c3571da94a1e41788f0837b06f40d7528586622a1a935c51f0c31490e6ad82751da148567398d5105023bd2726c28f1c99461e078834aa2d70ed41a54c75817e03348c3819c9517086471f4a878b2a1a548658608839f08340e749b58cc2077249ac5e70b3e187240dc6790f491f2e288851b135d0ed61a183b513051dae2ca8608889306e4921441b8fd61fb43cf8cc6876b1f2c5718597083603c419e8327250a11244e78a870c1a239447489011fda0ed4086876a88931f2c571841b01e20cf4193844912691dae09b80ef13691126078928510362a2c08885ef0f962b8c2cb832721a223a4304876b01de04dc2249283046e2afa545c1730bde15e42a88faf07da064a40dc7cb15c6106c078833d064e206c49ad26b139d206e07885ef250a0c9c49a881b0af20efc7d7493581e217bc3e58ae3250a165c19e8327150e183447288e912023fb41da8579021a31d42ac43b59f5e3e841da8399152a449c541481b8ab2485462645ab8bc6181a224c7950222165c2f988391fda206c47489350c12183486385ab08912a1e27a851b0a22145c2828a9115122a1c8b58a8aa50b106c19e92850372273a942c7cb15c6106c0788327037249ae93889d50bde49aa938c5970a2e01943068ff7223d49ae08885a1046e434490fc9d711d23e9282cc76709c61d7a46bc8d70d35157e01b855e999300dc01d855890f747cc4c2455d8bde313220dc7cb15c633241a1898323e62bac43d859501e20c9c20d8ae720b22afc2ae90878a2e18322aec1170ab9416619380f10f962b8c43d8cc90686260c20d8ae723e62bac08b8595046e4a0c304855d91ca23a45ad8fed22f6485c55280ef076e49c220dd1f315d6045c3ca859520b22afc2d082372506182447288e916b6237c7f690d122f63edc90b85c7154a1dfc07783b71fae15743f4841b210d47ce08b87950b2a0eb490f91e7a3e6182287fd1e712e921ee19e8a9310f61f2c571859501e20c9c08b926b21fe168411b92830c1223a42f790d0a507178c56550ff8f2a416455f50d191be3fb486850598b2a145487f9058846f16842ab8237242b1dfc0779214a5031bcc6fa927f959648b636b8a6c90f71f2c57180f106860cf4549898315ce045c3ca83f907fa165419383db0fe62bac1d691d3229248b41808aa524fe0e240778897242a2e6443d876d02d60b7293fc5ef06e545ae35485a122d51f2e0e287caa4fb212c46588490bf202ac21788430b66134a90bc59d026d1f2e078859f0bce18743fb8ae701e2167c2f3861d0fea2bac193833d068603c42cf85e70c3a2a4c1f982fb242e1f2c2918983157e44fe2ce91d68f97179c17d84f50bf644fc55f90dd0f9543462ce90d11f6d1f2e2a08ad515960ad437e848d0f96251446584d5014e02ac0be89e08f971e6486487cb154a1edc0bc837d0bba098c132849aa27f1e6482e892b118a240456a86fd085e44fa268c5b909a143468688136a42b1e5490a521787ee485a93dc2e90ef61de43f452799972030c6cb501d824226d47d7817303620424092901ca4ef1e243318558a4eb171c2e4837ca0f31e542ce917b02de21245cc88df01de41e2939c179032949c638d87ed0fd615dc3cf85c70ab232fc3318cc6a4c705ec93181b50912176421f84eca4c7161409284ed243b126400d51638b4208da363c6c70935112622488d4833317bc084819891370df48b1837683673fac44d417d824206cc0d8812502f9477e83f87ec936b17bc3b5418f831e17240cc40f1936a03c45715173859237d27d6c7e9210e1faa3b5c173032104e629287190ec903c69358add067a2a4c8ef8111064e165c7d888e91fda04dc2a480f10f2a237c82c8abf218e1a2c2f9853b11ca2354216890111022d6c84f805f02721dac7d689e10372498c1fc839522cf45cc5364fada4d60cf45498111064e45ec7d68aa515d61efc1db81790722482490e82d50606079436682468ed70cf4549848524ce15dc93889e122f63eb45528aeb0f7e05e41c8921d0ed629b41fe82c91bdd3f862cb860881e303c456e48339e2a03246b440f39bf6032468040f19f6223a446f88e7118623944808b5b0a7649ac2cb85f3067a0c9c1028a9315ce1e540888fb7218e23543c180f101e615dc2bc927113c245ec7d68aa515d61efc1db87f30fd103ce216868b0bc249cc55f844924e903c63368ae70bc213d493b8abf0d36149429588fd15aa2b2c21a916701e603c42a48833013e3f8293bc4f524eb11343025273890e017c84f527183720ed47d08aa52192) (ReplayFast.packedGroup 6 0xb7e5738a931f4a23a47f688e516b60b7c2a585ef23a2440a2a5cadd0a962afa16fc9e105be260a7fcc5251ff10b7e5498fa511ca23a45ad8fed05be0e44881c10f154a42748b2816f14662bac0ce81f1014e4cba16fcfa511d23fb44728b5b15260b7c88191651549440e087909d154a4b741cc8aeb0fe647ac51942df9f4a23944748fed16b6165403ac10f213a0ec451981f1067a1aa4881831b00be0b8416f813500ea49d415d80a723811c3638691e8a3a30e448e846e18dc218f2264c5770991152e032854aa24f0eac893536987720ffa8dfd1bf21a547e61de87f323f1162e3f9858aa6cf0f0498253178a4a4c5a80ac3c1080118162f185950f261ee42888f9e8a9716542f185090c0e23a47f688bd0a96102c80a84590f5a15b430244498bde11229b2c65f24754d8e08292aca6c314442d5454b8a12102c2a58606a6bf19943c4535d8e564d6e3f785d709de13cc21b8538a49f4a9492786eca61f168c9875103867a440a9acc5db032d4d5e8f98a90a383043c07791c0a6ab167409d87b300be1a2c12451cfa39e430203ac1f104ca098c3538074a6a73fdc7f053518bc61dba9a7c105221a24dc0af534d82f20e4c0ca52d3821e42ca57cc3a1073a2be24f6d2d313da27f240ec5a50a4620729a5ce050c2e3cf2505c3a5127a1594505484582de0e744229348a6870b2c1638a1ea6734ce46f448b596b624049a14867874a19a42de8866826f044409b8b99107216f448088b4a69305bc1ce90929eab3d54706533ba676385a9a3c2ed06494d160808109003524f63c983a507d2424c45185bd12794d0e1d29341a24a16f4869533f9bd64cf677f86171de94cee7bb86171ecd4ce677386171ddd3f0e1ce810f25ba3f0c0704f559eaa185c7a5533796b624040d085bd22494cd62ce83370f654cce2558f06971f16745c753318d3e1a94663532f8e360f4c161532d879a1efc995c1790726486a994c17703294c9e133863303c54c9636b8746a21b499c2d1910d261d45e62bc91789daf34ec2a48ce2894b34b42528ee69d733ae4144826f1dad3ae6785827d1d7136067738d81099a3bb2929c6330c6e1ac28ccc57723313bf62e392529de705dc24c809c9b5b3bcc77e85491b5927b61ce89eca6470f3486c90a723494c862d4815f02c201dc1a3531da63a0b6a98fc5a924ce0414237815ea63b16a4933810508ca057a98dc53b0bca230298cd25b119a1d2298bc71d23414c563c986fd0fa241a492d50fd87a61e8408f834121f94c4e0588fdea62304140c8530f820a40e27fcc71d1ff14c362d285230c354c2e2ba861aa613179491552998d2a1a4c4b249ed87360e7c4f6502f851e40ba942c79525093fd67fa9298a4a30254928509d8b3a427241fc59d107d139e2e284e69013163c40452cf87464b3a45bc26f116d4a2e018928aa56b088c95a52b18d924ac2863c59d218d447e2ce911ea4d717a493541bd823606f2959c04d2565268e2ce89a2a24317c4890516d824e45b2457c5ff115d24862c685e112414b9e2cf92e6a103070c84052fb8f720e7c89252a9867e047c95448918dfa13443e7435f86be224444786b712824bea426c84d0341487627884ef087e4872983c173036e064a982c7f308011c363cf879b198e1c343f542db8a820b6a273c09709cd4c0e028846508854c0624692aa9907320c1ee83df1bd14bfe76d8f1104da3d9a97ec5f103294bbe1c0818ea52b17c426352678bde4a527c5c59f0bce31327c4c3c108092a2e7c48f0f0e6a3e2a479ca8b25de23cc723821d190939ce9338fe89ca339cc72852fb82de4be61d587cd25ef15bc0cf52f580c61812979c1cb1c9a0a34946436f86de1772976c7a125d94a562d19294a5e334b46a482711a354bbe5458c991cbe082c74b45598bde1562976c11f0b114bae0938322a5d30cdc90b52e78bce1562840c5eb257141e61d3833320f121de2d785bd10ed292e2ce9081218d28de52589c1075a28da388c7170e2218f2972c1f106414b8e2ff85fb10014b860278078a5bf1a0c0f352dd82de434a96dc65b047e00cc0ef4bcb84722f2a96cc5cf0b9a486a86ac25d04b6435431e48698eae21a296bc47b00f943560ff801a97b7013c02582be979f2c645044aed87562bb25e5c67d1727013c1014b8f821e43525c6cb8d17b62e4c1058bce971b2e3c103821117192e3e5c7821d1795301635c86da97bb00c403e4bd5980a2f545e5821f17b92f56109820717a930165e78c05041a2f6a8a4c79922914b5639c82d2a5a70e941d1839f13c948662e785cd0bfe180490c83d8a5a30eac52552cf875a0ea44f752cd80824afa58cc3a716314b2e17b81e8a59301040f652c78d82094a962c7390cd61a6a961c043257d29061d28a40a58321840f552bf8ce207aa95ec6e30c794aee021900ca56f1a6c46e8864981f012c05d4bfb804e0732403c80704a52f4695b8c0f17f6087c5e852b98b4e187295bd2b7180a088c5e752b7843608a45ea52b5843e089464852b382824922958c661052a1bd2817c64d255e40bc36d526f8cd6191c93792af804e0742956c1c1031d4226055850521120682955c42f09fe134a954c5a7038e0582953c0b921614a9636186ec8e2b1c5421e84eaa54717b424885210dca107c25f52a188ea196401a842881cb0394049801aa53f164c30649238ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x4140778abc9a8f127421286b3072a4e340ed8ae726e628cc93f8d469ae707042d3816102ba04746b98073211935ce95690810fee2f14359849d03820e549c68ae7093a381a5e2c5eb1e9e2f146b9806b020607048134d73978a3d3c0e085a702ca047408185eb265243c25e2cf4f093a42043fb87f5038217ac2d3861b0bf60e549c681871efa050403b806b0a662b9c8c1927f1ae638d47448bc50bb9460e24c88549d13174c7444f7d9e9e061c24e90810fee0e540e085eb0b4e186c27a87f50bf605947be930d15ce2bac5528ad507564e4a578cadf159e2bc49c94f7d820614cc7be81e30486092c33e86aa9efb04742bf939b10aa12642ee4f4f8382169c0ae90fb00e24232714c1c10bd64dfc7144f4595ce28cc93f9370961f05dc2ea892f10a92af656d8a31161e2af2714c5a7210207042f5861b0fee4aa4714833f26d13a2691b939b0d5538a608180fd067e070408f8165093a0e541f7938d14d607c40ed8ae71c5211bc23d927f14661a546a3ce891e9e351c2558f449c532b9c24e86b31c0f4dcc93f8e349ae71a4c55f4b0f80ce143434c880894f318c491d4a6b86460c6c3ce82ec928b0fe49b14137a72a2b8c09b89829083102c28586930b2217e40b787b9224a25044a18945128e4c6c45e891d0d6e122c22b845f085a15b453581a48a971b5c53c41378bd6071409b9211275207140788405080e38441c8833327220ef45494137821e167458785eb038a1fd409b8d73064e0fe42a585a5261a186c27a8e070f2643e49d08a59147e123437e837301de2102703ca61059e1a5403193971be5152e193872f093a020435993af1c0e1e4c2a58e2914a20b3c0318c548a97296c2a58695171d381e5c08e2916c935ce09b87f5161e17ac0e28e070b4a4c3430d84f51efa0ffc1cc8d73067229849c98a589c0f04dc3fa8b0f038a12747be93af07fe381c5288513059e0ce499c41378fea2c3c2f581c501e204dc2d2930d0c3613d47be83ff073235cc1999183275535ce1cc81c51ae6460e1d9810f21f24e4c597504b88de11b41258e0f8076460a6b9c399021e2df405593391ae6068c9d582b91092383c46f8739218d3df63fa8391272104de078810f0b3a12749d68f7d07fe0e647038b6521f22c84825837315fe03bc09b4e07821e475c2058e0706664eac87c83b307722bda9d5c3b91621475e2ce8b810f26475c9d5904b161138a6349840b1c514ebe2128039031d3df6397849d07220e549c683ef157e127456e840b15d62a9493f83ab1ef94eb6212842320aa00d432c824aa75302049d693a8961f2c3c4c153ad80c631aa587cb0f15ce07143fb93910722484a9d5c10f21662cc29d4ca51274f01946354b0f961e03c42f581c50fea484404093a914be1acc9d38b62a75347e48c353a78d3201a46664b0f8b3a17ac0e293a70f8e4e441c8904b06e60ffc20380ef07321fdc09b8b0ea74f071457587f5080a0ef470893a586662a4a862c7930f720eac86253a38c6618dc356513b8f6224ac5ad89012276434a9d0c69500c62e3a9cfc47b0d654e7601b9044a73718cc31a87c4a733039c176539788f631529cac5ef15c607149bf81c5126a1fd49c88982a72702ac98a5391821e2a9487c8aea9e9b1cd47a642db88760b6a9c7d0290bb94e361ca86f2a7174e2c1d583a716194e2e59b83ad15e549de93b8aa0a7131a4c7c64137866604da578c3ab075a2bc2527c695149d4dce3979372a20f11b4883538783f60c929c2cfcd0bb94dfe1c8927290d319549bf88689ea705e43df837c9e973bac7a9873b1e954e0e39591a4a7031b24376537f8c6e1bb29bec03702154dee3fb84068ee71dcc3e2436d8c660db29bcc0ab09a54dde8f28674a6eb012c03c53738d2a289a6d4cda91c194dc634a8e348f0f18cc31d87869b5336a40988c649d133a2410d8f16a1ff43fc4bf41238f4207c418d832302460bb2912c10f23753d5e7778f570e723d4290bc77526bd479631a863b0dd943fe1998a8e9f133bf43f742df8fe63e2203acae705be01d48f290ff01de485c178922510f543fe077921721fd04e63f98138a1ff16542f190fea42f045c7d283331fee485a8f2c97f15ce0b7c03a80ef0b3a0ccc9b891e526de2e12912c3910fe60edc912537180ea0b7c0778333022e485c41c8b5b22f62cd29b7c3ad026d4db6078824880eb2b9c16f8ae313064db4549810f0b2a03bc7d288e91fda04d47d288e91fda0e444728b5b0b2a019403a8abea6db2a4c087936d21f22a929b6d1f915d54dae38882bca4ef0eac57252698cca078209cc719027147368e68a5ca40321248f1cfed2139474621f84f2a39b480484e43f187e238628e0c1e526a930462f785dc85bf0b7c571466d8f264b4a2f9c259057914fe2f7853da4ee40e2226c09505850e2605b801a85bf278416f8ae713060e242ca83331f4a23a47f690c1223e008446f8fb7218e190c3ca811711ca2d6c2f191e70be619b422688d50a7614f429f89268cdb2d948bd87f323c62c821c4cfa511d2237c7db877f05e2111481d91870b2a0ccc7d288e911be3edc8638795022e23945ad917b0bc6479c1c4839115490e2657586430b2a178c2f987f31e7630441c488d5112e19b428891cd24d104e645781390bae125c35191289faf0edc7eb5103a13a28fa16fc9e105be260a2a5c06516bd) (ReplayFast.packedGroup 6 0x293c587413782262b8c2f584a10b4e070c24e8137059a0414988934f031e05a40bc810d070219a426dc39d07422a0a09bc13709422b8c2d381c3059a0ad408290fb21190b360068adc826f044c452800d09422b8c2d385eb0386186c8408137093a0d1c16686b5161e2b9c26d8e0a961f499c8868105006a0572166c13702260d1c2508ae30b4e17ac0e1861b059a499c0828a4f88de0572166c13702260d1c2508ae3114a00342d385eb0386186c27a8ae7145a0b3499c4113893a2b8c2f584a10b4e070c08f8e29269e22940069081026e1fec08990fd211d136e3498a4e822704dc2508ae3210222943fd87a11c52047c2d385eb0386186c2fd849d0a66044c1a08bc102c205942c480fd161e136c2ee87d921273f343134113893a2b8c2f584a10b4e070c08f8e29269e22940068113093a128457185a70bd6070c30d8e29114a14cc09b90810ff61e841e493829c53128408f800d15c6169c2f581c30c36482c98f8e29211f0cd45164e2989422b8c2d385eb0386186c08f931f241622940068e290227296c598811316fd38a609b84a115c6420445287fb0f42169c2f581c30c36047c98f920b261a003427a83c9234a1be452d8b7716fe0b2c98c48a59c52229484784a115c6169c2f581c30c3614bc006849d15ba04149a7810d031e0e04433508f9c52128457190810b4e17ac0e1861b0a5e1fc4006849d15be499c886810526224d3c01a816902f204340c7815d15f20e0419386689c53128457185a70bd6070c30d852f001a127408f8bc7a69e2b72576c3ad15d9044e1688e28801b044c2508ae3210204dc3fd84a115c6169c2f581c30c36149c2978113025a2bac55f800d15a9044e0898a2b826e2aca497c48d115120261c08194822712845718113066a2024452c32d1525202619385470b4e17ac0e1861b09ea17ec08f816102ca1e2c077805f114a1eb4519880924162afa452c7a1023e2f1c2c4892f08d243f45ee411395c6128484087f1022622945498ae7154a045c1689348914b044c57184a121021fc42f28a9315ce0e8408b82d107d2424c45285bb265a230c2588a6c82272b8c25090810fe217ac0e18ae705a24a045528113108a423c55f86950156482c9868a2aa5030b4457184a121021fc40e1849d265a4a02513cabf0d32289a98cc69501564c629a0c71b0e562de2992cd3d193a02f46c5523b878a4412915c2cb0d32282a8d8c1170156068a8b4c393032d307e3d083c92349231e32f84228e43047c1a08162895f0f1499544a1826e307c571411589421d2a006c7930019044e1688693108902863c99168801b17942c8853b09fa12342fc842f08161c8446388c911863f9442184af2456044c08a80a1013e0032847c16f073a423c0d04f558f420f4c5c74c1f81c2260a60ac6d309352d5616883ea95033fbc2ee48a989fa134a390c50d091a46c22a5c79311e90386070923b1566152c2898721265a0d245aa47219566152c1688513066e043c91d80e10f7e05e42f585fb093a1e841e48fa90fde1be499687210e5622a41f5838106fa06541318617093630042ee48a98a26228c4548b5b118a24748ba93251501152e070854b0bd63d145734ab98d26431a2a5c0e1156648ec2a583491572144c9968b558e5e0cdc24e922d0de63d5255ccfb515cd152e3df833702f217ac2fd849d0f420f247d487ef0fe21be49a0851305a22d541c0839307d622a448e8ab90a961d1a5aac7bf06fa1b3c39582630a662d5424d85dd1802307c1ef8c14a6833ea43f88ae6a6370c2c2c451e1914e0faa7dac7f11efb0f348f044818b3e3ed21bcc5a5086e148c24040e195660cdc08780e115d60b4449e40e1a6361114559833724760d440878aeb0f260e94471893d1efa219c45a82c7071624ac41c8897266a038417f864301861a6c0d1866b06f14cbe28680d4a6372acc0878aeb116a2afc41c806501c14aa61998a84a3db1fc47d448678f26219a8b8c523086e16948f6881c8f6b237c45e87b522e2115a91dcab327222a9419b810f26923f0c8ebc5eb05a201945738f45157d44ee3d083d30fdd429e03280ab085e457c07050438f420f4c8f44f7d866e16743c983a522752e3e3f891e88963144c05186d7096122fe5c788bf1079184e3f887190a4e488430986189e9f07c49974f458fe241da07ac6a90ec10036006883501e93a263ca832d0f6138a634a88449ae70cb408b86689a8f0cdc46f8fed1106431c7db92e901c20c04182876d01ba0b7482188ee978b171c9ac4b4f8bb2065a58ac7e9214e1fba578d32d14cd2af65ad890126812ae6349850b0e9125160bb85dc91a7232c469484190822c541d28b3690830e741d58b4e870f18c41c342db922e0b6a09bc13715c642040e085eb10820fe49399081108225141a183271c5207042f585a70c3613d43fb87f515724c345738a3315e21a5455e4ab995ce4dcc55c8abd8b222bac8628aa495732b7c55c8a9f0b324312420c1c10bd64dfc0e085eb0b4e186c84087f7178a35cc07e810310822af4036847b1a8e4ca400d4e0781b6080a6a3c49d072a4e347a24abda1021fdc7148bc51ae607042f585a70206059408e9027093a0e549c68ae7146649fc54983311c19210684087f51ae604145e287f70206351c0e085eb0b4e186c55e849d07fe0e642998aeb15ba2a944208abe957b)) (q (ReplayFast.packedGroup 6 0x10bc27b84589783197c32e8c4c972f197c3774afb866604dc57d4b8f8c6e1bba58ac19b00ea2b22587c5f10bb243bc7f54a8d8bb20652543c6d525e209f41448eb2949f043c7e2819c9457105426048f780ae23da468cb1321f22d1a45ad239224922968c984c0908b029c0d1483fa022034a406c7a107a62c52404c57720711e2607792288d7f17a4296861a8cd3029c0d04649a17e0faa309c2d101560e74426453b884214ea2f2c41d0a7724dc664803c899f184c38c85270b8a171c27585830fcd12b6492913a812307c43d083d30645003604883db15d60e9400687fd15c6389c8f98a93095a2b742f0876f078a2a92256c09115d6003457191f31526123c4c184ad064e428a256c09115d6003457191f31526123c4c1811f074a0f6c3fe8e27179238441a0831314664c749158abe891f16541d28793021e22d443b83c991ca22947df400d801a2b2c04883db0bd2123c1e48982891f003456590dd157e166404885e915d60e9419b810f116a43e4552817911a1112e20a92668793169c95c861b0a5a1fea054c57b0bb902460488a93065a0e840548ae30b2a128445d82d508960b7656e8fb111ca2d6c1e482dc88970244549832d01522b8c1d0859511760b542508669154a0f261c083cd241102a60488a93022e0cb43ca800d15960f6c2fc90dd0bd22afc2cc80a905f6187c30d8add0fe2169c29d8ae713060d24349883f1c12112c40640a989ea147c2f28ad4812300342fc83c915c602a4552816f073a19243c58add1f6223945ad84ad102a06842b78ae31f6223a446f88e70bc214ec2ca87a107b60f4c87e8e27162a389451987b70fae1e043c183351182388c3d980910d7e133c335848e8cd30e740b78381031e03bc0828983066e48f2324c00d159617b41e487a107b60f4c58a85db10120f6c1e4800d159602a4552839d07a6389c401816f0f12153e19b864887930f24552839d001a2b2c86e8abf0f420f4c5c78ae70d26387c35990fd13060cdc7e191d710890f260068acb21ba2afc2f487a1079247b48d28ae70df21a4c334861b0b4e260c2a787ab8e562b522a7cabf0a9e2b9a334c4f50a3e19a456a47898bda1e843e383d3162a1c6c7138e130bae1eec711887f0f121d742908e25261e387c4be8ae30f564222488c5e90a3e4c2c3c747898e5e1e2c3c485470c7e1b9420f86650cae388470d8dc11c3e1ae4017866b0e06104c45989109247147c30d454f8a02153a16dc2411c590ad615a82db268922ee3ca81170602221462386b711752336744892b12662d6c62388bb9f6622962d8860890ff0e5c3dac6e9098919ce2ca86728d6b1c6c89d466985a210bc0558749119a135a2f2c0ab0b321e541d0811724fa068a2a7c10f214d15363d09386859b0b3416891e0808b137c2c4400d808a15345528aeb073a1e4c3dc90b3224a15944a38c47001a4d8457140458a9a01142a085f9154a05bc1ce800d15c616542f186090a22422449188e511d22b545ad84ad102a45ec2d1810d0ace15bc54987a121be43f455f8a330d32468a006c603001915361a8804507b6003430185950bc6182447288e916b615343ca83a1022e128487a838102d222ec6a38982859b1a4c2cc88df0f6a15ac82e404595ba17942c8800d0c1223a445e88e516b60b342568aa5102a45ec2b68a930a9e011455f454f8b2214248ca840b08b203bc22b805f0d3205741a08a32859b0b3456e454d952615343fe8aeb074a0f14713454d8c0602a2166c00d0bc6165430488e51202180c24e83db008a2afc8ca840b01de153454982cd10062b9c71586930846196471c42cd81520b322a6d2ef09410b361ed87fd15d638ac3c983a50fa2108c37c865f0cb21d7a054c3db0151011609b8045059a178c2ca86090a1f23945ad84ad93062e5c55242cd86a2178c2ca860911d2066c1668983152649543ca83a11a8d1036196833713190b362f185950c1223941ed8603130622d40548aea808b011416681370bc6165430488e516b60b76552917b15250b36022920b026e178c0c9c5950c1223c44568aa514660e7419a82cb07d101163c581370bc6165430488f1115a23a44738fe5118623944408b5b07b6180c1a88193100638f4573850f059a2b7446f80450a922a4c3ca832d07423ecc3d983e90b761cfc25642cda4163ea45198aeb066a1e4c543419386a204dc2f185950c1223945ad81930b8e0b3429282dd0a9a153c09b85e30b2a182447488e71fca23944408b5b008a03bc0c742dd8a4a482c27a85e30b2a182447888ad11ca23145198ad5066a0b2c05583e924b60e9437c913b15d50b361a882cd15ba04dc2f185950c12239c7f288e511022d6c474804501de4bbc334419382f20d4409b85e30b2a182447488e71fca23944408b5b05ba1494206854d032603bc022854f951a2b3c1d091b08a9b1ad409b440d82f2482c09b85e30b2a182447888ad14660cd4165880907d50b761a881370bc6165430488e911ce3f94472888116b60b3445280ef15ba01162fc853b0a9e15343c0840d15261e5419683a1022e3ecc1808843034605ac0b682dd008a21fa452c2cd02f204dc0c986b5870219a654984a18b2a0cb490642cd826e0f6c30185111c6602a43fe4137801a28aa089c11d2119003600684a115c6169c2f581c30c3612740898137064e0cb45469267020a) (ReplayFast.packedGroup 6 0x17c3458485085a10dc8a28ad4863b458c2ab80ef063910d62ca869321be14544748789201d0ede0878061076e0e447d388e91fda427430187f923ae28ca1dbc06127210e2607790e72482039c09a801b00be00dc121430381620e22125c8b311fd0186030816d8382260a086c89510bd0246055917680c301840bc83910f7e0edc90485ff0382180c086841f1f4e239c47488c311be02441818fb71606178c0b68b090a8217bc2ee848b0962092a0b6cfa711d2237c7f688e511020b540b643038122043c30181c100c2043420f8fa711d23fb484e88df11ca22041c883b724120b543df85950efe4e94860813b01de01940b6830303820ff48c388090fd10c0e07793a50efe0c0c81d8abe8607296c5848795086905b69d2810f213a2a4c3ca830303ca05b221ad1c10605092e9968a708123043c30181c100c2043420f8fa711ca231428d8435012104360308ae71f4e23a47f685f1072205e42ca810d274a473a0b6d3a50a8e461c08ad355146504367d388e5118a2d6c28d810f01231efc87786f922ea1eaa030c1c10b2a180c2fc806102da2a940b7824b0f96183447288e711e223ac5ad882f123a45ec37d83c1136226342f1872b22761e843db935b0fda029c1fe819d021a159c04888c112d60b3c34a811501a11bee1ed819b00ea26ba125caa502de05b403081c10b2a180c087843522f64b740ce8399083e3e9c4748fed021e427405386fb14721cac160935b0b061e6c27984f10bae125c81485390fd641fc35383fd03b2092c02f93a502751bee0538432886b2d6c4728fa51f4e2dca219c7a126b907ee1de915482db01840e083db0b2a180c0cd8aa502de05b403a8b69135e1414055810f216905b60b781c10b2a146c30688e516b605b44d98b99136105b60b7898a82d7019480d4061838207ec030897482470b243a5406192d207040fd80610e5628f42ca851b0c1a043c4748fed213a288c1da8123153249c45414123878244ec3dd812280c30f042ca851b0c1a23a47f688df11ca23145ad87c707b6265c0878b2f220602ac8a2890f22ea06740d1842d0ad610d42198b210df21bec2d8816d02d601847db87af0ce62bdc34583270f4207c489d8b05223501863bf855716621e0c3c09023101e2274030911f075d07ee1e0859512d2146c30688e91fda23945ad85f10bf205bc0fd810f25ba067405389a509221cac2798583085a1fbc3f685db07f6065c0778135018602f46978ba706a6235469590c10f4e421469d4ad38be21bac1528667098d26962ca851b0c1a23945ad816f03f6262e087819d12fb02ac56a4457961e065a0fdc5950a3618344728b5b22f607044b981fb0e5628f4248816f0782165428d860d11d222f44728b5b03821e843f683fd12fa067405384f3058610b40f8845692fb146c086856d0122115e94c859512f21174033895c83f7180c0fd84450a6e07044be86930b2a146c30688e9117a239446285f1015610bc9558457091647720fdc5950a3618344728b5b22f607044c6816f0b2a146c30688e516b607040fd819d015625f20fdc1c112f207044be83c10f4204342b685950a36183447288c50bfe07040cd80ab09ae1be489d87ed0ba60ff40488323063e07ec4d2896b059e262c23b8d84934b02ec00c8fcc93170b3c34a8d8692d325a42828517131526563958a3c93172dec3958a3d16c525a60e085950c1a23a47f6898b12d2265408781c1132a16541e0872b147a2c7c938806515ea04d43d0913b01de1fb42ed83fb193d25a62ca860d11ca2d6c8bd898b11d23fb445e8a910e5628f41e0816f092207043d087ed07fa25a4087909d033a029c16181f1146125a639589a515a6067405384f3058610b40f8896895a704342b6809112d344d44b44a3d892214748d0498b8b2a18344748fed11ca23145ad81c113161e841de8ad3132a2cb4087909d228a243c8ba8a3d085a2c7c37c833d0fde1ef43dd86a7229e331c582c7a103e20b0c7de925105792b4e2ca860d130205bc4728b5b021e06740558ad2931723945ad8b3902de45ec4c592251609475e1dc91eaa363019406951a98922148426251958bfa1c54823513580ce1a6422e4b998a0a178c30388e516b623145cc4a81a5462a0220bc52109221c542fe8437226a411c37284171fa5411e31e8fef208d45f63d083bd0fd92e6624680ab22f928ae2f884f50a0a145c5be8b65092228aa5a7cb4f0b064652583c595165e26cc28b816f16ba458c58383a7066603bc5cc4aff8a0a145c58388af15fd465638c924c91070ccc3ca8b2f0a2e45ec1d38b5d10923fb4441911f213a0c1402f8a5903ca1aa49b64b4f892214848ed48af892222ba58acb4f0981107e1ed8b1482cf047c2d1841f0b121e740b35193820a05728c0c577230121e61e28878a31707c412150f58cbe10aa58ccaed16322bf2853c97706722892708d0a71c2126261968337131143be3d0918aa1bf145430650a79bf60f8c70c508fa47a43042d893529f8b22844324fc3823e0f62520c39d1481295609b8a549f6741ec1524e89a35222aa71ec03703b50cd619a833712b922d62ca88b49c73045c1d081a2820f16a408385e4916b228c4558901188e22d2714c137158d2be61d28af896470e741d28b229c4b08449664e2387ba0f846f54e1fa68a40ea70dcc831c25370601b92689793))) (q (q (ReplayFast.packedGroup 6 0x12ac229840e93030a54822497d80a6015c2c48153069102464628b5b012116c628283b111ca16c24b4c0532491243e8c3834891b32be44f644e78bb2139a2adc3c10ab516362c692328b1f163c98448cd8b32468a461c33321a1230680991ee917716748e14237866608da0d9c50324f906660cc81b2912f2e5c2604895a2de1fb2448c76509721d7a43bc16f12022d6c3dc92f88b6302ac28288770c1a16c42d685610342450c9bc48838a2e4a7a43bc5050c160ec4472480f8dd214ac262480d82f20e4c64f48098dd209641c982a08e531ca427947e9879a46923e7cb5b12021f3c3e885bd25ed1f36150909905351ebe1448d088ee7019c34b8ccc8e43039c9be471999b603246c246b78a8a150c175432986520fa234cc7d10ad62242334d1212689128641c8fed16b623a4250456789224742197c063065d156e3f991f68a1f311c35b84a19fc210862d890d28793165c08783ad0f32479c43b85b11f7d0cbe197813a876323145ad80ab034606842b688d885c303bc81d42dda55225da0cfc877021e16543c98abd0791064e7a384531ea101d65ad88c3237d018603a80610c06064c07782e10f5e067c1d8855b25062a943b78aea833f16540cf92830c11067e16e819e85c3064c03a80610c062acc3f4814b0762156c30187fd078a16549418fe715d60e9499b8d5f017a32f20cdc5790649064e0cd860300c2072403a8ab305c20ec487e87a126464a0c0c943b18b2a4a0c5498609022e0cb41d083b109410b8655986030ffa159c2ca8acb25062bac3048793074a1dbc28888e711d23e7c55288c311be16e43db83c505c24cac6db878b15ba29b47c280a30a923eaa18fd1f315d50b8608f930f08421dfc3ce82e10f620c9c18f43b191da0fa416582c7076112c619683a107d10b761a8850e833f23a47f682dd12e9059e24a809c80eb1ebc258839d02de01d40cd860300c207240b387a10b2a0f4c40687bb0ab6067c40187ed0e5619a20cfc19f1f62108456e419f873a05bc2ca88e516b60684053819f0cd3422456a455b81fa05341e99093101912c6301806100ea059c225c7a126462a92210c5a30a7d0ede13c8ec2833f1c643d5416782ce1ebc0cf8aeb0be216543c983a5076e23944809337224a4bec3e880a70f6e1be457386fd15aa17f424884f30af617741fbc17915490ede7d8860d0a362dfa0cfc0750f5e059c30180610ffa2bac2ca819f210e0e943c988e512024cdc3e880a70df21eac4be419f8b2a1e4c1d2819f0c123ec430685b10b5e2d7c28287cd16ee251c24886692245067e1d285950f2623944809337224a4bec3e880a70b7a1be43d5819f0a560edc56a84cd22610ede0558b2e833f42245ae416780ea156c3d7816724ce1024987877f089604142d18595033e0edc1fb90df170d0fde2d1810508964c3c3bf92670812067c4748b870a2a467a1dbc5a3020a112c987877f24ce1024560819f8b2a067c30685170a362d8a0cfc5950f260e9408f88e511d22d6c48088df117a44943d885bd064e067c0b1856d00be203c55f41678ab61ebc03a859510120fdc3d7855b08964c3c933807510122d9421085410be20edc2588b7d0bfa124429084c50dbe1dcc2ee817702ea006c21f81668963499c204810509610ede3d7855b020a112c933807510122d9420485f102f20edc56b84b191d222f42d1859509fe10bc25884590d32017c3908a609013499c204930f0efe04142d1811f0b2a0e9440490870b2a1e4c47288e916b6240446f88bd224a1ec42de8327033e058c2b6805f101f145c22c480988962afa3f4c60303360722334c6b70cd11f2e2a1878c8f5f0184559455b8336180c03081c8896322f446f85a30ab510b628d860c87631e5408b88e511d22d6c44088df22f6068c18287b30716010c33792c1112d0e260bc916885bb043c97440a9892202a4279416d87ba3bfa03ac0610b2a180c0cd81c915662a4c19691f30742128446688bb0efe0b54575930f05b901860e08983038201840b6860307b6066c3978075159505b60b684b100c205b43c48793071205e42f883b7021e165456a85050c1a23944748b5b118a237c7f6890f08590e260b681c10f120ec41c881790be2065c56e80ef021e16547d888e91fda42748608a33064e07c41c4831a8f5712448f847898f8e4e421dbc5410bfa12442908715150105b61db816c8df717f485543b7876e2baa20fc5fd0922148438a8fd30dca1b7c82343f79f6218345158b80876f01843f9810f0c0607041ed819b0e5e01d438d83c123d21fac1db87bd0fe63f5c594878920fe4cc4372875e876f05bc1e080610fe647a43cd85770e363f5c1db810f0c0607041ed819b0e5e01d42ca93a50df6107c3d583f703123d0c777853f1a960e9c63a85e116111eae1e087a7876a4c1237dc595160649c437d47898fe62d3c2ca9103165e3fb428290e88df705bc5818b59074e04e48448b6a883f1fcc5a7810f0b2a107c3068505160e220c57f441f821e23944748b5b1fda45ec84e8a38876f47e4030c1c1076e26041db8061083e4d5c574441f83820edc03086fb021e43e43c986030ff22ce420f839123ae297c031833921ae427c5b1831d16fd1bee1db806115d117e628b806522010ede0b68061076e159e57584b1a3e62a4a216cabf021e16848b18557082a03bc3bf81350f5e) (ReplayFast.packedGroup 6 0x76412342038c66097436481e30f5e03ac53341cf8176440c8034113838642043fa85a70bd617fc089817321e6046c0d6819122da1f743ec8165020603f45df897d1275044e0e190810fea2acc075c00d13c1025e86f808599de02f462a401f822642043fa87f1003e169c0e1834702ca047446781050f1603f40819081207637e404290dd040631540b28585010a2a0404b846d10d233bc6dd8de91bde37d411084ab1451025e0b28585150239cc53c8df321ea10ac321863505d633bc6dd8de91bea379c6e5828f0cde0bd485b40858d66444a00fc1c321021fd42d38113119e040c04b81db01fa073c54080eb010a09a484c907b212a37cc6778c551bde37d400f84ab1316118681b80a4839f070c84087f50b4e044c4678103012e047c07e85eb039e4ca400d81e10c6a065480983d30a99073e0e190810fea169c08988cf023e40ec0c3916d177e0a5c2bd87a10bfe33bc62a80bd1ae2015c27484e1017620c404a83d30579025e84087f1012e1acc0e18a271be5025e2d381c321021fd408988cf020617ac04b8bbf032a0a5c0bb843b21e1025e0e185a721021fd408988cf020a1e2c6fc85a70386044c84087f5119e2efc14b843b2076118408f87a10bfe11dc0c3916d0a4603f42f58cef1be637bc6dd8c550c86089405e8d710176025404b8dd90bba09d43eb8fcd05ae37dc6f388510cd61b043b6862e8227070c2f58bdd01de06442d381c317ba03bc81d81cf00e611a484087f50baa0a5c0899320852f17fc97641cf97ba03bc0e185eb032205cc0b48efd207642043f8939f00be13d43fa8df31032073c6b8804b2206138c89d82970fde0d1c8cc4297873220fc0d041cf83862f7407785eb032205e40c790810fea1fc45c98b73038640ec9cf8df321da0e5c3c582691bf22b9c39891131bea0d1c14b8299061e37646dd81cf1b952e4e0e1908117ba03bc77e903b0fe24e7c5c985eb032217542d385ff0fde43b43c58df922260524395872721dd2e4e0538b9297bb2f746d390ed8bd6070c81d85a7020a4c3c29f8937221a0e1c3b8851f21d9369e0e18da7038642043c5910b0fe240ec9cf8151222737cc3d68de8a217070c6fc4bdd838640ec84087f50b4e11a45ee85d50bfe2acc6d3814102a2061c8894bdd8b4e070c81d846917ba42042f581910282442a889cc830fba1622885c5ff177e3f742c485d717271f743d087db17252f760e1903b2102169c2f5804b17ba11a429191030322050488580bb012e2efc7ee510b82820f5c7d74bdd80962f746d35103812605cc05d510184fa392a5c7c631171d43be877858897271fbc1618685172543be23480510885044e0e18112a1db17ac0e185a724ce24dc98181132005437e0e18d70a1af03f4081807700d6006c8c184950a65434628c86931e1d43067bd87ad1ee11c3e01791b482b31c3c8d040918a0e02420a3c159028e162285bc02325921a0c0e8436986d20bb285ac64d051e4aba855c5990a0622f47f690b70f523772491c5e9124518863fb8620a1470efc20150938fee483a844c3bf03720ffa1afc7b902de0eac1af449b8172126a843d1150c7941a62f581bb0c39419e15b90b0a0c30f5c879503b8b4e442a80dc0610019403e2ca911325f53fa61e390f29fcf049c4d74db787a236da7ebc3bf21e53f4e08e806d1fd12176195885c9f7f04fc071810a9c4747643f74e1b866e425a3e9c3a50f9e433a2d5c4f90b561f4c4724c839c36320c7118e029f7b0ecc13344a38946114420749278eda03744934fab9bc2384c1a9835d1bbd37861a983571bc13e960608cee9f3b37ec6bc80bf1a013e1600a801100f13936726928d052209ec6824f518e6a301223ec15b08fa02020e9c64703a53d1e10481d29e4b219443788869cff176c0da4e0b865639fa702c6590d6137f62d286189bbb166c8334dc58fee48826dbc1270172361e0b981b4838f071c95c4d4b8416087474d4d3b9972114c7b14d2b892e13ca684c7390e7e3e7263ac01118e913ee27d931494f3121483d88f28407080c53c800b040619f42424c75812a1f32540d07b03c2196c24240d1a50e034251cca391501093e127906103d12e9e84c82a103b52e662c8859515b12e5e7028ddd06ba37f25c0c3bf08092dee78d87ad1e492dde5bb8f1b0e6e3c525bbc73b0e723e322c7d0ed0b1d2dce6fb87df1bf514862f884910a421ed25aec64511de103c5a7c8b310bd2cc60aa807894bf214c0e947af94be1eba596c5650ada1172226c44d04cd04be2cd856d025e11722f2c5a10bc92c7e98686b2961f083c9654b098da2099a583c1032559241e582890725f52c162ca860c9607231448084d495ff167419b87b095f3070419f90a295eb00cc84a4ae9843e4aba55ece571cda084c7204a819b7636f41148dc494e305cc0d84a5f94be29c413f82811aa929c652f8d3705164a7252fc28d051e0a0c69747af94be1ebc683829125391ebe14387ae94bf398468682851ced28e651c821f0436382a51ccdf3044637a2418c0db23650c163cc830481ef20c407b4a2b8bc6144430547d38bea178c8ce47cb8a821f2a2dec5172361135e8b5834889ab135c26a856b22791366472890125f623a43c981110746351a0d1c1a3034215b42b785bb0b7a136483487d293db17ac0e2861c935f06ec7d749a582f222c24c5c01f0c82)) (q (ReplayFast.packedGroup 6 0x375481586b90e6a193442d8853102621cc36d82d3093a12ac10f821d1b9e374c94d8c50998b18d487148319f72161c66241138e56044a3eac3d70e5602e441881130faa388a6f3cf8d1f221cc47c949ed8b4a27b2464c8c9128613426f2c795022223526f0c2eb2141068e28381a29b4f08a41118c6e9a8f06e48514ced8a6e22924a0c59d067225025eed2e7248e3e2a5e4ce131bc238025e3c16f24492efe9798e4c95eb08fc57a47098ba617342c440d181a2181a383c7070c521c2253cc5e90c3121b60878a788dc31b9c3704257875e21b412b4b93a0de323a5b9c23b24d122de35d88b696bb02fc6cb4b2d817e30aa578c39526f515c6217857117912b6e337824e912b22544534931a17e3772427c795065a0b4482e89c50961134621785010dfa1344899470b80ca1a4c28c905d126224cc802870b109d2ac61048ee8955b185c78044cf8fe2133a555c5a70fee27b2554c8391bb92a5e08b91d30609235e43b90ce89ab141c26a46999202231437e85070d3113561d281a2839f046c0e741a38dfa135405581a28f071e0c3c088d68b6f0efc53841b38366210c2db91ba950b02ac281842f021e457c6ee41c78bd2071a53eccc9248929e62cd806522ad29de53b8ee71d3e081c7354a7794ee39741078e4494ef082410d8e94949f4b6c0244a49992231fc1038c70944f3a8410f8e9093bf05bc91e49d58062042a197c111065d262e0dc83bf203925f629291a0929318e4358494180c605bc52740f181e2071449a44ff928213fc53e494194ee13e4539493d91b61c1249dc5a3189900963378453004a192c5ae88ef0dae4ada06bc26903b500b601680d691f309a436648d384d2233e01981da919729044df48c3918633cc676827b19f9231e46384fd0a222b42463cac70a0a2b0a341c6832599230e4618de504f2385a461c29104fa377a45fc26d19d901ee222807a86530b2c19448a9821e167419b86930a32019445f8ddc912b1e546a3484f965a3772425c11111851f3e1d287ce908f070c81d44d5909e252442588cb01561bf426a48158b4a148c8fa91a08ad3250442387b90ad22052392c72505ad221e89781908abf00ec2af4869a22216222dcc10301fa463a27dc4fb01fa040c0db811b231e3fea27dcfd709f516b62f08adc89f7221c27d81b702363fec05390f3073216e45568aaf10d216b444a8aa890d316e48308ab48b73221c27d81b702363fec05390f3073241848ac83cb264216e45728ad7152a2b04196888311ca23c446288ad26020f94566838124d916e657185b9156e21a454e45b98b5a2a6428289068b5b13fc2d692ab118a239444145ad8b2a1e4c2dc85ad1f3d21a628b89068b1f178480744fb803e2bac0db85a709f61afc43444fb89f6163c2f585a7023606dc5e344fb8b1e06dc81d85eb02363fec05390f30732456c86e930d263e2b6c56284fb159d163e0db858f22b621a244ac1b702363fec8ac80ad01662154990458f910e06dc2d3811b1ff6029c4348abf15aa1afc2178acb091a163c46988a8910f06dc08d80b91ff521a647c88068b1f06dc2f581730b1d20fe0bf85dc9063495c44a41358a064472097d12b01de04cc09a87ad025d206608783371279201e840801f0ff518be8bc81648a9b17c49a644e98be22a3426344dda4ea49ca26dc58908d60592179c17f0f7e0f3c1be42038ce21b0444341cf836e3fea0d6c061026d069632a86ec815317f42f880a882270f5c05c87ef0bae176c27985850369041e35d90b50116201a072c9d50816276a05ac54305d902be0b9916c803f007c07281c321021fd430190dd20c202d4555401f81ca007c0e1903b21021fd43f880af0a3e418455889d3020e43f41678a24820f041c1648af0820f2a145548aad152e1e5408b83a70b3202ac0b781b3034902be84087f1038617ac81d8533015e420407287f51556180c84087f501ca02d609b89d2815f05cc08d81ad015e02d442a819081cb007c168906121021fc40e1800d13bd025e3ef82be8107040c0c7403da686299c16282c91491007e0e1903b21021fc4041803d003e435c07e815100e201ac7f581410b4e17ac04b8bbf0bfe17747ee87d91f9a42b204bc5ff012e1adc9c240978bfe025c3ec8bbf0bb9025e6f48ded1bce0bcc54940838386007c01e807100d6423201ec01f21021fd43f885a7038617ac089803d020a4c3c87d8191031e4ddc0bc8feb072e3324083829f1f76091c15382ab010500f60e1803d012d020e8cd8f88807b070c81d8083022642043f88533039e136c32c865b016e070c2d390810fe2044c041903b0a66138c5df84e109ba17ac01e810301ca080c7ee403d807a423226dc1c3003e169c84087f10226020c81d853309c62efc27085ff08461aac91b811d04060574846823d0079080e08e931310a9073e0e18083022640ec84087f10a66138c00f85a71bee2b9c27085eb1be61cc46fa86f3118e073c0eb8299031e065405b80e4839f091c02a931310aa00f487840838386007c830903b0a46021486f8bbf022617ac041811d0bfe440c0e781910f7a1eec0a186a7209639ca041c1c30b4e007c905903b0a46418408990810fea17ac0af8103010a437c04187d90f7e2acc4f084db1bd9020e5df85ff039e0054041843b03e61e6c3ee87db057a30547ee8179030e080c83f86a7089a) (q (ReplayFast.packedGroup 6 0x72c2e885c317ea131c14784ab053e29a20e9cc8517ea2e8c2e885c30f96198c5f784c720b5056e0f68ba28087074c0ad804305ea2f942a182f10a8a0bbc1b28be906a2215c44c8be107c609fc1c2404383a6214480f815b041207a40f3867100862fdc15c8bb484fb06245dd41ed972203245f041d38412074a0adc20902b6217c42981d397462fec1408be082b72fb417b82090a82056c1c6885103a643dc0f68bf30c463d1c017802317de4a845c841d38412150400080411e8e074c5c8865317e64a845f7415b97da0bdc10481e917da0bdc104862b02b60bf45f2415b8afa0c9c2bf81e506461ada00ec75d0eae1d4413e815b003a34dc78880c11b11128e2f884c4803b056c3a887570eba09f4134801d1b0a34cc1478e5d25b602f4024401d82b61d443ab875d04fa09a400e8cd5051e35ec96d80cb187d00760ad87510eae1cbc00e80c11a710076134801d0182344c1538d1904ee341c96d80c5185d007626686b9008619c466e87051226218481a81ef05e203041028269094a196c96d903103be30bc698801d0945129610287af1a0e0fbc10483471a59056e3a887570eba09f413488b3094a0a0c66d815b018e334a66dc75d25b6344466d80c30091344696d80c7019e30a266ec671258631267e2870491671d443ab875d04fa09a41408289116635f40608e8491671d7496d8757019200140638c48894b359c0638cdc84fb09a415682b304fa341432d92db094a344468b88b31a3e3e8c6734da984da355268fc26904e23e8c6704d17985a09c461c4d119a2209c468b48b3804234141348da904e234846938e2510be22cc25186cd1a3d36a60678d66894b09f4144826f019a3b6a13ec26904fa34dc78884a51cc24b6c0658c9a84fb09a46d884a504fa3b047258e8f1d76196c96d8fa3191636ac01082690d9a41346d48eb89b6309a469c8d191a66344c13b8d070cb64b6c7d18c2f19c60084366904d1a6236a610284a3169e4b326d2cda51b52346413d8d2e9b530a4413e8eb49b4b34dc75f82791df12a1e54392f104de3b1a686ca871dd534166828281051209bc7294d059a0a34341358d249a0b09c41418d0499ef11549374c858cba1f2a608c541182122962f888a4982b17142754b818bfa15ec27285dc96e706b44ee478d8cae1e32578c97b026e2532486c671216d0dc6360808b121a4b321b7c37106dd0d9e3ce836695db3b5c6984ae98bd6484255ec17f23912ac61ef8eee8bf3166c2fc43ed805e0fb2544c1c515e1128e32584a2949f0a04574425584fa095229dc6530a75125e14a902082b3125c0ac447d848211f2016c64f0059139e2e884e6949700cc5b9409b813630520b5c59902d528c62cb908e84ab1aec12a48798f4621e2513c335214d222e1d28aec8a7700bc20944a5851e09d475f44438be217bc21543ed8ca6499416b4003800e000c96f81d0837b19340e841618bda14ea0adce5d0512342a012c025072a081419d8395094a0fb41b482670d9e0b0c05c86c90c7618dc319888b16120fe4012815b02c236e47588e9b050636920b0c3f9003a08146e4820b040e37d43268d3d1b6232741478035010240ac786844510b212ac8e5415f82be058472e82131d05058610682071e1d057e7558e95043e39120adc00f07da0814300811b037a38040af85d511e6110c0ad8160894b289c01288e1040a0e545c083ef06d2222c13386330c6e1b2470084a51b72372c10d8dcc894b12946dd820f1b79129600e88e1040a082c103820914923bac6968035010219341478ee5088a11ec0ea84a524c9289e0128205072a0cea4b7c96f144e3f2411482271909289e4b78c7f1d2208ac750496f92de289c10882131955289e4b78c9104323ba24b7c20f042e085464c48e192de238455e820f042e397a4b7c96f144e086c1118e9692df390471f82291c8d2386103820d1561222e0908369003602cc0be45b78c0217742bf81ae86d3004404a817c867707740ed863311c1009601283bf024216dc04a80b300360ed419d82450066092219dc395077e16dc04a812104ce18ec1b4839520520efc2db80951612009419d83b5063640a404a8b0904ce1b2434583b5080a180427d81731f5e39ac2bf855b0d521d742ee85f1149628c44b78a4f1115292e544897b159a292c54d4a319462293e2888ae29463293c4c18065157d25be5378a6514c6292c4b7488b8146375a431c56f21550cee30081731f5e17ac2bf85dc804b0e542db809504ce1b241df81210166006c158833b004a18dc31988630c42494c3af48638d5a39cc51840258c6e18cc3fb86ad00490cee1ca85b7012a099c36483bf024202cc00d8b0905623f5c72683f91cd6156c012868b1ba6257451a8a2314962882012ca1f067638dc71d80251bed0cee1fc8a1f003a0f6c19d88631bda372c6f48df30ce20bdc0f4885f10a6074c6dd87ad210637e2431c28919f60096144828319d200ec0198cf719d60094615433b803a38846ea8df51c1a38d433882f7161e217c43188531116074c19d8dc7006636a2739d2971ce61cd439c8e349ce737d43988df29cd73ebc3fc858724a139367eb83bf080a0eec1a54e018236057c358416182c216241fc833f1f5a1e920afc5a900e6057a6ebcd331a160a0c6b34dd3824e29aa6e7c2d320d607a26d2c3db1bae372c6d28ceb1b72) (ReplayFast.packedGroup 6 0x16a426d416b8a3205aa070c12d01c12cb62ce8de48ad30eac2b4486d8a0621b2590c8a91641021661e808501862cb2710c3371299253e1968337129d382e3d18e0a9c27029c05587ab16f918ae3ba862a83ef07dc18d4e0d937a425c4cb499993320e744ad4e0b8b061e7489b4c4b817e312a700d33d26761cfc7b84dff8f361c4a6fcc3d70f79376e25e8f8a82271e840894d9b9e0a02fc6cd44f7891a13da3dec7bd1f59375e20a84c297eb46b40c08bf489ef13dc88e4dd587b223647ae4dd38a324102484c9091249182e7f7908689f313e4305925c9b9b15045e090708c1745fc30546efa0de1bba3dac5e90f6936f638e8d8891af0e9446b4db987460e7c5794db1851e33ca6d4c9f1081627ca072c0e513ad16be19585ae9b4b3c1c30b8f0c9b13147c3c74d7d82fe0f2c90d4d7b8fe240626a4c6eb257934c67ae83e11e7513362f484cc8c930cac3248e0a9a5b42e46fd4d2982f60baa692c7a107aa4baa68fc3d702fb04840be47ed90061fb23f5c7ed0fd6161c73f483b865620ec70547b58a5a1ed268ec7610c2e1d7a68cd0d90aee29e2392c7251f0d345e28c88c9117a34462ce8065215d15ae2b591529a1b04740b24627867e189a683cd3d19be031c6b44d058e7e38b2671cfed065d336e2eb85d906f5048e48c812299a71cdc77b4565a3aa10b22b1c87711ca10b42b28563216532162e385d70981101619f83bd0fe61012602c0c91bd1250e1fe8e1281eb14ac07a485d8f2a0ccc9aa45af8746165c1f285af10b918b62cb88fb065618b40888943128e3fb4623813b019e18322d7c5af1d11187e0e08e188b6b17ac0dd861e8b6716d42d94bff85a242f2316c8fb065618b25fcc2a505362f049c04bf781360dba2d9c5b322c12fd62f486fa8e4b1c9429d483f838a424a35bc60105d60b9c35b877b107d25be470896f006642625f9c20d1d392fc63b887a4929318d44a44beb8aea15dc3444be399c630bc0988d2c876f29d477f83b71a792eae2e285c9013929fe75e8d3504f23bda53dc26f050a3b3253acbab1da20a14694422794ea39bc732822718f529d653a8caf0436327253ac221236d286650c8a751a5a0a1c6a44a7585220a147754a199dc235041448f3887534e2c4f489f907522862284c2410ebd13fe27f8a7f14f6142453a4bafa4864a4256ccad9153d2eae137826d1ab52e965d28bff175609e45f14ba5975e2fac1428ba4975f09bc1368bae97df36945f78bf104de36a25f8cbef1d9e0a146924bef850e0a241388d1c97d31e745f4801a97db0b8c1924be985c61df25f2c6390f464d1a0bed18f02f909ae1358be495bf0f2451a4ad993b62b7c3b78ad884eb341413a4a87950e343213ac27517d20a3c8804be99a0e09dc68c4be597ca396a5f3d2370d612f9678182771d6d09ae5f28e7d04d63b4a5f2c2711c9d2f864198cca97b3033c0618718979b0b245364bc982f20df25ddc06513852ee62ab86b2976b24d4840810a900b0ddc402837c8007000c56d4ba3806e4e6431a81e0912f2f247d5889706aa376a3f2c5d70fca13ca5c8cb910442089c72f4b919dd2087473642759a0a398475f82751a6d2cc679b8ee907be3cfa1b5c36b271d2af609383d1232129a6324813a945b0f3c55e49d58e623012459c64b0052103a450cdf118c2032467c48998bda4392188c3110b111ef63dd87bd124a477a44bcfab1bfd0d767ae8f2906ba3b42437cbc10ebe215e32c8657189920d650d8519141907ee0fd8a32902314ac565478d866e260a0dfc1bf25711b6e2cf853c8c57168c29e4623912e1bca05ac5450169133628f90e4894b0bc41a643658e6a1ae425586da85fb17442a085c31c1e413c23684c485eb150c36486610c790a7e10992ba841f083c17a82998ce207a20f6c6c1258e1ce4335886f11421c0a0adc22925a900260048bcd02b62bd40048bcd02b600cc2e885410b8607b45f78ba305322fe414f862b04762ee484c854917ea131c2558ac4853f00245e6829917f22fcc3d68be68533150c2a0922e84fb00cc11d8b3083db15040048bcd209e056c2378e0f03da17442e184c505321b320f6c009179a2e8c1c281ed0baa15042a285c30066042c0a5819481f700dc0cb40f9847a425206ec46f0989010e01985410a8a054408540098a8215140218be702b600242668bb88013002417e8bf8805700d487a400984fa09a401584a517e6191c0ea800917de03745ec84a517e6056c01a885b11ba09f40e5854117c203e4214844508de00b43a18bf081f3197c14f40dd82b600d40218be7046a013c1b28078805b191c106866f0d35002613e8269005612945f9864703aa216436e8857106a214480f815b00862f9c2a185450a9200b422280fb040a08d45ec80f90012037487b901717c912960ad827d04d2010c5f3854104824a845f7802f0ca6188c5dc84a517f215240ea88590dba2044016844501f7020409680fa8c47056c2a080430c462f9a3a8c445010118ae2a086238a8a13360a889d4894b150c2a0878c870b17542e1819686cb05545dd427d97c229b41408ba280872f840218be904fe072c0e9c29b14d9010e0218bd9039609f45dc836517222f8410d81d317e60bf43d68bf883a72f842a08239254228b45f7854917f2321414f8d0503a50d965f080c917450bf664282fd0cc61f2a17ecbef1746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa74698932b09fe1f047bb86e726d608bc14d429da1020f1419a4003846a028400181c52425000e00182050bd605e41a88c19183a0d841348259265a3b4477f8e190c3e15a47bb829d20e6412443882d30e6a1d047008f791ed608cc33b8e371fe5187e12c85eb06a2187c2b48f768c3f3bfc7688269040a1b54839829d209221c4169873f0e6a3dc47bc823f057249e21b0ca670de61bc47bb40038d1a420477f836105e23ea41e281f11a62000c16382d1139a21044b840039d5208141a8826904b24cac27f85f31da21f0c7bb92a5034a18fc0ec8f71000639ea2b4c1791832307483881d90535123615682af1b2e3de439a848c89ff3b4413486d520e60a74435822f047a08ec4308ea91ee223bc65c448d855e0a9c7bc8ea90d723372128cd9704a20ae43608f78873f0a3c6ad4361a1020cd2078c1c501e2101a1afc6592002065a19ac3db0692103479d4235846a2b1c050835f1fd242c41dd92a70166187c19a92a7078e0bc4397820503e23bfc7548361073e11143548f710cde07a443288dd005a1a6c73d86450d9a3d8a1cfc5311ed60b1c27f43619afa09642f987c10e2e1c443708568866b0cd41a78f3a86bf08d456380a11a8e2abc1e58f5d1efa2a3c1d18ae4846b2b1c0508235254e0d8211ac0a1158e2c4c1b08179079602e412c817b10090286050868d01420d7c11a848d07a23d748798d471b6e049c0b981b50166187c572839f1541187e178872f16862d2427e8f6b0a623bfc30f820503e21aa47548f710cde24c230fc99f148e018c65c847b00f23dc4019861e891b08d40508867091a3d743f5888f9b2e3bfc05f8d5a90cf38640dc8aae8fd706ac70c423586be410c11a456983b20a7211ac0a102e60d7c5ca871b20c20f5c49487d50aee161c2c187eb1f4202b4557856913123cec6fc93310ebe1d94373865f0a622c2424282350579213669d8f7086bf02841af868d837638621afc36106be0282246cdb90d1a2cda1afc35f155e02e40e78db709191a361cd8b0c891b26245a343f182e61f521b0c5351ed60d845b684fd16f10d8629a8f6b0a2629021afc1b91c3102864b083f106be0d8446b848d0d1a0284420c10f026e0cdc4338acc814317ac840888f02de0e744208137159a02844d548418a4e1c747b586190aea13c4053884d019a356a3dcc99b00ce258a346d081133a043c468448d8bd641dc840868d09191a4644a895500ce252a346c5eb21020bc483b894d0f72019465c808103e23bfc75482c7040a0cdc79d824104763dc473d868d0d2207a442f8853255e356a3dcca0f1c3627c2246c2f10e5e28244a98a0113de27fc3dc88410a1a08140f88f6b1dfe3aa429387931406123421791610ce224c65918dce91af0d847aa835e912b018c5dd436186c221de6ea8b191a8120e6088832b12620f921b0c35f099e17ac83b908106c220e443b888f026e2bbc1d08894911f04dc4c848778a9e0e740b781371ae6261a41cc99d15f620e2420c081119a32e241cc137167a2a145a043619836305c84085eb20ee133c1b0894f168d15a64af90cc86c3254c4f38a03107227fa1afcbc1140a27a408f89dd10822b244d0816f1602235c2b487b906be21dc165888f05aa228c1b083e5049a0c9c52a81f125ca1e4447a80a7018e030c15f8f6b19721c7403b8530960304dc5b84a0593ba2b240b7904313420e746b98137160127a66ea8b191409187e10f8e7a87e332fc1f889dd1c32070459343f1997e258430f89e919462b248fc813707e127a630f895723f227a4199916b1e752c661ec8b191eb9234609b88d093ef36a44fb4d4194120f644f392cf1eb9267609b899c994704dc4d64b4786923cea50ac3ad034528465088a150816283a593c1ad16e22c9c33689ac9647028c6ad4b138de6328c7bb4ac9826e2c9a1f8c3f11601290629a8b670a0e3daa1f8c3a706660fc24d0c137168525866a08960933304dc589496192c2263e50d81371591258677f82d1156501a6034898f12c20e7c4e48063133125864b089f0931f23344a94069931e290459183a500d226624c7c8cd13420eac4c74b2b941a01944ac4b1396262d1c1ce8b2a9b630eac1d28b1696270e941d58b129a832b1c65fc1c51c31328e5c1922d16dd2f060e48e1896e70ab47ae4b51a0ae4b1a563ce1916e62b1a5a2c9fb219227aa596c63520a529f636887c492870a046df493b9c2e36c46df4839a21210bc5968838919f084472441db919e076c01b815c87e709a41f948c98b461b3453e893a8de32d4436b8b4487e71ebc9258bc10de10fc64a188c907e60fc2315c5a30c5632fa4a1ce031e760fd479a448b891646ba466c06500c6290a464c9431eb909867f782608dfb328c0648d408b671e4c37e88c9085e16ca464c7930bee1a4c464842f119938de27182ba912b044419b889507c938d635887609bcb02ac9a04c3d992602f46c14275855609d25dcc67103d63f143814ab184de33ca355c77f177111de23b86aa952f3d0c5588f3a89a31a4c268491983ea4daa3a4c6a914c1134637e87491232231448084d084c309841be49c587ca271457f496d80ca019c4b6496180ca019c4b049d5875a2a5a313c6710e0909de32089d4820f09dc08343bd877a189a459c4ab1165293e3238a4e8b3300548e341598a4a0562273c5cb09cd04be2cc812e89b7) (ReplayFast.packedGroup 6 0x2540dec0bb014a42420b8ce0f08da247a083cc33019a012207bc0f7186602fc62140f78186032466b40f1a10227b404040a580a602ea050c1ab0391027e8368e24811f023c639822b1ce9023e10f821d196900be2228532805b194c017840f049600b2044c445084d00f63388c492599009e7f78b08800703dc047803d004e00cc0468027007a198404780330006356c25c8f63005212ec77f849d01123de43a7809f1ee219140788ed10116029406c8821103e1114430904904a6418c314835101423aa4109829f03d2365c17884e3228e14dc0df81c710ee0ae43de40f181123de46ad81d11dfd0226013803d0cc2023c01980031ab612e47b180291dfe12740448ed1052a077c11d8107055a2d72044c08b16a2029201ec0270006356c25c8f63251e00f4410902d05b100f60448f79004e000c9478d5b09723d8c0148eff093a02fc0528d97011600f2044c02700064a3c73d8d5b09723d8c0148eff093a0b644288859203e208c05f80a51b2e001c0458ed105523aa410392be804f3bfc01380f0807b0ac476840279eee05c47b886411dfe1cfc013808f000612746ad8289011206f47bc80a11d52084c337803d1da207461588b5c837b3ddc001808f004e05c46ad80891dfe0a247b8873f093a1ae43358277120a204c80f904911b621d40508ea904260a7c10182990e060b4c6cb8ed107462dca050c033009e08c403e4089811e3bfc04480a082e3009c57a808e813f11ec04f403d8d76481479240279eee3bfc73d8003093a356c15280271d5205c47b8873f043e40bc35c86bb1ef20aac7684027804e3bfc141864d0006127410381bd10a2216c8248813116e00f20b8c08f1cf6009c77f82830c9a000c24e8bcb0472287c10d8f3b061e0c247ae8f2903aa214442d9049102612a401ec0bf1ea200f2083ceff1a62100453340df88da415204fc75304a90006323866f005a23f447f901f10a607ac00081d0808f0c5c2c4400380063d8c0238d5b011e11bc04f4087820e356a001c0471ab6023c04380331dfe02247bb808d008e023c22280871ab63bfc0448f7701ee11ec7b8864509ea00a4001860302e23b4404580d90bc602fc6cb80df1ef21b0433592c703da21ac17f903520464b14208879704521e0433941718066260207bceff01e3356c0668f6a81131114078864b11660a2436e80cd01b202fc4858f6b0116365c0448ed0807b3de401e8ed0810f023c6ad8047088a000c3018e7b0ca6021c7bb8eff019a3dac23d8f71149e087c42d88dd017e4b146cb8f7901bf1d3c92f40d98052118420740879cf600a422280f111660a3c36e88b912162094052808b010e3b446cb8089013f09cc7b5408988f60ac47b882771ef1011e6ad8eff011e011c7b19119006a443405f91471b2d011e0478eff1ab60a7416b80890066011c046c2692089011e3978409019a3dac3ac874f1ee23de4023882110c200cc05f8e191b2e012c8a3807d04fa499c1188f3b1d52083c8608b571e51011e01980030c0602fc6cb804b228e01f42988205046208ec26584e11d523cec09680290c8a000c60c8c171836307470c81c1029606dc0ab81451b6a16243c8808d013e28ac4728901008e4b1447e88dd203e236c43a82990c4e1c1c0ad86bd11f5011e2c984470816235402380d901ed023605f8d97000602940458ed1055a01846988a0081130b5c397829d1ab63bfc00186031cf64a3c32982d910a2216442d8853205a412446d88230dba237443980cd1ed61d643a785311ee23de4265821f0cd64b142238593017e365c60b8c1b1106386447288e900c202242f1849f013e4b1c76882ad1eba1c1c16989070f261f2442185bf01be05c2044c029182e306c052853b011202342f085bf0d7a1c1216cce7b0ca600a40ea429d9ab6023c14e8f6b05ae0b6477f80030c0614c45ae80330096416411f807c85b30b5c14e8d5b011e017c00182a51eee12ac77f828914e6164c3978f6b0c96180c29880bf1106132c6cb88e909c6416445e8f790d161ae41b2845d120a10c449e42d7853a3dac00186030a71095633b8254853b356c139c0cd1dfd095611f90da84a305540a8818e846b09a43794107819632e2078c4a709563dac050c46f1ec500f61588d96800708d40508003007a42042f590770102023e65c8eff0192356a01ec08f197e00f477f408f8bd6096493081791832307483886610535000e11a80a100063bfc078829d011e299c53a80f114ce3bfc13281071eee094494741078512356a047c0a1046a000c14e8eff040a17ac0bc835118323074083906f011e3b4437a865f0cc23d8c73d900b066a2142047c5eb02f2306460e906f04a208140478f5d0bd605e4346928f1cf6306460e906f1f6a41dc10283510dea1a9432e865f23f63dec7c58f6301360b5c2ee885106ea0e34794876d05b20e841d18a10811f17ac0bc8c19183a41bc1a88255011e094633086f4811f3b4473d82730dea197c7b182d710a24124047825084ab0ab41578bf70a4e481a083c2350142000c77f85eb20ee1cbc10283511eee041c1b08d3106a2081439781071ab63bfc05f8d9701920ac42848cb8820f3ddc76881071cf641547b182551ab5041e0838d5a86c3306460e8bf70996123214eceff0e5e08141a8826904b23b4414e82d310e20cd682490631ab50a7612c8eff06a2)) (q (ReplayFast.packedGroup 6 0xd8460741c383862b9c00681b31faa0c4c22b848c862700347ea831308ae1e4c2304457801a3f541898456891b123459f441391b2104a189c381072629b455f806515660b1c189448d9412061c5a644279abe3dfc0668f04838700342da852d15cd06ce006926b0aea36f20c3c42f0a0617d42ce810f01562a14436912d0f5206ca075c72b03a102be28c8b550e161a4c2b588a681232f1c8088186801b024455981c3003e260c07582d1015e003402f83810627109c4f040eb81d62b9a057c1bb0386007c0578091091a0d240578312891b17ac0e181bb001a007c10f90dd09ce02bc075809115220d24206907515450fe6566813713c5070e0e180eb81d61fc457543ef84b63bca0e1c0910ff503ae1fc81c307de03aa1fcc3f907de1f1c22bc3810a610fe63e383ef07f10fee026805120050fe604887fb0726180c1c08a6d0952115c24680a70df2129a1f7c4fb0f8e06ec2f58091001a087c8ad87fa843f05cc4438361001e012c10f41878a0e1bda048c7f715ce1fd4575839507221fdc1fc83fb07de00340c38091271a16cc1dd86128c3f4e944c14613a4fe260c5e693a51dd5024686e80910b67278427fc7891305061e42384f507de43cc1fd86030a66169c86e892315aa16cc55f40918bd605cc4d7804d110d003600680911565057609b897a801b0e543fa83fb07220fbc27f800d02ba4e34573818724fe45cc5374187830e0ccc93f86131fce45cc2df8a650756272a309d17314c5061e301898321e614ca0aec3950fea0fec1c883ef09fe0c9c00690dd02ba184c7f3818715ce187c56089e315ae480c436461f95aa345c55f4613801a13fc1f7839107f61fd41ca93a502bb0c9c0ae8982830f248c48885750aee15e48e28ffc82bb43742f585fb0b4e43cc8c9815d230205944918187020615fc3098495037a0212309c5dd273610a437784c689ff024427f8ab28bc3175447b45bf9bda33d40648c5c8b2727049688a3a8a7331646028cf08827104c5e78afc8a132d4c6d88a068827222c20944ff801a0fec1fc8ae7072a2f346f4449f8a321a4c032881720b9104e96789e6872f1e548704313881a127a048c09107b60034403431184d20e5a166c313062102461ed800d0ff6024420982cc89cf05cc3df83cf106216dc2738a70859b0f6c16680af06921e34573849f85a237a2209c1bb059b2784301849e8123104c1ed800d07021e34166839314da02443df81790bd20f3c0dd80af088e29c42db8831069212d41588a8681231e344c182c707d6228c57389e111522afc5ad899515aa02ac0488e390df2307c54942cd882617a427f82cd037605cc0c881091a3d0b3627f859f0f1a17a400683810a72437417d892309ea15a4284854f14360b3450645699376265c4ac89b302de184a29cc4ff001a0e0430b81890902458c7dd89830a12153c50d8a0d106a01943498cc28a132ce459089fa89ff104c2f4800d070213fc0dd8173015e43740c889a301de2b9c549898305a2192227fc38113062a942a789e088270f6c3fd800d801a1fdc559427598aa37bc2298df2801b003427d87f115d6003413a87f70f1a0e04209839309fd104e3c6839714da21f41a48508801b104c13a87f1001a278a209c6030826211c296853393c2127e09b8aca88271fc413a8381082614cc5364413a2b6180c1c0849f058e37cc62a85390a5a104c59545399be2278422a8819134d14261638de884eb185c42381bb0fe20e0413a80a70ad20e4c29c8381066e142229cc9850a721e4c47a89748ad309d43f880a70ad212a653682c709522baa2b4c38108af29b44de8959058e0e9422b90ce8a77031c0668c288a732544710909684eb1fc41c082750a670e4c298c78d1c1a142627f8a1d0a9e2cea27fd097154909d630b87f10c060e04536849f04ea1d3425382c70952287421388411c263614270c0cb19a912a640c89e0894f26f44ac82c7026e0e944d883e70f56228c4d980ab08ad127e1c0868b093e0cdc16383eb114e237c7f693350ade1e4c6ee909d0e922d9224fc9bd12b20b1c3c68a0a84eb29b430183811a3a1be424682c7093e2874213884100c6130c53086cd04ea091a24fc381066e0fac45187cf13c112364de8959058e1f4a230ca0725a62c5a22ec61b0b0a305222bc3a5266d111e2f581bb135e15e430d44318bd606ec887861a884f167419b810f14d1104e09b884113610c564b68a52808f0c54023438d8aee21ba1b2cfbf0b1103a607482e6866b0d9419a838c882300cc0f0440f84de35421e2c5f116290d961b28cd685b3195416c438d9b06030477a43659a5e031c6a84361802a47fa19ac0cd017e364a190c5f108ad0c5e5e98bfd05022eb2187cce51a9e15246ac4107820e324c69780cb1de90b6683f82d884971dc49af408f811e396464982251ded03de07b824a85ff1ae45dc42ef866625fa16cd3310fcd0b5e7ac80cb1a990a7e2228538813f1cd404f429d809a24b214cc5c721350a3e2e4919684ef1b2c33f87e10e5909ce2f886fa84ab2934032896684a7094c7af84551961094e22784511969092e61e8d2e82af1ddc3d2414582ae05142c44203a0aa226482741078406041a11cc60110d1087e8888ffa843b44440da420f969e104a101c0cf019235420f6c3750ef60bba0eac917064107466c4857524d5071e01d84c6837f) (ReplayFast.packedGroup 6 0xd0c8bd907915c221242d080af15750d0e1a18b33063a1c2c58e41398272162c4e7413981e215c42c585950bde13449388a1b141a168409c884b21d1162e1ca806100ce422a2b8c2e5072a019c1e083ff00c225322b7c39500ce42221e4c6e9051d03c607881b906732b8c18fc06113c103c61ca806721120e54172831f00ce101c3fc833907fe0e641d9868d01e20dee5758a930792278219cd2fd0dd2063c27490e700723faa198c339066225ca172c2b503820e5403384070ade0dec3fc857105ca13ec34642e589f60b922b8d2fd0dd23fac27482a51fa6413a2b7c39526c50dee0e0831f80ce0e5484542e595260c7c4f0426181c616220c0c1831fde060400d837b05ca098207fc06b1a1903b607f80ec891315bc2c2843f091115be7ef84f30bb2087229fc7f90a7d158e2958dd68a7f019c2fa44498892349226dc08126ea4a2c2f24449a0ce307a219c06726d10ff626d86b2871f019c1ff433d8f7e06041be41658aea16140b2432f9dbe0d5c76142b5872a2c1a033c3b500cd03c64de8997136e18144d84067856a0ed451980f107fa019c397838f13c207140e0820500c22cd44db86bd128216445c28de522fa2c2a078c9e1065e08140338395064e03c4219833f067a112429f86bd021e19cc5ba453f937a4d444d84433865e03c410284330695112609b8af10d7a2dd2219c067072a112419e8aeb26a22b2a078c20500ce0e541c7832701e20cfc19e89971652043c339813681e30e3c59d820500ce0c9c57b91f3166a04dc22480f108651126033839515560cf4346432f872a162c03340f1840a167419789f913ca27f403185eb1b8a18843fb883f126a03c408887950bee2e744fa89f113e627dc2b8432f8b3a04dc19785eb1b8a188441f8b1b150a2c92197caf3166e44e41974433907e26421a1cac913f10cf63748fb309d1019e03384fb072a019c1dd8449121d0ad61dd8fd70695019e1a1833d14660d0c15a80670bd607141c78aa50866278221ac49f141910ce19e894101562b9c34a82cf0c9a2c7c56a4067867a0cfc4b589bb059e1a540e2860315e243744d380810d66019c64c42b58a7e1bdc1a1833d072a0e3c19382b5142e2e0c52e8137021e1a5416786ab16dd0ad615a8a1b138e3e9c36d88e90ade478a15ac5ef021e0184994856321f210cc5c385f90bfe1e845b182b5031d10ce08790f902de17bc21a8fa711ca23a45ad8fed21a606748dd909d0732029c52c8a6114a23f6c2194563947e1bcc59c453f8dee17bc1a1833d067e0e541c7896b136e265c4ac89bb0ac61a541678061137a193499485ff0f4214fa355c64d0d5622ea29fccc50d66168415a853e8def0d0c19e833f064e260c57189e1021e1bdc84f806314651bde52d8b7f0de742747fb8fa68b2304448e68b3489a33e9c89f88e909a228321a1c3b506960e540e083430acb04140c743438aca0e3c5528343064e2b8c00f89e115ce28cc56e8aeb0d2a1644862456586860e3c54985ad0de616544f0856515cd1bce5118a83250a2a8a378c67d0d311b769448f2a8db7165434a90cb08591af68b2810f24011a6e2ec85c909811a6634d86991a96233a35dcf05197a03246af469b8d3231ec1038c888d3332746a58e648bcf12e41524183830600642f3468d9c52285a1c7c3b3071e096493a83b505370e243e68037053519ce2f1851125e919366f983fd1e35192e40489ac82d705ac575464985123bd2323c6c30e5917d61d985f48c832b544578abe8273145c2828a0d0272284a31fc7090fdd0efe7bf83551db905f61df817c8c5b00cc00d46278d66331440d84da8c271cc478940f381e631aa1cbc5770f3614f2106c20d03ca0e5a2fac38f0801179e12f88048b670a2c68940d18a220342106c11110b9027e108809e80030834000440d874618b21cbc333072d0b7620682dc82e305c482a456b80ca218a27cc5e309f115a6006933e8ab714646884533840a25ba298c20b1219140e2f386da89cf1f0c8de44d5a49620dc3d744d18b42212a254cb5b1089129e6d78f0b0a923c7a097c065025d0e361cd832d07c903462f180a301a1087e50d89eb157228320b5c7f30e36156c1e091e90f7a171c1c640af8a32019446f88bd1fda04bc0b5402585520092006c00d0c0602bc299400d8bd606ec0068ae92102087c55f93a71305123609b89e0836734f40d98f2087cf42c46944313989630ea0e1ccc1187612ac66741b389563c320d7c20d1911061e032932e815f003484080ae81d7278455f818715a902be057883f038a0e54573800d22cd02be0578977001a3f5405781b3035e070c07589790e5e0e042b4800d1f5227844278a928387003483481bb02e615e486141af83660b44057800d1faa06bc0e189a70a3226cc006851f1e29070e1688507001a3f540e1831309a2256a189c4d51309070e4d484d512a906be0d980af001a16d483481bb02e6147c2bc81af13660e041cc82d107ce0e644518699137906ce05781c3036626ea0e1c0af136602bc0e184a7001a12344dd852d0a0600347ea88330625129e0068959091b16d429689ba838700347ea89a6815f2acc24681c3070201942cd8337015d123600684619faa2afa075c00d01d5070e0e18ae688af02fc0668da0838700340e1852d203215dc68c85e910fe0d862eb8712862702ac2818ccb1b42))) (q (q (ReplayFast.packedGroup 6 0x427a07fc5950c122c1494185050a9203fc56a416b87020cdc2ca833f15ce05ac16383eb1156311c4418609160a2afc2ef92830a0a105c56a4337866e0b860c484fb1305062680d89e0825f262c27d8381025e456480e82dd07320f5c4c28a950b2a48fc4e2883910761dfc1708ac0825f06242f784fb02e6260c57583d70faa1c6c1cb8ad50fde14143dd8b050a7a23a42d088df117a3fb455f856b025d112e2478595001a0e0455989e115d6260c19b920d0a9e112c549448f8f8e13fc2478ab289ff27841c884fe8def1f1c1bd448f93c22bac2478982839b008c0e6442d97b21c6405e8d3284e309c42168f0304da3b4a216c287085909c67ad8ec904e23bc2189c66105f10c0660c8bb1050a301a172c31305ca1cfc180421d855e087237ac65b0ec11bce344863c813b096c04e437b86f6260a226c17325f909a6134844c85f309a417c41db84d2076a129c26904a50fbe1f78a6c89ab09a426a46ef901e29b20c0c18114d91bae92c8a6c815f02bc536429b853629b22f3c5e714d9060e0c18a6c8043008453646e984d22e3a373c2691659009e13480268dc7352453646e184d21bba36dcd7d14d91b363da8a6c8d7b09a45ee46af84d2323a311c2690c451aae1348836867709a419d469584d22e4a331c6e114d919361348e3c8c9709a47de454d8a9a29b2290c52114d9190e63a8a6c8be717cc536462f84d24912313c80d14d918864048a6c87130e24536461395a629b2302c269273917de13493268beb09a496d45e5a43229b22dbd0d514d916be96c8a6c8b3b09a493f459184d226d22c5c269206115c613490288adf1b8c53641d783ae29b20f1c26903c50a5614a8a6c85270a4c536425d84ba29b212dc25b14d9077613481dc83bf09a40ef45498dd229b229fc2690de9099e1348266854b0a94536450f8dd629b20ecc1d914d913f63738a6c84bf097c53643f387e62fe4536444d889a0af2257c4af14d91366403880289a31fc438644a7945e01844df44a199de0a1c67e413182621284142826d185904c6098828504f2129a098cbe304da346c0988ce0894f3acc0988daa894330bc13c8c8a885b09ec75b430f861e10b414282871ac635ac2a48ce6885b129c1488aec861f36b418782891b663d842a48f7487fb27741d6cae5075a2a3a1e0c78b0aaa19a2129c18f273a1b34274422184a632ca104c28d044232b41048c86844308841058ea284470f041118bf28783390c10b8e66877b3c5c77b82911a69096612c8a6c873f1114357436986d239ec68782911d190da61b4839f1eed0da6146836886d7026497e4369851635b211bc2371275063670a829119f100961c8802102e629c41b4836b031a00921c9c3bd072613f42828b6c877b141c289851b16cd0e4e5bc851116d10e2e2bb8583090a12e4243436ba0520ab458485b6867f2ffc216426ba65629b20edc9b5054105ae1c98a6c823f0e4455284fb13c20034571802114da047c2a08af9261e499c2f788c91526198c1d3836d234e47cc575816b0bfe0f0488b836b04d5047e1c88aa5001a2b8c2d684fb13c22e641a881c100421dbc3048aeb11ca17fc5ad917b152643f41c5811f067e1e841de8a3303b628e405a83fc825f04bc57f449f82e606ec219443584f233ba219c00d22b910369968a6c85432fbc1508a6c880b0f643ff84131c4d0f266ef8ab11bd50e562ec85c90a521302151c2a3177e29b21c5c1c108090c161a482488277165c20684d9247104362cb8111065616bc18290c907d204ec1c5810d1c490e3e282859716064192172c2e50601016e0829306808f016c0234373999a082c75743438e621ccc7c6431f97ae309c1128ba0863b2ddc7918f9b0e863e4a189c3131e1e3c5c3998f1886270c4c39e87371e390c4e3098f1086032a2c39d87411f2d0b9639c87431f1d0ad624984c4846f08dc13f828d1be908de6dd82871b8d087e1488f20828333bc679827f19d104e62e28a8c81e3004c07381d480cf146478a402180ce03c40108395038a4da207fc5f1235103c6571802101e20eec18f40f180420e542194021952615bc07f806700422a242f581c50c060e543ca833301e21fd409c8141131e08dc10f8a1d141a24ac24f890101de0dcc5a24237826e44fc5ac41418b3a0ccc3ca854d25fa063c0b480ef028210d450d4141a6de48f41d38b3a8273019c54485eb038a180c86e930d131e278409b8b75142a2daa07fc9e10042180c09b8acb0042180c09b81390f8e03fc4c141398042180c09c8af1003e2dd209cc021027203fc4de40f1838a0e5407840ff872a00840e290dd0bd64ca40338a890bf60ad42d3818f020a4bf42ec85d515a610a43178feb09d2050407f804f2132189c0cfc8e1146504e60e283950fea03c6033840681874c9418980c30192337a057c3c9193d00862b78021161600844ee813902220ccc0578021244e03c43468b85063a41f45548b60827302bc01082e512ae26e409b91491326192c29f40218042273c0108139015e0e54030838f0732067c588413985ca2632010c0f10bde151c09c802124e228342d082371096487a010c11106661e541ca806700c20ffc1cc84a10a1e28c488f8933110a00848638fb70602190c493413985ca2534172887b015f04e4547813913ba0e54033936705ca03c409c897f02220ccc3ca85ef265a) (ReplayFast.packedGroup 6 0x494c133817901da1e3c08c841e81db149c42380ed04a905060069077026f1d5c3d740ed8a4e211c30181370d2100f601185eb0a4e211c38e800102b202e415480b7012a180c3b091fb02be1b243558179028200f4123881d000a1a4409b8254804717ac29388470e3a00040ac80b9055202dc04a84cf00461d848fd86c90d561fdc0bc8141048e23cc40e803d01da0b1c0ae850d14ad057652989c310322592076ca430a1a291201ec4910dca4652011c00102b202dc38e800d03a2066c011827f050605740678cb68047066c38e800101da057438e80b702b200040e884cb001a00f40118c9b051a324a01ecefb051a3c72011c20b00461cbc966803d10be189452f419b8e3a02dc0ac800103a203b4293884709961cbc0cd8c6f1cc601043388e650fee1d5c73086b90e0a00f44898205042a218472b84a503dd066e38e80b702b200040e880ed09960034397819b18e639e4108803d0d7239dc3ab8e7a83a317ac2938847012a003426a87af02f21d5c0cb8815225d066e143815d019e31e20aec6c90eae19540e8853e81db00040ac82a9001a03b40ae819b1c8638fc1428d02833700340cd8e93051a3a643ab8e9a8337003413f82831d4e1d5c754415d9d2e391c13f8ea481db149c38e800102b20aa405b80950d161d848fd86ab01da05063648527108e05048a6865f147a14fa0a0c1790bd6149c423800d032e10cc8978615127103b600680ed18da033c71f40ed81da16cc74940ed84fe0a0468a4087810e05041428942810f05046f5828b1b75000612c80b900020ab401084cf0826149c42382dd06923b8c79e80cd1a850006000825d0e3a149c07681650f3a0004156825902b202e4154819b0b0a0c8c1a084e50d9a008405384cf0c0617ac043824700be2acc4f089991f8e05720cdc2ad0552149c38e815909d61714043819a840702548fe891717d9021e0108527001a0a943ab8619099211f410180871a7a3c54134c0cb1939021e55983df010e3daa101cf7f197a032c6af419b8e3a149c27585d70b8a0004076825d02ca0ab40ac82a9016e02548fd8247048a080c0cd83250efa245c49b878a8407150c00685fb05c60c2c8fe8589006218540c740ed887a03b20b2c6630c7a1a943b040ed8d3e453a000c2590042056405c82a9055a02dc04a871d0a4e03b413484fd1c1605942f580010cc610f434487570c320d3c26440018a4e13f4705802100021614854400180421c7418785eb0a4e1524267800d0e5e13ac2ec819725164d149b28379129247ec479834f144e080c2c98069166200146388ca718fe113c000430f8a4e13f47058021069e132422e832284d30034152420798a231541038c4e82cb149c4234119887a3812076c02104b2133c05c841302b20aa415680b70e3a149c397834702ca1d84299854909fa03b408c8847144e39a46a18ca51e7e3cf467b8f408233211c04040ed8a4e25f42d2881d22e217142ec861b251624dc26d91fd023218ac0764165801a0a940108757102a13f429383470d621c542e286190b4e289c040836282b302e415482ad012a1c7429384cf001a0e340b282650ec61d843fb830f09d617142ec815901f642520acc71d0a4e133c05b82ad055202e41c68165012a09943b187610fee056412e81d7047a1a7c11f91fd0c7a09a4171831a84d3104c13483639a8632940658f3c861f17ec2ba85850af610dc5f3823d047e160c2c283230826080c134c84705b9080e9a58d43019632920acc5270e3a02540b282650ec20aa415682690bea056404a826504061af43c385eb012a0994266830f0bed0996355829482cb149c38e838d012a096413283630a7e0964293871d071a00343b187610fee17d41c885c50b92183c38a931709d62224358823d1432059416e439184b21c7429387610bea02541b18265071a0ab4006839119b6485c1c0830f801a00dc01d855f061e0de4562810701460e5c2868b5e872f359c1438d328723149c0bc9194871b198437a438183c6023437a43638f1e17a426684910af610f433084c1004e00ec5fa433f89e213bc2ba91f4866f0c445ec8048833715dc0cd431197b214ea170ce1519f20a2c6e140e9824e03a203fc44500fd0b2e66387ee82a30d1c1a48151048d0a4e786844f1e29086e10d8c98849b154c3c5422b818e030461741fb818a10b20cec719019e1382096cb91025a089472b416f8ef24e62022c5fd008904d625d893e825f1e84192412d84562e4208fcdf119f202fc6ba40ffa0fe1fa2012c025001a2b8a012c0ff07222a9409680ff023e27841dd81b909f60f0c7d084d7004a03a430f8b96823f04bc08f80fe825f03fc0968983025e04d20b5c5050a2e190209acfe111062c147d39283157e141457388af15a904be087816f11ca23a45ad8fed22f648940ce909d15262b5405381fa825b2bac552812f01fe04b44f09127091e251c57c8c470b5a1daa097c0ff023e0dec096caa515d603fc1dd812d12062a4a096c0ff131616b2089c8e9117a23944628065026a10bc245845881ff2acc1ed82e1025a112c0b9816b07b60c441708381066e165419f8ae7154a425c57580ff11ca23c444688c5115a0f941f5838d07320b2c5498a33024e1e84089812f0d6a1c6c0f88f4f15aa2b743db9331064a0af4053850505aa09341498363048e16ec02f84d30ada)) (q (ReplayFast.packedGroup 6 0x239207ac0a5022207bc08a8a93005a47cc4eb85e30b2a0432052c01f022a2a4c0f783db0c06009427d82dd0b2a135c30688e511d223c4440890111be3fb445680a50ffa2a5a052c4fb07320f2c19480a5219204ec4ba40a5946a08344c2402d822a00942f88549005a14ac05780a50ac61bbc15080ef006e102483d8139124203d40308fbf03a2276a0f7ca930222045400f85110a0a07bc5668ac323e63f644eb41ef822a007c29085490c422b5c2b18a9d0b1e2b3a088c01f022a2a4c5758111041207ba088cabf13060cac08885f8841341f44728883157d07ee54a89e315ae0e842d8410d8c1223c445688e91fda23944808881021a479c0f7c4fb13c1074e16383e915260e8c57541d185620abc6c3410d8f320e8c3e8810d130505ae1e8825924ea0a6a08ac02715c503fe012819681d7063c3268086803f007c07f8ae2803f007c267849f0bd63d14075898281ff062427d80ff022a135a097c383154904560c480251f9e0f6c07f818909f60d3c1ea812702e6009435a81f10b8e1eec0b5812e81ff1c6c0c4811522a203fc0b980252296171c3dd816ba732065a08ac18909f6260c2cb816b01fe2a940b9802515260cac1cd811503a23c9c6068f351e7a0d6c1ac87d515aa49c42d58811157d07461eb8188822b062427d8983152603fc552839b065605ac1eb82e90f761e6c93d918d1e7903fe0c484fb07b600940bc87bf05e628b41e7844905aa0b744c18a930b2a1e54938816b02222afc306871b09ce03fc35188e511d2388c1548b311102237c7f68915022901d64138075105106761d0811711da12c20b5c16b0a222b2a078c01901e1066e5d3814082cb00943d3415d8042179207dc77b01f502c605883ee80b717bc02d41598c9600820a0d24b03a504de1869222823f1ebc1524119893e2782006c7c103e200349b5866303b20a8a013c027093e03b6301848c804f2b2c000c49f0001003631c863112310006013852d092217a400686cd0982000447c924a811f10543349162804f03b4509802716fa14b4423883f13662d2c336808f165d03b64f080ab107e009c5598aeb0a5a211c2a58aa5011f188416388191305009e6bd85770a5a1fc448f85e91e8a003404780ed004e04644528039178a1c4a08cc4b70f5d009e29687f11af6169c01391b90e361d8c16c876481db14b42f48f450fe2247c6bd8577209e0d84260408f8a92029482782a4804f14b401385a50b3e023c8278137014b1524261408f907e127c07680270b4a020441f87f120860d341138a32804f14b40138549098641ec0068027005b152415240278a5a003409b87af005a1afc006852d0bd2406409b8119030a06ec41f8757011e0204513834f004e04b4519408f801a406492587570e9a1b7c37286bf0bd214b42fd8a3d014a12dc0478f85251611940278c0f09aa0b0c823836f0afa1a22047d0190e9a28f4006924b0eae14b42fd8487071615ec0df8022805b1afc006852d0bd2406409b8119030a06ec016808f0dca1b7c3a68757147a492c18b80a5096e047c26a80950669047e2fd90470872121c945804f06de3e1460782c2814b120c23f80512515023e00687ae805b003429681370f5e14b404086bf001a17a480c8137023206140dd8d7b107e127439786e50dbe1d5c925808f062e0cd404a82a9055a135400080a5028200b416b811f062a0e943484141801a17a42fd84b7097a411c1ba8879144e0d2437e8ee08233166408c8196826f162c2c884c2823f23343dc40fb86ea29f2016ccb1196a3204110802d18e503b655989e11466260c4718aea81c3012c8fe40c7823e031c66880cd1ae1031e0638fa4807b03940248337045630fa011c0e5000a08ac1888c3e8003008c29388470e3a000419f87f709de126436985d90bae1714278843d087e160c006803d0692441491d830704ce05943be878b268a065a01ec00d00023fe4293871d09e210fc27785c50bb2211c070802308620cfc3fb84990da610f42c18585099e00f42b8923b05ba03940028c41018e324201ec25902ca00f4072c1fb033903868978196807b00f48c592e503ae0b8c00d403d88260f6416e8ca48047008c38e852700020cfc3fb87ab108e10c44ae8a2901c226fa011c71d0a4e00042188847067e1fdc27785d90b8a13c421e857b0b0a15d43d58ff9099e00342fd8603040a02040118259007a03b4345835f17ce215c1a78a2707f203ec1538137194e329407283a50a1104de0348d8f018a3cf207dc205144e02045248a7713c22acc0678a0a81db081401e8847069e0814513812d192230c40668004807b0e3414a8e34804700047fc8527108e1c741028081067e1fdc27786d30bb21714278843d087e15ec2c285750f5600342fd857100461ac4444853f1c0e0d3401e80fb03bd00f69498223007a082410c822d1c8100f6104929318e2085c63640238a4e1c7400084ef0ae23fe4423820501020cfc3fb84f1087e15ec2c28575001a17ec1c6802311e6023c1538e0719b60c24513812d004f31c413f8c908047149c38e838d001a04da000c527055205644238023004e0004102834f14ed009e2f581c51b89000638e8159000217ac01e80b703a205040118527000a211c05c82a9012a0034076869f0d4a090c013815d170213ac2b8888906910576006811982f21352076c5eb0a4e) (ReplayFast.packedGroup 6 0x940468025004209540438117032b17c40ca927302ee099212ac2551c2e37d41428cfc84ab095414884a084ab37ac1448cf284a7383c86e904e823f009408f422d84b64d12115c57b0a861bca114ccab256a31c210ec2b10439089e0bc85f10c15088e83f87ee8237046c7e142218726228210fc00b15cd085e10b8d6d050e08660128d5a842f0a2414280251eed0836005880284171d841728ae684131e8c344858517c907ee15682b10fd907be48b832483cb1b143e241e38016201a0a0c1411a6503ae18191d10035020e04180ea83bb18cc13341db860648720e9c173157907461e68f5283830e8c1d089c8836b0f2c93a40d58a22035441688eb145506767458e49043231ea0cbc1b507ce03a20c8ce5721763a420b6c1b9089905ae2ea829d1fd504c62a0854526f903760128384808715040b58e0f0af615cc06e907b047600ec07c84870a52170c2e888f90dde199c02181310baa06442a085d50a8a05b40e48abd121d010e0b5803b0cce037409885411c1e17442a285c30216010c47c86ef02d903760b5907b004a06740cb816b0a82383c06e82fd049103762e885c301b906760cb816b0076150470785d50a8615140ce856f0d4e092403b810b193d06762bd857d0012067424b82f50d121d34180419782d6065c47c8020832f15040b58e0f0af615cc1198231090e14ac0b6854102d6383c2bd8573046608c42438529097200ec2ea85450382072447c8197157a0b720e0c16b007617542a085450b863ffa0cec16b0b16002435082f4832f00842a0816b1c1e17442e184c50dde14a44018c12831308a4405416b8b86175407f85410a8a15ec2b98037021605ac2428a810d52196c0f1802102db13645d88c0701922e7a0b5c5450a8200dc08585d50b86052c0b2c025032900260048165175a09b45d4416584f209bc5fe415982b2349a006cd23001a354a0accd3904da355a0a0cef50516397209dcecb081e3bd2098c1e30041045e0108115801608d2089c22d1b4d023604683c88223140428a8ad0820f1b2436c40f7806e063a07ac18f25fa00c47f540eb8be2409a068c661006e077a04ccc9b005b0a44617401f8d92198429f400d84da34d2005c00d005a026400f800b001a0084046c08d050a22fa046c4351bb1007e04680250016007c93a837701d62f243e088c0811b00340058021004a0edc1fa83c8803f0344012800b001a00841db800d0042007c302808d004a0fd40c7408d803e002c0068021004a03442c88605011a0ed401984010eb6041c9568131130503460058063804a050200fc0d10016018c075800d00420094151827103b60ed40b283ff0752070437b801e81a3002c0068021004a03441fa88c281a300340058021003b00941db400b801a00741da800b00420094068864d2559035e0128086803b003401080d111f2002c03180250382499c956840707fe094c16f80ef0206181400e82ad055e0ecc5718a1907024a0c27a85950c0e239c7f280d70b1a2b6206bc7ad1aee0ef405f8cfa81a3002c0068021004a0704043400b801a0084012800b010e0266031833880170034010802500161b244c086610c0a00443558179193e14fa005c063004a003400583b5013203ac0108a1901a2018487f40d1939e0ccc4a6409980420ffc15683b3010a00cc2fb8019013222c40c7400b81d60034010802500160cec06b81dd0c9a0ecc0bc80130c6a37840cb400b801a03ac012811f0d9203440ac800b01e903460068025023e008404a8f85004603dc3ad8bae801703ac03180d102220034012834b07fe044c47081e500160aa415581150eb613c408b89dd151e2b9417789d4822f003401082c501d601841988d8113b1045603180eb001a00840128e710ec20ff427a8595160a018447489cf19c62532089c00d00c603ac01080250eae39c41bd83fc822328bc51089bf15be2572086ceff043e34f2031c063001903ae00683bb001a00b457189e1001a00941dc80eb00c20ffa075c00d076a2784010802500c203aa07ac34b0801034600680250fe6135c80a40a5804a49ca006c00d1565023e01280ea80c70eec27d802509ae4222016c0250fee2aac0e2840708060ee426b400d801a062408a401f80c2278a006c0a507b60454301801f004a003401687fd07a205b4782402d801a02941ed81150c06007c01283e107c60f443fe8f5c801b02946db801f15d613ec08a8595014a05cc87580ad0166029c397802500c600340168a2b11ca23a4462890111be4bec54e89750f261ecc3d884f709f224bc335877f15321bfc2b68e1f0ce61e0c54f402d804a0294031800d09f604542ca817321d602cc053808f11ca240497d8115153a2a6c4ba85050be21524089802c801b0f442578259001a05aa016c02d1531023e4418fb10c1a13d42828ac3159e023c55b4063822a0b1c052817321d6029c27d859501a21cbc3c98ad513062b2c282838f0c1a1bfc38088e911e2237c41787b30f62034c2de877f00c62afc3c1855715b9029654980a5058e007c08a80f5021a0e8c45a82c707460cb41f4410d93c616540ce40f5814a0b1c1ed801f022a13ec16e859501ea26149388ac11fb22b5c282860d11e222b40e940f587460fa445188ab1202311c91c88fa814b007c08a8111152607bc01680a501ea2b340fd89e314563fe41d081170952)))) (q (q (q (ReplayFast.packedGroup 6 0xc40688081085a0774252408183c612e41ca8080885b078c8ad808081a3186c2d2808080d310cc0ef806302ee127c034842d01a2018c04280bb0562002c48884a4885b0ab404240d183be047c32a80630866034410388f302720da40f1842d06c60bf40768a28840f0aa404240698bd6077c08f81e3001e01a40eec65d0cbe0772034c43301a205d400781df0baa05e42f585db093e05dc0f1818f176a018c2fd8085055a16fc05b82b10552047c36484b1037a1fbc2d282ef00d2081a258c57720fe186c050875b0dd90ebe12e81e1a0fe103a0efc18f01ee37040f080f703c617ac33381dd9f160a0a068c17902ee063c1c880f701a2077c0ee826684af1f741dc4253a0fe0ee2097c12f0825079e17d8252800f0ebc44e886103d2079c314800704ad12be2298abe895315046ed44a5823e4e04031406f80de2afa21bc437157d1286005834c8933169455f448f9bfa2afa246c2b100c502862a4840e808717c42a085d10baa010c452837f0c2e33b2010c02101410b7601082dc841b0084106411b8042046a245c021146d07ee01081fa88fb008451341518042054222ec02109b11016010840485df00841774069804201a222cc02120a1113601092e2868f00841a3444b8042291a0e4c021039111260108a02888300845a444358042200a217c021169510b60108a24883f00844e044178042258a1a7c021069d104e0108ab2882300844bb440f80421fea203c0211001100e01089d2880300844a943d980420f62182c02115690166010804d00b2047418243ff8f162fa21fec78b17d2243a1fcc8f9023d0fd66c580c11e290fce2a08043209d0fbe2ce821e87d7096c13343e98042200c00e810d092e09fa03bc077157d0f9e154806287cb2ab46f643e18922468455f43db8a324e221eac26700c6198437643d185a2087a1a6c0211006000a100c02103f208041a643cf8a92047a1e6c087019208621e4c25b00c50d1612282ab00c502b6056825b1fc50a6e12c829a85fb00841a2429185220bf4108410f821e37721e2c015002249041a443c38bb203fa1dec5c70bb605921ddc10301fa02c418191d110a90ee600587f884f31cb418e41c584f23b02010c1c500410a1e6b68da3017a333a012c025050d0ede01283c4832b00940ca4271804a09c212ac02504a90a0e0128282876b00947084159804a0562006c025001904ee012813a836b00940da4009804a00221d9c02517490ea60128564874b009481341d1804a074207ac02501e90b8601282e084a3009412840f7804a03da1d1c02510990e8601286da872f0094994433d804a0cf20c6c025031904e601281388723009426a405b804a016a0c0c02503010e3e01286ea815f0094057429b804a0a6a1c6c0250bcd060e012818286430094190438b804a0fca0cdc02503350d76012835c870b00947284381804a225a1bfc02525f90df601284dc86f700942744379804a26921bbc0250c850dd60128bc486d7009464f4369804a184a1b1c02519050d8601292fe82bb00940ae435f804a16ba1adc02511350d660129274833300940cc434b804a22c21a4c02520790d060128f62867f00947b4433b804a3dba19cc0251ef10cde0128c72866b00945e1418f804a063a199c02506f90cc60128f64865b009477a432b804a3542194c02518650c8e0128cf2863700946594317804a37aa18ac02518b50c460128d2e861f00946494309804a0dfa183c02506ed08de0128c8c837300947b5417d804a3dc20b6c0251971021e0128efe80432b8c0108061010d045e012836b0d550086012802113c206e407b817c8043278401081170372009411b4117822e00940b689e0860308cc2c54291804a0a443248d5085230a441cb42fd9e220a146b342f5804a223a0bfc02502fe0f2c1be42f3892a251216ec92505b90bbe465859285cb009470a4003804a000a0b3c17702cd020e012808285bf11042c480590d110b7683f87ec85b3009422642d7804a34b2109c7bb1bfd08460128ef90422084c6ca4211804a08447b982a18562099a13ec85f10a60732133c025054108460128ef904223d9c0668d548423009477c8211196e03246aa4211804a0a840128ef9023e355416b8ea70422099c012804b04f90b5e0128d551df202fc1548d94842300946aa8ef90422099e05f8d948423009408f82d705b2407c4388ef91e7200cc10886f900960ab47ad83e105a6099c11f92d685b3009477c86711e72084458792c31eb60ab46ca42d7804a047c2fa8f6d05ae08ec79c82d90f5a3dd216cc11f006618ba16bc8d3023d09f613e8e16842300941088d951df2084e05f8d54842300941098cb71df2084415042c780161ab2109c11f004a3be415082a91d4e084c16342a3804a0a8a16ac35120650b1e57a8f6c8423009410882a91d4d05060128141242909fe012928e828300940a0827f050a342a115c57d04550b1639f821e845300941b4410d804a0432096c12d04510a9611d8410851b049c7d7428b85163e6c7cc87351e3506fe0258b8d037d0a2e6848f210e621cfc79142879dea334c77d40eda04a03b20f1c1c503c50a0e91a818e8123019404841c5838a021a086c217021909ee1428c38805b0a1c01642719d7609ec77a42679df23db439c8f7284cb3aec13c8d32801b003453d8a7e811b009404640878042) (ReplayFast.packedGroup 6 0x60e064873919f5035e04280630552021403184cd056209b40c18dcb1b76035c0038683099a07320c1c08500c61334158826d01ae001c0648ce919d609f49664007899a01a400380630306314404282b104da19c462a8c2b062a0a146278bfb10a2407c0f5803f05c1060e042806907ce001e62a831518560a1404281d7049e0a54629808b000e318c0c18c51056e08bc13685390e724b1c82f8188800f30ac62a8315050a093c14a8c530116075c16d84cd047a08cc29c8c5107c6001c13686710d824b1c435886103d20bc47e8828d18be0b143b487752046193c63442c5862a0ba41a88892851b12e488340078eb2021427182b90d8604f42df87c706aa0bdc003424f98d631941338c5505b6021412782b10eba0a34136424f98ca31541628c628307318c62a831518560a1416d84cd052a314c635808b0cde0a14042875b15ce1ce413684e3057216fc1aa8aa520c6093c43582f110c2060c806803f0036048609080ba85c3021404a8c55062a30ac1428b8b17120b6c15682590b7e2a941a98c57031e01a49a2885501ce1c8417382ed02de047c123824306162f9431a875908ed0b6e0c684d9019e0cb2169c46f154e091c1d18e0e847706346fd80cd1a010636063818d00c5088621a8e3282b70d5455240c79be2077c03484cd031a378c172815b19f2031c450808b05720adc11f823b1c3a37447168e0906aa0bdc56d415b9c6237c40ef8069031a378c1728cf91142022c11f823b258e38b4704904907c621c40ad418d8442063410f422185c2370c67c82e5099a37c406388a1044201a424682a91c3a2fec7188dd107be21444298671203e21cc58782d31c121ce416d418d8e5e063414a8df1114238bc034823f09b906360c684971c5d13763a08d0489b717ac24c861a89b330ac62a80cd18c113563ab811e89a70a7403f44cf840e099a266c20500d10e061c084cb860e2a92186c5c106190f0e2e283c2899341ec2ac8dc10ab9123e062848e88eb124423a4425806a1092038c07100d617c413dc27b010512fe082847e80fb0a742c4807d08a512be1b584ad831e05cc0e444a98a922b9a097c39b0b11007e097801e890f06dc16c44858f420f4c25681f10eea07ba241d07b023d11b61ca846c88ff17bc07f447ba222006c1cd918888f31944298431986321de417540ad892a02b223ac43709d905ae2e7816a888b17ec254405982520162197c32f010d085e2e3821685e717c4179432b8b860caa03ec44500f911ce2228536884711142114429888a10a2212c445084911c622286b288df121c55f446d88fe2afa20ec41d157d11ae28e8abe88d3149455f446788da2afa232c46f157d105620a8abe8833106455f446388e22afa22ac469157d114e2328abe88a3118c55f444f8d522afa21ec6a1157d10ee34e8abe887311ac55f442d88ce2afa20fc475157d0ed623d8abe874f11e455f43a588e62afa036c06d157d01ce0398abe8747168455f439b88762afa1cac439157d080e3ce820286e710f4394427b82960d22112c259061106be13d8cca833b06741b98225035d0e0e397843486fb14bc55f40c58a522afa060c0c5186a030462240c5818a032c66c43619b32357405e8cba84db09b46fb434d8e821ccc776430d8b9e03fa136cc67019233fa132c30d263508b61168348827704ec132828504da348219bcb7b1ddd0cb662a88a1019633ba195c5d107e612fa144c483157e0cac1968289192d0cb6227845519290cae241832b157d025e04b83d886573c3c64c84511e1100b6016801e8653383c82784b9207d09ee7c684531f0d02661c1801e805b0264016827a864b358461b8d65090612ba138c27106c10c8e2918abe85c7097403141d58f3a00cc00c82e3054a075218ec39913a23f04177431b846a08a2188c3b501f21d7a187cca11dbe032469f421b8b522afa096c40f0639044e09681131722086c63b42ff82e6063c018834a85bb0e6c1d3841e85af0a2c10f429786920fac9a240f78be203dc1d2428d8e6a2b9a0c9c193195d0a2678384531e1d0a0618e8ae684df0d449cc4237998a101c9d182dc842f174c2e685db0dc107ee2428abe83371b5c10f41438e722b9a00fc01f079a007c0a181fb011e066c1a684f50c2e15a4064832283f7023c10b82550c2e08320a1c08f0286002c12a81fb0c2e0fa210bc3cd003d07ee10b8086828708d400f808f0eb60f3200fc08f061e0ca40a1828104de084419b8237003e125c0cdc4b90eb21d6c0cd41df8592087a0dfc52b157d066e29583a3157d054e3eb84068083010417f87c70771050e18782890651023e0478143065a032c1884143819e0324195408f861e0c6c066832880d3002c0478069086a0ed42094137823e197425240b78e3e13ca047c08f04a20d3a047c18f010a023c0fd80b70b720bf205bc19b011e0214156828c811f07ec0478085031e066c04a80b710aa0d3a047c13703be0df40478258826f04dc1a781fa826f07ec04283bd00d2063c07e810302a6050c0cd82ad0562081c8fe80570b7e0a5c3f781bf026e0bba14bc57d068e0a5c1dc82d7082506fe3f7832513a104de1548137016a2e8c0df43638eb6101a110c2ad00c507ee0ee81df810a0ab40cdc19b01ee018a0eec3630825034604283030a6a0882040d07f03f501a621981df023e01a42f581e3031e)) (q (ReplayFast.packedGroup 6 0x116c2b0845e82870ac414541278bf60722074c77714f903960748127154a039400985870b0a15fc2bc814304c608e20a1c09b0062030a04dc0b90135049e04d80b90026049c0a983511736050a0a9c09b002616142bf81730362062c09280e5093e161c2bc8601023e00dc11c9263091240243aa8152824b026c00981250b0a43cc05c816702da030c3a6875b09e105b6018807b08d2498a0b3c0130136039405c849f092e0fc4203827f0186096c018911082870bd40b68353030503ee07d835c8137026c072c0e50026038c2c385850afe15e487981730c02018c01b82390016050c0d3834a8287018c1338661175641c204dc013024a049c07190f30136069c8fe82ff006e081c03484d70485026e072809b0026049c07185870b0a15fc2bc81730c0206c40c585dd03da03a417a80c302da060c018835304722a9412f800b046a0432074c49f04190396009812701c615fc0b9860101ca127c16c81a702ce444401b803101d2065c1ad86350286096400581070451059e17981ed02cd039600985870b0a15fc2bc80e505b2069c00180fb018605b40c1803106a608e41318aa48307366c6af416d9b1a3b7c05f8d3e81f703ec2654143823e008c3ad843481cb05cc07281b103760832072c013034e0b6205ac02506621ce419f40b381361b1c1334013802626bc106401382e6361c7d7818b0166004400980370062039405a814300160c6c12c4143816600dc0314027804e2a9a05ac6010286000c05a812b0bba0bb431d849a82873f2c09583cd02d904ae0c98aa481f707e436e40e5816600c401b8013135e361c0b980e500c502d655280b503ed0396300811f04fe002c2878ae7000602e4158825905521ef45528193210a03ec17380b505e204d40f585070a3607341688440816703948798d8701662a940958201060d04ae12c810d0c0a09fa059c209041e0ac4100833901660f34043818302da04ac03d83b5037e050c0be420f84020d72104c209041e3b541ab82011e55083e1588f8301661aec2138f0500f60ed40df81431f0108261a982090562080469f8f3301660c3c76f807b019a04ac1da81bf02863cc2104c35306aa3b14100c0e7231d07e61aa83531d8903966c380b901c907de60583531841077626b861f1fe9039600580e4839b09a469e41938d760d4c187412b8256109a0c1c219019a021a095cd6903723c54797828506a604460c18aa481cb26bc29a839303723dfc07280e71e5e0d4c5528183046a0a42072d18f1b0d03060b981010212464204ac00b005100fe14e8022805300a42a8841503ba041408481010bda15040eb8ae7007e113421a840f0182127c3cf8185088a14643eb87bf0fb23f34552811108e248dc095823d0482135c031878501ca025448b412b83ee187c95989690399044628c82df0222082430f84d70d263d22088c0db03fa04aa01fc0290aa229e45738415020a04242a0803f0cf619e433b878f022230940c9829d17c1064e03d8be0807f00a420a83db15cd00a60ee81050bda151c24e8f8b224231349a283a3007e08cc0c98beb0e2e2b9c21a85191f1a3ab46b48f870d2e1a3c8068029041d064e0fc8201009e11f40058435032508ce2f681dd189a0e8c7c5854703ae18dc318849d00162b9c36c843508e208cc1028af50a321c94743423395ce10d428c8be083d73e547568ccb1f2611e474341dd83ae18e433a41d7870e130c0eb811e839b07346a241d783d619dc0ee843d00162b9c31888f9065608f40eb81d908524c3c14784a30c3e0dac2e584950aa2245c91b41eb823e23e40ee81d7065618c42f8828f098a05941b585cb092a08cc105867f0d02093c2a88429074a07ac133424f94f2162411c813f039108ce105800b0e4e103a117c267041607ae158803c83d312642cf842883bb120c26141d99e960d347a68ee6839b32a405e8d908103097404041af8436168c2144189872a10f40fd418180e606020c1c3cb071d0606036801a82b70964552413d817211d2097c61b031a146424c409d8a8a17442ea809d0035048615782a281e7047409740d78cce10a2060c1e3031e0bec04fc0390505010e060836080830e5423740278a3206ba00fcae703f6146414f81ae80330d4400f400785b601a400380d702b600641368043024209540ec81d7004e01041be8001011209d43ae80f280830484266800701ae056c00c826d0086009c6fa8dcb0e5e01040794027899a01a412a81d70e5e032467e8ceb013e0c4401380408243010c09082da808701a40038ae7003209b40ad80d7010a010c1338e73047a0ab40ee404395ce125c021808d85a2104a021c08d099a010a090c75b01e5010e6ec8dcb06e233ba00cc15b01ae01a416d8085030219843a782f903ae0a5407982b90b7e010c0498019093210d200cc2b90e9e0be436184e300320d7c0c1813d0e5a1a040fd40938e9e198425c92a480330e045528019066a0d545de401989c6062404980190241024e05a874f05da006c3bd8093026a4a920c4c0b5002e015c02982e704ca29aa021c0850e9e198417c81d70d86138c0178473097617ec30880f7008612c447b41838fae1f6c19e85e106650606150808482b7021415b80f3010a01a406b8233000e0b6c13684cf055219843ad808d15ce075c0c183171bb2021402a82b303ea07c42df818102b5) (ReplayFast.packedGroup 6 0x1624028c779032500ee01580b5002a0b8c02c83c9007601440b7854102c600d494d808904160e8c22986ed0eca127c129823880a317bc2a08173002a0f2430080b505b2018c1b581a90356047c01193450aa212dc02880e880b300ac02c803b802a0b8c0b780b502c600d49508443085210ac105822b074a114c2a4803b0bf6186426d81e102d616247df80fe8077082c01a816300760784203816b0bfe1f6425e405980d605bc01a85ef002a0f2405a816305c600fc00d80af2536022402c8a32815f005408f80b502c61524057891f02e307841fd40af802a047c2a480b515ce105428c81c9044101ae0b780350bde00541e480b502c6078c08281af007e12fc1a4818102d601ac0448257015e11c401d416f802a018c05a82ad004500ae00a80b5009e00ac0b6c2a700c5013e01a804380c60aa4011402b805602d40b180150886018c15480430692013c0114043802a018c154811f016a058c22183c902da07d40f9934500363fac04e885508524d9402680e3096e010c0938453074a065c2c4416d802a018c15480b500d2010c0a592e081a3028401d402b8732034405a801502e603941b5811f00c603fc15485ef0056008a068c16d03fa07d451082dd01a22a920b6c399016a058c00a82e302ca059c0f889d104b2018a0b3c39905de3fbc1354165a0fe0b2a0b1c65f0cb2082a068c40d01a104a609485890f42103a0aecd7f18f602f468741438d8634aa06fc5ef01bd03e62f7817302ca004c07f40df897e07240b240d18382122a063c20700c503060bd86b6816b00541c6811f0cbe002c252409f81ca0722049cbb1173e02f45db404d813e063a020c015023d009605a80250e861cec19d403b91220a0200ac041002a00a4958803b0cce110c707808902c641ec1f9800b007e013404980d1012b01bc0cc4093a31e0722026d2a523ca0afc16081f303e23fac175815d20e1010602080150076199c22180291c1e0fcc005804c80b30e6c03781f305a501362fd91e520e2061428140418052383c333803b011217ec00a92b10746110c83d83f30332079c30e806f0eb6024c042805511ee0af43ee840e807f005c0808348802b00fc0148e0f0cce00ec04483a30886058c83d82670082005400b839b012a2b9c02680c1010a00f406f861705160aac02c805c818317ec57380291c1e199c01d808907460fcc47b825d03c205c40a1404d802a005c0264095889e11bc1be804d82ce001c0e4801308f5010613380291c1e199c01d8443045900fe0148e0f0cce00ec044844320f601bc14b402982c641ec01d8667008200a40c7836b02e600fc0378051009a072421490030496120201fc03f012a12e401e409580520dac0b9818f02c6072401f818f06d617642518617018500fe014836b02e60c340c7800b0082199c01d844302c60fcc0e481e911ee00fc214824b207100fe062848f051e15bc0f0402980160104333803b0886058c83d90e70aaa154420a8029007e12e400b834b06f2001c10282a5009605ac133816f012a0ebc30e409585b211cc2b38909055e0ebc18e8182807f058c020802921ce10540058ae70a32031a014c1850082058c87384150aa2002c00a86670076110c1f98127012a06ec88880c1035600a425984730bba10fc2b3816d0b1100a60058ae70082058c87384150a321544333803b08860fcc0148491092612dc0eb803f15ce094c83f8f911fe631f41a18f92805300f414e8029032d0256005804102c6439c09381850aa2199c01d844307e6072407c8619012a06c40da819711ee00f20dac00b0082199c1f9849303c223dc01141b18c320fec0cb849303c1065e25181b50bb903e60b181c9024e061402090e70aa2002c57386670076110c83d83f3097212cc30b85dd01f208fc1fd828b02db1ddc0b640f984ce1b4406188f70eee41fc12c8a7c81d316242ee836f0fc603a2020c6670076110c1a4804108524d1407c854907d503e601d804102c603e403d8ae70a32012403289828027069c00940f98076199c2218349008210a49a284b907d503de1eb8406808303dc01d866708860d240b184151f7e06c402080c508ca072421a80130185010607b8163024e00ec3338443069203dc20a8fbf02c63fac0d880f90ade065c39083c507e6010425e41b58eee1b8a020c03b0cce03dc020803c802706ac0094041882a110c3c581b503d206ec24780410176103c22889091b1106d6573843501190106573804108de331c21b840f04f1065e573907b0cce0fcc11f83a508a6049c25e85890eee05b483f812c824f180409340f98076199c2218349082a06c4573816302160f1483d8197053203e411f823103aa077207ccae7045e03e4133803d07fe0ac430f81d88363058c20a87210cce00ec221907b000215240df844f04ce1d9c105819705321b3c129889f0ef9058e00586670076110c0d783f302c6383c0448105261e0c341a4824b01e5058e0f186670076110c0d7907b07e601c40b18429020a4c3c1868349086a092c47b80c282c7105483d807103622b9c333803b088606bc0da8349023a0e6c0b1845d047a030c194814304cd06d683d8071029a2b9c22e80c3011a12e4233826705520922046cbe1011a07320d8c667007641ec1d4842900ee001a0cbc1d7228213120c5c1b5154905b6365867f0c79059e25680fe82a7))) (q (q (ReplayFast.packedGroup 6 0x124426380330106003c1bf81750ade143c02283630606030a022c3bd08e611743959128806717c400e80b5001611cc24884c7013615bc287803320fe01140a7813f0bfa017421f85890a861c7c1dd405d81622152022c00b08e6026c019872b003a17c405a8491098e143c2b7907f06ea11743f3403380160074239803309c6026c05384910776121c1b5862702d22a944f08045073a0eac182404583422d6c472888315c500ce2f8801d016a002c2398491098e0d8c04d84870a1e2b9c01980c300e2060c1b98167073e1a5c85240338be2007405a800b08e612442638363013615bc28785fd0066189c0bc80bf029e052c08180fd027e3bcc049801b208e10fc06d805c806717c400e80b5001611cc24884c706c6026c243850f07b2046c05883730dc6150c3ce804506d605d4054856701d6030c057807102aa00cc153839f033d02be061862d00c502a62fe84df028a030a022c3bb029e011204dc5f1003a02d400584730922131c28780a9039205cc1b580e50356026c018807b087e02bc27a83cb016502fe1b780b797622edc05f8c068167023455240af89221f9405b854304e502a604d801d0be202d400584730922131c0c7803100f610fc02584f301521cac1b140a98136063c018807b00963e7204dc0070be2007405a800b08e6124426381c902e60dac07281ab01360d8c3ec87df0151026e0e4817306d603940d580c2803b002c00e409183920f2c072401d815e007408f85f1013603fc01b8091021a101c239849107e2131c06f80d6815f02440df83e88137007408f82670be2026a048c01d023e099c2f88091013717640bb8179038e17da048c01d06fe185c086401d80162b9c16485f1003a026c30b80c50a3e127c0f18433014a02440bb811701ea0e441898bda8137002c1f4401d84fe198400e4091954a02642018411012210ba047c00b081d02365718413120e2baa044c5490081021e0e2815880ff050424b813a80fb021c0be8743037101662e185d10981010602084c280af0a4c78d405387f2130a00ec1070039014601a81710851013e2f8856f0569013614e807a807f053407e8a6b173500ae05a8015005600ec01f8035009e23ca01fc0b5007600ac1028163002a0b8c01f8639009a1a1c34281fd00a6015c028811305fa051c0634051802a00ac01d803f05c601340fe805703fe081405a816300a20e940d7807e80af08141a38bd080a302d401d8163005600fc31c801505c60134029868503fe1a1c2c480630b6e038c0284053802a15142db8062809b081405a8163002a2f5447988e117d608ac0298689009a134c1ca405382c61e8c02981e305f9014e1298038809b05245f5807c807f02d401d802b040a058c00a82e3007e2f5447988e1009a014c17e81af029208ac03e4053802a00ec015803f11e602d40b182e30c7a150c03180530586012c1014053802a00ec01588e111e62f5405a820b02c60f4c068842b01120e8c22982cc809b058c1a3879d0c7900fe00a80b50076002c573816305c605b40b2812c807700ac10280b502c60b1c01f80b502c6014c044929b007600ac10280150099014e0158205002a014c1e7847080a700540158205016a058c02983cf0d59014e20f8015007600ac10280b502c6013633e843b0d3205bc11b403f807600ac10280b502c6005401a804f023e05bc34c8757046d00ee00a802b040a00ec01f80010bd211c424780a1023d00fe01f802b002a013426a8015005600fc94d867d15ce08140f1847d059e0d3c0c8404da5361bc201fc02b040a02d40b182c6807700ac10280b502c60054171803b009a00fc33e863d0d5a1fc4109404d88e20004044403f816a058c01582050076107c228816f016a058c0f4801505c641fc15e82c3044618fc12d85d700a6444427580ba80770054171907f006a047c0b784d1249e11c420c40398eca0a02015c02b00760af405a80390416058c161825b002a0b8c1158a33016a0054122824704a200d402580e108863fac028803f01ce01340a8936503de049c25b87a3032d0146221834880730164015803b057a096c2f982c3016a058c00a82e3015e00e422880510a8217bc07c8415083a00fc00d81db00a602cc04685810cf20d9c02b8ff1030a40e2046c0530a82400c47b85cf01bd014605a841f011e11440b180af002a047c552809b26ca15243c780bb00a6014438487ef002a047c9b2854915ce02d4050808c80a341fc1b3881b03c2014204dc0b5011e058c0578015023e0c3406e83c309d602ec00788f7085641fc1b3881b0142014201cc015023e0164015803b057a096c16180b502c600e4211809b0a9219ec63e4039816a058c015803b05860af412d8059015e005408f82e30bde03e401c830d207203fc2ec80571fd602ec0b084eb0cf618f400591e480af150402988f7246e41fc1b38bf08073150405a8039268a0614082808900a6015c06f81270a9216240f0891e81f306640258006815f15d4231809b0aa201ac0c7409b884610a43c7800f017501ae2cf85a303910166015803b0be62a9416180b502c600541718601013605cc223836b031e069c02c806b08c603e4211406b86d602d40b1820b17d6059437683b90ec901661b580b502c6005423f842b084600d408f80dd0dda01641238a3280b302d40478015023e48dc22887570cc6) (ReplayFast.packedGroup 6 0x1c00085190d26367a012c04b017605cc012807b00620daa012c1b7039e012c041400d843e0b240038001007a01fc01d8063001a02dc39b8087004900ee000803d00fe141c2f8803a807b0004029403b8d92022c2488ad4805b0004030806280530f2400d40218062002c03c401382e60b64009836a801300046e940078be2087c0008009004200a42478519000e0b2478a4007800217c430c8575091e14642da81e30082195406e86770f1e001c5f040298042002410f8001005200b45f0804b01ea0c84009814b039100b616882cf0a36033c066873b089630ec6b7823f091900a60008f150a32073420f803304760edc00981c8804300240008d0707ea007600084568013002410f80210caa00a40358091015e000403182bf060246e2004c21f005a0084014806b00120072016c5fb0bfe004200ec021043e195401480d900d602bc36a85f1003a1a2c000808505e605cc01683e10a3201fa016c0bb0096015415e80990732100c21785070762048a014c0210caa17c410f8001009e0394016806300521a6c8908059190a13041db837f0df6172c022803f007a004c0de402d809a00042f8802d098200ec030c2b10045013600085f1005a130420480210daa087c345805f083e14640a988bd12361d1437c802a805b087c01086550002013c07285d10b9612542488139078600b401f80458c2a0e0a01fc14b00620394026800b08724d141b2402d8002008c00983830c2a06f2010c001008200740008267008a128a00ec21f003a19dc038802d00421464000803f0bfa12443918437246201841fb836900d900fe0168071003a02fc33b8001009e00fa00ec071005a000401584c3003a018a038c02d02b501be0008015052a130a016c02100de01ac28c80010986105495082c90002047c016803d01960ac469b87331a7101be1338655014a02a400483b301ad008600080210592300c600806f070a09c432d80a50152035a037c02100020a44035c6550189008607b80f9003b01c42f8806f07ee000414a8029006e130402c8c852242172c010801d15ea039c01e801b0632004c47b814f00d61c8207cc15b00c503de00084c3002a056c151400b8e5e002a001c72f000503ce397864681130224573407f8e5e01fa028c72f00a103ae397812881d31cbc92f40e58e5e0782071c72f053d00be397802e81c31cbc29a40df844a2a9206ec72f18f9007e397801e81b71cbc09b409786a2025a06cc72f042d035e1138aa481a31cbc1ea40c782fe2a92062c72f020d02fe0e88aa4816f1cbc18940b38e5e1172058c3a1154902be39782f881531cbc37440a58e5e1b9a050c72f1b99026e397838a81271cbc22c40918e5e1aba045c72f0c450216397869481031cbc0d240718a9a2a92037c389154901b68238aa480d31cbc9bb406186b22a9202ed0b1154901161a88570807f1cbc396402186662a9200ec309154900463978406801f0f2c552400b83c20a72003c04b00f6004405d400383c206f2000c0030002078c24f851f018a2b9c34989e1130621b456a40038016000c0348045000d000e00184af001e002c0df81c9024e03940d4802100ba0e9c22a8061016e007400581bf007e003c00184af0392049c0c280e5035200842f8805d074e11541da806107ae2b9c235858904ce143c09a82a50eee09dc7ab81e5078e187a030c4070fba04c42c4405d818606fc07b400f807e003c00184af00160a8c02e81c901ca0084036806102b901b60df801d016a12741da84351d02343c72a8e8b0116191406c405d801606fc00784351b9100fe007800b037e007405a803f06f606542878069008a02146e480810141011603780f4807f000c257800b037e17c40e48127030a03940d4802107ae0abc022840701860ed416b400f8006003c0e4803e801f072c00184af0016017400782a280bb000c16c84af01ca00840d481730c02002c2f8805d008b12d4022806187ae0d8a02ec1cb023d011606183a708aa02dc074403f803a002c0df80b5093a01a410283ed086a38aa007c01d001e1274300817301ca0f5c01f86530e1d00fe1b18aa5003a02d461183411db204d41ab81e50ef63cb2007c0910a99000e0058033003a121c10d81bf0be202d4007800306fe0dec04180a50baa173c287856f073603cc0fd836720fe1012007c00b0066121c23581bf001e004405d84350185000e00580330436007405a803f073604740fd805d0006011494a85d10b96124c2c4923700c218f43bc826701860964156812a80c3196c08f4045807e002c0df821b0066047400e80b5073607ec02e848715ce11ac0308185029a01c4022806c80e3150c0498b9f18261b8c02a843d17be0854253406d803a15bc2878589026a48dc1b3907f02ad01862b7850f01ba0c342c489e115aa0d9c83f8061075a068c572405d801606fc21a403f801606fc22e801d016a17c41a48855235615bc28784951fd6002c019821b007e0a6c0c49047008b2ecc5d080c9181100fe00e85f1069221547f5800b006600fc005801d090e00cc55289e100c202d42f891ab0a1e125409f814d043613d4061837703121b8c2a180450566092421687e30119011620d92770d7500fe5528855027e030c12d82b7057200fc07d40338be201b4039827a8017026c019800b00e201a2005c09b0be2007405a800b08e6)) (q (ReplayFast.packedGroup 6 0x167c00d40078012001c00880030002003c56e801f1b49002600380010022000c2f585fb001e167c9738185003a002430b8024800f000400185eb0bf60e5c019802f016a001c56e85410b3e24d4973855d268a10fc01c8013000600440f18001001e187c99c4007800617ac01980b50022000400f8dee800700040088037001e00f2000c00d0002000c00881e31dde001c30f40038002004400181e3011e15a40069339002e0f941e9861e801b00040f1800709ad0006000802d002200d401e40098076047a000c00d00020c8c00480410031001e0768006805301d400340258366001a010c187000d007e2058006802f0f74209401187a2104a007c011000d002e05180068013000400783f1001a0c8c27a808c8003104c006832300020ee400c800907a210dc6fd81c9004a086c00f825100e60cdc934802a8003001c00683230052104c003800d086e0c8c0048017000202d41e884f5041a008451588f111d620bc48e80d3014e002c0e4821b003e052c1e191848017001c00684f5027238ac27984ab0015000602f80bd003e08342bb821b03920ef46bc80010fcd005e0068009064610dc00b805f003e083410d81c91a01005e0038413001a0f4419180d500410026209800d064600fc0038045001a119c1da8437008600246ce84ab002e0a1a004c0b900110116003800d08ce0ed421b80a7017a010c0e180178286005a021c009001a0c8c0204009801a119c27a83230826001c34583d1041a00842f1876b11d6247400486d5036500fe1e8820d1a7900a6011819b014608346b6400d805227842098007001a0f4405c83f108620ee478a403d841a3c5201dc015007634ca014c007001a06340d68006804b00a401b8024801f02c405c85d700ba056c00781110316030201dc00726663c42014c037007d009610d8077003f11bc05a81fa8033008c08640138026195c1c382c7047a00aa009c0190bd6078c2fd80250026023c01586650f96469c3c5836d09ae00a42cf900919921212009c02b1496004c1b6802901860ac416b4019803e063c001837507860c3410680130f1630441fb817302ea0b540e4815524ce128400c8015016a00f415182af0075007e1068025113e09343c58101020a042426b801f03a6072200fc23b006a00dc21b8095003d00f67bf83531e5d0096022834f0f160d1c0218105004a078c2a085a324ce17bc02d84c9094e0c7c0ce803d008e10741a44045869e0554021c3a90f1501061f883b8807f10dc01a400b8df2002a01ec773043d00ee6f3821e807303ac10f4001800203a410f40378002038c10f402f843e00040174035843e00040704033825e087a018c001084900b600088c6803f000400f821e8057087c00080da80530004068821e804f00041f740258166087a011c00102290086000868c803b087c00080a08037087c000809a802f0004040821e8027087c00080688023142c10f400d8a26087a005c747043d00263a5821e800f00045654003843e00042898aca8003004c0f1821f001a001c0008009002a000c28c800b00920a2406483248017000c00480130002003400a83b7006e130c2878059009e005a001c0090022004c000800d002a0edc01b84c30a1e32142f480590d361bec890806f009e17ec10f800708c2126455380e50016000c00e82a5268a08c400d87210576025c06f400980020034009804f0bf6087c0048021005600d424680410a1e07a453c80e502d60dac0118453004a00a404e8260804b00840118415001a004c00480350002010428781e9009e087c53c80e502d6439c1b54023802600040108009006a0034020850f03d229e4027821f00a201ea010c009001a0004009804f098601641db850f0062008400bc07b002e008c2cf810a8047004c2fd821f0002002c53c4021804200040098009076e00c400680630986143c02c8c8504b6013c2fd821f000e118424c846d00160074371934507fa0d12010c013000200241db8031001a130c2878059190a013c2fd821f000e0084230849908da039400586e30052039c1e0877c8043001c000821f001a018c00985e90982124400483b70062096c3a8802500f607cc161839900420b448684021802600040068011076e0024018807b000e018c3a881f3048a0c9c12d85e90982124401280ef00be056c10f80210b3604cc4ef883d089240142ad40218022087c4d98401015600ea004c21f001a001c000802d00562a9c28c80090512010c0af82d1048e105a00ec01d00020034009804f0bf6087c02c8021076d007600985e9043e001c00083db091d004e008800d000208342f8801d0392004c09c84c1002a12347ce401d841a087c0068001004e0054015848d0046341c019801d00cd009e10685f1043e001c0008027076e13040a58138802700340158011000207242f881390981004600680110056005400982d9090e127c01e809309520482008c013001a000426184a9093e00441eb8125076d004e006803f00de000400a8c85018e004c0008007001a022403e80390a32015c6b483bf05720072009c001000e003401f8039002a130c2878df9011204f40798639001a00fc0378001002a32140638013076e341c137801d065d00fe0068013090e127c0568173095e030c018803f043a018a01fc007000200e200dc0f1003500f604f84ae8077) (q (ReplayFast.packedGroup 1 0x8c013821103be0004007800b0042209c4158b5b1fda043c00b842100510016002800303c6260a002c0030bd600040078065000e02d400a80050062) (ReplayFast.packedGroup 0 0xc0f18983000204640014001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30675 : (runProg 6 (evenMask 217) (s30675,get4 s30675 0) p30675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4461 u26 26) u62 62) u90 90) u126 126)
  have u81 := (R (R (R (R Z4462 u26 26) u62 62) u90 90) u126 126)
  have u33 := (R (R (R (R Z4463 u26 26) u62 62) u90 90) u126 126)
  have u97 := (R (R (R (R Z4464 u26 26) u62 62) u90 90) u126 126)
  have u60 := (R (R (R (R (R Z5650 u26 26) u62 62) u90 90) u124 124) u126 126)
  have good : Claims4 f s30675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3315 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z982,Z5269,Z982,Z982⟩,⟨(R Z1673 u88 88),(R Z6470 u88 88),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7345 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3572,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1107,(R (R Z5492 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1885,Z6797,Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z7473 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3795,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1383,Z5682,Z1383,Z1383⟩,⟨Z2055,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2055,Z2055⟩,⟨Z2804,(R Z7661 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4987 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1519,(R (R Z5862 u62 62) u126 126),Z1519,Z1519⟩,⟨(R u107 Z2236 107),(R Z7108 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z2949 60),(R Z7811 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R (R Z5340 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1775,(R Z6626 u64 64),Z1775,Z1775⟩,⟨Z2486,(R Z7373 u16 16),Z2486,Z2486⟩⟩,⟨⟨(R u8 Z260 8),Z3613,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5603 u26 26) u90 90),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1953,(R Z6838 u64 64),Z1953,Z1953⟩,⟨Z2664,Z7526,Z2664,Z2664⟩⟩,⟨⟨(R u107 Z551 107),Z3831,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1410,(R (R Z5723 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2078,(R Z6965 u70 70),Z2078,Z2078⟩,⟨(R u87 Z2828 87),(R (R Z7684 u64 64) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z748 u16 16),Z5020,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1578,(R Z6028 u64 64),Z1578,Z1578⟩,⟨(R u107 Z2270 107),(R Z7162 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z5372,Z1035,Z1035⟩,⟨(R u107 Z1830 107),Z6738,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z7401,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3665,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5624 u26 26) u90 90),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z1991 u70 70),(R Z6868 u64 64),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u49 Z2694 49),(R Z7575 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z593,Z3882,Z593,Z593⟩,⟨Z1447,Z5761,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6992 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,Z7745,Z2856,Z2856⟩⟩,⟨⟨(R u78 Z815 78),Z5198,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u87 Z1607 87),(R Z6254 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2313 109),(R Z7299 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3501,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1077,(R (R Z5417 u62 62) u126 126),Z1077,Z1077⟩,⟨Z1864,(R Z6773 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R Z7430 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3741,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1293,(R (R Z5643 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2029,(R Z6904 u70 70),Z2029,Z2029⟩,⟨Z2764,(R Z7643 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z614,Z4941,Z614,Z614⟩,⟨Z1490,(R (R Z5809 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2212 43),(R Z7016 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2889 u88 88),Z7778,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R (R (R Z5245 u26 26) u62 62) u90 90) u126 126),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1630,(R Z6402 u88 88),Z1630,Z1630⟩,⟨(R u45 Z2330 45),(R Z7324 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,Z5276,Z991,Z991⟩,⟨Z1731,(R (R Z6492 u64 64) u88 88),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7356 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z199 1),Z3582,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1111,(R (R Z5590 u26 26) u90 90),Z1111,Z1111⟩,⟨Z1889,(R Z6805 u64 64),Z1889,Z1889⟩,⟨Z2626,Z7479,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z503 78),Z3813,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1388,(R (R Z5696 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2060,(R Z6937 u70 70),Z2060,Z2060⟩,⟨(R Z2812 u23 23),(R Z7668 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u78 Z709 78),Z4997,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R Z5966 u16 16),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2241 107),(R Z7114 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7833,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,(R (R Z5344 u26 26) u90 90),Z1007,Z1007⟩,⟨(R Z1781 u97 97),(R Z6713 u70 70),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2495 49),(R Z7378 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3617,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u87 Z1186 87),(R (R Z5608 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1961,Z6842,Z1961,Z1961⟩,⟨Z2673,(R Z7538 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z558 107),Z3854,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1418,(R (R Z5730 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2086,(R (R Z6970 u64 64) u70 70),Z2086,Z2086⟩,⟨(R u87 Z2832 87),(R Z7704 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z756,Z5028,Z756,Z756⟩,⟨Z1585,(R (R Z6054 u70 70) u88 88),Z1585,Z1585⟩,⟨(R u107 Z2277 107),(R Z7184 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),Z5378,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1843,Z6744,Z1843,Z1843⟩,⟨(R u49 Z2527 49),(R Z7410 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3683,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1217 8),(R (R Z5628 u26 26) u90 90),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1995 u70 70),Z6872,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2714 113),Z7597,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,⟨(R (R Z1462 u90 90) u124 124),Z5769,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2175,(R Z6997 u70 70),Z2175,Z2175⟩,⟨(R Z2865 u64 64),Z7754,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z828 u72 72),Z5207,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1611,(R (R Z6292 u16 16) u64 64),Z1611,Z1611⟩,⟨(R u109 Z2317 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3226⟩⟩,⟨⟨⟨Z161,Z3519,Z161,Z161⟩,⟨Z1095,(R (R Z5435 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1870,(R Z6777 u16 16),Z1870,Z1870⟩,⟨Z2575,Z7445,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z3760,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5649 u26 26) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2041,(R (R Z6917 u16 16) u70 70),Z2041,Z2041⟩,⟨Z2776,(R Z7647 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z618,Z4948,Z618,Z618⟩,⟨Z1497,Z5819,Z1497,Z1497⟩,⟨(R u43 Z2221 43),(R (R Z7026 u64 64) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2893,Z7784,Z2893,Z2893⟩⟩,⟨⟨(R (R Z958 u17 17) u23 23),Z5253,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6414,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z7333 u16 16) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,Z5291,Z995,Z995⟩,⟨(R Z1755 u33 33),(R Z6565 u64 64),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨Z2478,(R (R Z7361 u16 16) u64 64),Z2478,Z2478⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1115,(R (R Z5594 u26 26) u90 90),Z1115,Z1115⟩,⟨(R u109 Z1918 109),(R Z6819 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2642 60),(R Z7502 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u43 Z522 43),Z3820,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1392,(R (R Z5707 u62 62) u126 126),Z1392,Z1392⟩,⟨(R u8 Z2064 8),(R Z6946 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2817 87),(R Z7674 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z5004,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u78 Z1548 78),Z5978,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7131,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z2999,(R Z7839 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,(R (R Z5348 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u43 Z1792 43),(R Z6721 u70 70),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2506 113),(R Z7385 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3632,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1190 87),(R (R Z5613 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1967,Z6849,Z1967,Z1967⟩,⟨(R Z2678 u124 124),(R Z7563 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z579,Z3862,Z579,Z579⟩,⟨(R u60 Z1422 60),(R (R Z5741 u62 62) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2097 u72 72),(R (R Z6975 u70 70) u88 88),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2841,(R Z7726 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z774,(R (R Z5034 u62 62) u126 126),Z774,Z774⟩,⟨Z1599,(R (R Z6098 u64 64) u70 70),Z1599,Z1599⟩,⟨(R u45 Z2301 45),(R (R Z7237 u64 64) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1064 u17 17) u23 23),(R (R Z5388 u62 62) u126 126),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨Z1850,(R Z6765 u16 16),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z7417,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3708,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u8 Z1221 8),(R (R Z5633 u26 26) u90 90),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2017,(R (R Z6885 u16 16) u70 70),Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R Z7604 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z605,Z4926,Z605,Z605⟩,⟨Z1466,(R (R Z5784 u62 62) u126 126),Z1466,Z1466⟩,⟨Z2196,(R Z7003 u70 70),Z2196,Z2196⟩,⟨Z2871,(R Z7762 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z5236 u26 26) u90 90),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u87 Z1615 87),Z6312,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2322 109),(R Z7314 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z181,Z3545,Z181,Z181⟩,⟨Z1099,(R (R Z5452 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1877,Z6783,Z1877,Z1877⟩,⟨(R u49 Z2588 49),Z7453,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z463,Z3764,Z463,Z463⟩,⟨Z1360,Z5657,Z1360,Z1360⟩,⟨Z2047,(R (R Z6922 u16 16) u70 70),Z2047,Z2047⟩,⟨Z2783,(R Z7652 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z639 u14 14),Z4962,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1507,Z5831,Z1507,Z1507⟩,⟨(R u43 Z2225 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),(R Z7790 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z967 87),Z5259,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1657,Z6426,Z1657,Z1657⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7337 u16 16) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,Z5306,Z999,Z999⟩,⟨Z1770,(R Z6598 u64 64),Z1770,Z1770⟩,⟨Z2482,(R (R Z7369 u16 16) u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z237 65),Z3602,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1139,(R (R Z5599 u26 26) u90 90),Z1139,Z1139⟩,⟨(R u109 Z1931 109),(R Z6824 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2648 60),(R Z7508 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u107 Z542 107),Z3826,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1399,Z5716,Z1399,Z1399⟩,⟨(R u8 Z2068 8),(R (R Z6959 u70 70) u88 88),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2821,(R Z7679 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z5011,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1572,Z6007,Z1572,Z1572⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7146,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u43 Z3018 43),(R Z7845 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5361 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u107 Z1818 107),(R Z6727 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3641,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1194 87),(R (R Z5619 u26 26) u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1981,(R Z6855 u64 64),Z1981,Z1981⟩,⟨(R u49 Z2682 49),(R Z7571 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z589,Z3868,Z589,Z589⟩,⟨(R u60 Z1433 60),(R (R Z5748 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2101 u72 72),(R (R Z6979 u70 70) u88 88),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2847,Z7737,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z806 78),Z5050,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1603 87),Z6182,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2309 45),(R Z7293 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1070 87),(R (R Z5401 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1859,(R Z6769 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z7425 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3721,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1276 u17 17) u26 26),(R (R Z5638 u26 26) u90 90),(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2022,(R Z6893 u70 70),Z2022,Z2022⟩,⟨(R Z2756 u62 62),(R Z7617 u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z610,(R (R Z4935 u62 62) u126 126),Z610,Z610⟩,⟨Z1472,(R (R Z5794 u62 62) u126 126),Z1472,Z1472⟩,⟨Z2203,(R Z7007 u70 70),Z2203,Z2203⟩,⟨Z2878,Z7770,Z2878,Z2878⟩⟩,⟨⟨Z922,(R (R Z5240 u26 26) u90 90),Z922,Z922⟩,⟨Z1621,Z6350,Z1621,Z1621⟩,⟨(R u109 Z2326 109),(R (R Z7320 u16 16) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3241⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3555,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1103,(R (R Z5479 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1881,Z6789,Z1881,Z1881⟩,⟨(R u113 Z2603 113),Z7458,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3773,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1369,Z5662,Z1369,Z1369⟩,⟨Z2051,(R (R Z6926 u16 16) u70 70),Z2051,Z2051⟩,⟨Z2787,(R Z7656 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4982 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1514,Z5843,Z1514,Z1514⟩,⟨(R u107 Z2230 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2934 113),(R Z7795 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z972,Z5263,Z972,Z972⟩,⟨Z1664,Z6442,Z1664,Z1664⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7341 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3316 u124 124) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z986 u81 81),Z5270,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1675 u88 88),(R Z6472 u88 88),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨Z2435,(R Z7353 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R Z193 u72 72),Z3575,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1108,(R (R Z5587 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1886,Z6800,Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z7474,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3800,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1384,(R (R Z5685 u62 62) u126 126),Z1384,Z1384⟩,⟨(R u8 Z2056 8),(R Z6932 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2809 u23 23),(R Z7663 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z4989 u26 26) u62 62) u90 90) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1521,(R (R Z5864 u62 62) u126 126),Z1521,Z1521⟩,⟨(R u107 Z2238 107),(R Z7109 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u60 Z2960 60),(R Z7816 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z5341 u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z1778 u97 97),(R Z6650 u64 64),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2490 49),(R Z7374 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3614,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1146 u70 70),(R (R Z5604 u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1955,Z6839,Z1955,Z1955⟩,⟨Z2666,Z7527,Z2666,Z2666⟩⟩,⟨⟨(R u107 Z554 107),Z3845,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1411,Z5724,Z1411,Z1411⟩,⟨Z2080,(R Z6966 u70 70),Z2080,Z2080⟩,⟨(R u87 Z2829 87),(R (R Z7686 u64 64) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z749 u16 16),Z5023,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1579,(R Z6050 u70 70),Z1579,Z1579⟩,⟨(R u107 Z2272 107),(R Z7169 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3445,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),Z5373,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1833 u97 97),Z6739,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u49 Z2524 49),Z7402,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3672,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5625 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z1992 u70 70),Z6869,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2708 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z594,Z3883,Z594,Z594⟩,⟨Z1456,Z5763,Z1456,Z1456⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6993 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,(R Z7747 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z816 78),Z5199,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1608,(R Z6260 u16 16),Z1608,Z1608⟩,⟨(R u109 Z2314 109),(R Z7301 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3503,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1082 87),(R (R Z5431 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1866,(R Z6774 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z7431 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,(R (R (R (R Z5645 u26 26) u62 62) u90 90) u126 126),Z1296,Z1296⟩,⟨Z2032,(R (R Z6905 u70 70) u88 88),Z2032,Z2032⟩,⟨Z2770,(R Z7644 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z615,Z4942,Z615,Z615⟩,⟨Z1491,(R (R Z5812 u62 62) u126 126),Z1491,Z1491⟩,⟨(R u43 Z2213 43),(R Z7018 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u88 88),(R Z7781 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5246 u26 26) u90 90),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1636,(R Z6404 u88 88),Z1636,Z1636⟩,⟨(R u45 Z2331 45),(R Z7326 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3322,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z992,Z5281,Z992,Z992⟩,⟨Z1742,(R Z6530 u64 64),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7357 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3585,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,(R (R Z5591 u26 26) u90 90),Z1112,Z1112⟩,⟨Z1890,(R Z6806 u88 88),Z1890,Z1890⟩,⟨Z2628,(R Z7482 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z509 u90 90),Z3816,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1389,(R (R Z5700 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2061,(R Z6940 u70 70),Z2061,Z2061⟩,⟨(R Z2813 u23 23),(R Z7669 u88 88),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u78 Z710 78),Z4998,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R Z5968 u16 16),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨Z2242,(R (R Z7117 u64 64) u88 88),Z2242,Z2242⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7834,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1008,(R (R Z5345 u26 26) u90 90),Z1008,Z1008⟩,⟨(R Z1782 u97 97),(R (R Z6715 u16 16) u70 70),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2496 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3618,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u87 Z1187 87),(R (R Z5609 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1962,Z6843,Z1962,Z1962⟩,⟨(R Z2675 u124 124),Z7552,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z559,Z3858,Z559,Z559⟩,⟨Z1419,Z5731,Z1419,Z1419⟩,⟨Z2087,(R (R Z6971 u70 70) u88 88),Z2087,Z2087⟩,⟨(R u87 Z2833 87),(R Z7711 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z758,Z5029,Z758,Z758⟩,⟨Z1588,(R (R Z6056 u70 70) u88 88),Z1588,Z1588⟩,⟨(R u45 Z2298 45),(R Z7215 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z5381,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1844,(R Z6747 u64 64),Z1844,Z1844⟩,⟨(R u49 Z2528 49),(R Z7411 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3684,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1218 8),(R (R (R (R Z5630 u26 26) u62 62) u90 90) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1996,(R Z6873 u64 64),Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z7599,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z602,Z4921,Z602,Z602⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5772 u62 62) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2176,(R (R Z7000 u64 64) u70 70),Z2176,Z2176⟩,⟨(R Z2866 u64 64),Z7755,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5209 u26 26) u90 90),Z883,Z883⟩,⟨(R u87 Z1612 87),Z6296,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2319 109),(R (R Z7308 u16 16) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z175,Z3521,Z175,Z175⟩,⟨Z1096,(R (R Z5439 u26 26) u90 90),Z1096,Z1096⟩,⟨Z1873,(R (R Z6778 u16 16) u64 64),Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z7447,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3761,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (R (R Z5652 u26 26) u62 62) u90 90) u126 126),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2043,(R (R Z6918 u16 16) u70 70),Z2043,Z2043⟩,⟨Z2779,(R Z7648 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4950 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1500,(R (R Z5821 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u43 Z2222 43),(R Z7032 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2898 49),(R Z7786 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5256 u62 62) u126 126),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6416,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7334 u16 16) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,(R (R Z5296 u62 62) u126 126),Z996,Z996⟩,⟨(R Z1756 u33 33),(R Z6566 u64 64),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨Z2479,(R Z7362 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u65 Z231 65),Z3598,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1126,(R (R (R (R Z5596 u26 26) u62 62) u90 90) u126 126),Z1126,Z1126⟩,⟨(R u109 Z1924 109),(R Z6820 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2645 60),(R Z7503 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u43 Z525 43),Z3821,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1393,Z5709,Z1393,Z1393⟩,⟨(R u8 Z2065 8),(R (R Z6947 u70 70) u88 88),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2818,(R Z7675 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z720 78),Z5007,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u78 Z1553 78),(R Z5984 u88 88),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2247 43),Z7139,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7841 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,(R (R (R (R Z5350 u26 26) u62 62) u90 90) u126 126),Z1019,Z1019⟩,⟨(R u43 Z1801 43),(R Z6722 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2507 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3633,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1191 87),(R (R (R (R Z5615 u26 26) u62 62) u90 90) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1970,Z6850,Z1970,Z1970⟩,⟨(R Z2679 u124 124),(R Z7568 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z3863,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1423 60),Z5743,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2098 u72 72),(R (R Z6976 u70 70) u88 88),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2843,(R Z7731 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z775,(R (R Z5040 u62 62) u126 126),Z775,Z775⟩,⟨(R u87 Z1600 87),(R (R Z6100 u64 64) u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2306 45),Z7261,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1065 u17 17) u23 23),Z5389,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1853,(R Z6766 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z7419,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3712,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1223 u23 23),(R (R Z5634 u26 26) u90 90),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2018,(R Z6886 u70 70),Z2018,Z2018⟩,⟨(R u113 Z2726 113),Z7608,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z607,Z4927,Z607,Z607⟩,⟨Z1467,(R (R Z5788 u62 62) u126 126),Z1467,Z1467⟩,⟨Z2197,(R Z7004 u70 70),Z2197,Z2197⟩,⟨Z2872,Z7763,Z2872,Z2872⟩⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z5237 u26 26) u90 90),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R u87 Z1616 87),Z6314,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2323 109),(R Z7315 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3237⟩⟩,⟨⟨⟨Z182,Z3546,Z182,Z182⟩,⟨Z1100,Z5473,Z1100,Z1100⟩,⟨Z1878,Z6784,Z1878,Z1878⟩,⟨(R u49 Z2590 49),Z7455,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z474,Z3765,Z474,Z474⟩,⟨Z1361,Z5658,Z1361,Z1361⟩,⟨Z2048,(R (R Z6923 u16 16) u70 70),Z2048,Z2048⟩,⟨(R Z2784 u126 126),(R Z7653 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4979 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1509,(R (R Z5833 u62 62) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2226 107),(R Z7058 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7791,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z968 87),Z5260,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1658,Z6430,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7338 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3339,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1000,(R (R Z5308 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1771,(R Z6599 u64 64),Z1771,Z1771⟩,⟨Z2483,(R Z7370 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z239 65),Z3608,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5600 u26 26) u90 90),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1939 u97 97),(R Z6825 u88 88),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2651,(R (R Z7511 u64 64) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z545 107),Z3828,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1407,Z5717,Z1407,Z1407⟩,⟨(R u8 Z2069 8),(R Z6961 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2822 87),(R (R Z7681 u64 64) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z724,Z5012,Z724,Z724⟩,⟨Z1573,Z6008,Z1573,Z1573⟩,⟨(R u43 Z2251 43),(R Z7151 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3037 107),(R Z7847 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,Z5363,Z1029,Z1029⟩,⟨(R u107 Z1819 107),(R (R Z6730 u64 64) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),(R Z7392 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3653,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5620 u26 26) u90 90),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1983,Z6857,Z1983,Z1983⟩,⟨(R u49 Z2688 49),(R Z7572 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z590 u16 16),Z3875,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1434 u26 26),(R (R Z5752 u62 62) u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6980 u70 70) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,(R Z7740 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z5052 u62 62) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1604,(R Z6242 u16 16),Z1604,Z1604⟩,⟨(R u45 Z2310 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1071 87),(R (R Z5406 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1860,(R Z6770 u16 16),Z1860,Z1860⟩,⟨(R u113 Z2552 113),(R Z7426 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3722,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R Z5639 u26 26) u90 90),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2023,(R Z6895 u70 70),Z2023,Z2023⟩,⟨Z2757,Z7619,Z2757,Z2757⟩⟩,⟨⟨Z611,Z4936,Z611,Z611⟩,⟨Z1473,Z5798,Z1473,Z1473⟩,⟨Z2204,(R (R Z7008 u64 64) u70 70),Z2204,Z2204⟩,⟨Z2880,Z7772,Z2880,Z2880⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5241 u26 26) u90 90),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1625,(R Z6356 u88 88),Z1625,Z1625⟩,⟨(R u109 Z2327 109),(R Z7321 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3242⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3557,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1104,Z5481,Z1104,Z1104⟩,⟨Z1882,(R Z6792 u64 64),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R Z7460 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3774,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1371,Z5664,Z1371,Z1371⟩,⟨Z2052,(R (R Z6927 u16 16) u70 70),Z2052,Z2052⟩,⟨Z2790,(R Z7657 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4983 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1515,(R (R Z5848 u62 62) u126 126),Z1515,Z1515⟩,⟨(R u107 Z2232 107),(R Z7070 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),(R Z7796 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5266 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1667,(R Z6456 u88 88),Z1667,Z1667⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z5272,Z989,Z989⟩,⟨(R Z1676 u88 88),(R Z6476 u88 88),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R Z2456 u64 64),(R Z7354 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3578,Z194,Z194⟩,⟨Z1109,(R (R Z5588 u26 26) u90 90),Z1109,Z1109⟩,⟨Z1887,Z6801,Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z7475,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3810,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1385,Z5689,Z1385,Z1385⟩,⟨(R u8 Z2058 8),(R Z6933 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2810 u23 23),(R (R Z7666 u64 64) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4990 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5868 u62 62) u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2239 107),(R Z7112 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7817 u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R (R Z5342 u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z1779 u97 97),(R Z6672 u64 64),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2491 49),(R Z7375 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3615,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R (R (R Z5606 u26 26) u62 62) u90 90) u126 126),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1956,Z6840,Z1956,Z1956⟩,⟨Z2667,Z7534,Z2667,Z2667⟩⟩,⟨⟨(R u107 Z556 107),Z3847,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,Z5725,Z1412,Z1412⟩,⟨Z2081,(R Z6967 u70 70),Z2081,Z2081⟩,⟨Z2830,(R (R Z7687 u64 64) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z750,Z5025,Z750,Z750⟩,⟨Z1582,(R Z6052 u70 70),Z1582,Z1582⟩,⟨(R u107 Z2273 107),(R Z7174 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z5374,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1837,Z6740,Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z7405,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3680,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u8 Z1213 8),(R (R Z5626 u26 26) u90 90),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1993 u70 70),Z6870,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2712 113),(R Z7587 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z596,Z3884,Z596,Z596⟩,⟨(R Z1460 u90 90),(R (R Z5766 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6995 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),Z7749,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z819 78),Z5204,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1609 87),(R Z6278 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2315 109),(R Z7302 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3506,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1083 87),(R (R Z5432 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1867,(R Z6775 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3758,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,(R (R Z5646 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2035,(R Z6908 u70 70),Z2035,Z2035⟩,⟨Z2772,(R Z7645 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z616,Z4943,Z616,Z616⟩,⟨Z1493,(R (R Z5816 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u43 Z2214 43),(R Z7022 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u88 88),Z7782,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z936,Z5247,Z936,Z936⟩,⟨(R (R Z1648 u16 16) u64 64),Z6406,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R Z7328 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3323,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z993,(R (R Z5283 u62 62) u126 126),Z993,Z993⟩,⟨Z1749,Z6537,Z1749,Z1749⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7358 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1113,(R (R Z5592 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u45 Z1892 45),Z6809,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2636 60),(R Z7485 u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,⟨Z1390,Z5701,Z1390,Z1390⟩,⟨(R u8 Z2062 8),(R Z6942 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2815,(R (R Z7672 u64 64) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z5000 u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5972,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2243 43),(R Z7127 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7836 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R (R Z5346 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1784,(R Z6718 u70 70),Z1784,Z1784⟩,⟨(R u49 Z2499 49),(R Z7383 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3619,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),(R (R Z5610 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1964,Z6844,Z1964,Z1964⟩,⟨(R Z2676 u124 124),(R Z7556 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨(R u60 Z1420 60),Z5734,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2089,(R (R Z6972 u70 70) u88 88),Z2089,Z2089⟩,⟨Z2834,(R Z7717 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z772,Z5031,Z772,Z772⟩,⟨Z1591,(R Z6066 u70 70),Z1591,Z1591⟩,⟨(R u45 Z2299 45),(R Z7229 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5382,Z1042,Z1042⟩,⟨Z1847,Z6758,Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z7414,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3686,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1219,(R (R Z5631 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2006,(R Z6877 u64 64),Z2006,Z2006⟩,⟨(R u113 Z2719 113),Z7600,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z603,(R (R Z4924 u26 26) u90 90),Z603,Z603⟩,⟨(R Z1464 u124 124),Z5773,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2177,(R Z7001 u70 70),Z2177,Z2177⟩,⟨Z2868,Z7756,Z2868,Z2868⟩⟩,⟨⟨(R (R Z904 u17 17) u26 26),Z5218,(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R u87 Z1613 87),Z6298,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2320 109),(R Z7310 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z176,Z3522,Z176,Z176⟩,⟨Z1097,(R (R (R (R Z5441 u26 26) u62 62) u90 90) u126 126),Z1097,Z1097⟩,⟨Z1875,Z6779,Z1875,Z1875⟩,⟨(R u49 Z2578 49),Z7448,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,Z3762,Z455,Z455⟩,⟨(R (R Z1305 u81 81) u90 90),Z5653,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2044,(R (R Z6919 u16 16) u70 70),Z2044,Z2044⟩,⟨(R Z2781 u126 126),(R Z7649 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4951,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1503,Z5828,Z1503,Z1503⟩,⟨(R u43 Z2223 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),Z7787,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z960 u17 17),Z5257,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1652,Z6418,Z1652,Z1652⟩,⟨(R u109 Z2360 109),(R (R Z7335 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z5302,Z997,Z997⟩,⟨Z1768,Z6578,Z1768,Z1768⟩,⟨Z2480,(R Z7364 u16 16),Z2480,Z2480⟩⟩,⟨⟨(R u65 Z232 65),Z3599,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,(R (R Z5597 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u109 Z1925 109),(R Z6822 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2646 60),(R Z7506 u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u43 Z530 43),Z3823,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1394,Z5712,Z1394,Z1394⟩,⟨Z2066,(R Z6950 u70 70),Z2066,Z2066⟩,⟨Z2819,(R (R Z7677 u64 64) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z5008,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u78 Z1559 78),Z6005,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7141,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7842 u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5351 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u43 Z1802 43),(R Z6723 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2508 113),(R Z7388 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z344,Z3635,Z344,Z344⟩,⟨(R u87 Z1192 87),(R (R Z5616 u26 26) u90 90),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1972,Z6851,Z1972,Z1972⟩,⟨(R Z2680 u124 124),(R Z7569 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z3864,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z5745 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2099 u72 72),(R (R Z6977 u70 70) u88 88),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2844,Z7733,Z2844,Z2844⟩⟩,⟨⟨Z776,Z5042,Z776,Z776⟩,⟨Z1601,Z6118,Z1601,Z1601⟩,⟨(R u45 Z2307 45),(R Z7264 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1067 u17 17),Z5392,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1856,(R (R Z6767 u16 16) u88 88),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R Z7422 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3716,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1254,(R (R (R (R Z5636 u26 26) u62 62) u90 90) u126 126),Z1254,Z1254⟩,⟨Z2020,(R (R Z6889 u70 70) u88 88),Z2020,Z2020⟩,⟨Z2734,(R Z7611 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z608,Z4928,Z608,Z608⟩,⟨Z1468,Z5789,Z1468,Z1468⟩,⟨Z2201,(R Z7005 u70 70),Z2201,Z2201⟩,⟨Z2874,(R Z7765 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z5238 u26 26) u90 90),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨Z1617,Z6332,Z1617,Z1617⟩,⟨(R u109 Z2324 109),(R Z7316 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3238⟩⟩,⟨⟨⟨Z183,Z3551,Z183,Z183⟩,⟨Z1101,Z5474,Z1101,Z1101⟩,⟨Z1879,Z6787,Z1879,Z1879⟩,⟨(R u49 Z2591 49),Z7456,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3767,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1362,Z5659,Z1362,Z1362⟩,⟨Z2049,(R (R Z6924 u16 16) u70 70),Z2049,Z2049⟩,⟨(R Z2785 u126 126),(R Z7654 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4980 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1510,(R (R Z5837 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u107 Z2228 107),(R Z7062 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),Z7792,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z969 87),Z5261,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1661,Z6434,Z1661,Z1661⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7339 u16 16) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨Z35,Z3341,Z35,Z35⟩,⟨Z1001,(R (R Z5312 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1772,(R Z6600 u64 64),Z1772,Z1772⟩,⟨Z2484,(R Z7371 u16 16),Z2484,Z2484⟩⟩,⟨⟨(R Z244 u70 70),Z3609,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1143 u88 88),(R (R Z5601 u26 26) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,(R (R Z6828 u64 64) u88 88),Z1943,Z1943⟩,⟨Z2660,Z7522,Z2660,Z2660⟩⟩,⟨⟨(R u107 Z547 107),Z3829,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1408,Z5720,Z1408,Z1408⟩,⟨Z2076,(R Z6962 u70 70),Z2076,Z2076⟩,⟨(R u87 Z2823 87),(R Z7682 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z746 u16 16),Z5013,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1575,(R Z6025 u64 64),Z1575,Z1575⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7157 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u107 Z3041 107),(R Z7850 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3436,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1030,Z5369,Z1030,Z1030⟩,⟨(R u107 Z1827 107),(R Z6732 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7397 u16 16) u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3654,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5621 u26 26) u90 90),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1986,(R Z6862 u64 64),Z1986,Z1986⟩,⟨(R u49 Z2692 49),(R Z7573 u88 88),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z591 u16 16),Z3880,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1444,Z5753,Z1444,Z1444⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,Z7742,Z2852,Z2852⟩⟩,⟨⟨Z809,(R (R Z5056 u62 62) u126 126),Z809,Z809⟩,⟨Z1605,(R Z6244 u16 16),Z1605,Z1605⟩,⟨(R u45 Z2311 45),(R Z7297 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z139,Z3498,Z139,Z139⟩,⟨(R u87 Z1072 87),(R (R Z5410 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1862,(R Z6771 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2553 113),(R Z7428 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1279 u17 17) u26 26),(R (R (R (R Z5641 u26 26) u62 62) u90 90) u126 126),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2026,(R Z6897 u70 70),Z2026,Z2026⟩,⟨(R Z2759 u62 62),(R Z7622 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z612,(R (R Z4939 u26 26) u90 90),Z612,Z612⟩,⟨Z1477,(R (R Z5800 u62 62) u126 126),Z1477,Z1477⟩,⟨Z2205,(R Z7010 u70 70),Z2205,Z2205⟩,⟨Z2883,(R Z7775 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5242 u26 26) u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1626,Z6384,Z1626,Z1626⟩,⟨(R u109 Z2328 109),(R Z7322 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3244⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3559,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1105,Z5483,Z1105,Z1105⟩,⟨Z1883,(R Z6794 u88 88),Z1883,Z1883⟩,⟨(R u113 Z2605 113),Z7464,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3793,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1374,Z5671,Z1374,Z1374⟩,⟨(R u8 Z2053 8),(R (R Z6928 u16 16) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2795,(R Z7658 u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4984 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1516,(R (R Z5852 u62 62) u126 126),Z1516,Z1516⟩,⟨(R u107 Z2233 107),Z7078,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,Z7799,Z2942,Z2942⟩⟩,⟨⟨(R u87 Z980 87),Z5267,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1670,(R Z6458 u88 88),Z1670,Z1670⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7343 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R (R Z5275 u62 62) u126 126),Z990,Z990⟩,⟨(R Z1677 u88 88),(R (R Z6490 u64 64) u88 88),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R Z2457 u16 16),(R Z7355 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3581,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1110,(R (R Z5589 u26 26) u90 90),Z1110,Z1110⟩,⟨Z1888,Z6802,Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z7478 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,Z3811,Z500,Z500⟩,⟨Z1387,(R (R Z5691 u62 62) u126 126),Z1387,Z1387⟩,⟨(R u8 Z2059 8),(R (R Z6934 u70 70) u88 88),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2811 u23 23),(R Z7667 u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u78 Z703 78),Z4994,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R Z5871 u62 62) u126 126),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u107 Z2240 107),(R Z7113 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7822 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R (R Z5343 u26 26) u90 90),Z1006,Z1006⟩,⟨(R Z1780 u97 97),(R Z6688 u64 64),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2492 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z300,Z3616,Z300,Z300⟩,⟨(R u87 Z1185 87),(R (R Z5607 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1959,Z6841,Z1959,Z1959⟩,⟨Z2670,Z7535,Z2670,Z2670⟩⟩,⟨⟨(R u107 Z557 107),Z3848,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1413,Z5727,Z1413,Z1413⟩,⟨Z2083,(R Z6968 u70 70),Z2083,Z2083⟩,⟨(R u87 Z2831 87),Z7689,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z755,(R (R Z5027 u62 62) u126 126),Z755,Z755⟩,⟨Z1584,(R (R Z6053 u70 70) u88 88),Z1584,Z1584⟩,⟨(R u107 Z2275 107),(R (R Z7176 u16 16) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),Z5377,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1840,Z6742,Z1840,Z1840⟩,⟨(R u49 Z2526 49),Z7406,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3682,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),(R (R Z5627 u26 26) u90 90),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1994 u70 70),Z6871,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2713 113),Z7593,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z597,Z3885,Z597,Z597⟩,⟨(R (R Z1461 u90 90) u124 124),Z5767,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2155,(R Z6996 u70 70),Z2155,Z2155⟩,⟨(R Z2864 u64 64),(R Z7753 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z822,(R (R Z5206 u62 62) u126 126),Z822,Z822⟩,⟨Z1610,(R Z6286 u16 16),Z1610,Z1610⟩,⟨(R u109 Z2316 109),(R Z7303 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3517,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1093 u81 81),(R (R Z5433 u26 26) u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1869,(R Z6776 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z7444,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (R (R Z5648 u26 26) u62 62) u90 90) u126 126),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2038,(R Z6913 u70 70),Z2038,Z2038⟩,⟨Z2773,(R Z7646 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z617,Z4944,Z617,Z617⟩,⟨Z1494,Z5818,Z1494,Z1494⟩,⟨(R u43 Z2218 43),(R Z7023 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2892 u88 88),Z7783,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z5248,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6410,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z7332 u16 16) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z994,Z5284,Z994,Z994⟩,⟨(R Z1754 u33 33),Z6552,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨Z2477,(R Z7359 u16 16),Z2477,Z2477⟩⟩,⟨⟨(R u1 Z206 1),Z3591,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,(R (R Z5593 u26 26) u90 90),Z1114,Z1114⟩,⟨(R Z1913 u33 33),Z6812,(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨Z2640,(R Z7489 u88 88),Z2640,Z2640⟩⟩,⟨⟨(R u43 Z519 43),Z3818,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1391,(R (R Z5703 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2063,(R (R Z6945 u64 64) u70 70),Z2063,Z2063⟩,⟨Z2816,(R Z7673 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z5002,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1547,Z5976,Z1547,Z1547⟩,⟨(R u43 Z2244 43),Z7129,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7837,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1017,(R (R Z5347 u26 26) u90 90),Z1017,Z1017⟩,⟨(R u43 Z1789 43),(R (R Z6719 u70 70) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7384 u16 16),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z341,Z3620,Z341,Z341⟩,⟨(R u87 Z1189 87),(R (R Z5612 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1965,(R Z6847 u64 64),Z1965,Z1965⟩,⟨Z2677,(R Z7560 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z573,Z3861,Z573,Z573⟩,⟨Z1421,(R (R Z5736 u62 62) u126 126),Z1421,Z1421⟩,⟨Z2092,(R (R Z6973 u70 70) u88 88),Z2092,Z2092⟩,⟨Z2840,(R Z7722 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z773,Z5032,Z773,Z773⟩,⟨(R Z1594 u23 23),(R Z6068 u70 70),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2300 45),(R Z7234 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1063 u17 17) u23 23),Z5384,(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1849,(R Z6764 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z7415,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3688,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u8 Z1220 8),(R (R Z5632 u26 26) u90 90),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2012,(R Z6880 u64 64),Z2012,Z2012⟩,⟨(R u113 Z2720 113),Z7601,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z604,Z4925,Z604,Z604⟩,⟨(R (R Z1465 u90 90) u124 124),Z5782,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2178,(R Z7002 u70 70),Z2178,Z2178⟩,⟨Z2869,Z7759,Z2869,Z2869⟩⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R Z5235 u26 26) u90 90),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨Z1614,(R Z6304 u88 88),Z1614,Z1614⟩,⟨(R u109 Z2321 109),(R Z7313 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z177,Z3525,Z177,Z177⟩,⟨Z1098,(R (R Z5442 u26 26) u90 90),Z1098,Z1098⟩,⟨Z1876,(R Z6781 u88 88),Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R Z7452 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨(R Z1306 u81 81),Z5655,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2046,(R (R (R Z6920 u16 16) u70 70) u88 88),Z2046,Z2046⟩,⟨(R Z2782 u126 126),(R (R Z7651 u64 64) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4953 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1506,(R (R Z5830 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u43 Z2224 43),(R (R Z7035 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2908 49),Z7788,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z962 u17 17) u23 23),Z5258,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨Z1655,Z6422,Z1655,Z1655⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7336 u16 16) u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R Z5305 u62 62) u126 126),Z998,Z998⟩,⟨Z1769,(R Z6597 u64 64),Z1769,Z1769⟩,⟨Z2481,(R Z7366 u16 16),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z233 65),Z3601,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1130,(R (R Z5598 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u109 Z1930 109),(R Z6823 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,(R Z7507 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z531 43),Z3825,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,(R (R Z5715 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u8 Z2067 8),(R Z6955 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2820 87),(R Z7678 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5010 u62 62) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6006,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2249 43),(R Z7144 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3011 43),Z7843,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z5353,Z1024,Z1024⟩,⟨(R u107 Z1815 107),(R Z6725 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R Z7389 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3639,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1193 87),(R (R Z5618 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1975,Z6852,Z1975,Z1975⟩,⟨Z2681,(R Z7570 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z588 u16 16),Z3866,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1432 60),Z5746,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2100 u72 72),(R (R Z6978 u70 70) u88 88),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2846,Z7736,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z5049 u62 62) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1602,(R Z6166 u64 64),Z1602,Z1602⟩,⟨(R u45 Z2308 45),(R Z7271 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5395 u62 62) u126 126),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1858,(R Z6768 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2550 113),(R Z7424 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3719,Z406,Z406⟩,⟨(R (R Z1275 u17 17) u26 26),(R (R Z5637 u26 26) u90 90),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2021,(R Z6892 u70 70),Z2021,Z2021⟩,⟨Z2750,Z7614,Z2750,Z2750⟩⟩,⟨⟨Z609,Z4932,Z609,Z609⟩,⟨Z1471,Z5792,Z1471,Z1471⟩,⟨Z2202,(R Z7006 u70 70),Z2202,Z2202⟩,⟨Z2877,(R Z7767 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z921,(R (R Z5239 u26 26) u90 90),Z921,Z921⟩,⟨(R u87 Z1618 87),(R Z6348 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2325 109),(R Z7317 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3239⟩⟩,⟨⟨⟨Z187,Z3553,Z187,Z187⟩,⟨Z1102,Z5476,Z1102,Z1102⟩,⟨Z1880,Z6788,Z1880,Z1880⟩,⟨(R u113 Z2602 113),Z7457,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3769,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1365,(R (R Z5661 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2050,(R (R Z6925 u16 16) u70 70),Z2050,Z2050⟩,⟨(R Z2786 u126 126),(R Z7655 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4981 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1513,(R (R Z5841 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2229 107),(R Z7063 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2930 113),(R Z7793 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z971,Z5262,Z971,Z971⟩,⟨Z1663,Z6438,Z1663,Z1663⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7340 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3372,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R (R Z5314 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1774,Z6606,Z1774,Z1774⟩,⟨Z2485,(R Z7372 u16 16),Z2485,Z2485⟩⟩,⟨⟨(R u8 Z251 8),Z3610,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z5602 u26 26) u90 90),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1950,Z6833,Z1950,Z1950⟩,⟨Z2661,Z7525,Z2661,Z2661⟩⟩,⟨⟨(R u107 Z548 107),Z3830,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1409,Z5721,Z1409,Z1409⟩,⟨Z2077,(R Z6964 u70 70),Z2077,Z2077⟩,⟨Z2827,(R Z7683 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R Z747 u16 16),Z5016,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,(R Z6026 u64 64),Z1576,Z1576⟩,⟨(R u107 Z2269 107),Z7158,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨Z1031,(R (R Z5371 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u107 Z1828 107),(R Z6736 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z7399 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z356 8),Z3656,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R (R Z5623 u26 26) u62 62) u90 90) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1990,Z6863,Z1990,Z1990⟩,⟨(R u49 Z2693 49),(R Z7574 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z592,Z3881,Z592,Z592⟩,⟨Z1445,Z5760,Z1445,Z1445⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6991 u64 64) u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,Z7743,Z2853,Z2853⟩⟩,⟨⟨Z810,(R (R Z5195 u26 26) u90 90),Z810,Z810⟩,⟨(R u87 Z1606 87),(R (R Z6246 u16 16) u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2312 45),(R Z7298 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z1076,(R (R Z5413 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1863,(R Z6772 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2554 113),(R Z7429 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3735,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1292,(R (R Z5642 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2028,(R (R Z6900 u64 64) u70 70),Z2028,Z2028⟩,⟨Z2763,(R (R Z7642 u64 64) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z613,Z4940,Z613,Z613⟩,⟨Z1489,(R (R Z5805 u62 62) u126 126),Z1489,Z1489⟩,⟨Z2206,(R (R Z7015 u64 64) u70 70),Z2206,Z2206⟩,⟨(R Z2888 u88 88),Z7777,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5243 u26 26) u90 90),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1627,(R Z6398 u64 64),Z1627,Z1627⟩,⟨Z2329,(R Z7323 u16 16),Z2329,Z2329⟩,Z3246⟩⟩,⟨⟨⟨Z191,Z3560,Z191,Z191⟩,⟨Z1106,Z5489,Z1106,Z1106⟩,⟨Z1884,Z6796,Z1884,Z1884⟩,⟨(R u113 Z2612 113),(R Z7467 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z489,Z3794,Z489,Z489⟩,⟨Z1375,(R (R Z5678 u62 62) u126 126),Z1375,Z1375⟩,⟨Z2054,(R (R Z6929 u16 16) u70 70),Z2054,Z2054⟩,⟨Z2801,(R (R Z7659 u64 64) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4986 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1517,(R (R Z5858 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u107 Z2234 107),(R Z7081 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R Z7807 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z981 87),Z5268,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1672 u88 88),(R Z6460 u88 88),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7344 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3314 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30675 ok30675)
