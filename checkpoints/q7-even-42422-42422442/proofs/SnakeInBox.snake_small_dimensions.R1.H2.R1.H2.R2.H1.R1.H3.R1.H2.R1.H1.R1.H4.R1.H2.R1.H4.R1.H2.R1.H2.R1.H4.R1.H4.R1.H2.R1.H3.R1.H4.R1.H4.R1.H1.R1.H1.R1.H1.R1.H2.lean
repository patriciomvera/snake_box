import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s41983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672658419804) (lf 855758700152324104) (lf 57349)) (node (lf 10994736881380318601250) (lf 13825761358) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8657575985) (lf 900803493189976088) (lf 8657575985) (lf 8657575985)) (node (lf 8657838161) (lf 9150593966940080570422) (lf 8657838161) (lf 8657838161))) (node (node (lf 900803497552822404) (lf 3162383) (lf 8707718976887310499876) (lf 900803497552822404)) (node (lf 105015105904783) (lf 138551552737404) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912455598217) (lf 900814494077878302) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1044957718224109576) (lf 16577847527) (lf 16577847527))) (node (node (lf 14295441557) (lf 3260741) (lf 8707800048277673082928) (lf 14295441557)) (node (lf 65424767508519) (lf 102264782405656) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535523156041) (lf 1116988373152940072) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 1004403883382341674) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8191210140077751713934) (lf 3457393) (lf 8781587035567761784900) (lf 8191210140077751713934)) (node (lf 105015911211163) (lf 116560447045686) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1117004869317623884) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 116012436029500) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1335435) (lf 1720445434587889726) (lf 9002947931467330224136) (lf 1335435)) (node (lf 97318390292645) (lf 16912449603) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630403) (lf 7084333434206809341976) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 9298077853035035983936) (lf 1990885) (lf 1990885))) (node (node (lf 1417355) (lf 3227941) (lf 1044926379994873894) (lf 1417355)) (node (lf 62126769446959) (lf 1116999922186387510) (lf 62126769446959) (lf 62126769446959)) (node (lf 5167996939) (lf 7084369466302363254814) (lf 5167996939) (lf 5167996939)) (node (lf 108807751488355205353373736) (lf 1044957718626762766) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12282159251) (lf 3457359) (lf 1044936275599523896) (lf 12282159251)) (node (lf 105015642841239) (lf 109961766567966) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322191048) (lf 1008911876090232872) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946281) (lf 950357389721616432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1315073083908046852) (lf 3219847) (lf 9445831974898843418734) (lf 1315073083908046852)) (node (lf 4362592311) (lf 113262583201856) (lf 4362592311) (lf 4362592311)) (node (lf 16711950553) (lf 6863008546213539004462) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 1099000917376532542) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1613957) (lf 70926889590849) (lf 1062927584633257998) (lf 1613957)) (node (lf 34637904994343) (lf 878301993499017246) (lf 34637904994343) (lf 34637904994343)) (node (lf 8412670170696942895236) (lf 8264979098121896673304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1008918474234003532) (lf 7852597349) (lf 7852597349))) (node (node (lf 113811198697607) (lf 3178801) (lf 8707691958588081111082) (lf 113811198697607)) (node (lf 11289668611578869858322) (lf 1135012670153392192) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 130306155323595) (lf 7527136360068471586846) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261412394) (lf 116009483075620) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 119309428007061) (lf 3318163) (lf 882809985133166652) (lf 119309428007061)) (node (lf 66524279136281) (lf 14227767336) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 1008919572671741992) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153425) (lf 1099000916437008432) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 88859811120685952352403462) (lf 10939990040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691372719) (lf 13691125836) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810587) (lf 7822320302841473335342) (lf 1810587) (lf 1810587)) (node (lf 141303956300021) (lf 1153052361456877678) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13355786375) (lf 141303889002688) (lf 8781397866791225835556) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 116561319460904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 40136939708425) (lf 9298167903037351002136) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 950349690455752712) (lf 16443547845) (lf 16443547845))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 8707691961886615994416) (lf 7748434236364146507923)) (node (lf 16443138213) (lf 1117009268907638868) (lf 16443138213) (lf 16443138213)) (node (lf 12322920481182758551566) (lf 1008893185466564638) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722662989) (lf 116009617293350) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12550660251) (lf 3309929) (lf 1062977062656868412) (lf 12550660251)) (node (lf 16711688377) (lf 16912842876) (lf 16711688377) (lf 16711688377)) (node (lf 12618104419557378146326) (lf 918834391085056054) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16846315699) (lf 950363987328352312) (lf 16846315699) (lf 16846315699))) (node (node (lf 57727649128487) (lf 12214362166) (lf 57727649128487) (lf 57727649128487)) (node (lf 70922862583869) (lf 16912449648) (lf 70922862583869) (lf 70922862583869)) (node (lf 8389369941) (lf 9150593962542034059310) (lf 8389369941) (lf 8389369941)) (node (lf 9445854496202495295672) (lf 7010510420318724866056) (lf 9445854496202495295672) (lf 9445854496202495295672))))) (node (node (node (node (lf 155659) (lf 141304224768237) (lf 1062924286098374664) (lf 155659)) (node (lf 102816082665643) (lf 14228676692) (lf 102816082665643) (lf 102816082665643)) (node (lf 141300197744817) (lf 1008889885857480728) (lf 141300197744817) (lf 141300197744817)) (node (lf 1013431976714764496) (lf 8265006138411358617658) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 109961364447364) (lf 3227925) (lf 8781695104366632828964) (lf 109961364447364)) (node (lf 131404458746023) (lf 954870335063883822) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013001) (lf 1008900885134966814) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 1098994316682887176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408773) (lf 3375433) (lf 9003074054247129382960) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 113259898847256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62127843434569) (lf 927841584031383592) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 1004407181917274154) (lf 7584211023) (lf 7584211023))) (node (node (lf 6510092313) (lf 3195253) (lf 8707908152260916215888) (lf 6510092313)) (node (lf 1126004372998078618) (lf 138550679928886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 1117005968829251662) (lf 5973385241) (lf 5973385241)) (node (lf 16712114405) (lf 129757338239036) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1089541) (lf 8658067577) (lf 9445777875628221857800) (lf 1089541)) (node (lf 130303739125925) (lf 878297595049787416) (lf 130303739125925) (lf 130303739125925)) (node (lf 55531042086981) (lf 9150368770466037219352) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1008911877164236864) (lf 1990887) (lf 1990887))) (node (node (lf 1679533) (lf 3162407) (lf 1153012772662378534) (lf 1679533)) (node (lf 1369155862660497448) (lf 900827140340645946) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 13893197963) (lf 8264961087021922041886) (lf 13893197963) (lf 13893197963)) (node (lf 136355080093924) (lf 1099000914155307022) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1253401) (lf 3424597) (lf 7674701319752812838968) (lf 1253401)) (node (lf 7010591510958326464662) (lf 123155906297886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159329734856) (lf 918844280247222312) (lf 123159329734856) (lf 123159329734856)) (node (lf 70926084202601) (lf 116010288382000) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1315106069256880132) (lf 3441021) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 34638576148511) (lf 136352327729216) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711884953) (lf 8264961095818015064110) (lf 16711884953) (lf 16711884953)) (node (lf 1117028513516142774) (lf 1153044114113036368) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1105927) (lf 70926621089889) (lf 9003074035555431710734) (lf 1105927)) (node (lf 61027123601455) (lf 89620801781790) (lf 61027123601455) (lf 61027123601455)) (node (lf 6912811079) (lf 7822320290746845429784) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 1135019264605814860) (lf 7315693637) (lf 7315693637))) (node (node (lf 927837190347636870) (lf 3162419) (lf 1071950177185005610) (lf 927837190347636870)) (node (lf 12550856883) (lf 1008916280780783688) (lf 12550856883) (lf 12550856883)) (node (lf 14832771277) (lf 864777997390446622) (lf 14832771277) (lf 14832771277)) (node (lf 15906726059) (lf 1004417077119418404) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850667668) (lf 3473761) (lf 1071961172301299772) (lf 972878684850667668)) (node (lf 66524279021593) (lf 16912449576) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704470204565) (lf 1117009263874179112) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991999184976) (lf 122607492366386) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 127005875298439) (lf 10603749406) (lf 127005875298439) (lf 127005875298439)) (node (lf 105015911309471) (lf 123159127523406) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728715) (lf 7822338317239982850094) (lf 1728715) (lf 1728715)) (node (lf 141303956283625) (lf 666607515668217864) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 8560081973902582349860) (lf 11208417415)) (node (lf 105015240155307) (lf 13087146024) (lf 105015240155307) (lf 105015240155307)) (node (lf 57729259970569) (lf 783713199668396062) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1004396184519131144) (lf 7449944167) (lf 7449944167))) (node (node (lf 1243006692703223812) (lf 3277117) (lf 882802288551755824) (lf 1243006692703223812)) (node (lf 16443187349) (lf 1117015865977405536) (lf 16443187349) (lf 16443187349)) (node (lf 114912858300559) (lf 1134993975838375966) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 1004417077253636134) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1810581) (lf 3195245) (lf 1153051255569743932) (lf 1810581)) (node (lf 1531963) (lf 109962840309806) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 1135007173199233078) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 1004417078461595704) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31339370061861) (lf 13087752250) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592305) (lf 6715326495137909162008) (lf 4362592305) (lf 4362592305)) (node (lf 16980386013) (lf 9298276001523035996206) (lf 16980386013) (lf 16980386013)) (node (lf 1007675) (lf 765686707470549000) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1204357) (lf 1153060609606975708) (lf 7674701293364533772296) (lf 1204357)) (node (lf 129205167038635) (lf 15033983072) (lf 129205167038635) (lf 129205167038635)) (node (lf 140750441922744) (lf 864785696656195608) (lf 140750441922744) (lf 140750441922744)) (node (lf 843877) (lf 8265060181606887161914) (lf 843877) (lf 843877))) (node (node (lf 2885902347) (lf 3408153) (lf 8560081975002093977638) (lf 2885902347)) (node (lf 8781505959783715651750) (lf 1116988376039227438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7969930299079227113608) (lf 6715398556030482104350) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 1004393985898496014) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3691192343) (lf 3375437) (lf 1062947375842558002) (lf 3691192343)) (node (lf 105015777091763) (lf 136349643374616) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192781) (lf 1135007169977434152) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 1044957720505810986) (lf 7449731119) (lf 7449731119))) (node (node (lf 319523) (lf 3252619) (lf 9445804936808404729936) (lf 319523)) (node (lf 173727132655674) (lf 113262180548666) (lf 173727132655674) (lf 173727132655674)) (node (lf 8120901705) (lf 1117009267364134996) (lf 8120901705) (lf 8120901705)) (node (lf 16980549845) (lf 134155384815676) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630683653) (lf 8658034801) (lf 747675607495917582) (lf 4630683653)) (node (lf 15906250925) (lf 918841536568459288) (lf 15906250925) (lf 15906250925)) (node (lf 97926681115943859833552900) (lf 7822239225953552613400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1135012667536048192) (lf 1925315) (lf 1925315))) (node (node (lf 9961448981879698046982) (lf 3326247) (lf 9445669805729839185958) (lf 9961448981879698046982)) (node (lf 105564995961004) (lf 1135014320964337722) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551710789) (lf 7379535385880762466334) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355080077512) (lf 1004399483859370004) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1677893641) (lf 3408215) (lf 8707746009480191049784) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 1409064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942163) (lf 1117002666804314152) (lf 942163) (lf 942163)) (node (lf 70926084202545) (lf 1004410480854859824) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1368103) (lf 3383707) (lf 1368103) (lf 1368103)) (node (lf 34638307647519) (lf 116561655005256) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007699) (lf 7822257252446690033710) (lf 1007699) (lf 1007699)) (node (lf 70926621122617) (lf 1099005866588143720) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 4764803079) (lf 141304224751841) (lf 8707691946493453205524) (lf 4764803079)) (node (lf 61026049810471) (lf 107214061027368) (lf 61026049810471) (lf 61026049810471)) (node (lf 98531217785703672605851654) (lf 9298077831044803428376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1008922872280514644) (lf 6778560549) (lf 6778560549))) (node (node (lf 1204243) (lf 3309875) (lf 8707908131370195288106) (lf 1204243)) (node (lf 16308986035) (lf 954875284275494988) (lf 16308986035) (lf 16308986035)) (node (lf 15906611405) (lf 8265060166213724373022) (lf 15906611405) (lf 15906611405)) (node (lf 16846250155) (lf 1071979317867429924) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269787) (lf 3195235) (lf 1044942872669356092) (lf 1269787)) (node (lf 11511308769138242289688) (lf 12886310976) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9003002017000365523092) (lf 1135030259721961512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111225898279994892218925104) (lf 1044951123972915250) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1035927981061849222) (lf 1409059) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 864796144299327646) (lf 123159530176596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1663131) (lf 7822347324439237607470) (lf 1663131) (lf 1663131)) (node (lf 141303956185305) (lf 6493992579054663139336) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 855774093315112996) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 138551552344104) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135754527527676485877768) (lf 900806791724859422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 1004403881100640264) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268876947) (lf 3350935) (lf 1071953475719888944) (lf 10268876947)) (node (lf 134152768077972) (lf 138549404860528) (lf 134152768077972) (lf 134152768077972)) (node (lf 113813078204559) (lf 11543642152) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639725) (lf 1071979318001647654) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 4228112399) (lf 3342701) (lf 8560226103384309628990) (lf 4228112399)) (node (lf 33539064487963) (lf 123156980039726) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728663) (lf 1116998272247857216) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 1071972722139840568) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 57728185999397) (lf 13087801408) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362575929) (lf 7822131139562495524888) (lf 4362575929) (lf 4362575929)) (node (lf 1810645) (lf 9297996782744185028662) (lf 1810645) (lf 1810645)) (node (lf 16846315707) (lf 8560081958509419560968) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1204359) (lf 8657952831) (lf 9002893888271801679880) (lf 1204359)) (node (lf 8633913991695816810658) (lf 16644333688) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 565315) (lf 94568201453592) (lf 565315) (lf 565315)) (node (lf 942187) (lf 9298276008120105762874) (lf 942187) (lf 942187))) (node (node (lf 1663115) (lf 3490079) (lf 8560118003799113007142) (lf 1663115)) (node (lf 8781505959233624260750) (lf 878307492667850806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443753096) (lf 8264925058224903012382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 1004403881503293454) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10671562903) (lf 3490125) (lf 8707908135768241799218) (lf 10671562903)) (node (lf 135802505339063) (lf 95668115193886) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858317001) (lf 900825483422728232) (lf 114912858317001) (lf 114912858317001)) (node (lf 1076488969238724782) (lf 1071979318270083114) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1368227) (lf 3449251) (lf 9445804950002544263272) (lf 1368227)) (node (lf 1564735) (lf 136351925076026) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1135030262943416416) (lf 14564368585) (lf 14564368585)) (node (lf 991351) (lf 1044957721847988286) (lf 991351) (lf 991351)))) (node (node (node (lf 11074084997) (lf 8657969217) (lf 828740400788733966) (lf 11074084997)) (node (lf 26941189349415) (lf 107212585173016) (lf 26941189349415) (lf 26941189349415)) (node (lf 125908377247941) (lf 9297978751853001097240) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 8265096218100487585864) (lf 1597603) (lf 1597603))) (node (node (lf 113810124955787) (lf 3260715) (lf 792726996932493354) (lf 113810124955787)) (node (lf 12886352046) (lf 1008913531800387648) (lf 12886352046) (lf 12886352046)) (node (lf 12249052440094493458500) (lf 8264979101420431556638) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315742795) (lf 1004396186398179364) (lf 7315742795) (lf 7315742795))) (node (node (lf 5973155865) (lf 3539287) (lf 9445777902016500924472) (lf 5973155865)) (node (lf 35737953558553) (lf 12885426216) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 112157702848552) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 1062965522348212272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88858040197222780681601030) (lf 3506559) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 96111964126363120197550110) (lf 138551887888456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1827037) (lf 8265006131814288850990) (lf 1827037) (lf 1827037)) (node (lf 113643749955258445950943288) (lf 1071986468652433516) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4765048839) (lf 141304157634784) (lf 6494001601647080685604) (lf 4765048839)) (node (lf 34637770711055) (lf 109964249595944) (lf 34637770711055) (lf 34637770711055)) (node (lf 15503843527) (lf 954846691403137048) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 9298276029010826690656) (lf 15638241445) (lf 15638241445))) (node (node (lf 3422773267) (lf 3522871) (lf 828759092486406192) (lf 3422773267)) (node (lf 12416606373) (lf 1135019269370642508) (lf 12416606373) (lf 12416606373)) (node (lf 61028331806735) (lf 927828392173748254) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930667) (lf 1004396186532397094) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1269899) (lf 3178857) (lf 1044949469739221052) (lf 1269899)) (node (lf 106115288719513) (lf 14228488276) (lf 106115288719513) (lf 106115288719513)) (node (lf 680007) (lf 819750801236213806) (lf 680007) (lf 680007)) (node (lf 111830139851395719213236274) (lf 1071979318806954034) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 22542605918217) (lf 11678277678) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 15033303136) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 954858786031042606) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812360888) (lf 8560027915313891016712) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 9740205152083657170948) (lf 3383707) (lf 1062939679261163556) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 116561320181844) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035271) (lf 1134993975837786142) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 936823494854443016) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268876933) (lf 3547567) (lf 8707718983484380266544) (lf 10268876933)) (node (lf 34638441930803) (lf 10200875032) (lf 34638441930803) (lf 34638441930803)) (node (lf 8781650092566125297806) (lf 900815587817930792) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598604) (lf 950356289807319082) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 999886538786652302) (lf 3342703) (lf 8781713133058793504830) (lf 999886538786652302)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 927853684967718988) (lf 2023623) (lf 2023623)) (node (lf 13724936103172250566740) (lf 1153037515432656952) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 57727649128457) (lf 13690830883) (lf 57727649128457) (lf 57727649128457)) (node (lf 8657575997) (lf 783709901133512728) (lf 8657575997) (lf 8657575997)) (node (lf 1843423) (lf 7822347328837284118582) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 7674674271766769500168) (lf 70926889558125) (lf 70926889558125)))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672658288700) (lf 882780298319200264) (lf 90117)) (node (lf 10994736874783047434250) (lf 13825065027) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 96718788228421268288241712) (lf 918817891967893528) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 12987084341976316444752) (lf 9298167919530025418806) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 109960357789828) (lf 3244303) (lf 8560226089090658467876) (lf 109960357789828)) (node (lf 131404458746027) (lf 878307492130979886) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107668906181) (lf 918828892587393054) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1062965519663857672) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220741) (lf 3293509) (lf 8707908134668730171440) (lf 1220741)) (node (lf 34638307680295) (lf 105563317338136) (lf 34638307680295) (lf 34638307680295)) (node (lf 53331750412365) (lf 1135002771930857512) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413527748780) (lf 116009885728810) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 4362330137) (lf 3482023) (lf 9445669822222513602628) (lf 4362330137)) (node (lf 138001528610987) (lf 123157516910646) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 1135019267827138636) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028069) (lf 127557509644348) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1597579) (lf 1720445434319454270) (lf 9445669789237164769288) (lf 1597579)) (node (lf 11879686315) (lf 16913031292) (lf 11879686315) (lf 11879686315)) (node (lf 1663171) (lf 7822203197156533583896) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 927847083871420480) (lf 1876163) (lf 1876163))) (node (node (lf 1679499) (lf 3260709) (lf 1062940778772791334) (lf 1679499)) (node (lf 62126769446953) (lf 1135014320695902262) (lf 62126769446953) (lf 62126769446953)) (node (lf 7181295691) (lf 7527091324072197799966) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 1062965520066510862) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671546503) (lf 3293521) (lf 1062950674377441336) (lf 10671546503)) (node (lf 135802505322675) (lf 112160789856286) (lf 135802505322675) (lf 135802505322675)) (node (lf 114912791199944) (lf 105560632983592) (lf 114912791199944) (lf 114912791199944)) (node (lf 70926084202605) (lf 1004400585250062384) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1315106069458231330) (lf 3375485) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 4362592303) (lf 116561118134336) (lf 4362592303) (lf 4362592303)) (node (lf 15101272217) (lf 7084369475098456277038) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 1153037515835310142) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074183301) (lf 70926889525345) (lf 1071934784022216718) (lf 11074183301)) (node (lf 26941189316623) (lf 878307491057238046) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412670172895966150788) (lf 837753101091291160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9150593979034708475980) (lf 7047258181) (lf 7047258181))) (node (node (lf 113811198828687) (lf 3211569) (lf 855777391849996330) (lf 113811198828687)) (node (lf 11289920815357227327522) (lf 1135014321366990912) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027432139) (lf 7600923336363444011038) (lf 14027432139) (lf 14027432139)) (node (lf 16040960235) (lf 122606552842276) (lf 16040960235) (lf 16040960235))) (node (node (lf 119309428007049) (lf 3375457) (lf 936853181466918972) (lf 119309428007049)) (node (lf 35737953443865) (lf 15033172008) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974726248130400632900) (lf 1117005965339246632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084153393) (lf 1153044111965552688) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 100617059360903) (lf 10201096216) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691372703) (lf 136353133035596) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 900815590502498350) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 1153055659991761012) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134610055) (lf 1157563659344150720) (lf 765702100633337892) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 123156241842216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729796874309) (lf 1116976278525575192) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1004392885984198664) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3178813) (lf 8781478938181588418608) (lf 1220629)) (node (lf 16443138197) (lf 1135023667417153620) (lf 16443138197) (lf 16443138197)) (node (lf 12322920481182758518798) (lf 9150593953745941037086) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727060930637) (lf 122606687060006) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12550627475) (lf 3342697) (lf 1071984262045827132) (lf 12550627475)) (node (lf 16711622809) (lf 100067235512366) (lf 16711622809) (lf 16711622809)) (node (lf 1777875) (lf 927841590339813430) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1004407182856798264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338833174537) (lf 13087719478) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356228145) (lf 138555109113976) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 9298167915131978907694) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 7674593206973476683784) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224719085) (lf 1071931485487333384) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 15033172003) (lf 96218878664843) (lf 96218878664843)) (node (lf 141300197695665) (lf 83570400231448) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942040) (lf 864793390553235514) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1138699) (lf 3277077) (lf 765703200144965670) (lf 1138699)) (node (lf 131403384938639) (lf 1008913530592428078) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 94568604106782) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1099000913752653832) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3408201) (lf 9445804919216218685488) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 116558433779736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192783) (lf 1008906378532012072) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 950367284923760682) (lf 7584210991) (lf 7584210991))) (node (node (lf 158336117375006) (lf 3228021) (lf 8781695128555888640080) (lf 158336117375006)) (node (lf 1126004372998013082) (lf 105565599039546) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288969) (lf 1135020367338766414) (lf 6510288969) (lf 6510288969)) (node (lf 16712114389) (lf 130856044576828) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 2483101701) (lf 8658067569) (lf 9003074032256896827400) (lf 2483101701)) (node (lf 15906218155) (lf 878301993096364056) (lf 15906218155) (lf 15906218155)) (node (lf 46734412128261) (lf 6863008534118911098904) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 9150593972437638709312) (lf 1892547) (lf 1892547))) (node (node (lf 112161729888388) (lf 3211559) (lf 8560145025396877279270) (lf 112161729888388)) (node (lf 1369155863667154990) (lf 918841538850160698) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8634004080183119200394) (lf 819742001116659742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 1153044109683851278) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13745439023113) (lf 3473749) (lf 8707718987882426777656) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 10604118046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728595) (lf 954873077803057192) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 122607358148656) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11611185285) (lf 3473789) (lf 11611185285) (lf 11611185285)) (node (lf 4228341815) (lf 138551351017536) (lf 4228341815) (lf 4228341815)) (node (lf 761931) (lf 9150404811357684154414) (lf 761931) (lf 761931)) (node (lf 2039929) (lf 1062977069569114216) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1006706695) (lf 70926621089857) (lf 747678906030800916) (lf 1006706695)) (node (lf 61026184060943) (lf 107212987826206) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528711) (lf 900803495874592792) (lf 4899528711) (lf 4899528711)) (node (lf 7315693605) (lf 1008919573745631310) (lf 7315693605) (lf 7315693605))) (node (node (lf 927837191354310794) (lf 3195187) (lf 1153014971685634090) (lf 927837191354310794)) (node (lf 12282388627) (lf 109964249923656) (lf 12282388627) (lf 12282388627)) (node (lf 15906513101) (lf 8265042151815214858270) (lf 15906513101) (lf 15906513101)) (node (lf 16846282987) (lf 1044951123033391140) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822186296669536392) (lf 3490145) (lf 1098982770468175932) (lf 7969822186296669536392)) (node (lf 11511056563710617518104) (lf 11678351406) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9003002018649834406084) (lf 1135023662652096552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279995991999184944) (lf 1004407182454145074) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 819750800901554310) (lf 13087522846) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 105015911243935) (lf 13825343566) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056403) (lf 8265060175009817395246) (lf 2056403) (lf 2056403)) (node (lf 141303956283577) (lf 7674512142180183867400) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 828752495416639524) (lf 13356032135)) (node (lf 97318524510351) (lf 136350381572136) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874249) (lf 819741997224230942) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1004399483054063624) (lf 7986815079) (lf 7986815079))) (node (node (lf 10182981044251920580612) (lf 3309885) (lf 936845484885508144) (lf 10182981044251920580612)) (node (lf 16443023509) (lf 1135030264486920288) (lf 16443023509) (lf 16443023509)) (node (lf 131405666967751) (lf 95669054717992) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590604) (lf 1044957720237375526) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14765211796) (lf 3244397) (lf 1153052355081388092) (lf 14765211796)) (node (lf 34638710399027) (lf 112161863598126) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777815) (lf 927843789363068986) (lf 1777815) (lf 1777815)) (node (lf 68727597867109) (lf 1044957721445335096) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26940786647049) (lf 12885426211) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862583857) (lf 6862900447727854010392) (lf 70922862583857) (lf 70922862583857)) (node (lf 1843421) (lf 7084387493895012302902) (lf 1843421) (lf 1843421)) (node (lf 16980599027) (lf 7674611221371986198536) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1335429) (lf 1153060609606910172) (lf 8560145008904202862600) (lf 1335429)) (node (lf 102816082649227) (lf 1335408) (lf 102816082649227) (lf 102816082649227)) (node (lf 140750441922736) (lf 918828892184739864) (lf 140750441922736) (lf 140750441922736)) (node (lf 876645) (lf 1008908578629353530) (lf 876645) (lf 876645))) (node (node (lf 1171595) (lf 3424537) (lf 9445525690541763067942) (lf 1171595)) (node (lf 8781442908838841073806) (lf 1116999921649516590) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 6862972508620426952734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 950352989393338382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3691241495) (lf 3391821) (lf 1153019369732145202) (lf 3691241495)) (node (lf 101717107957927) (lf 138548666662936) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192777) (lf 864793387331960872) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 1062965521945559082) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 352291) (lf 3375481) (lf 8781713156148537688168) (lf 352291)) (node (lf 1423205656265465914) (lf 116560715481146) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 5973286937) (lf 1135023665873649748) (lf 5973286937) (lf 5973286937)) (node (lf 16443547861) (lf 140746078969916) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630814725) (lf 8658034785) (lf 765690006005432334) (lf 4630814725)) (node (lf 15906218149) (lf 954870333587488792) (lf 15906218149) (lf 15906218149)) (node (lf 117111747322053) (lf 8264961083723387158552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 9298276011418640646208) (lf 1925283) (lf 1925283))) (node (node (lf 9961593105863866925062) (lf 3162411) (lf 8707908129171172032550) (lf 9961593105863866925062)) (node (lf 105564995961004) (lf 900827140743299136) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162629) (lf 7527109338470707314718) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1004407180440879124) (lf 1925227) (lf 1925227))) (node (node (lf 3825410069) (lf 3424599) (lf 8560226100085774745656) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 11677319208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 1135017065582231592) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 950373882396278832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30239724216359) (lf 3408255) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 123158724870216) (lf 4228309039) (lf 4228309039)) (node (lf 1007691) (lf 8264979110216524578862) (lf 1007691) (lf 1007691)) (node (lf 66528306077753) (lf 1099005867393450088) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2617368583) (lf 141304224751809) (lf 855765297222090772) (lf 2617368583)) (node (lf 34637770743823) (lf 102265520603176) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893181639) (lf 7822347312344609701912) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 9150593983432754987092) (lf 15906709733) (lf 15906709733))) (node (node (lf 1543675923) (lf 3359031) (lf 9445804915917683802154) (lf 1543675923)) (node (lf 16308920467) (lf 1008918479804039244) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 918821192918990878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187))) (node (node (lf 3959676955) (lf 3228003) (lf 1062957271447273532) (lf 3959676955)) (node (lf 12953526455) (lf 13423181896) (lf 12953526455) (lf 12953526455)) (node (lf 729159) (lf 136347495825448) (lf 729159) (lf 729159)) (node (lf 1990771) (lf 1044957721042681906) (lf 1990771) (lf 1990771))) (node (node (lf 8486322024707295297670) (lf 1409187) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 864796144299262110) (lf 14227996756) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2056347) (lf 9150512897748741242926) (lf 2056347) (lf 2056347)) (node (lf 141303956185273) (lf 738665109706276872) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 9740205152082650513412) (lf 3326211) (lf 882795691481989156) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 112163273670732) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485861384) (lf 1008893184392364062) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 116007604027400) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268876947) (lf 3375425) (lf 1098975073886765104) (lf 10268876947)) (node (lf 134152365310100) (lf 138551552344176) (lf 134152365310100) (lf 134152365310100)) (node (lf 131405532717199) (lf 136350985551912) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590605) (lf 1098994318696153126) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551816850382935736334) (lf 3162479) (lf 9445669818923978719294) (lf 10551816850382935736334)) (node (lf 33539064422427) (lf 11677859886) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827015) (lf 109962706419784) (lf 1827015) (lf 1827015)) (node (lf 13724936103172250681444) (lf 1071979319209607224) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 57727112224777) (lf 13423108168) (lf 57727112224777) (lf 57727112224777)) (node (lf 70922862567481) (lf 8264852997332330070040) (lf 70922862567481) (lf 70922862567481)) (node (lf 16980353229) (lf 8265006136212335362102) (lf 16980353229) (lf 16980353229)) (node (lf 16846250171) (lf 801715504489578504) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1335431) (lf 7986864191) (lf 8560226073697495678984) (lf 1335431)) (node (lf 8633859947400709554314) (lf 16643981379) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 581699) (lf 1116987275789402136) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 900825486107148352) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3293473) (lf 855775192826740774) (lf 11476787339)) (node (lf 1450033) (lf 918841538581725238) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 783713204097630238) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 116008006680590) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893319) (lf 3359055) (lf 855785088431390776) (lf 10268893319)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573325) (lf 918839882200645672) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407344681134) (lf 1098994318964588586) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1400995) (lf 3473785) (lf 9445831971600308535400) (lf 1400995)) (node (lf 35738356244535) (lf 138550948364346) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885013) (lf 136350985551984) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 1062965523287736382) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221568645) (lf 8657838145) (lf 855761998687207438) (lf 13221568645)) (node (lf 34637904994347) (lf 1116999920173121560) (lf 34637904994347) (lf 34637904994347)) (node (lf 8412670172896167502018) (lf 7084387477402337886232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1008916275210747976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113811198697611) (lf 3309867) (lf 9445525692740786323498) (lf 113811198697611)) (node (lf 12886352044) (lf 105564055928896) (lf 12886352044) (lf 12886352044)) (node (lf 12249124497688531386436) (lf 837756399626174494) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315742763) (lf 1004399484933111844) (lf 7315742763) (lf 7315742763))) (node (node (lf 84628054252196339615170568) (lf 3359067) (lf 8781713129760258621496) (lf 84628054252196339615170568)) (node (lf 66524816023607) (lf 13422362664) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 1117004865827602472) (lf 1744981) (lf 1744981)) (node (lf 70926084186193) (lf 1062972119417978928) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 88859811120685952419553314) (lf 3539327) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691405495) (lf 113263388508236) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810643) (lf 9150449847353957941294) (lf 1810643) (lf 1810643)) (node (lf 113643749955258445950812216) (lf 1099008065611399276) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 9597689991) (lf 141304157634752) (lf 747687702123823140) (lf 9597689991)) (node (lf 61027123585063) (lf 112161125400616) (lf 61027123585063) (lf 61027123585063)) (node (lf 13893165191) (lf 9150539907251877609496) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 1135043453861691504) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3211577) (lf 7010591507102250238000) (lf 10134659219)) (node (lf 12416606357) (lf 1008919579315667022) (lf 12416606357) (lf 12416606357)) (node (lf 61028197523471) (lf 8265096195010743402526) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722712141) (lf 950356289538883622) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1532059) (lf 3211625) (lf 1062963868517138492) (lf 1532059)) (node (lf 136902151184567) (lf 15033794656) (lf 136902151184567) (lf 136902151184567)) (node (lf 974919) (lf 837765199745728558) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 1153044112099770418) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727112241189) (lf 11677491246) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356260921) (lf 136354475212896) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321741) (lf 9150539919346505515054) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812229816) (lf 8781388844198808289288) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 110511187370119) (lf 3178761) (lf 1071946878650122276) (lf 110511187370119)) (node (lf 105015105904807) (lf 123158389948512) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912455614601) (lf 783720903766032414) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 950373879711924232) (lf 16577798375) (lf 16577798375))) (node (node (lf 1253525) (lf 3178821) (lf 9002866888664269963312) (lf 1253525)) (node (lf 31339772796967) (lf 11543969816) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125265038) (lf 927837185984806952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413930598572) (lf 1004399485335765034) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 999903581552459926) (lf 3375473) (lf 9003074061943710777406) (lf 999903581552459926)) (node (lf 105015911276715) (lf 105565330604086) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 954875282731991116) (lf 1630359) (lf 1630359)) (node (lf 139104933028083) (lf 1153044112502423608) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 57728185999369) (lf 13691543628) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362543153) (lf 819738698689347608) (lf 4362543153) (lf 4362543153)) (node (lf 1827023) (lf 8265096208204882935862) (lf 1827023) (lf 1827023)) (node (lf 70926889558077) (lf 8560117987306438590472) (lf 70926889558077) (lf 70926889558077)))))) (node (node (node (node (node (lf 90119) (lf 114852675792889672121417788) (lf 936823494652952584) (lf 90119)) (node (lf 10994736881380117200906) (lf 13826023502) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 106115691389105) (lf 927825091356852248) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441489) (lf 7379562422871689527354) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 900803497552822404) (lf 3293455) (lf 9445669804630327558180) (lf 900803497552822404)) (node (lf 131403384971407) (lf 918841538044854318) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 927836091842150430) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1062972116733624328) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295408773) (lf 3342661) (lf 8781695110963702595632) (lf 14295408773)) (node (lf 30239992635415) (lf 109961363914776) (lf 30239992635415) (lf 30239992635415)) (node (lf 62127843434573) (lf 837769590141796392) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 122606955495466) (lf 1957999) (lf 1957999))) (node (node (lf 6509813785) (lf 3359091) (lf 9445777908613570691140) (lf 6509813785)) (node (lf 855786745484361882) (lf 12214730806) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385289) (lf 954876382243618894) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028053) (lf 127558314950716) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1597587) (lf 1720442135784570942) (lf 8707908112678497615880) (lf 1597587)) (node (lf 130304007577771) (lf 878288798956634136) (lf 130304007577771) (lf 130304007577771)) (node (lf 1613893) (lf 8264925054926368129048) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 9150512907644345892928) (lf 1876131) (lf 1876131))) (node (node (lf 1417349) (lf 3309861) (lf 1071947978161750054) (lf 1417349)) (node (lf 1369129474381430824) (lf 864793393975787578) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 13893214411) (lf 7600878300367170224158) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 1062972117136277518) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12282224791) (lf 3375445) (lf 1071957873766400056) (lf 12282224791)) (node (lf 100617327796375) (lf 113260301500446) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159329751244) (lf 1116998268757737512) (lf 123159329751244) (lf 123159329751244)) (node (lf 62129856946257) (lf 950360688256548912) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10773348921001831055364) (lf 3391869) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 16711885001) (lf 7379517380278345973806) (lf 16711885001) (lf 16711885001)) (node (lf 16577880247) (lf 1153044112905076798) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221666949) (lf 70926889525313) (lf 1152999578522845198) (lf 13221666949)) (node (lf 61026184060967) (lf 1008895937332641822) (lf 61026184060967) (lf 61026184060967)) (node (lf 1630279) (lf 8265006119719660945432) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 9298167931624653324364) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 3244337) (lf 1044928579018129450) (lf 783713206178758790)) (node (lf 11289920813158002606098) (lf 918844288233209928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15906480331) (lf 7822284265248361283614) (lf 15906480331) (lf 15906480331)) (node (lf 16846266603) (lf 1004407181514620964) (lf 16846266603) (lf 16846266603))) (node (node (lf 828746454143238280) (lf 3408225) (lf 1044939574134423612) (lf 828746454143238280)) (node (lf 66524816023593) (lf 917544) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762089264516544363790356) (lf 1008922871206674472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129454063665) (lf 950360688390766642) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 127005875364007) (lf 13087473688) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691307167) (lf 138552156323916) (lf 106115691307167) (lf 106115691307167)) (node (lf 2056415) (lf 9150485876150976970798) (lf 2056415) (lf 2056415)) (node (lf 141303956300009) (lf 639585917903945736) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 792723698397610020) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 123158389325864) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535120437257) (lf 1134990677303492632) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1004393985495842824) (lf 15369543845) (lf 15369543845))) (node (node (lf 46730922074131) (lf 3195197) (lf 9445561724836340236336) (lf 46730922074131)) (node (lf 12416491669) (lf 123156241973344) (lf 12416491669) (lf 12416491669)) (node (lf 12322920480632667160590) (lf 9298167906335885885470) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68726792429645) (lf 1004407181648838694) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12550627467) (lf 3457387) (lf 1153049056546455612) (lf 12550627467)) (node (lf 136902151184537) (lf 102266258800686) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827033) (lf 100067101769782) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 1004410481391730744) (lf 2007157) (lf 2007157))) (node (node (lf 57728185999399) (lf 12483584058) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592313) (lf 711652306692849688) (lf 4362592313) (lf 4362592313)) (node (lf 15101305045) (lf 1116988373153480750) (lf 15101305045) (lf 15101305045)) (node (lf 1024123) (lf 8560036922513145774088) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1106053) (lf 139104664527069) (lf 1098953083654209544) (lf 1106053)) (node (lf 129204361732267) (lf 15033720928) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115624272048) (lf 1116976278524985368) (lf 106115624272048) (lf 106115624272048)) (node (lf 1153045214564942032) (lf 9150449853951027707962) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885804043) (lf 3293461) (lf 792724797909237798) (lf 2885804043)) (node (lf 131404458745999) (lf 95668451278894) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906121) (lf 1116987276192055326) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 1153044109281198088) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2080579607) (lf 3424585) (lf 9445831940813982957616) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 123155503644696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395977) (lf 100063074762792) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 950373881993625642) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 158336117375000) (lf 3277173) (lf 9445777915210640457808) (lf 158336117375000)) (node (lf 1126002723126591642) (lf 109963645616186) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120967257) (lf 1008922876307046484) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 130856849883196) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 8658067553) (lf 9445831918823750402056) (lf 4630585349)) (node (lf 11879686309) (lf 878304192119652376) (lf 11879686309) (lf 11879686309)) (node (lf 97926681079912863791333380) (lf 7084369463003828371480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 9298167925027583557696) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3227943) (lf 9445588740936546369574) (lf 1171471)) (node (lf 1369155863667154984) (lf 1008913531397734458) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1679437) (lf 9297978755151535980574) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 1004393986301149204) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 31337759301653) (lf 3490133) (lf 9445588750832151019576) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 136350046027806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696403) (lf 1008916274136809512) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 1004407182319927344) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15369347237) (lf 3506557) (lf 15369347237) (lf 15369347237)) (node (lf 4228341807) (lf 112163608428616) (lf 4228341807) (lf 4228341807)) (node (lf 1007709) (lf 9297978763947629002798) (lf 1007709) (lf 1007709)) (node (lf 66528440295481) (lf 1062977070374420584) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1543577607) (lf 70926620958785) (lf 792714902304587796) (lf 1543577607)) (node (lf 34637770743847) (lf 1134996726899245086) (lf 34637770743847) (lf 34637770743847)) (node (lf 6912860231) (lf 8265060162915189489688) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 1117005965339525198) (lf 7852564549) (lf 7852564549))) (node (node (lf 927837191354310790) (lf 3227955) (lf 8707718980185845383210) (lf 927837191354310790)) (node (lf 16308953267) (lf 1135017070347386952) (lf 16308953267) (lf 16308953267)) (node (lf 14832738501) (lf 900806794409476126) (lf 14832738501) (lf 14832738501)) (node (lf 16040943819) (lf 1044957720103157796) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850667656) (lf 3514795) (lf 1153025966801928252) (lf 972878684850667656)) (node (lf 11511308769138242404392) (lf 12215222326) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8117540287063797563540) (lf 123152819290152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279995991998988336) (lf 950367285460631602) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1035927981531652258) (lf 1335336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 105015642808479) (lf 136353267253326) (lf 105015642808479) (lf 105015642808479)) (node (lf 1728667) (lf 9150503890549486485550) (lf 1728667) (lf 1728667)) (node (lf 136905641238745) (lf 8707529810309797806088) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1122313) (lf 3285391) (lf 8560118002699601379364) (lf 1122313)) (node (lf 131403519221931) (lf 136352529055784) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877828) (lf 837756396002148382) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 950357387037261832) (lf 7047274567) (lf 7047274567))) (node (node (lf 1243039678052057092) (lf 3326269) (lf 1044931877553012784) (lf 1243039678052057092)) (node (lf 101167016476820) (lf 136350381572208) (lf 101167016476820) (lf 101167016476820)) (node (lf 114912858267791) (lf 102266124582952) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314358860) (lf 1062965521677123622) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1302559) (lf 3260781) (lf 1153055653616320572) (lf 1302559)) (node (lf 34638710399019) (lf 113261375242286) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728711) (lf 102266125025338) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 1062965522885083192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 57727649128485) (lf 12886237248) (lf 57727649128485) (lf 57727649128485)) (node (lf 8657575999) (lf 7379409281792660979736) (lf 8657575999) (lf 8657575999)) (node (lf 14832804045) (lf 7822257256844736544822) (lf 14832804045) (lf 14832804045)) (node (lf 16980599019) (lf 792708305234821128) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597573) (lf 1139548161054703836) (lf 7674728314962298044424) (lf 1597573)) (node (lf 129205167055019) (lf 917571) (lf 129205167055019) (lf 129205167055019)) (node (lf 140750441873584) (lf 927836091439497240) (lf 140750441873584) (lf 140750441873584)) (node (lf 876647) (lf 9150593969139103825978) (lf 876647) (lf 876647))) (node (node (lf 1269899) (lf 3359007) (lf 801731997163995174) (lf 1269899)) (node (lf 8781505959783715651726) (lf 1135014320159031342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560262138234951729288) (lf 7084333437505344225310) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 1004396184921784334) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691175943) (lf 3440973) (lf 8707718984583891894322) (lf 3691175943)) (node (lf 105015777091751) (lf 10603528222) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716473473078771784) (lf 954865381221548072) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131407344877774) (lf 1062972119015325738) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 417827) (lf 3408249) (lf 9003074085033454960744) (lf 417827)) (node (lf 173731159187514) (lf 123157785346106) (lf 173731159187514) (lf 173731159187514)) (node (lf 8120901657) (lf 123156845953120) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040563618513108) (lf 140751649374268) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1122437) (lf 8658034753) (lf 792711603769704462) (lf 1122437)) (node (lf 1062946280693907620) (lf 1008913529116033048) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 125908377215173) (lf 819738702581776408) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 918844282663174216) (lf 1990851) (lf 1990851))) (node (node (lf 81605370723245044522893318) (lf 3195179) (lf 8781695105466144456742) (lf 81605370723245044522893318)) (node (lf 11879694508) (lf 918841539252813888) (lf 11879694508) (lf 11879694508)) (node (lf 59929625468997) (lf 7600896314765679738910) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 1004393987374891044) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759285257) (lf 3473751) (lf 9445669815625443835960) (lf 31337759285257)) (node (lf 1515577) (lf 12214255656) (lf 1515577) (lf 1515577)) (node (lf 1728707) (lf 954875276826345512) (lf 1728707) (lf 1728707)) (node (lf 70926084186217) (lf 1004417077924724784) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 30239321546759) (lf 3441023) (lf 30239321546759) (lf 30239321546759)) (node (lf 4228309023) (lf 13422690376) (lf 4228309023) (lf 4228309023)) (node (lf 1007643) (lf 9150422825756193669166) (lf 1007643) (lf 1007643)) (node (lf 70926621024313) (lf 1153049062921994344) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 4764852231) (lf 141304224555201) (lf 1153002877057728532) (lf 4764852231)) (node (lf 61027123585067) (lf 107215269134376) (lf 61027123585067) (lf 61027123585067)) (node (lf 15503794375) (lf 927825093638864920) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1117015860944175200) (lf 16443580645) (lf 16443580645))) (node (node (lf 1812111379) (lf 3408183) (lf 801737494722134064) (lf 1812111379)) (node (lf 133603213631667) (lf 112163273179212) (lf 133603213631667) (lf 133603213631667)) (node (lf 1695823) (lf 9150503881753393463326) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 1153044111160246308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1302683) (lf 3309923) (lf 1071964470836232252) (lf 1302683)) (node (lf 12416639129) (lf 13691617356) (lf 12416639129) (lf 12416639129)) (node (lf 974937) (lf 138546787516456) (lf 974937) (lf 974937)) (node (lf 8255348851) (lf 1062965522482430002) (lf 8255348851) (lf 8255348851))) (node (node (lf 26940786663461) (lf 1409091) (lf 26940786663461) (lf 26940786663461)) (node (lf 864796144030826654) (lf 136353669906516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956932425629850) (lf 9298086850338686091310) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136904835801273) (lf 7010501413119470108680) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 79791760605869319544422404) (lf 3350935) (lf 936838887815741476) (lf 79791760605869319544422404)) (node (lf 105015240155279) (lf 113261241720910) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455614661) (lf 86868935114782) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 122604673794056) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220755) (lf 3440961) (lf 1153018270220517424) (lf 1220755)) (node (lf 134152767963284) (lf 1135043458626453624) (lf 134152767963284) (lf 134152767963284)) (node (lf 8781650092566125297862) (lf 819750793317302312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 1099000915765919782) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 105014032031887) (lf 3244399) (lf 8707908142365311565886) (lf 105014032031887)) (node (lf 67624059232299) (lf 136351119769646) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023647) (lf 1117002670294368328) (lf 2023647) (lf 2023647)) (node (lf 13724918087124272316500) (lf 1098994319904112696) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 31339370061833) (lf 13422362691) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362575921) (lf 711652311524687896) (lf 4362575921) (lf 4362575921)) (node (lf 1810637) (lf 864791191529979958) (lf 1810637) (lf 1810637)) (node (lf 1135045111048913082) (lf 7674647250169005228040) (lf 1135045111048913082) (lf 1135045111048913082))))) (node (node (node (node (lf 1597575) (lf 1720445434587955310) (lf 8707800026287440527368) (lf 1597575)) (node (lf 8633913990596238000266) (lf 16644595832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 614467) (lf 1135001674298916888) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 8265060184905422045248) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3178789) (lf 882796790993616934) (lf 13624270987)) (node (lf 35737416622121) (lf 954870335600754742) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302231115) (lf 9297942726354516951070) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 122605076447246) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282175639) (lf 3408207) (lf 882806686598266936) (lf 12282175639)) (node (lf 135802102669479) (lf 102265185058846) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573321) (lf 927847081589604392) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407076245678) (lf 1153037514493132842) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1466531) (lf 3506553) (lf 9003083094431732973676) (lf 1466531)) (node (lf 35738356244511) (lf 109964048269376) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 138550008840304) (lf 14564368537) (lf 14564368537)) (node (lf 974903) (lf 1062972120357503038) (lf 974903) (lf 974903)))) (node (node (node (lf 1220741) (lf 70926889590897) (lf 882783596854083598) (lf 1220741)) (node (lf 26941189349391) (lf 1135014318682636312) (lf 26941189349391) (lf 26941189349391)) (node (lf 7822338331541218279556) (lf 7527109335172172431384) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1117002666804641864) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911367) (lf 3326251) (lf 8707664936990316838954) (lf 96217938911367)) (node (lf 1466419) (lf 107215269527616) (lf 1466419) (lf 1466419)) (node (lf 12249124504285802504266) (lf 9297996769550045495326) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449960491) (lf 1004400584444756004) (lf 7449960491) (lf 7449960491))) (node (node (lf 101715094462601) (lf 3391835) (lf 9003074058645175894072) (lf 101715094462601)) (node (lf 31339772715033) (lf 13690830888) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327403610181) (lf 1135019264605519912) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186161) (lf 1071979318672736304) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88859811084653856798556166) (lf 1335363) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691405487) (lf 116561923440716) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810635) (lf 9298023799943902789678) (lf 1810635) (lf 1810635)) (node (lf 113643749955258445145505848) (lf 1099008066416705644) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 10134560903) (lf 1157563659344150720) (lf 7010510435711887654948) (lf 10134560903)) (node (lf 61026049777679) (lf 112163272884264) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646665) (lf 1008889886931681304) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 122606687248422) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3277113) (lf 7231952435987167510576) (lf 12013707411)) (node (lf 16443187379) (lf 1008922877850550356) (lf 16443187379) (lf 16443187379)) (node (lf 12322920481182758551622) (lf 954849989938020382) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 68726792478797) (lf 1004399485067329574) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671579283) (lf 3228009) (lf 1071971067906097212) (lf 10671579283)) (node (lf 136901614297241) (lf 1409136) (lf 136901614297241) (lf 136901614297241)) (node (lf 581655) (lf 837769597792239670) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 116010825252920) (lf 16443662515) (lf 16443662515))) (node (node (lf 31339370061863) (lf 13087653934) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356260913) (lf 138553498501216) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389402717) (lf 9298113871936450363438) (lf 8389402717) (lf 8389402717)) (node (lf 9187586568371679461560) (lf 6494001586253917896712) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 110511187370117) (lf 3293449) (lf 1153011673150750756) (lf 110511187370117)) (node (lf 96218744414351) (lf 11544060016) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 819749700785061918) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1004417075240370184) (lf 15638257863) (lf 15638257863))) (node (node (lf 14295441557) (lf 3195205) (lf 9445588746434104508464) (lf 14295441557)) (node (lf 34638441930791) (lf 95667712540696) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092016033906830) (lf 1008901980485435432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1067481769849749676) (lf 950357389318963242) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 999903581552459918) (lf 3408241) (lf 9445804926912800079934) (lf 999903581552459918)) (node (lf 105015911276699) (lf 112162400469046) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023575) (lf 1008918478260535372) (lf 2023575) (lf 2023575)) (node (lf 16712114419) (lf 122608297689148) (lf 16712114419) (lf 16712114419))) (node (node (lf 1400875) (lf 13690830915) (lf 1400875) (lf 1400875)) (node (lf 70922862534705) (lf 837753097467265048) (lf 70922862534705) (lf 70922862534705)) (node (lf 1826975) (lf 954863184077553718) (lf 1826975) (lf 1826975)) (node (lf 70926889492541) (lf 8707691939896383438856) (lf 70926889492541) (lf 70926889492541)))))) (node (node (node (node (node (lf 155655) (lf 141304224768245) (lf 1044909887320457224) (lf 155655)) (node (lf 90068884532267569981440010) (lf 14228414548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 141300197744825) (lf 954846689523728408) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191888) (lf 7822284280641524072506) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 109961364447366) (lf 3178773) (lf 8707908128071660404772) (lf 109961364447366)) (node (lf 105015105872015) (lf 954858789453594670) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668971721) (lf 954857689606422558) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 1071979315988381704) (lf 15503777959) (lf 15503777959))) (node (node (lf 1745045) (lf 3293511) (lf 8781713125362212110384) (lf 1745045)) (node (lf 34638307581975) (lf 112160387203096) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750412361) (lf 864791188308672552) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211051) (lf 950363986388828202) (lf 7584211051) (lf 7584211051))) (node (node (lf 6510092319) (lf 3178869) (lf 9445831951809099235396) (lf 6510092319)) (node (lf 1126004372998078634) (lf 136351656640566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120901717) (lf 113261241303118) (lf 8120901717) (lf 8120901717)) (node (lf 16980582645) (lf 129756532932668) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 7158066364012550996100) (lf 2105473) (lf 8781695088973470040072) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 107213927677976) (lf 11611234469) (lf 11611234469)) (node (lf 46734412161093) (lf 783709905562746904) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 9298086860234290741312) (lf 1925351) (lf 1925351))) (node (node (lf 1679493) (lf 3326245) (lf 1098969576328626214) (lf 1679493)) (node (lf 11216124835161333678120) (lf 878307492936286266) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15772278987) (lf 7822239229252087496734) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 1071979316391034894) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12282159239) (lf 3391829) (lf 1153022668267028536) (lf 12282159239)) (node (lf 135801968418983) (lf 116558836432926) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159329751240) (lf 1135012667535654952) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856946225) (lf 1004403883784994864) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10773348921001831055364) (lf 3416479) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 34638576148527) (lf 12885819456) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564270233) (lf 7822239238048180518958) (lf 14564270233) (lf 14564270233)) (node (lf 16577781943) (lf 1071972723750453328) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 70926889394241) (lf 8707908115977032499214) (lf 13221798021)) (node (lf 34637904994319) (lf 1008913529518686238) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302198343) (lf 9298023787849274884120) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 1117004865827897420) (lf 7852630117) (lf 7852630117))) (node (node (lf 927828394254614662) (lf 3326257) (lf 1062942977796046890) (lf 927828394254614662)) (node (lf 11289920815357025861650) (lf 954873085252239432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14027432133) (lf 8265006123018195828766) (lf 14027432133) (lf 14027432133)) (node (lf 15906726091) (lf 1004410480049553444) (lf 15906726091) (lf 15906726091))) (node (node (lf 972861642219094152) (lf 3440993) (lf 1062953972912341052) (lf 972861642219094152)) (node (lf 66524816023577) (lf 16643981352) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632852) (lf 116555749425192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926083956785) (lf 1004403883919212594) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 127005338427527) (lf 10940039198) (lf 127005338427527) (lf 127005338427527)) (node (lf 105015911309487) (lf 116562057658446) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826971) (lf 9298059828740921819182) (lf 1826971) (lf 1826971)) (node (lf 136905775456441) (lf 7674485120582419595272) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 7010555471708161441828) (lf 13355835527)) (node (lf 97318524510375) (lf 10939662376) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745221) (lf 9298275989428408090648) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 950352988990685192) (lf 1892455) (lf 1892455))) (node (node (lf 46730922074117) (lf 3244349) (lf 855780690384879664) (lf 46730922074117)) (node (lf 16443187365) (lf 123158389456992) (lf 16443187365) (lf 16443187365)) (node (lf 131405666967755) (lf 1116979577060458526) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 950373881725190182) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1269909) (lf 3178861) (lf 1071986461069115452) (lf 1269909)) (node (lf 1116998273120780440) (lf 105564793733166) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1777863) (lf 1116992774689718326) (lf 1777863) (lf 1777863)) (node (lf 66528306159701) (lf 950373882933149752) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 57727112241161) (lf 12482797626) (lf 57727112241161) (lf 57727112241161)) (node (lf 70922862583865) (lf 774706007527112728) (lf 70922862583865) (lf 70922862583865)) (node (lf 15101305037) (lf 1135002771931398190) (lf 15101305037) (lf 15101305037)) (node (lf 8389615675) (lf 8781397851398063046664) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1138821) (lf 1153060609606975724) (lf 1152996279987961864) (lf 1138821)) (node (lf 102815948431499) (lf 15033172035) (lf 102815948431499) (lf 102815948431499)) (node (lf 1153027620231119024) (lf 837764098891923480) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564909264) (lf 9298023806540972556346) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 5033287691) (lf 3375385) (lf 7010555472807673069606) (lf 5033287691)) (node (lf 7010555477762724118670) (lf 107214061568046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769540) (lf 1135001674701570078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 1004392886386851854) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1677910023) (lf 3457353) (lf 8707691962986127622194) (lf 1677910023)) (node (lf 93696104730989123407757334) (lf 10201464856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843418185) (lf 1116992771199516712) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960527) (lf 1044951123436044330) (lf 7449960527) (lf 7449960527))) (node (node (lf 303139) (lf 3309941) (lf 8781713142954398154832) (lf 303139)) (node (lf 68723839311931) (lf 112162668904506) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288921) (lf 116559776186452) (lf 6510288921) (lf 6510288921)) (node (lf 16980549861) (lf 134154579509308) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483200005) (lf 8658067521) (lf 738668408241160206) (lf 2483200005)) (node (lf 130304007577765) (lf 878307490654584856) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681115941660810297348) (lf 7527091320773662916632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1116998268758130752) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 3309863) (lf 8560226090190170095654) (lf 43433863667727)) (node (lf 106114751783085) (lf 107214866874426) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388921925) (lf 7084387480700872769566) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 950352989795991572) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3825410071) (lf 3359063) (lf 8560172056890246201400) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 138549069316126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680003) (lf 109958679560232) (lf 680003) (lf 680003)) (node (lf 70926084202577) (lf 950367285326413872) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1026915284114751620) (lf 3359103) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228341791) (lf 113263120072776) (lf 4228341791) (lf 4228341791)) (node (lf 680011) (lf 7084387489496965791790) (lf 680011) (lf 680011)) (node (lf 70926621122665) (lf 1071984269629177960) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2617319431) (lf 70926084087873) (lf 7010555462912068419604) (lf 2617319431)) (node (lf 25841409253391) (lf 1135014319085289502) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302181895) (lf 918817894384107544) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 1135020364117442638) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842271574514024582) (lf 3277107) (lf 9445669807928862441514) (lf 7600842271574514024582)) (node (lf 12550824083) (lf 954875282128011340) (lf 12550824083) (lf 12550824083)) (node (lf 15906480325) (lf 9150485867354883948574) (lf 15906480325) (lf 15906480325)) (node (lf 16040943787) (lf 1062972118612672548) (lf 16040943787) (lf 16040943787))) (node (node (lf 972878684850651272) (lf 3162467) (lf 936856480001851452) (lf 972878684850651272)) (node (lf 11511308769138242404376) (lf 12483657786) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9003002018649834406036) (lf 1117015860944044072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225898279995991730552880) (lf 950373882530496562) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1035923583015338118) (lf 1597480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 864796144299327662) (lf 138552290541646) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 2056395) (lf 9298077843139431333934) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 6125057697579801018376) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 40134926082057) (lf 3293443) (lf 8707691955289546227748) (lf 40134926082057)) (node (lf 105015240155303) (lf 138549404860456) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135164195684672269221896) (lf 864777994169024542) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 1004400582565707784) (lf 7047274535) (lf 7047274535))) (node (node (lf 1243039678253408260) (lf 3211583) (lf 1062946276330930224) (lf 1243039678253408260)) (node (lf 134152768077988) (lf 136352529055856) (lf 134152768077988) (lf 134152768077988)) (node (lf 131405666967695) (lf 105564659515432) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639757) (lf 1062972118746890278) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080595983) (lf 3309933) (lf 8560172060188781084734) (lf 2080595983)) (node (lf 33539064487979) (lf 116559910174766) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023635) (lf 1116994973712973882) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 1062972119954849848) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 31338833158153) (lf 12885450816) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222010417) (lf 7526983234382605828120) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980353237) (lf 8264979114614571089974) (lf 16980353237) (lf 16980353237)) (node (lf 16980598971) (lf 7674638242969750470664) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1138823) (lf 1153060609204256988) (lf 8560172030501967134728) (lf 1138823)) (node (lf 6862972516324592599178) (lf 1597552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1597507) (lf 1008900884732313624) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 9298167921729048674362) (lf 942183) (lf 942183))) (node (node (lf 1400971) (lf 3473695) (lf 828753594928267302) (lf 1400971)) (node (lf 8781505959783715618958) (lf 878304194132918326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769480) (lf 7600842271570151194654) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 1004399483456716814) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10268893331) (lf 3457357) (lf 9445669812326908952626) (lf 10268893331)) (node (lf 105015777091735) (lf 11544018974) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396716473473078755400) (lf 1135009369000722472) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131407344877742) (lf 1071972721200316458) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1351843) (lf 3424633) (lf 9445795942803289505896) (lf 1351843)) (node (lf 173731159212093) (lf 12483166266) (lf 173731159212093) (lf 173731159212093)) (node (lf 15101272277) (lf 1117015864433901664) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 140752454680636) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 8657969249) (lf 9445525677347623534606) (lf 10000343173)) (node (lf 1433647) (lf 89620399128600) (lf 1433647) (lf 1433647)) (node (lf 117111478853765) (lf 9150404799263056248856) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 9150503904843137646664) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3244331) (lf 9445804913718660546598) (lf 96217938911371)) (node (lf 105564995961004) (lf 954870336271843392) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114947140) (lf 7822257243650597011486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255283307) (lf 950352990869733412) (lf 8255283307) (lf 8255283307))) (node (node (lf 3825410057) (lf 3490135) (lf 8707908139066776682552) (lf 3825410057)) (node (lf 35737953558569) (lf 12482723880) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 1008918473160097832) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1044957720908464176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 56628540153895) (lf 3473791) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228243487) (lf 136352864600136) (lf 4228243487) (lf 4228243487)) (node (lf 12765696388744587329562) (lf 7600923345159537033262) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 113643749955258445950943320) (lf 1071986467847127148) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2617434119) (lf 141303956119745) (lf 9445795896623801139220) (lf 2617434119)) (node (lf 61026049810447) (lf 109962102112296) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490512007) (lf 8265096191712208519192) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1135030259722092640) (lf 15638241477) (lf 15638241477))) (node (node (lf 3422724115) (lf 3424567) (lf 7010564485504485965872) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1117004870861127756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523106831) (lf 8265069173412979130398) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 950352991003951142) (lf 1941613) (lf 1941613))) (node (node (lf 1269907) (lf 3342691) (lf 1153029265336860732) (lf 1269907)) (node (lf 16711622839) (lf 13825835086) (lf 16711622839) (lf 16711622839)) (node (lf 729111) (lf 1135043453861691432) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 1062972119552196658) (lf 7852679219) (lf 7852679219))) (node (node (lf 31338833174565) (lf 1597612) (lf 31338833174565) (lf 31338833174565)) (node (lf 860289795624386718) (lf 138552693194836) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810525) (lf 8265096203806836424750) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 7674584199774221926408) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9740205152083657170950) (lf 3449251) (lf 1044925280483246116) (lf 9740205152083657170950)) (node (lf 131404458762415) (lf 113262785298510) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147973) (lf 1116979577059868702) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1004407179635572744) (lf 6912794663) (lf 6912794663))) (node (node (lf 14295408787) (lf 3522881) (lf 7231979457584931782704) (lf 14295408787)) (node (lf 1499191) (lf 86871619387416) (lf 1499191) (lf 1499191)) (node (lf 8191291231262545068174) (lf 864786790262095912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 1153044111294464038) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 105014031999119) (lf 3285391) (lf 9445777905315035807806) (lf 105014031999119)) (node (lf 34638576115755) (lf 138550143057966) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 1135017068803883080) (lf 1826967) (lf 1826967)) (node (lf 13724936101522781798484) (lf 1099000916973879352) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 57728186064937) (lf 13423370312) (lf 57728186064937) (lf 57728186064937)) (node (lf 70922862567473) (lf 9297870665461944008728) (lf 70922862567473) (lf 70922862567473)) (node (lf 2072797) (lf 8265060179407863906358) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 828737102253850632) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204363) (lf 1720445434587955262) (lf 8781587002582412951560) (lf 1204363)) (node (lf 8633913991695749628042) (lf 16912769148) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1614019) (lf 6862972505321892069400) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 918839884616663104) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3195173) (lf 936839987327369254) (lf 13624500363)) (node (lf 62125695688745) (lf 1008913531129298998) (lf 62125695688745) (lf 62125695688745)) (node (lf 7181279307) (lf 6863008537417445982238) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487591464) (lf 1004407180038225934) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10671546515) (lf 3440975) (lf 936849882932019256) (lf 10671546515)) (node (lf 105015642841255) (lf 105563719991326) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556937) (lf 954868679756480552) (lf 123709085556937) (lf 123709085556937)) (node (lf 1076488969238724782) (lf 1153044111562899498) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1351717) (lf 3187075) (lf 9445831973799331790956) (lf 1351717)) (node (lf 4362592315) (lf 112163071557696) (lf 4362592315) (lf 4362592315)) (node (lf 15101272265) (lf 1135043457082949752) (lf 15101272265) (lf 15101272265)) (node (lf 16712130803) (lf 1071979319612260414) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1351813) (lf 70926889590881) (lf 1044913185855340558) (lf 1351813)) (node (lf 61026184060971) (lf 819744752982736926) (lf 61026184060971) (lf 61026184060971)) (node (lf 8412634141899923931268) (lf 7822257240352062128152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1135017065582559304) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955783) (lf 3457327) (lf 828755793951522858) (lf 113810124955783)) (node (lf 63225878470707) (lf 1116999922857476160) (lf 63225878470707) (lf 63225878470707)) (node (lf 12249124504285802504260) (lf 7379562407478526738462) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7181262891) (lf 1004403882979688484) (lf 7181262891) (lf 7181262891))) (node (node (lf 101715094446217) (lf 3490139) (lf 9445795916415010439224) (lf 101715094446217)) (node (lf 66524279136297) (lf 13825065000) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327672045589) (lf 954876376337989672) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722499121) (lf 1098994319367241776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88859811120682653817520134) (lf 123158389325859) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691405471) (lf 123158993305676) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056413) (lf 7527172397661583638574) (lf 2056413) (lf 2056413)) (node (lf 113643749955257345633878072) (lf 1153051261945249900) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11208302727) (lf 141304157438144) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 61027123585039) (lf 116559171977256) (lf 61027123585039) (lf 61027123585039)) (node (lf 57729259987013) (lf 9150593950447406153752) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1004380791356112904) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013756563) (lf 3309881) (lf 7674674293757002055728) (lf 12013756563)) (node (lf 12013838485) (lf 116561319690324) (lf 12013838485) (lf 12013838485)) (node (lf 12322785372643846045710) (lf 9150539910550412492830) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 68727060930661) (lf 1004403883113906214) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671579275) (lf 3260777) (lf 1153035862406725692) (lf 10671579275)) (node (lf 12953526425) (lf 16644407416) (lf 12953526425) (lf 12953526425)) (node (lf 974871) (lf 864791195556511798) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 122607895019576) (lf 16577880243) (lf 16577880243))) (node (node (lf 26940786663433) (lf 12215148598) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592317) (lf 16643981424) (lf 4362592317) (lf 4362592317)) (node (lf 6241820749) (lf 1008901981559586862) (lf 6241820749) (lf 6241820749)) (node (lf 9445854497302006923448) (lf 747672308961034248) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 83572078723204) (lf 3326217) (lf 8560145024297365651492) (lf 83572078723204)) (node (lf 131403384971431) (lf 13087637616) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 837764099294576670) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1044951121154342920) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876933) (lf 3227973) (lf 8560226095687728234544) (lf 10268876933)) (node (lf 31339772698647) (lf 100065759117336) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 95665028186152) (lf 1712209) (lf 1712209)) (node (lf 1135037413930401964) (lf 950360687853895722) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 999903581552427150) (lf 3441009) (lf 8560226106682844512324) (lf 999903581552427150)) (node (lf 138001528610995) (lf 113261912113206) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002143725928598) (lf 112161729675340) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549875) (lf 116011630624828) (lf 16980549875) (lf 16980549875))) (node (node (lf 10994520702000933650442) (lf 13691805772) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8657575993) (lf 864774695634141208) (lf 8657575993) (lf 8657575993)) (node (lf 1843297) (lf 1008906379606097974) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 9445561702846107680776) (lf 68727329366077) (lf 68727329366077)))))))
set_option maxRecDepth 524288 in
private def p41983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40540188419032e07340e7804900ca3f1c0469223244e404418f8ff501ae1d5c005877510d22192911c2f7243e3f2c3319021045a0acc90986590926237c4438ff920361ecc31e9231069e404418f9222a43b065c133922f035e187430f921ca46308b40cb8193032a3fac7fa8267245e06bc30e861f039a0b2443c522f801a003c0e78627043548b6116819706d2489c7f5826710f2085c30f800f035d489e1b6900490f3099c10c434fa43e08b49099015093240844438ff9032e00fc0d786590cbe406c80e87b310f20d3c80252239fea1d5c9048775119221a64cf8986869f3f2c2a0864d1ff20f6c3ff8779131221a446d91a9069d21e632f901d0c3a126481082b3045a221c7fc819705ee07440e68065046e099c7e38feb200a02341ed87ff10f20e4a904c0d7058136361268d8d1fd5233e43688ce9b1b08dc12d82592411117e331845e90f307fc43bd22111c51d560cb81ae896b46a407442b38566408424cc663045a117e0cb922485ff0b847fa42b39fc608b40cb82b305fe489c80d42ff845a221c7fc82fd202240140c8866f03ca0bfc3fb87ff0ff64074811865f08121bec35986c30d92407c7f5825108be3f1c0468895115621a445a820288bf09d415b430187e2304217fc22d110e3fe40f2866f0f66190490f8fcb09321a7422e88df0ef2261c433822d110e3fe43d98641243e3f2c0f2866f09321a7422e88df0ef2263443689010d320c0417f82fd0eca48b4233845f2029119e20f80470cca10fa22fd21f1f96117446f822d110e3fe43d986410eca39e473d8419084a00c4233845f08621584497893310f221dc4a189b5244648bc3aa901d096a1cd43018d93204621446c64755929e19bc32081910cbe1bf435986c30c36407c3aa8729103d48be11688871ff207946a4522da43e3f2c256922d202a10640188430a45b08b44438ff905fa404490f8e7b083e011c33284410bda153c2cd8597245a133c80e522d8e6a408c204886091bf14ec2a09015111b107c02386650881126611688871ff21ecc320921f1f96256c434896913121de43b9853b0a82186480a841f008e199422184ad099e1bac80e42b39fc6487c7e5822d110e3fe490990150832193401885412456406c3d9866f03ca48b43bc87f7056622a443388fb12b210c434c84ad0dc61bfc80e42b39ff2079433781910376126411b80071f963fe415983d9069a46a446f80eb10e321c4446522d83ca19bc0c889871312219c43488a911b606ec1a6823707b20aca915c22d2453065c913c659244b00fc0d752238be21542910c99f1165487e11681970086487c80e865f035d232e4d088caa43f010c11688871ff2065c16f82eb200a3fd481087ff032a1d5c32381af0c3a187c32c901b0f661dcc4c388671152232490f8fe324420b0c1b4836f1fd6025c10e522185ee0be40e6826f2021487e0ca81e505f6126400382c4a43b073c00b821aa437166490cc5f10a9d48564c888fe910f065c9099015242a003c01480431f960b641738ff5204240140ca80d70eae1504076888710ce2324163836906de0dac7f59011242f09a410b5215a42640540cb81af05ca0b64173861f0c7a197c7e58ff52042401480e80d70a8206543ab87ff0eee261c43388c9058e0da41b7836b1fd640441348218a427065c0238665035d48464b5920f93222282906c6d3013e08724a9c86b12a6186a904cfc7203e026c367821aa28722cc4cf89668e0717942cb86088dff1bfc30f8702912b064c029824f037903364d888948197032c00b80cca25344a4904850f0a022f2a894d209176a14145d74bfb868a0cec1a38bfa985b0cfc1a48c2c87cf0f9c894911f07c244d21f3c3e722be0f6c8b943e787ce0fcc8a1520ba00a408c1f98ff8a4132eec5e085091759396e3d78e5aa40f013c33781bca03310640198431085a406423185411f9548165828b9d2407060c5905019a042118c80c4cf399e61a546ba52019aaa354c3b68d469cb71cd43fc8e5aa3ff06ac08182f4a3fb026c364821e999b1a0c361871e91eb265c4cc88f48d631ac46388ccf0d263332487c983121d31de7f18fef04723faa358c6b118ee1a4463a46b18d2a1a5c67346af8d62187435751fb8bf214cc2cb857ea3f307840ea8fd8a3ef05540bc51cd8bf647328fac48308ee15fa797cf311e5e15fa8f9c6d1043547c61ea8ec4a3df478c38a51ed871a47ae3f987f10c7546f68de818123d3057c01351e7979602bc5b944998cde06fa249c4990ace124a8f2c41f0a92198422151e38d9a1b2c2ea51e18b4e052a8efc15702b2009a8eec5a70299476e4a286a1934e249a34fc6a10c221a7a8ecc49d0971475e25484fca3ab17ec22984a50a3213da8e9c7ef23a308241c551cf8bf214748e6c45309f5472e22985f90a3a13da8e4c5f90a3e179c30351c78fde205238ec6cf043d1c6e38e86270e3547161ae85a90299470e44c894d13710e1e3d3863a829f085c10d815b0da21b4c2ea4145829e15ac0a24385870e174c1c251c18d761b9a8dfc6690d7a1c4a8dec11f02ba06028ddc28b03a546e632a86a6a36f1bbc379863aa36b1bc437a863aa36705840bd51b18b2a0d043dd51af97522f6c8d6c187165946ae0aa817aa3533f2c0998ff8a34f407c80e87271fdd025604a80990ba946960c9825506da08028d1c18f0349) (q (ReplayFast.packedGroup 6 0x205c80f4549833a08dc2a488d5802e007c0e9862905ad152611b819d0a92074c00c806505ae3f1c317823d24b5152611b86270d06087c80f823f1fd5015e7f7819d1fc6015c11b824318ee09141208fc7203e404404d86cf06f6087a02bc057133e227429fc0eb1fae0dd416e9020858b196c0758fd7005200cc01790151f96107c2a482c486eb063c32781a280af3f8c7f78335057a06740758fd7031e22a4459925905b60b747e59005204200bc0d088a1132225ac93592451fd649a41ba836d06e6404493180570fee1fec811853f203e19cc35e924e8a7f101c1e7885b051a1f4c7e3901b0cde225202bc0eb1fae063c01781a1114625dc4c6864f1cf249bc10186150c321afc0dd81bd0ee61ddc02b879b0a7e0c342db88d5134e24f2937c0eb1fae193c0c78005037a185c337877720361504329901500822192931c0eb1fae193c7f7818f203a1ffc35d91c124de080c39e808d20463f1c2039262a48b03ac7eb818f200a00bc0d088a1132225ac32792710d9e1b24922926ea4e340140758fd7031e3fbc01781a111422644473896b0c9e025c10e821f045640743ff926f050640441ee8396a4df407480f91a724db1ad4373526b81d63f5c0c78fef1f9600bc0d088a11322239c7f1836924d2499c7f55259916622a40758fd7031e0bdc92c81b90cce1854339800500a6407c7e382031fd61b3c1428716a4d322cc454820103fe185400281bca4cf0da41bd901107ba0e42932c36901d63f5c0c7922d1fd60dec808900507ba1ffc1c95263851a0f3a930c8a124bf26444738390a4bb063c0ff525b843e3faa92cc0eb1fae063c17b83131fc607540dd52578b3215fa92ac6550d550c9633f819901d63f5c0c78e7b1cfa06a431e864f0ca2408480a86a90d561f0c8fa832500d20742929c18f0c8a06a28f2c06b03a11f8602291e48fb31f642b487e0a4a323144aec99112b905960b28163004d493e0c988a9116606f4002820290cf22cc43388e3072d49362f98810a497407c1468fc6a49322dc4568894a48f1af480f52458ffe4072921c249054d49061b48391200948fe1b48390930f08dc4b880532022261c0de523d8eba408291dc65f0df53fd64c888e6931f05dc06249878ce60a0c80f4971846e064417e81bb037219cc029901f050a3f1a464c6d10ba921de4c8896a90cb14ec2a0901505ff107c162c4cf08850ace20c864d0a8210c2075c03f01d506be4cf88c881d703ac7fc900505fe40841598fef032e48ec7e58865203a1ffc1629023101e1cf416c8ff5032a1d5c06b887710ce2324163836f1fd606bc0d68d9c858b0bfc81080eb1ff20b143ab8970858b03ac7fc82c512e30b647fa42c590ca0bfc8109005203a1ffc323923b1f9603ac7fc82b31fde065415e80d710ee219c46482c7058a0da41b7836b05ee3fac808840712e21964332901b202a1ce420c923d203e0a0c1e74971a00a48ec7e580d7032a0af443b886711920b1c1b78feb032e06be11381ae90e31ddc0768871131d21de17f9021200a219480e87ff0c8e48ec7e58967130e1ddc29d8541202a107c3328443095a21dc37586bb1fd5219691d8fcb01d63fe480282ff2042065c32f81af04520b647f589711fea064c1b7875701ae0b1c43288cd132222da91ec6b50cd21b9c30d8967133e253a91dc0eb05ca3fe240bc2892021203e40785bf102d33c6459886712db238c1c847d18cfe0744354806900d61f443e2857e9113107c2214877883e0bfc8109005203a1ffc32382b31fde065c73d8e7d0dd61bb43598739234e406c33c863b0d521aac3cf84770ec6173c38b8715050a13da436c6790d5521ae33c86a888bf25dc4c640eb85663fbc80283ef05fe408401f845f044e08cc7f58971203a064c3ff80eb1f960b7c7fa836f10ca21dc1c940eb85663fbc80283ef007e117c11982ff204240743ff81ad0c8e089c7f586bb01d614ec2a09015083e110c25686eb0ef325b443688e9072d03ae1598fef200a0fbc01f845f04660bfc810901d0ffe06b432382271fd61aec0c9897119e207dc0ee901b1fc648ec373896712d6219c43588b31112262c1018779000600241a480eaa47719fc17f9021200a40743ff86470d76064c1598197234e1aa43d58779130e219c459886504060db404690111f8e0a2491c4cf185fe4084802901d0ffe191c35d82b31fde33c439c91a7203619e435487ab0ef2262c43588e7072d33c637382a7246e25a222fc2b31fde065c0d786590cbe406c80e873903ee33c217fc2ff044e117a91cc065039d48de4d088c2a46b407c7e3809b0e3948ce0e581cd002e189c10f52258cfe406a17fc663032e48944b88feb03260acc7f7900505fe219445982e710ce3fe447183ef07210bfe7f5836f05fd25c67f582b31fde31dc11e897100ca3f1a4b8cfeb05663fbc0cb823718ee08fc0e78683203d21d643a8970a463267c454522f8cf21f2435448ad90d622b24abc61b10ea255a916c6bb0401489e36286c70ba9488e3618716a43f3fac7f78c7704760c7c80848df9152267c46048878c76009c0e4863b004e1e9c093833090d32304154486584021aec119901c869f268445a42b3845a0acc1a7901104de065c4329224869f0acc918922d069d219690f8fcb0cc6408411682b32426196424988df110e3fe480d87b30c7a187490e8feb2462) (ReplayFast.packedGroup 6 0x4832936c275241a49b2938c0c500c615fa936d02324da0bdc0148ff901d63f5c0eb83ff24e20d048d4927306d2401492e83750ff6228c1c988e992ee23a2939c0dd033a03ac7eb82d70ea61d7481090050c9e0dd43fd88a308be1dca938cff907fe03ac7eb81d717fd49b6204926d204600a47fc80eb1fae075c2fb85eb24df2d145a18843169149b60148ff901d63f5c81181d71cfa1834935cb45106e2d0a933c6790e2d49960148ff9069a0d2c3d891a924bb0b8c81041a9869a227c4d088da81db00a47fc80eb1fae08c480e900503523f8c0eb80ed05ee4972931c08d049e080a92ec0eb1fae063c32580291ff2068c450899111ce227c4d088db07e20d2c8d482e320421ffc1cb40ed84463fac0d48fe3046203b480e524f84a2493a076c0eb1fae063c0148ff90c96075c0d188a312ee222c317819d01da0da416b80d101ba12d2927c673249d12d60758fd71f9600bc25a40ed81d63f5c0c78ff9200a192c0eb81a3113a267c45488b301da4044450899111ce494c906902324161ff41c9520d88120ae2076c2fd01d906a60148ff901d63f5c8028231203a192c359862704463fac0c7920d0352000c92c901107b60db46788204a4b30674137831f0399483680286b301d63f5c0c7889d133e22cc92c820506d2483292cc627033a02347e3806504e2073a906c6b301d63f5c0c7820504060db411b9011063e205a192c0291ff203ac7eb818f0352068432281d720360c947f150198bca153a4b8c0eb1fae099c1348fe32022075c4b8490381364962221c5f710210ee645488b301d9037e0b883b8805300a480e80eb1fae0b74810864f01be0da40c790050ffe110c075920d1fad015e910889c8053037c02b815b0051015e06f805701d63f5c0c786c50fde0b6c16e8fcb204200bc32781a9114a2504481823101d63f5c810864f0df61bfc32e8653095a405480c901a805339ec73e83110051496e4a08902a4b309ac10d402980ae08c401441a78fee1be430e87168053067401486c9034e025c10d41a78d92015c0758fd7031e08dc133826d04d63f8c80f8fc70ce6014c37e863d0cba194c80a901b0066076c0d381bd23eb48c444e44cd9032408a014c4cd00523fac06f836900ae0e2c20291f5113a267c45982b724a703ac7eb818f046e09dc9238200a3eb03ac7eb818f23ea406c32986fd0c4e1aa43e790210c9e06a2266c4cd0dfd483601782db1f9547d607592531fad21960c781a8899b02ac73d8e7d0bee0252221c1a91142264447383948623131426885d485a717dc0b540df81d63f5c16e90210c9e0b6c7e5802f200a015c0ce818f035222744cf88a911660b4c06f82d705ee0c4418990111fc603b47f58223012e1d8410b8d8d0d9e09ac80f8fc70ce6014c0e040ed849a0db410081ff0c2a00140e040df81d63f5c0c7864f005e06a445189771116067406880df059603b40128011003e39ec73e853b0a82405422188651fd5110e1118761241a187c3688443099a1752432c541202a03ac7eb818f0c9e00bc0d488a11322239c4b588650cae197480d901d0ffe0e541cb854906da0f6480f901104ee0f3a432c541202a14ec012801101d63f5c327844310ca12b480e87ff0d761baa4c6c67b0c751dd6202827505711d86111821c8a931c8493642d380ae0b6c7e5900505ba40843ba87ab059a03ac7eb818f0c9e00bc0d488a312ee26342a4901b0f5e408c205836702520b4c3b087530c6a1884445819d1cf639f48fa87770a76150480a80410882110c2d384cd092e0254922c457004d47d60758fd7005e1db407747758ea618bc31080eb1fae063c327802f0352228c4bb898d0ee61dd43fb87ff0a82407480a84cf0df115263a986290c4203ac7eb864f0d521eac3e987730ff6408a02bc19d01d63f5c0c78e7b1cfa3fbc02b81d503da3f8c80d83130cfe074400c806b00d2152416b82db05ba18843af8fcb204215fc017864f03521f5445286ad128211748fa8903202a1f4620c8541085d15267f780eb1fae015c0ea8fe3062606740f6901b0cfe07440328fc7003a073411b818f06d20b4416d82dd1f964084017864f0a7e3fac0d48215113a228431d899f1322194c45988e724ca407229fc18f011a07fc45b8991114206a202bcfef00ae15241b4925d046e1f447f5853f24b603ac7eb86830cfe407c80d864524b11f467f780570a92497411b8313033a39ec73e827f04f6407c8089005248a469c39687312036408c32987d0a4bb0c4c0ce853f039549660758fd7031e08fc35e9259040114fe1b480eb1fae01947e390050a7e2274450899f132222cc47392671fd608f4046925ca4b322dc4c888a10345152602b8313033a152492c8629039949660ce831305ae00640e54817833a189c31781d300320b5a2a4cfef00ae0c4c2a4819d1cf639f49359263003201ac034806505ae3f1c310875f200a15fc29f889d133e22cc40b8feb24b21f54354526b9fde015c189854901d63f5c0c786830cfe407c80d92590e5a19147f581a3200a491444e9011133e0a1c4598fc7102f023440b526380ae0c4c0ce81d0a4b74014189819d0a7e22744cf88b3102e02347e391bb050e469680f90110d7a469292cd01b1fde015c189854904fe09ec80f90110e5a4014922c53f07ba39e644f9237054d205e0758fd7031e080c92e86bd06da))) (q (ReplayFast.packedGroup 6 0x6f4339901f012e1c7240bc0ed034e22744cf88b3033a03ac7eb818f06fa404418f88b5102e2354450821f1f8e3fac932901f0d06073245ac37d2022069c44e899f116603ac7eb818f04f60a24143926d1fd5228603281ca8d671b2404b822b04390df6359823700523fe406f8fef07c603ac7eb81e906f91ace0148ff901be3fbc1f180eb1fae07a41628feb04760df60d3889f1342230c15242c580523fe406f8fef07c60b1404b80ed00523fe40758fd701be3fbc0f4819d0e3a087c364837c86ff03b40148ff901d63f5c06f8fef03d2067404d91fd0e3a0df68d38e79034d0c0691b889e858b03b406f8fef033a0924123923481db00a47fc80df1fde0da4076901107c6401493081a780523fe40758fd701be3fbc0f482c481db0da40148ff901d63f5c06f8fef03d2063c1bd837f06fa3fac162889d133e22cc076901f047e1af410040ed80523fe40758fd701be3fbc0f48feb058a22744cf818f01da08dc14492691fc503b60148ff901d63f5c80280df1fde3fac1f781e9058a22844c888e7072622744cf88b31cf639f407686b30d76407418881a681db037c0758fd71fd606740c782050402023463b921f11b5037e06f819d01da0c044b888b51fd525c604b9216916b25c4162889d133e22cc06f8c1104ee491c45a4c1181da0ad246ac19d11a922d60758fd7031e08dc13a8203011a3f1a180c97101be03b401480eb1fae063c1b4837b1fd64014162889d1142267c4c888b312d6494c45a901d0c961aec102808b011a3f1c18084ad0dd61ff48118409056d22d606f837b1fd603ac7eb900506d200a44b882c5113a267c459925306fa0dfc076818f1cf639f418888b503fe022c04683011f8d25c606f80291ff203ac7eb81d703e23f8c1ba901a916b39f473d80df06fe0df4188837b1fd603b4014819d046e22d400b80931f8e095c127901f1fc61a0c18f81d2916b08dc80283011f8e095c45a86c3203d0c067fc80ab001a00f406283bf2352051418048b5846e095c127901f1fc61a0c38b44cd8cb6204206fc0df0592133243ccff51141133626683d901be0da443c900524c20b1243cc36900523fe40ce80eb1fae075c0f88fe3203619fc0e682671fd622d4459899f11c621e2477c5a50afd21e61ec9240899b404407680291ff206740758fd71cf639f443c900507b6357c677833d05fa0cfc0f88c111fc635c480d85a90cfe07340e8827300d601a480f857f0f8a133245ac0291ff206740758fd7031e075c0f88fe3203619fc91281cd1f8e08dc04681fe90f30b2406f47b18d9221e206fc7b1202203b40148ff9033a03ac7eb818f12e2075c0f88fcb1fc6406c7f592251f8e094c046900507b60db460781ff067a22d44d088ef01bd25c680880ed12e23fac802836d19d925c680880ed00523fe40ce8d8d12e222a44cf889d0589363667582170432363400b8627039e3f8a3d8d011200a46947f587b11f9703b40148ff9033a03ac7eb81d703e23f8c80d867f1f9546960ce80291ff20f6c07680eb1fae063c73d8e7d06da33b40eb81f11fc6406c33f92251f8e094c04681ff116a268447791a505ee037a8d2cced033a35740e8833f003201ac0348d6f05ae16a43af857e91b71a0c7e3806503a51ec6162889d113e267c4d088a911b61ec2810c653202b19fc3544fcb84ce085c00b81ce8f6304a480880ed00523fe40ce8e7d12e2085c10c8017001e007c011809b0c5e1b3c16b8fc7203e0bdc08e825f069646f46ad839d18f50dd60ce831f0cfe09bc0e640ed81da088c7f543258d7a493a076d00500523fe40758fd7064a3f8c0eb82c5113e268446d837507723f1c13a80ed02523f2c128901f0f62483481147b187e60d443d587b10f6a408480d865510d53f2e7fc80eb1fae075c162889f1342236c1ba83b91f8e09d49068cff2046482c4188350864b00a47fc80eb1fae40140ce818f202a07c480d867f244a49647e39011011a094c1ed836d03fe22dc4598991133e22844718325072600bc1188fcb203a1ffc92e501581da04a4162889d113e267c4d088b311b648f480a826f04e6469280ac19d01d63f5c0c79015039a006403286290d060b5c7e3901f06d2023435e8257040d49b680f8fc724cb1af412b808d040548f60148ff905ee0c7c1a583db202103b69328fe301da09c41118feb200a019480ad015058a22744cf88b3033a073c0e58683063e4692912c2710cfe48e280ac0291ff206740758fd703e248940e740eda4ca3f8c1118feb1f8e03b41298257247a4042076c2231fd602349328fe301d63f5c0c7900501da4054162889d133e22cc10186bd247b407c3419258858b03ac7eb818f058940560758fd7031e40441b681ff116e264445081a30c9608c480e40ed80523fe40758fd7200a49947f180ed04463fac0ce818f03e2406c33f925920220f6c1b681ff116e22cc4c8899f1142238c1928393006608c480a901d083e195c3ff923d0c7549961118feb00523fe40758fd703ae0dd49328fc70773014c127818f077206f430886150346015c93143b9831e22a4455899f1342227445a81a30c26498a1bac0eb1fae075c0c7901105fa40141dc899f113a0b160d183750342192c81082c5203949960148ff901d63f5c0eb926d24e6408c01480eb1fae063c9058231203a192c0d1889f1342236c932527384ea) (q (ReplayFast.packedGroup 6 0x4d064138fd6a67f17e42d0860aa67b055499dc125079a06062fe8180a35717f48d5454f8b36153a352c5f70b4a1e1c3ed87d910221e8435293108a9f17c429981070f16153a99cc161079605f62fe817ca66f4a8c3dd5335806a01fa999c6550f2a4cc631486a8a65f044418752bf8be214cc08392bea65b15f40a4532b8bf6114c2bf497f88fa15fa47fc3c9024a0cb228fc5f90a3d21de43b88fe921b25fc4865329935a24664a689189b1b24b44d6446f888e47642378d8d12254c9e32c86aaa64b06cc85453239cf211b228fc5e70a3e1822990c33f0f361eea98fc32b10054c762f3931b8a36134a98cc355258d4c5e47a8402a62b1e1c3ed531391e6100a988c7ed0fd618ea987c5c1261b174c40a530b93322432984c06f16a54a4e3de8993135f26c44d7881e932317e494948cd93222332983c7a30f0e0d5c3ed53058fd20eac3ce881ea6071e8c1ae87dea6031e1c1b187d89fcf17e47f352ff867e4bf63cd87bca4b3167492c45458a5a151297dc5fd1fcf17a47f352f98bf2182a97bc6930d2e35ca97ac42723094bce223847092ff26644bf52f1832e0bba977c7df0cfa15fa976c42708d921be005894110dd49663c89258a5d7194c31d52e98a5a038c2a352e78f1e1aa296bc7bd0e124b5c4cd492d929a24b2972c5f91fcf168c3054fdba04e3f6c0ed8fe6923726c448d52e38fde1e1c40852e18fde48d296fc2a316b94b6e3cc92daa353066c8d452dd87664b4a96dc70b0e9e208c96cd1a512f5155e2ab8555061d10ce2998432916714cc45952d78e9e26064c18980a5ab1a4c3de478f8f1e205246ac5fd11a946ce2fe91b2a11f06cc84752598a6617bc92c52d383660c3a968c9b7117f260c45f49a58f760cae19589a4a56b4ad43dd527581ea06ea084c10924e94b3e2fe812502c20602966c57b0af20cb2965c4a50ba923e629985f1020e23e2964c5e1124d0cae4d3899486530ca42be832a924f1f943cc852d0b0e1db449352c781fa0474962c59d02914b0e2df85c107114b06296876d0a8d4afe3c8854e99df17f467752bd8b464aee08e835525094ae627780ca924f151c493892d134e25344ca89b3135a4ade3db881d0e42200295ac6a113294ace3cc8970a43714cc90d48e1934e2382958c7e51fd54abe01a80aa91a726c4469520d8bd605542fe81190b4646ac8fb860b080e48340b54fef8be23fba956c5f702b649b4955c2e902d54aa607d92a782b60b4a952c1551ff14a8e8d28992a543111c497c9b1125e158290cc533243123e62ce854e91ef23e447b529f81f60b4a94ec9b71243260c490529b857a0444186529986be051294bc35f08294a5642a92938bd2182a8f5c5910d221ef210ad1eb04294a461db9216a51f0eec206528d82aa482a945c58b0a26180a10ac3c707120e2c16a8214a51319fc3555287812a009a942c0fb02913f5e2fc85a11fad4a0e3d187daa4fb17f493e528180b6020a93fc5750afa49f61df91b2a03314cc80c527b861a235e4cc88d69127266444952798dc6467a93bc7a10f3e18ea93ac0f7004d49ce2fb926d8fde2042479c8f3135d262e4c8898aa4d3095c878454b8a66153a219c4330a95497e32986faa4bb14cc2a5494b929a252a92cc0fd0a9d022622b857e810f021c0068088a4a719e4927c6530d55492e3be87890c75491e1648384a4831f9c1c78802a47b0d8420852378bee204a91ac2c90711487e2d48148a42f1c2c410520d829a024c02d8fe2a41717f41e1812502f547f62d48c76a3cb17ac0b548d991f22362676cced124d46f608b811b004d39f62fc85a11cf946a6364821aa34f250c8d2c9b1135d407e164832ca03b0b241ab832ca0231e741d0881e9ff303ec0b54ff588261f2c2064fef81fa05aa7f5c79d076a207a10ac2150c753f8e07c80f1004d29462fc8a509faf17ac3054fcb88a6125a7e3c9a7134924a64948803133226a273ec5eb10ae182a73dc4731cf3249c6c6c9a7121535c62d4836519d5357e4cc892899df0f2409291b292e31f944178971103e2694676c9a71365224649389a7112129462d08a5099d704640a44c77823a0522608c77b0f0618ea44cc94d113129462f488510c15261e4a5894d133923ce4d888f292e320bc46dc7e51005235608c91b28e0717e438141a58066069245ac5990be21532459c5ed08661532454c073114322a44cf887a902f1a1c342857e896b1b3c38b43b98c821ebc34c437f83321a1c8f2437d8c66189c02f81ce864b497c46642c58ca61aa2140c08d0161069e3e780ed8caa1aa206fc6530df900a60758fd7031e00a47fc80df1fde07a40d3889d133e22a440b8fe301da0df480882c51fd60a044c38fc6858b0df480880ed102e3f8c0d3889d133e00a47fc80eb1fae037c7f781e9064a0ee492540ed902e3f8c0d3889d133e00a47fc80eb1fae037c7f781e901da3fac192901f18ee33ac454818f046a1b0c16281bd0cce1c5a162c8a11f8e00a47fc80eb1fae037c7f781e9102e03b463b81a7012629444518977111606740248007096a03740ddc03d004d03b64508fc7102e3f8c07681a7113a267c45480291ff203ac7eb80df1fde07a40ce818f058a026c808871d203e0914339837f03760f6417b83ce9143205c7f180ed034e22744cf88a900523fe40758fd701be3fbc0f4819d031e090c1dc80531fd6) (ReplayFast.packedGroup 6 0x50c6345829b0ea150be36c886ea85b186c47d542b8d9e09fc10d523b8d9248eaa14c7e9075a207aa13c0970435509602f9334a84700ec444542188461752a0fc06d092550760e18026a8370eb490b53eda7da0e42a06c8492819407e2b585690776407a970c16125c150661dd9414a82f1e643dd541582b64b82a09c6c30c75504619482ef243a0e1295bc7e50f324ada38cc2730e31503e1a486930f7d50364218d9ea8172194a04c905114d501e2d19400a80b197421f540382be02e40bc54018bd64be29ffc70d0e994dce2a19373097d4ff62ef91d926e6150a9fdc91913714fe63f38936a7ef244425e53e792824c2c49887bd08e2042c19a93e6a7eb241c4ce53f382264ac49f8c79d27df24c44da53ed92a6239a9f5c11b01054fa6020854ca7cf01b40a653e588a613d29d0c6e3274212da9f1c49d126d4f86020843ca7bf198422053dd888e498a9b7c5d90b061434213936ea7b7060405bc0b7017a009a9ecc5f726192536032894ca61b4c3416953d78d2e4bfa9eac5f527a7477c0b542d585aa1d8a9e8c79d26cd4f3e3328888a79b04648fb53cb8b7605aa9e4c92112914f1e08c814ca78b140c93153c3808222229dcc0fb27714f062d984bca77f114c29253bda34a246c3f28709103a156c27153bb8d861bf29dcc36302894ede212876524b94ed62cb92be9cf7109c2ef8e7b0a894ece95a8546a7631c1440e53af820e15329d6c041087d36366c68800a75704443ce8907137220729d4c4dd253a20729d3c0bf23ed4e9604980aaa74704948fb53a18b6620029cfc03b01014e760368494a73702b40c0539982b61fbc9ca538f907a1f943cc938ea72f26d40888930912f248444b408980c602229cac8131022175432d86c70df94ba63b292e8a7271b5c25f53918fca20729c7c70910394e363d282cd0ec54e2e2d9881ca713025405553878ac2243c23849a78b2e269a9c2c7e50f3220729c1cfeb254646c29c0c16103014d8632a91b90c521e5273cc4731cf2150a090c12126c11b7e36f8800a6ff1fa43cc8833103d13ce8f184f309554bf61a092fca6fb114c27b537ba62220429bcc5a50af615f424787dd0cc222224cfc127133d4dde2d088510c0d476e8ed8542a6eb109c2a284b726e7245c4955371a53a20829b7c5450d42251430153238bbe109c99185448b6f16dc4dc536d820e1e529b5c11f004d4da63cc93678fca207a9b2c17902c20f3a9b1c931136a20929b0c2cb01c14d7e330843ea6bb129427a535b888e138a9acc5a126af17ac3045355a3460c0415653538c8a468a9a8c5d9107e1db430191db0a8d4d3e08f80e0a69b154423382f490df21bc49d534b8fd2207a9a4c45112754b6e32b843ea5934b6c3db529192824a4496484250eca154296ec83f0eda46c296dc55b08d94b2634888490f7d4a4698589410d222124236855b0f79498e24e84dca4670b24194522d92361372022c045087d482638583b31045481e38484dca3f31f9494851f18e0a13ea8ddc03700761532616c0610afd26c632d865d0fae15e62bc848e934f179430349a18dae20024cfc121004d266625b84dd123624424cbc83125b5249e41889268a7f08f429f414f8336053a4c4c79d25b9261641892c8930717f48f841a58ca206923d8c1990f6125e60cd92328a9318fc2a4476183361d824bbc19124c525ce1a28c2c92d3077c8fc4965832a48224b1c1e7240d25560c9922c837306440dc494d833246ea161c19505850b1e0ca82c68583065416041bd832206f20e0c1910381080e0c9820283ff064c0ff420583260812100c1930401081e0c98206885b1064216442f883210ba218c4190861068e0c781a28a8f14b42a345438a5a150a0d0c18f034116de4a685b6920f25344834939934224e24a8c9a1131123f64d088fc91cb2684472489f9342227a4a7c9a112d11b064c186c0922f260c48b4931933224c24a0c999132d24d64d389349227269c489475993621d6249bc9b1126d23c64788978927f23c44b1490591e22412228c94108a1248e4a089229137250444d48859282221243ec94110f923764bb88dc911725dc445461b933e186a49ec99f12e522064cf88808eb326143ac46c192ca1b0230dc94f0c3524ee4aa861a9273254430d45b7927e16da49bc93b0b6d24d649e85b68ac324d42b0493392721582498c9330ac1241e49b856090e724c42b04451920e1142005c873001517b633781bf832206fa219c5990bda10ca9a3c155268b04640bd51b18f3646c2981c5a9260547f61ae91fc916b14cc45a52958bf24a52159c031056549960c992649207066c4815239833248e28fbc5fd23ed47ce0cd91f2a3af17ec8eb471d83361c7221dc41f0875110620f84408ec714dc3b140e18a7203820e8c19903a1074e0cc81d2842f066c10b460d8bf21832304c5f90c11181e2fc8606839f06640e741cd833207320e5c1990395154629985508a9b14cc2a644ab884612aa21ec41f087910fe20f843e89ef17ec27b460f8bf2183a10fc19b043d08660cd8218843b066c10e421b8336086a27cc5fb09f113d62fd84f489f717ec27d44fd8bf613f216bc19d05ad471608e91c482ff17f40bf41798bfa05e20bdc5fd02f5147e2cf851ea59f0f2496746b383361aca912c19924494876110921ca393167c8e453438bd6182e2fc859f0c15)))) (q (q (ReplayFast.packedGroup 6 0x32baad2c5fd1b5e0ebc64a554184fa5502ad1c04f2ae1568611b825f04b63a5caa08edcab3f08dc12582451d3e5504772559d8d06073aacdc8c30551566602781beab2f3df41fb8fa4ab2b17142fc85b910be21843c38814ab273c6411e8ea6aab317ec2fe80932ab1033e2fd85fd00b6033a1f1c3dd07c63d7aac8c5fb0bfa032aac7c6bd04055636396958b8cd21a6aac4c0650126033aac3c5f910b20d8442f558580a60974ab8556d8bfa55b41ea558380be009aac0c3f11e4d55fe1d78c6aaafb483c0d1557b8bf238c44168e28aaf319e42fd86c30e2955de09b807090d348c443455758bf20fbc1fb8ebf1daa55ce3e98860aae319cc0de556f811a54d2ab6d56107a555ae2fe8da091cb239446148df80a6237aab4c5fb0d9e1a0c38f55678bf61b3c33c871eaacb0d4c198556381361c72ab0c5c70b8a0b241c6555f85f63442aaec2e10659556e49f88b0aab3016c063555786be4a12aaac227045a3beaaa9d54d0bf217f407d9551962a553e5a1818515f155362e385b902d5552e2e385c50bf217f42dc816b01f60b7c1c694f29eaf3d5caa4c36f29e5551e175816aaa8b1a0c91c55418bf617f4aa05543846e17ec2fe823b048e3c64753954181360194067553daa7a3dac79381ed1d7d54fe2d487deaa7b54f479b81f11d7554f60f481f71d99157e7968efb04aa3cf2185c3ad076e31fa184c30b0abe0c22a9dc5a50b5202126b2cd65067e366aa9cc02b2345240e3648225120554de90886e8aa6b1af411f82a92886080aa99c0530cde237e12182a911be06f2482c6110c2a1ba243fc073120a21fa98ac853262954c63888820aa5f111c28384de959f2b445678026aa5b1e64418881caa57168c0a452cf81864b3aa94c59b0bde1e1492e536990524da2a93c4850cae00ec22055258af611f40a353738b0a4dcaa91c58b0a0e180aa90c5dd0c05506e3f4941aaa3f142c384951d103a15542ad860327921372a8ec9b7137224844a584dd0aa6180aa8dc58b0a2626baa8cc097043d545e01d8657090a10faa8ac6930d2234b2a65c7992995544e1578716aa232b9c5748a9f14ca2a2c349833f03664262a87c2d705e5543607e854c9ff73fec0eb81ef1fc93fee7fd81d9213141664c089489fbb17bc2f988889fa31974330880e88db14342364fcf9fa207b40f081f91f9d3f467e881f303b63f727e8d0591fa1542e367942699e72cc497b8cf31b35542617a80dd05ad541e0ed81a2aa0b197c40754f58b1a1444a7a550383b60784832550195d21a4456454ff830a28e2a7ec4cb0a4953ee32f8754a9f306640e8801d236953de5738ac90a122b6aa7ac84928bd53ce5ca8b01030a2c72a78d4330d5153b613694eca9df51743de54ed8d9e086282cc1e720b12536341894ca9d717942cb92f8a9d319ec3d454858f325212a73cb0f0a222c1aa6ec57b023e048ca6e84f6a6971e649a554e58bb6180aa71c5db0a22180aa70c5db0a1a180aa6fc0bf29bb02e401354db8be24972a6cc5f12919535e2d784dca76f178c9db54d58b661372a69c17f0ba215ec27e53b78fca1b8c2cb85e525f2209c38184ff093a4e3c4d989131f8e12dc9db8800a9a3127438484bd27f62072a67c5bf0b820e2aa66c8290fca532e3dd92a3103953262bd812309ee12a401354c78d8e12aaa62c599092d4fa601e93e8a9871a448cc4561924215828f4d4b902fe05f409191e8a983024c06453fd82aa17d40b5530b877e104a236c427088e17649fe91d9122a244c985894508da1ebc30154bf8fd226baa24c5f728922042a5ec16102f952ee2b5857b092951b63cc946ca973057408f817aa96f1e7418654b5a81210b29a7c15d269d52ce1df817ca963047c93e54af8bee52b60aa816aa9571a6c039887d12c152a62778524a94f127427054a590623172a51c83117b152861048384a93f1fbc1c4549da4fa4dae091936aa40f143c24e8447240d526e2c38591189151063cd9440a7eb4fd43de5499905220c45f05387888e4e1aa4bc7e70dc62012a4ac0c302f9524e3f29382a92318bc37e548f82ae12ac2ea548d82b605aa9b9c5df084e4dcaa45c56b25f1522641488331c2d3686a448da1076e0eb464f4da199220ebc6d0548987660eac1da8c92a90f1a444cb547f8b1a51faa42c79d186d4d8e2239362a88320c4a2054839046520695187bca34f208c8d38602a8ff161c2ca8c56a8fb177c2a34479890e11e42bf547b8cfa19ec2bf5479a8f213da729c5d90a8d316e62d858f1ca551e614684f4a8671954a19546d906651b2a3bc193034921e643c8396a8eb14444d754738a2251c63ce89af935e180aa37c5fd07ad51b62ec93b2a8d73efc3ff8fc2a8d3109c2a2546799da4ac2a32c3b5076e369aa31c7e528c34cdc40f545f8f7651764c38602a8b72c44a2ccb2d030a2f6aa2bcde107663802a2ac83317b947ce1c491f30709514e3f7881323520e32a28c08d047a07fa8d4c22b2351513e1de91d0a89b23644dd544b8b0e1db42f093b2a893174c0b55447a36251169519304a4f71e7493d89b4a8870d3c4615441a66e4c1245ac437020a22d2a11d423091d50fe43a86e89ab30ed41db8d58935f26bc4a15309a6122cc2a1ec76d0f7550ee0078080a8730f04207528386b64a0a9bac58526e9002e482800aa86f1c2c41154358f0e1f62a19c653101d) (q (ReplayFast.packedGroup 6 0x3a9475482412b7e55a47484ea98bfa569478a8c909d4b3a7c2e385c51d2a0e2c11d95a487ef0f8c3fb95530bf617f438d83f70572032c74e8ea71d523aac3fe8ea5045e08947478e9504aa094474f8e91080a3a640f881ef2be65584aa44ea98fee17e4204840b10b23a7c74c95c71d2a08841128e8f1d4a07c43ff8ea10f923aa27d0c7f7105620bcabd43f796e617ec38d85fd01963a9c38485fb16d90f8e2fd83f71f420f8cafc8f9f2c272dcc3848b6caaeb20b44158dde87c70fdc7d083e30bf6088c78482570e363e7aaaec6b50dd13e861f185fb1f42097c129871b04463c627d0c3e307ee171c2e28fa11b47088c1c54c919b4632541d08c909b470e941da8da29f43088c7594f9d8bfa0e7c1d28c929d6717ec2fe8b650e360ebc64b8c9b0e123e341b68f1887c70fdcaa985c70b8a15d42bb95750716584c1f18f2d2ad6232caf58ccdac060cb21f1c3f72aea584c2e385c507163334ab588cb07c61034ad248cb8fee17e41a9835710ba232a666c3f70fee554c7be8ccd1dca07740ea8f631d8a0b9c7d087fb2b0e3e92666c3f72aea3c247be87f72aa617e46668f9f24ca22dc4668eb31f421fec7d2885f2b0e10327a5c4d9237d3ace7ce95eb1d8a0ba416e81ed03d63acc7a595f301ae0dbc17b82c09f3b15d42bb82e705c20cb4b064ccd9efa554c2fd85750aee575c66686831f3a07343ff8fa105ce5572b09d613048e08f478456139e5a094c77d5575aaa655d411395eaac1f07dc0fc8e70ac1b3cb47b181dd03ea07dcacbd5f31dc955d6aba87f72b0d55d61fb80ad2aa65784af595d72b7e232caba923506c220bc4b25575abde3d0a91ac5f9105a36be4148de092cb17e44b248cb86a60d5478a88cb1b5e3cb47a18f2b07c2569278ac5c70b8a48d26d7c5f90bfa36bc758cc951b7206146104daf871e565c1f58f96919717f46d78c930306307a1fbc7f72aa617e42fe8f1507aa0f4cab682f706d20b24b068357062a2174af0960f2ace584cb0a88cb1dba3bdc77883f704962592465c5f9119607541218ed52aea25964168db89197014c7918f3d2bba097433982e903823ac445588cb12c958567618f2b03aa3b8ab09cf152c23088cab6560fabaa0894aec95f503b63ed47c287fd1f59583678a954d0bfa0f541e982c90aee15d4197956d0422554cb0395f0ac17582c0fd81ef1d99582e74081f11cc5582601b8082ac0f066c3fb85c50aea17e42b281ad2bc20bac42e938d2bf61f72af8c2232bd53c5678a8407081257c47af95532bd6553417582332bff3ddc3ff8f6eabe33c5420384092aa657c40ee95ff2bca3b8aaffd5531e2a102420395eb2bfe5816175954cabff554caf881f703ea077478a8409080e57ac0d695ff2c070b7caa65601863e57caaffc1970b8a15d43b182331f6657f4afd837d1d0a1ffc74555fd9dde1ffc77a55fb8cfe56b2afcc5fb0e353ece7d687ff1f6557c6aa98f150812101caf58f2b2a9a0bac7a087ff04663ceaaf5d53d2bd657e479381d703de57f2af5d53d2bf63aea78ad5531e2a57acaf8829b2a7a57e4afdcebf03ba07d475a95e31cc557e60ea81e903d63b7caf18e70abe357ac78a95532be257ecaff95f904623aeaaffc2311e4d57e6aa981d703de08c4afe55498aea17e42bb85fd0aca0c7c17682ef0cb657e40a68e751cde552473455f980be00dc0e795f900fd57f6a9e8edd2bc639aaafdd55328d657ecafad5f51da957ee7c887f70aea075c0f795d9063e0bb4af3805f006e073c03f861d2bf318a433f953f02021e52af3d5e71ce957de02f81ceabe357e411895f71daa57c47bd55f9aa7a3aec793868b03ae07bcaf98edcabef57d4af8946ba8d63d7aaf8c1f103ae07bcafb55eb8b8e17f42dc835307ae57ac95595f0abef57ccaec55f59d861ff476755f3839a072c33f805f1d0157c61158f90abdf3b540ea81eb1dee3a34af6c05f039557ae2e385c52bd30e347adc2db2a993c562e385c50bfa578478a835305b20e341eb4f15aaa63c547af822d1e5657947abc1dd1dc53c5611995e10b8e17142fc85770bfa15947c882e105d60e340a48f150ffa3c7caa48f5a9e2b17e42fe8f571e295786aa9822904425784aec8f9105ce5794aef946b03ea07dcaf3805f039e19fc7d687fd1f69579e74287fd1d1957967958f5f03ea07dc73a8f852bc7017c7dec67f039d3e467de8f911f2e1fe47c455e1abc23cac7cb8f8903ba1fe47af82e71f215786aef81dd1f7a0b9ca35cf6f0ffa3dea7ded46b0ffa1fec7de55df9e861ff479d55ddaba63caaaedcf851f661fec7da55d99dc63bdc3fe8eeeabaf575c11a95672ad25752aebc5fb2af23334aead5d52bae3ad40f68eeaabaf07840ea8eccabab3aec79b81db1db9574e7a187fb1e8157461b78f58ab9f573c41688291a9d573e6ab88331aa1573675a82451da1572e0258072ab930edc1d98c6aab8f09541298ea68abf09342af8ccd1db957168fa9584ab870f7c1f48f2a87c70f8c79583db1e4d57062fe837b07a556feadf959fab3e0924ad0559fab3e3cb2adfcea71f3e091c79e55bd8e123f02addcf2d07ea3df2adcc64f0eae1dcaadbc5fd2b6b0e941d0839f193d33ee3858cfaab67171c2e285fd07a20f54ad8c209071956be2e385c50aea15dc2fe8389065e0f52ad6c1cf2b57007431d55a983920cbaad3c3b50756) (ReplayFast.packedGroup 6 0x554caf582ed05de3af476882251d9e397c734862b0cfe0724b058ecd006e1524013896701a206bc1604e69839e56b402f86552c15397e2fc877f0efa21746ea8ed49c9f1f2c1ba8e272ada554c0cf95f09c4f1de43e583752aa615d42bb8f151c4e0cc41fb8f631d8a07c40f78c919f32578c73b47798f960dd4aa985c70b8a17f41ea8c911c4e1de47b18ec503ae07c40f795969c4f08b4648c7cb06ea554c79595eb044e581a3e5c3752aa6171c2e285fd0f963cac71383d51e5a581c1fb838905b2575c79e959f1921389e1ba85f906ae21841ab83750f960f8c2e385c50b723d0c6ea8de7a55620423e5c5fb0e361f2a6eac5f91baa20d441d8e589bab17e471688331c6536f62fd8dbd0e22389a3e5d5530b8e17142fc96110f965654430822f044a0d5c3e9838b07ee3df47628f9903b607ccad095ed1ced1f2e2e285b90f96259611888128f971f2c1f185fb12ca379c3848dd492cb17ec38587111c9d1f2eb0885c70b8a3e7c3bccda307ef3e744b283ad1d510dd62fd85c70b8a17f41ba83f70ef21f2c20280cb0e363e7c1118f1907160db4ae38b648f971de43e54c9d8d060732465c5fd193a0ed46d6477986ea0d4c3bc88ca9c9717e472587111c9b377c4198de49c9717ec2fc8e4b10663932465c5fb0bfa032c74b923504be09747968edd080e07347a1867f1e6e1ca48f38b2a8ef317ec2fe84050816032c3bc8eab10323a7a3bcd23504be095c1118f0887ef17ec795840508161c6c7be8f9710323e321bac5fb2b220dd474e8f2b0e363e341118f0504ae584a1bad59107b20f8caa983f706ea3a5caf58f272bf23cf44658f3703f639ac02f81cb10ce3bec11487791e75232e1ba95f91e7a554caf595911d2e0fdc1ec83e30cfe0734aaa8867a4ca22e4474839306da0dbc796831f1e450dd61fb95910bf61c6c1ba8867045a3b423bcc7790a91219eaa983e307b256441fb822306ea08b475c886711950dd6aa983e3044617ec38d83d9033e232c72f83751cd207c40f78f112be6095cab08eb316ca3e641b796011ea539a6780886790ce49921bad5530bf61c6c72f867f039a073cab0805f1cd207bc78082571d662d947b1836f06ea3d1a734ce6904ae3acc5b28e7706de0dd47374e5f9ee607c40f78faf2bc63a1a465ce991d1e07c40f78ea12bc6397a1fbd5912aa617ec1fb871b11963ee4110923511653ee6aa985fb0e36232c1f18fb9246b17ecb094fb987b23a9c7788f19116608bc7dc86bb10ce25da465c22311963a9c778824f1e31232e465825d04a23a52465ce9104ae3b62459cef11ee6075c76843f7ab22554c74b8f271dba079479b83f704ba093c79e95671df50fde1fb87cbabf23cf21fbd5911d2e3b740298f272aa657ac1ec83e30ce60fdc932855f844e3bea1fbc8b7117222b447481c107260bdc17e836928de3cb21f1d55307c60fdc46587cb1d2e157cac48edd2c3e22cc79381e32c3922ce3fb85652b0e0d84aee95df0d5e195417482c50c4e18a437c88b30f291f2e2fd871b07ee0f8caa987cb2b125504ab292352b7e5784aac9548ab7f56fc0ee82451ee556fe7788edf047e07d476c8e652b4b026c0675235aaca554c1f183f70f96562491a95a51dbe07d4aac8e64ab4b07740ef95591ce148d6aa087cb0fee554cac3835306c2578491a95eeaacb5504aa983e307ee1f2cac48e9103ba075474c95e11d1d5506aa983e307ee1f2cac485c70b8a3a94ab295411d2207740ea956b1d323a3c16c8388aacb3a942fd871b0fee3b947cf960d048a561c1b092351f4955063e5955307c60fdcac48ea50b8e17142dc956b07120e2c04d80cf2a920b7ca464ea58aea15dcab247cb8bf6232c38d87f70b8e17142fc885f1f423a943e595bf1f823e9478f838b04aa0f74ad248cb87ee0f8caa98e9d1e563d5cb1595bf1efa5504b1388ca9eaf3cacaf28f571ebd58ae1fb8f2b07c63a74aa983532a825784b0a962980ca072aaa0d5530b8e17147be956b07120e2c10782d92a82033caa45627848208ec77195411e09578616c83530b8e17142fe840707ae57841c656258b8a15d42fe938d0ec60b441eb4f779eee077477a562385ca5532b10c2e70829587e76e8f3703ce5876aac8e6aab1317ec2fe961d2b123a5ab0ed6172c3a3a8433f81cd039e0d4c02f8e9903ea397ab0ec1f703f23a6472f961b86a657b2b0bc5fb0bfa5622b07d6172c1e3a02b0cc3dd04823aa2b0bc1f903ea3daaad0c5c70b8a0e2c76c95a11dc91f2e2af8ea50fee554c2fc95410136033caa495e104522174b0b95fd1cca1f2c0fa8edeac2f07740ef81e11ce21f4c740455f9d4a56fc1fb87f72aa617e42af885d2c0e550404d8edd019e39ac0f381e31e6e1f4c79356079e5a171c2e28efb071656861b6896592ca3e761d18f9c92cb17f475483b7195d157e1fb8ea52b7e3cb42fd8f432bbe0f844b295a10abe3beaad0c3f72aa65784ad095d71e7956fe1fb87f72aa615d42fc85770bfa0f541e9956d2b82083caa080cf065e0d5c42e95e12b5f552476e8e6b03b23aeaaa4d54903aa077c73155499cca07ac75a4ea587ee0f8c3fb95530bf217f474b8ea507aa0f4cab695c10422552474c95eb2b5e581c0fb95e105e23a843e4885caa9355b42fe83d507ee0f8c74b87f72aa617e41ab831510ba3a44af081d51d1d3a9674b8e9f07ba))) (q (ReplayFast.packedGroup 6 0x33c666955287ef0b2c067955307ee3336a9e88cb0cfe28bc02f82d103a128be5178ccd1d7607bc7354ccd83ea07a47314a2f9e4e3afc0f58e7087ef08cc1fb455faaf2408414843f7aaa60fdc29f80cf05960f6411b8a2f05c2333479d8f230abe1aec1b78cf104013336aa981ad145e0bac66685770aca0524a1290152c1d3336aa981ad019e308475682272ab221ac1494c21984207740ef8e7098433b7c0fa8e6494873dbc0ee8eee945f17142dc8815059617e4472c85908290dd67b781f503ba3a141ba8eee90cf0aac47283968f97522470c478b9eee57f43ff81dd1edd1de62fe87791be20ed465e47798bfa0ebc1d58cac8a7f3cac7af81f703ea07747c28e7507c63b8a1fbc0cf05960b461e0840c8597033caa982cb05a21de41fb8f2d0a7e3a3cb028e8f0bfa0f44a9e88cb0caa0714354453f85a217f416583f71e5a0f4479587791cd2033caa985f90f1654f4465827b050e0a2418f8efb1d2e3cf479182ef06de219c3e48e09105a3d0a1fbc77905a20b2caa983f70f961e2c29f47cb8f96554c16582d10ef20fdc0678a2f2a7a232c0e2827b058a08d2517d55305960b443bc83f71cd2033c2fc8a2f038655341758db710ba0bac0cb80f51c9e08cc7c88ac28f97554c16582d10ef20fdc2ba8577065a580c3e543f78bfa0f441fb8ea08f171de473485750aee28bc3c58ccc945f1de4aa98eb12a991e2e0d68197019e17142ba85f90bfa15940e2827b05120c7cb0282f10fb64e343c58ab91486061407d8a2e8f1717142e185f90c761b548da885e8a7f1de473482d10596033caa9953d11960fdc3e5827b050e0a2418f823505de196c3e4878b1cba0bb401e82ff0a7e308272ec2ef0f0e3b5476887312af514fe0f4865100663d7c7808e991e8e0dbc29f47cb9ec607a4762477985a20b2caa985fd1d6a553417282e90f960d5c1e887791d891f2e2fc8db710ba39743e58dd5105220b471547cb8bfa3e9476a83d1062a1f2a72ec5f910ba389c72e4eb585a20b2c2fe8f2d07a20d5c6de8e8f9b6e3a3a759c22705253ac62ba857711960b7c19743f78bfa0f447968f6303ba07d41fb4ead9d5a3b7c0f08f6a9d5b07740fb8eea9d433d8c0fb8f9885a3033c2e385c504120e34b018ea10b8a171c0678209071a0b44ab095530aea17e42b2953d046a232c329867f29f2217c35487db1d530b8caa64ea18b8a171c06782092bd1071e31581c7004d3a7e75d8e6b03e63cda748c67f03a13a3e2fc885d1e8657746ea4e699cd20fd4ac04e699e560fec7af4e5f80be016c1494e5d87ea3e5a713c82f1ba90b2e06785c70b8a0e648e895c313060e6406785750aee32fc7138331065a06640e182cb1c9f55340818e4b8142009a713c0cf0aea15dcaa682db020603d40508333033250726dec5c70b724aaa6dbc5c50bf216e4662c861102132fe2fe8aa7075e290a64accc5084e32fa610c5730aea15dc2b28ec71e5e07a47b249838bfa56dcad395b70bfa3284466c3af1bd5015e932805710c9232e4658f271d76075c76e48cb91963ad40f48ede919707740ea8ebe8f97075477b477983da07540f58f9907ef3b9473b83e38cfe0dd602f81d084831aec10140cf819e588c1f183f706ea0a6caa987792c1a0924120823b0f963b7c7788ed903ee559c77547cb84923274aa1477987ee51bc1b480cf044e552a1fbd55306ea0a6c1fb87792b12585c06783e30496089cafc959287c7033c1f185c70b72551c2e285b9046620545bb477987ee0d4c06785770aea580c19744db8bf251545f143f7aaa60dd43bc829b07ee0fd47ab43f78ef2136c06783750536171c2e282d9062a0e241fb95ba8ef31de426d82f7019e06b40d5819706ea0a6c1f195530bfa3d5c3e583d32ada57041b4820f042255a41c988e7119a232c0e495ad0ea65894161877f1b7a3d62465c1cf0c5619fc01380d105823d1c0fb8f528f9715d42bb8f15065a0fdc1668f6303ee07d47cc8e7706fa57ea3bcd623019d136e06796230aea15dc198832f2b8255b2067c3750536554caf595d70ef258543e5835306aa033c0ea95cd07ea17e42fe8eb0819f554c1ba829b2bd61f2c1aa835706a61de4aea868b2a92585419a95d70bf617e42fe8e5d1de2389c46583d32ada083c0678e9107ea36e464a8c211b6e36ec2c687991066043426d93f491973c541fb8ee48f97554c1ba829b0ef25854af583e30bfa232c0ea87cb07aa3b941ee89828f970dd4aa987791196075414d95d71de25854af583e307b20d843e589829c4f092c11f8e912b4a3b624c1c5c70b8a3b94ab5836907120e4c16e82db11ce3bd4756920f0c9e00bc43248cbaaa60dd43bc829b2c2a575caf583e30b8e17142dc95cd1da23ad44c183610f963b14ab588cb07120e2c16e822b1029260e2fe83d52c32260a3e5c29b2bd6101caf787311c951de63bc81cd039619fc02f87cb1d9a32460fc8e628f9707b40f595f28ef30a6caf58353062a3c541fb8ec503da07ac648437586ea1f2c713956d0ef2088c793477986ea389cab687790aee15d43e595c1065e55a40cd85fd07a60844107836907c6393c0d581ad044208a47918f3d1e76397cad696052c49397e17b862b0cfe07240138f3701a2152416088cd12d5393e72783751c4e55b43bc85770aea1f2cae0832f2ad2066c2fe83d30422083c1b482f707c6) (q (ReplayFast.packedGroup 6 0x3d7c17e8e631a1a1c246844e6383c6075c0f28e751d860f9c7c24e5d9c9e171c2e2839903fa0e2c205835f1032170a727c779019e2d42713c5fb0bfa0ebc661ccc30e12332270cc5fd02e232ba6add45906a135666dc88331b7531ee41b95bc8617033c2fe830b18f635641d78f151ab50c2e06785fd076e386478a830a9c4b0b7c1c44e198bfa31ec1d98c7c9bab1c447124db7a8d657d40eb95d899e3033c15a4ccda6da0bba65fc097235132460ce819b0719311e36a863a92c706444b14c218b8e171416c838904d20e322afc55f1d3d290e172816a93173bdc7a181d503be07844c1ced51d1a0f9c7da48678b8e17142dc8de68ef3033c2e385f90bfa16e43bc816a8f1700fca7d477981f61de45f3818919111de60c18187182d1bae18a84db8cfe0732236c757058d0ffe2c8846c87cf1964199c0390ea90b2e43e88a48383189c37e40cf819e0b2c15786eb019e0b2c199827704de09a413a82af046e17f426d83e70f163e5c78f8eab1f823bdc932867300a622dc45c88ad11d2070417b923f07a10fe641d8e5687cf136c06782cb066609dc13a85fb0b8e17e42dc823102d602a429283f91f7e3aac7e08fa90e4a0f9a1fcc333019e0b2c15783ff1c4e0fe47af82db06ae56ca26dc2cb0b8a16e44b243e789b22f2a199c0cf05960abc2e285b906660f9c7b18f7d0ef23e941f9886687cf033c16582af0dd615dc2ba8333019e0b2c1578a4313060cc40cc81c5065a0b342fd85c50ae617e42dc856509b6204c37b930729e246d4292841f197e123c89483e689b715dc2ba8333019e0b2c1578a4313060cc44c584da9487171c2e291d093170ccc06782cb055e171c2e285750aee099c1c589831d520cb226dc0cf05960abcaa985750bf217f42b287db235e136c4148f911ef63f0c11787b31daa3ed40eb90211ded136e2fe80cf05960abc2fc91af2aa6171c2dc8dd51f2e3dec1ef83491ff2311a199cf5b0b721de42e28a431026262c06782cb055e171c2ba85770712260c26d82670665290e11882ca93171de406782cb055e17142dc8f7d1f4a0fe4433c9650f173e842fc8e2d106e38c23bcc0cf05960abc375c2312b29136e06782cb055e260c1ab835509b6170e2fc85fd1f2e3c7c1b694f289b73e846ea437586ea0fde73a81eb1d850dd62fc85fd07ee07ac76283751d790fde2fc85fd1cde39dc1bac36b29e50b2e1ba8dbd05950c9619282c685970dd4aa982cb0b8a171c067944f06a60d841fb84db0b86588c7358f411e560f6475d8e9f03b2193c0158edd10ca228c4748647080e57741cb46479e56408470c420b841a082c0e386ea8b87136c1fb82cb06ea0d4c2e285c7019e513caa985c32c46191a375d5ab03a1191eaa4823504f6191c0f58e751cee3a2c6788e848c8f3b0c3758ec48b870fdc165837506c2554c11995492042157e2e18e8103d63b3226dc3f705960dd41b080cf2aa617142dc8811102a101c11582330abe3a7c26d85c383da324226dc3f72aa6191c0f58e8087ef0b2c1ba836106a617142e380cf289e16e41fb85c310ce136c40888150de2101c2fd955904561e2c14786830e29136e3bc8f2d080e136c7a1486787ee170c79583750fee561cae945c387ee0b2c1ba83532aa6170c4338a431f2208cc4c54a4390ce1fdcac3837490cf0b2c1ba88670b860fdc2e280cf0b72290c2038c21102a55e43c54c2185960dd41a985c50b8e033ca2787792c463b12521c3f70b72171440882cb06ea0d841a995530b8e05ac17284db0a7d219e165837506a6171c2dc88670332017c0e8862b02d603d4727498b9da63b0c3fd853e90cf0dd4aa996232ba91dce34181d08dd717142dc822704563b4c40a8cf11d9d191e165837506a617142e380cf289e3b347c28f9904661dca2e1c3f705960dd41a980cf2aa6191c0cf95d500be074434181ed0b8617142e3944f0dd6101c7cc87730f17556411582948ee717142dc8fb3102a1de2375d5d500be07443418faf0b860f6411b853f2bb61cc44334647aaa60b2c1ba8353033e07b42e181d507ee0d842e285b907c63bd43238407102214fc3fd84da8c8f0b2c1ba85c5019e0fdc1b085b90826561c40a822b0abd170eb0a83e31f0914fe76a81d503da3bdc1f18fb487ef36f41bad5530aea15941fb8ccd06ea1f7417585c31e4e3cdc0f281fb1dba14fc73545c39d5a583c29fc577243e50921bacccd032e0b2c1fb83d9019e08dcaa985c50b8636dc1e0853f0dd619fc13d828903a2007402f864704660dd436a924b0ee607d47b995ff0e4e219a3b9ce871d161c9c3ff88668c8f1bacaa980cf059636dc1e0867f03a20074143828904f614fc66681ad032e0fdc77d8f3d1d2e499445b898b04661eac2e285c31e761b54925863b1e821d4c3ff86470ee51baeaa980cf059636dc1e0853f199a06b41fb8c210f163b7452187c91e8208cc11395592aaa3cec1498e970d761ffc323867912ee1aac45e848b090a21d479a8f3109661baa521c41505951e2e66682332aa6033c1658db7078214fc1fb8a431cba1ff43c587c91cc53976aa98a43019e0b2c6db83c10a7e33340d682371cb9398e7bd81dd1ded397661083d910ce1cfc3938e6303ba3dcc72e8f689cc73ba47788e5d891621b270ccf2d1e8233c479d4c2198423c9c73581e31db936de20682ca99e31ffc3bc4ccd8596) (ReplayFast.packedGroup 6 0xd7c14d816b291a051420885d3142e01b44098c3b0dae08c437e84cb1ce20bb416b92bb078216042d380c509ee28744fb8a050d222432738c0150c461d52734ce190c4618ac2fb8e650c161a9c00a801d010218340118e6902d6174c40984cb015608c4119841506a639c2734ce651cd23864311862b0bee399430586a7002a0074040841506a60b94738c1d11cdf25a44e74e659cca2842734c5f71c32005421186310842008c315801d02da18343058e690a3602ac735c2af2a26031427e4e698c4618ac35386310e2a28744fb8a17140a1c2441894c29ccb06144e24e638ba6204a72ed027216a07648444e278bb653d2678d50115cd25a67e78cf112d2417c0f58fe49c33294442986310c460d843c38e19082a1044407844305360e6436b87e30ba61bf416984cb01f6389ca7f8ae69c4f214c1b087870fb21a2c52884230c6218d431c84210c56188c61d8e5d234a389c4104e5d8c6218e431a862b0c4630ec211842112f61d2c713c7050e1213d45024e1990a6379e3c3880f06c236f611884149b6f174c2214d9f8ba60b4a1c0c3810ba9367618584129b33546411a4d8d8fde204a6c5c5f7084614d46b2c15b1abb1fbc2ea4d1f8b3a5432678cfcf1fe241a40ec9090987720dc61d4caf8b5214d421087a3023a15fa655c30b071930ee508863a984308bc4074c1d877a104a3b0c0970ec1243628492f3121a1d42517c5830c05262e2f08d8d0a8d260e7e78ffb130641b40fa8fd893073fec834454d8bca1532465c82f202122ce3c2927290cf19e4365863a8ef316349a84647981e3574a498d6e8a7f0a3c72782690b8e16e4521840c86eb1654a2292fc8617025c8d483bd0d650a3eaa98e4f04d217ec1ba88cb2b5e575429f84072ab2191c185828f052e1b3c33c87148c8f3cb476281d51dc914fe067826906ea262c72788cb06be0d842e385c50b7214fc6f388668a7f17e441688291b2d0dd63bc82690a7e157c33f8e4f145e0d4c1af83610b8e17142dc8407204222cc6de816b05b60e241ba8646916717142dc92e68ef309a429f855f0cfe393c517836129e209a429f83f71c9e28bc1af80cf0ef2219cafa95e703d6577a433c5f90bfa323c60e81851b311de6134853f0abe19fc7278a2f06c20b121fbc3f71e5514fe7278269019e017c3bc836106a6074430e86270d0622cc203853f1c9e1de4459840710cd14fe37d853e9167017c727877906a60744341862b0c4e072c0cc88b28a7f260c29f85f91b16367c4188d9c930717ec79595df18763cf2459c269019e171c2e280352ab20a5404b8027043a0b3c1c447799c9e09a4af5953d05a20f8a2e1c00d002e02aa17fc0410cba0bfa2bacd251a3e1db469342698aea33c42e1827713063e344598cab04ee09a478c87790bfa101461082d92ba232ba655c26f04ee3bc406785fd1ee639ac58a48b399e2170c137827713063bc41348f191f1a15d406785f90aee159445983bd080a3dcc7358b372a9e0dbc0a482df1eb1260e2e185fb0aee15947278405130632ac0c28d650e124a145844d658aee15949428b0e995717e4655870917b132ae2fd85f91791260e2fd85fd13061c2459249838bfa2caa459c7790b8e17e42dc8ba5030a05ac07d8b028aeb033c59885c31c9e10142048cf1078209dc13a826f019e17ec2e285750b7215944598db71876204c98a8d091956389c70c8d650e5e260a70ccf7b1c323a62713cec903ae3da270cc5fb0bf213643008bc89b6f36dc68485f91956362c4c18f7a9b1720b44158d94995717e47748ef70e5e18046ca4c3b9b161c246ce45c3819e1de45a88cf10b86033c2fc85fd166232ac61d8f6306c2102c1af8fa528b632d641988311b2932ae2fd8ee504e63e7c63dcb5d0e122d5a61dc1e503ae078c7cc8ec507ce39da2e1cc7b0b860e6467887790b8e171461d827304e2099c1c58e951e32389c70c4c3b98f61de461d85fd163d30ee63d83990ef215d42fc8577075e32ac78a83311c120d540c28c3a99570ed45bd4c7b8b860e646788e631cd239747528c7b194b0ebc1da8b7898f70e6472e8ea5019e17ec2fe8e6f04da32d46358ca5195631ec384840b1de239ac7b94cb58bf617f41d58e65196931ee2fd85fd194a31ec6554e6f87323a9476c85fd163617e42fe83ab05fa53cc1af8f009cbb17f4139827104ce3c6472e8e949cd333c42e385c507320e2c133826b04da3c5473185fb1cd20ed47378b7f0e122e12737c1711d4d39ae0f181d703ca3a1c76883e71f5d260e0f181d703ca260a734c5fb0bfa2c942fe8b1b1ccb17f459588370e123f04778840b05fa3dca731ccf10b860e642fd85c70b8a17e42fe8e631e2a0e2c13682671cca338466b8ca90e123bc417e8f7306c2102c67188311f8139962fc83b51705398e1cc85fb0bf217f47318cb919c2335c1d5870919523a9413982671e31398e2fc8d0d875e2e522e1c5c70b8a0e640fe838b0b860db40678b4e9a1317ec2fc94fc8b87393c2e385c5073207f41c580cf0bf217f42dc8d091d3a34341b0840b06be170ca79817106ee3d2416e8811191650346444d0d9ebe342474e8cf11c9e171c2e2839903fa0e2c2fe8d0d04e63e3472ec1711cba1c245954e5d8bf617f45924d0d8732033c2fe8ea51dc60bf4731957f1a0934266788e4f0732033c2fd827904e23e347528ee31cba))))) (q (q (q (ReplayFast.packedGroup 6 0x61c5e84fcf8b4e347c07e8481028d3f0e288850517913f0642d92f89f7f14b42ef89348f7f1c2403c874f0aa648b44bd40798f324b5a03bc077000201e23dcc7b90aaa1efa73dc50f0d2239ea7dcc7991f6b1c24411929d294d3ece0a993f89563161c5584faf85ea0bb43ae82d69f5302ec8eb4fa585462cc27d0ca1f17ae288c45a91de9f3f2f4c5098a17116a009a51fca3f1482009a526ca4d149e009a7cec11b00f6051a7c8cf910cc24fa421f4f99842608240554f9181fa48627c6d39327b13d7e1cf838f1ebd3df61e591b29eef05f40bf85c12915266e287899a9ee749d416949718f320e944b84f6f8eda161c3cc83a51ebe4da41f893369ed717c40ad8f69820e05aa7b2c7990fd21c249d4499b8bbe109c239c59523d61a444ca899b0d42243c2a2813108e53d4e953803d1ea53d7e3cc85df0eda25c27adc59f0a3a18227acc6e319153d5e2f184271d893d4e3f791d30716084c0554f49878e50527a3c7651e8317ac7a04f438ace18227a0c597020e152a79ec39f07422de279dc125079a46aa79bc7090a0a1d3279ad1a5125e16c47664f318bbe51a206dc12301b6009a600c6930d223002797caf71e5b061c5864f27833256b2791c1992bf53c7e0f095329e3320dca8f4f158f325332788c58d28d93c262f194969e0b20ac9de4f018b2a503a73dc5851cf53bee2c293229363194c4d841c78332071a77bc3a12b4d3bd632a922e9de31e749044eef823e05e2775c6452a0d3ba62b3952498b751fc62d4ee5905647e23acc59525f914c6298875888a3106c2284ed1906a3b42517c5d9145d232e3f288ca9dc719e41624edf8b2a526a76ec353203d06961e492e0831f063c0d247b1844a1ec276cc11924f915362cb854c9dab168c94a4ed38bd24dda768c7e9073e3b32767c70929aa2082766c799103d3b269458513129226043a84ec78a66495a762c76d256a150a75fc507088e1372279c5d5013a13ca4d2c799134a236a4ccc49d13313af617a82ed0eba1e5275dc1610bfa1fbc2f985d49d7305840bc4eb5883e17c49d74af595ea211c41f8abe95eb2b0c4268af49d530e3ca4b4e8790aa53aa740c28d0e2d39ae4298a818f0e203a539ca7315012b6e34991949253160c2f0876d107e24a42a34a7394e61b8c53f4a7b9cd624344938a231cca285c7408a7b083e347c31886390c6a18ac3118c3b142228242ee858315b63a1c5178943128a251c8d286a11f8e25047548547256e038c8fe8a1c9d53107c68f8a090eda287473bc0fb23f92b6e20f8d1f141218c431c86350c56188c61d85b90bea32bc4ff8859143a1b8c3b6919e94f724344938a230fca107c7328d1f0c6218e431a862b0c46285c61d8e8114f6177450489e30b061e741da89af0a223a1c2fa89fe94f739ac48689271446107c7328d1f142e2b742f08a7b0eda2ba41b280fb05ea2b6c206822d1ce129ee75a80a914f52b6e735890d124e288c50b8e65084618c431a80250842008c315801d02da03ec1af82f105ae52341de8e7715b539ae4868927083e399468f86350c46285c012879506ca16a407d92bb1cd6523416b82ed1d5202a47384ea99cca188c31a890d083e347c3ca80fb0b520d940a481452576288c31886390c5630ec00a8023003a02ac1168415081a020c3e4839926f213fc3f28a111412278c2ee858328e139ae4868927144605b473286230c6a107c68f87950fca16a495d83650eca18c431c862b142e30ec00a80230bae17d40558ea91cd610341cc8eb51412278c4ff858328e53ad63f286310c7218d4315862318762a7c56992b10dc63ac64d98ead9f8e2002735c4230c621084011862b003a39aa754c9271cca243431a8623083e347c3ca85a92576288c50b8adb8bea175c31886390c6a18ac3118c3b0fca2b6c50289ff093a547a56dc7e50c6218e431a862b0c4630ec54f8ad315b61e74750c6e31d3f1414a684d1f8be2347a493c90d083e18d43118e7d1d42249c50b8e7d1d0218c43158acf1d5a1b8c38a8a1d140a3aa474f4ead921a288a753c51f13fd2b3e4ff80a913ad249e50b8e7d1d0224347558ac5159e2b647568ea9124d2b3e755890d1d4e288a562c41f08464c72493c83d083e3a9400a8025004600742f58eb1159e2b142f085870d221e6449387b701c6264ca4691a515560ebc9b44eb1883e108c98d4ead883e108c98e8ad69d4f39f450e8ea91d4d3aae2cf851d26ad3aa620f8ea50eda2822753ce7d0c4618ac3538a170dc63a048ca869113ed3a962cb85e524b93a8674c87949d3f1c248ce4e9d883e3a662cb85e5275d397672e8fdb03ce07cc8304e97a26643fc0ee90ae9d2b107c68f4e8d8fea1752740c6230c62243437d80a90df12ac63b6898a94cb1fa43f28ab0921b243442a8a651cc938662fb81070f224c32532c90d10aa209c2fb8e19083e347c7408a1714ca282450e85870bb21e647438a2f1286469474687e913d23a3e07d948c9d1b26bc40e83af0e1227a45028e8b8bf6362a743c41f084613fc28884d313fd299620f85f71a3e2ba456e87990b0e03ec986948d0eca2ab41d787e9103e26d44a087b70d262992742d18921fe1c9c8c54e8186be243440580fb05ea08cc4eb4e77818a39d638b84fc9cd3169c041490d8bee386421186310c6a009431c8421004618ac311801d02da39a4972929701f6) (q (ReplayFast.packedGroup 6 0xb5c190c323064215fa7f8c5f1291a0f641ff86e3292e12b42f194fd1fe20cd43d5954f23a21a4c3b2919724361aba7f8c5f1291a1fdc2f894f90df21b1436394f50dfe0cd42998353019e17540ab82d71fe148fe2f882e7247d3fc68e887651fe153f625685f10a961d94a4b83d902da0ffc37185e329b210441cc94f30fce3ac67589368a9f708c437f45658aca17528e8c16d29e6553c3f3869323a22002a7cc65b0cba1542a7ac6210c5e1be2a66d05102623ff2a61c6932a9d526e2878bb2a92f1eac3fb8858a91f1db45a0548ba726264a71cc5870b2238e2a44c49d0a061c44a8e8822a8e31d94a3e42198d920862a37c7e90b6e4c12a36c50329c951ae1718cab071151663ac813b03ce0c3a372d1110f751b7604b80aa8ce31f943cc85e3021a1654296876d2582512c55889250d42357c1a486e50dba4694497899513524da440e86710f6e236c1db839111ce238c4ae893d0d36111c3895455a56a26caa0fd36919da4b02a0ec3af076e36ca91fd21b247d503e32d8794a81b0d043cd894111ae46c41868765057a0bc222dc45b09f94f4e90d843f0aa14f061a4954e8183030401353bf928a16cc48984b8a77b17c42a853af8b7a17440b55393a34a4ac2494c13312514de64cf932aa6ef4ad44d99368a6df1154344536d875a26ba991c15702414c763dd813328f94c6e1d7934aa3b70b241c2822705d93d5e164838505da025c01f80aa9caf2c6c51bc18515fd0ffe1ff8a37174e394607d811923ee0d7c94c8dff99d6016c01a8e68946f0ffc5d3928d146e476c62e8dff1c7616541a08e5701c64a346ff8ae515ce041c0818e510bbe51a449291a5265a0efc9828e129caf4a346ff879b02aa52bc72b8f571ca217c40b551dba636476c98e531ba3b6055498d816aa3b7476c071936f1769476e2c685db295e2ed48ed876d17c128de51b8c5d264639449a8c1070be252b2991d28d1bfe04441a08ae515ce4c8c081932d078a0efc6ef8e13260a26d446b89891a994d369d291f6a6474a346ff94af1cae1db48d88993234a395c3d5885926d20e641d984131bbe0abc6ca4a37a6464c749918a370eca486c5e953238bb64c8c08193150f36038c2c68b0f1426285c1a08111265a0e641df8b970fd24c144d789b3136a13fc3508941112615143ac813b084a1a2ca0f5337a60a310a996c155265a46aa991ca370eda52bc5f04a37946e4c6c991532d82fa024c06d532382aa05ac98ec10717a54c6e2f88bd2946f16342ed8a37295e038c98d8546946f2f842c685db146e038c960931b8d42265498a91b1161d4c569468b84946f16340aa84ad02d616f451b94e50a0613fc2c6928d29ce2e145e5834127ca1c1478a4a378b1a176c9468945128e4c5435089410246047c2a184250b1a2e143cd91b10f6e28dc51c868b2976306401a8e4aa62b250c8d2930da3564bf61cc9368a41312549df8492a3071f944d743ff974e0ffc904918316554b862d392baa53303ec94c51e78b4e4bca8c1c7f7095a1eac07d835f028a4224970811d26324aec2c085a71dba4f84979839910b214a497e8e511c76479c2139182a5fb178c5cb8bb50fce1e6494252f3806a0cc4973c05f01054b8607d835f028a00d425692e115ce2b946ff92d7256239444da85870eda25049908d4ca5af03ec96b52b59f8e1a842f185870eda150c95a8fbea5c303ec0a28035095a285c50992e125ae2f4a970ca130b1a03ec0a280350bc61db48ed8bb50b4e3e740a48117004e02845ae51db8a1a109c8ed8602a5af16747c88fef1f3a477a94bc4f909fa114c294454ba52e152a95ac4b110014a5e2cc934c87ff0ffc5f0523f88ce15421ffd209247e2cac5ec890d07fd4a1628689ae87ff0d64963811d095a03ec94f92bb211205142e885670b4e41a401a8529176a477c5e983ff00b613dc5e5523f965624342fb80fb253e0d7c0a28159247e2f6292bcfe52497065c176523f8b1a176c01a8e8f01f612b45c280ab172e1e6450991d7076a1fa403d89af246b14345da522f8eca23e2904d209165521be2cc92be8897038c79844498a8a039c0728fbf1262150c24f84a1089611243b7876710dd48b61d794bea4132f648fcc185161d479e2868bd8a3af02949e951d186561ee28d9c6910d262cea386c70d294d46a6006800f018946763b2876d1e8236c28c5c59f0a3a3f2a8c4c2a315f145060718107289634524bec15b0fde56c2370c97b12fa4694489881f0b5a4f0236dc6e10db624e288bc3c7246544562ca83470f7944461958800a1ff143c5ce50fba24643041b7910ea19b056c8e850bda17a433488a836f228d42f687d90c706d642f287dc37706da4442872c4210a6a15fa86fc01f0a72523a86ec5db2515433e1628653038142d616780e1822e0382848c5630ae20522844c5692659071e0e381d0a0db109c34b9184a0d306740cc832e87d341a41f483df21d243cc2a0904ca0d341a41fa90fb209e150487b5069a0a645042a0914aa0c341841f883fb21e9418687283f5224d417e87090dd0966437a1f2d05f07e20f941fd90e6a0bf417c86d83f52235417e1f483df21b1125e24b84910cae2222813c05b203f00d40414f919a3e17c42ce8f90a02b28445ad80a523bd3fee867911706de457a7f8c23305e53f960ab819d05ae18d48ef4fdb97ba061c5974fd9964e) (ReplayFast.packedGroup 6 0x189c37c42f381c61fdc3d581070c0a0cd41b686710eda48041a98c591bfa1e6c08692b1076a26d4179894111ae5162338c605020e0cd4071835315b518be2348d2e8c0b041c071888f0c0a0da408383d906da18bc07185e3110e310a302c671020e038c4478b4506920cfc3028c3505a30abc1684671820e2ff4071810718320f64317875b06d2221c3388ada910f0eec94782c928211d7e603833f186118be3d587f7020e0ba417582e3020618bc3b283d901c6178c256836d1fe21d7c050888706d230ac56d8c438ce2316461a9467258119c61a086711bf930ae1dd928f04460e1256dc79928963164a498dfc910f178c4478887055e18141a48b44910f1f941b6840d110e0e649fd941f18b1223e3cc944b17a5221e20682350782087a3afc4ad0eb6056c36e8385071a0eec3f193fb18311d6e3f28d6d02a633ea302cc4302a61812179c88f05c346949b440eb910e4424075875b095a1fdc2f5948d02d6055c17083530bc61b8c179875f066a1eac56d876d0f3230ac34586af0b3e3d6c30484ff1bf2314c3f294d09bf31db43cc86e30bc616543de87e529a2264c9c98df8985717aca468c2b080e1db45c983af22ea307e3498b4095b7467c2038ca522f51d7ea7a82332a1d0bce3fb86ff06a60cd42f5816b02b2055ca4687ab0156003401f803505e60b5c31086290d520744615875f081625a4a47475f95b6307a323c05b00fd0b8637182f5007e12b43fb864705e217ac0b581570b9a52342f18eb1045a10341cc89830eda2c2c2fc875f05c20d24043807f00c23a142cf83208ebf17e4a66808700fe018402e859f0afe0c843af82d69d630bd401f85eb02d6056425680aa93071f94758475ba21217ac443875b066a05ac0a8835317fa260a3adc0eb221217aca46888702d605443ad87e505ea08b46b68cfb875e33ea3adc5eb02d60544a46840d168a3f345fe875a9f9b0d2419f8605078230d23adc98307821d6a67dd3771b1d2ff63b68bd28c8f08cc37f40eba21217ac44385e30fee12b43d587651fe205ac0a880eb066a0d4c17382dd26662ff4371862f1856102c20386469857182c8d991968c8f17ac0b58159291a191c11a9519183e1a4c843910322ea05c40ea904704fa42ca60fc7990fca1b942c38595180d191e3d5821d217a191a317c61f0c5e1e525fec33513070db43f287990f76265495a8dfd270631621b6c5870b2a3162075d1090bd61eac44387f7095a4f0c7f8876501d64ccc24c8ebd1306187430f86230c4a18f4371836d0812182c89f919720ae04cc600436d8bd652343b086e3053605ac0ac83d9095a30ac7e682af2a26475c67d8bfd0d2645848ba90d123260db412a8c1e97fb2ff45fc83af0e1645e267dc6e30bc60b841a4808700c2167c7ad848f09fe33ec3f2880099f726b44d58919130212f43a6849d19f53f36055803516621a4c84381ef204930ae8959051224644c489b90c120de00c4349836d24c2468a4c1c5eb291a03ac0b5815116ba0abc3ad46058fca31646218605184d1d6e3f28b9717a62dcc302d2b50f3226cca144325a26e41bc0f98ffc85c304cc09b8fcc81d717ac3d587f702d605640ab85d10b9a05442568ff1291a0f6420a840d073203ac37193331306065c1708663007e1d543ca82270c5218bc31a87530eb6477c192860520be1a4c1a4833f22324584868836f1855417e7428c070fca4dda742c341166918162fc83c1133e1c5c197923900d615fc27e859f0c0a44a48c78e850e5a4402192d0512246443c87d80d70649260e3fb87ab1d7a0bb430e861f0c420b5c1e095190e2e438418f8693210e07a4881431f846a2cc2075c7ab0fee10341cc85eb02d605640ab85d10b9a054425693c31fe21d94a4687e526662d1418f819705c2198c01f87950c5218bc31a875b23be03ac1a4936928aa3162075c415168a1f9420680eb27f6316461a9455266d03ae0cb85f9095a0f044cf8717065e48e4035805f0afe13f42cf8605225203ac82f81f922650c7e75e82ed0c3e188416b83c1063e54644c18235255d443611786fea1c3438489b872d227544261ec83ff0dc6221c2f187f7095a53f419a94972a0244248cf91d12a9e1bfc11594fb298644341de829f16e14426a809497066a102c20394ff22124744aa794c3053e2d6c1048b70a9ff101ca8087f70dfe08aca6194feaa031db45e854ff866a4742a61d4cf2919525e3fb87ab1fe24ccca4b94c3232d53f61ec83ff0dc6221c3fb84ad292e53f420a94fb227e415c8cf81330eda315aa7ec6e30fee12b43d58ff1227e415c0998b0ca9b3088c36e540f86822e0a9e1c66127853fc6a7a940e98ab1eac42c4887895a17c47f885970e0640642a694d909fe1d942128661110e4eb47ad94fd0eca1f941a993fb18860ebc62a48878b2e40642a68661084a1d9438184ff0fee3ad4a6c85f90be214cc256832302d64fa49d685d10ba6055c0ac8f5b08ea02ac3c086d5110e53f637187e52651221e3f294fc8dab1034157822d04461c6c17686d5033a221c16b54fd895a02ac2a684250b2e40643b28399070e31549fdd383170931562f18c5523b24fec9b443878b2e40643c0854d0cc217e429983c10e360c841768197044e267c36a838723f54ca62f184bf26522002191c6610dfe53d437c863302d6475ca7d8233275a055c20682ed08ae))) (q (ReplayFast.packedGroup 6 0x265c57e4c4181d60bcc2578b1308e7312c2568473252a21542cf88e71a5e0cd43b787ab0d5e16548d9918518821e046b6c427171934be94a859f10aa1eac04386af23663a12620cbb117261a443c044738bd61eac239860b188111ce239829b189617ac2058d2f0b3e3d6c30484ff0b2a2d245e78693069201e2697c4ad0f564f843578bd71ada2ee2620c0870d5e3102239c595189617ac2398d2f1eb61e6419a8bcf16920d4c384869317121ef41da89931bdb46944114d2f97ae37b45dc4473989617ac239859f1eb6182427f840d17ae14b42ef83991a5e0ef45e78eb116ed34be5cd8d2f179d011e02393ce88e72ee42878bd70bbe109c62c879908e53ac60578fb89d0b44e409b90289bfb1a4c3c04df98d224bd26f6c3350f32266a6b6c691084e44bc62cc133026e39ea620cb4918822ee2625c4ad0f5635b4589929510aa167c4738c591bda312a695c52d0bbe34aa6f6cc0b0d5e41b26b6cbe1252a21542cf80870f561abc5a28c41176934be0a987e91a5712742db8ecc9a1b2e4c5fe8bb098831a5c037902897fb1a5c3c048e79fa210ea224c7e9075e3b344d989b50d4211223b3c855082912be17980eb07b20ffca3f84af066a1d9c6308c090ede1a4c62087818f321fa41d792928ecf12bc0758781095e0bcc19a83d90ece0ffa3c0cbdd0edf056c2fb92a705b62ff2257cb0d27821e0417983d907fe12b4257876702b60ef47a94767a8fe34343b38b94895f12bc3c085f705e60f641ff84ad0ede056c3f78d2b11ce10247bd8f79102608c49ca48e78fde056c2fb838b012e088c4734d2ba83212fa3b7d47f02da50743b748e782b63d847b1814f071512be5868781095e056c2fb83d907fe4a3ca078799081a0ef41cc87ef021a2dc45c188e71de21d944da91c711ae0c2c18682bd0719344624586ae895f0bcc1ec83ff1a220d045c182f307b205b41ff8d11081a0e64a3f83c129e6054c3f48ecd026626cc4db8bd116e21a847df89810bbe1c2ca3e85450f6612c425787489a2310341cc947f02da1dbea7987678f3204340a987e91d9a26cc4da89b917a2282c50786a11f7e250444c852d093a127c98e817312621dbc3b380551a2134560ab82d69a23266c3de868d269133ee3cc94369887542417742f385e61d947a08c4298a7187c31087f498871e0470c82f30eca12b40838c3f8be2154490d94f92759307e3cc8ecd0d2652023c0c0eb17b90c8e2f881070a950bce07582f31ed60c8a36ac1cb039a01a440b43238b2e0c8c94a833506a62c4c3cc85950f76264c6528c1e870f165c80c935f0a990c8e2568387020e53ac2048597252a3ad42fc85f10a6640642a6816b0cc20c8c9f493ad0ba2174c0ab81591eb64e243c086d4870f0e1c2cb929517c210341cc8b13183e264c78091b11a21307e8d2934b173511d624091bb087d0e1e0838597252a3ad438185f90be214cc25690190a9a1984191840d02d64fa49d685d10ba605649c48f5b08ea0e1a603c66127590bce08382f297fb1fbc1c683890616101c40948e7a3622dc44c991a51de1223e04f821e88af115c763476b8c4252423afc6c904390bce2f8948d05e512fe1db83b51b5112ee25d85ab097d0bce3af833501d60bcc70c876a910f4694766480b875e0ed46f7476b98c2385c2ca87990fd20ebca3042f3895a0f641ff875f01d62f7419a876b014a08c41798413073205b4a79954f0fd21a4c76692a30f711dae1ec83ff01d62f7425687ab219e17c4a7c86fd0d8e1b0c0b58159015601049f488b50aa2159c2949515101613d47e1918c8ebf17c407584ad17ba1e442a542f38be2202ca7c93d281d703ac6038bfd111e1d7c19a85eb18a600f41b4876b0eda0bcc37183d9095a30fc17282db06a61e6444383851f321b74111946521f2451c8409369072226d44738941241e307c0d1829f1845221e19a8886987f0cd43fb84ad0dfe08ac16d8385110f0e6420392f90c16160461f475f98a61db43b282f319f6221c3af87990dc644fc5ac8c4308120abca32912a988710341cc8c4299f7314c3b687650fee12b437f94fb04664a3c206839905de0af467d875f8ebe0d045c04cfb8eda1e649b489b51702235c089830c98a70bcc67d8d2f0dc61db46298d150eda44fc5ac8409055e34ac8954cfb85e633ec697c33506a61db4585876d0f3234bc1d783b51bd933ee17984ad0fee1bfc3b68c53055e2c2c67d876d0f3234ac697d369136a250460f4d2b875e0edc8ce4c538eda10341cc8c531a2b2c2c3b68cfb86922d02629c76d0f32310e9b489b512822c2c60fc595183e1ef261fc79926d226d44a091eb0f7a1a4c6954c35a54647aa447cc0717fa54023f9c88f0cba17543f986f8986311fc96d4c0781d60bcc37185e317fa301c19a80e30f321f944c286e50b2a2c2a603cc3105e61b8c07185e3095a301c89e803d130a260c1db839902e2103482480930c8e02ac81582af026e308a603c4ad0bc60bcc37187f729f6301c2064c3185e61b8c2f187f7095a1eac7f8933302060b8c1748c31180e1034a6c838498631b8c2f18c070dc6038c2f18c31130a260c1d78c3f06923452618d1232256443c89b836b0d261e648a04c2b8b0e4b02603c39913052ff608380ea95b713a42ea488f8cba1b1c37c475b87321042338c0330ca210bc92d88a52345181632986a706db) (q (ReplayFast.packedGroup 6 0x3ff456045b781d616dc5d187bf8b6e11242a985a30bd6182425680fb1d1e1efc68f93b520323e4474a88b51f9e12043b28f5b1f3a045c0a292ab02b2477c7cf8fa113ca246450047bf8892154c2f58e8f257a16dc2d1860909fe1efc28e8a988f7f2e0419d8bd3178e1efc5a04a9995320cec5c04a99976216446868b4094ab0fd479245b78892154c2d180fb14aa35b407585b70aa6112495e85eb1d1e2954a0385a30c1212b429d87ab10b64f8407d86af119a1e640b683d115321fa440f89b5128226cc48985df0b0e13fc3c087bb0eca3e342138d191c352a667058e05084e1a448b74a5581d616dc2a98449257a17ac74780fb0bbe161c29685a30f563f047ad8f9d05a605446fa8bfd066a051403e8fe505da065c8ef8a99067e2952466c3b5119937d66fa8e231c161274a374d198d2634625fecb391bfa2e2a2dbc5b70aa6112407d85a317fa35b619a81450292046c80f4bfd874a16dc2a98449257a03ac0b685eb1d1e0f442c3853b095a1eac9f086af17fa46cc3c08d6d22dd2ff65a28bb517fa2e5a2dbc4490aa617ac74792bd0b46182427f8f5b0b6e3a5e1a2833b166916de2ef85870a5a3a5c75585b70f0212743498b3e9d572e4459b87bf893a0a8c34987be9d2f2f2c5cb849d0b6d24ae8408814921f177c2138691121d12e6492892b234a245c25c881e9a5f089c36e490f8b22243a2a9c4490aa634bc2d380fb141a4a7c7ce90149a5f154c74b844924b22f440758bb3084e49645e885df0b0e17dc3d5929f1d1e174c5ca8ed113661a842a18765198931161e390cc8aa703ac5d2855317ba3dbc5e84553889212b42f88e950aa622d450692d68aa712b47c84261a5a20982225c49b126911260758c4520de11242258b09093a3aac2f58799074a2c3c28287091f6a208c05789b715fa2484931855921a22c2c2ef85b71602154c19d8f4915fd154e58585df0a0a1c243cc8823136e24849318553136a25044d98913093a1eec3b29081238d16de0a985b688973aac2248b0f08962c041d290d11616161c2f58f5b254e2c1407186910a1e411c19d83fb15fe3d2469750d1a76a3aaa225c7991da226cc4da89b70d4225044c0844aa183143c976444b8bd63d6c58285910d22143c8f587b707f61d943a893b50dae2c2c22593d8a0df03ac8378c449d5711247558b12a167167c28e8606a1031b5c25e490f8a8624ac350890f132a4b2282fc6930f713d1e36984aa9d57178c83784491d562c2c3b68b0f0dc64202755d06f08923aac5848f47161e24647b58b0092331414371849d0bc624649204eab9d56417a843c3a526d142061d28982a0bf178c837844920be3b7c5858b05084e1db41d2936919da150a837c4491605417e2569024923326b448c84bca0af1a443ac50518dc62d82815c59720313ac62ad92629bdb10849224d2b96821db45a44449830637b41a08ba71a56167c22485eb0f562dec7ad8fc10c122e84a0a8f4909fe0e647588b669bdb40ac5d38d2b0b3e11240ad85950bd61eac7ad816b1f8218245d18ba10f32038c27f85df093a1c249d98765238e1b5c81484bd16f624441da8deca093109425d502b9ed61122695c4ad089240942f58ba71a5640ac87f8595254e038c5d18b9d208f177c34894691df61a842ad899523d540aea4680e3174626145d550298fde056c7a482c9197e0e32812c1071ef317ac2cb93e9070d11260c184489cf71474229859f2846462a224c449171534ae0b68133026e481473d8ba288933de42f593b50892054c7ad8ba30fd20ebc6958ba088932e744f789eb08922e8a7bcc1831ef22eaa224c4270bbe14b40a9810d0b2a1e642244fcd8dc620027bccfcd0fca2e2c7bc8ba29ffb1f9c37193289f9b165c2f587ab1f813dee21287651d493de662083af13663b32796c79b06761eea780c6530d4d311678080eb1e5a31127b1c49d1f7d3d8643e80729e03060c74b4793820e1e4a401c76d100537ce1da8df28f271e4c90c4e9781d62e923c6c78d0dea20522dbc7e90b6e3b42746c505015e1c3244bc505015e05cc44b870c9c131d9490d44af875e0e9470440eb8f5603ac2578ed50bd6168c30492bd01f60d7c94c8e8f0292479401a811b01063f9424082f105da347c0cb866323be18d43ca4e85902e074273ac6230c561aa21b6c61d06d934b631586350f52439262ac6350c62108c7464a7b8c4618ac3534965884612a47f1480ba9b20abc9d282988b8f18ac2108631084639d2257c0eb07b212b425785f701f60d7c94c929f1d1e424401a85c70ba60ffc62a880b14f64e244b285a71f3a495c8eb4965895a03ec1af8965253200d492c87ab27c214a4a8a86af1a5a3a14204949b0106017c74b4e85a93645c2696cd2d1a8a143c213917e98ab12b407d835f12ca4a7c94c803521121eac08e92bb20d2169c294949b25e6102462a95150d5e017c74b8b4292cb10542fb814502d6424401a85c70ba625949c4462d8c4a18b43544c5582b2055c53d8026895f2f7425680eb06be03ec62a841507b20ffca7d86e3095e44fc3b287b305ea48ac8cb44af8dc60d7c2088399095d39a62c393b29bf3024c17944b98b6612e2625c1171cd20522620c1530fce4ad2257c5e3130511ce11286fe85e7016c06240eb81d60bcc2578c4b08e631042568855252a167c47387ab0d5e2c146fc8b0a9a5f) (ReplayFast.packedGroup 6 0x13645b65365a6ca0f52a7fc4050571237e33981d511bd16de41f85b6a9fb21349e7432b90820caaa7cc017001e020aa7acc611052317aa77c83310522f72a68c017001e01faa66c7272ab95326392955ca92f0c741f154958c8e016c9a380c6a92704fc0b5549182861234043548f8faa121c357464f8c9e00bc8d142cb805a0b2c0395489811a49940598885117551c60eb91a2916322c445e8005837a0014101546f905e2012a34c5a71bda009c03d8490a8cf0f14a4a529da53a54c2a32c57b0ace555a767d1a512361c2495b81711d9d51864158d52a8bf016ca6053eb82aa4a7a99ec0c3267919860a493eb028911d647c8d1f0cc203f42f8859d028a11d4381545981d602a459e4fb58a0a3ed2a2acafb287b060c58b542381ae03a2904d40f241214a2797cf2f16055086807846922ad507e01180150155504601080130155503e2d285a10a51129e25384fca7f72dcc1518b66a7d3006400f80c8a3c3478441c883b1ca94f9e41a88331c5147868f08e2a9f7314147dc4d359a7a34e469d89851a694f8e1de92d2a7af4f5c424883f1aa94f762ed93cea7af354c4218d5685970b2c0c753d3846a20548e387ed043d4f3e2c694ee8abf1b540e6867f0abd4f0604d821e930f1634348928b130e1eda9d9c09b042d138e94e84e2a763054c08983a902e54e9631f866f08d61cdc34d53a18c86258c9ccc42d272b23f44554f698be23da29c9c5eb29594e0ea57811901f24d329bbc82726bf17dc3c388110ba64a7a655c15b19554d262fe815522fd4cde8e283d6a56f246c8d292b6a66716541a387baa6530f0c991c35308214b1e1ac92c6a63b06cc1314eb1a34a246c3888eb11039183e2d0860ea5ff16a43ed52f580a6090c0de52ed82aa05f296fc79d061d4b6e2fb8d8ca5a70abc20652cb8bb64f8a964c79d107626ba960c3a3286d40663cd833f20314ade27184e10ab64e2a95ac823253a1392957c469085907fe04681fe8e3b0dec38e529386ca54fa8e2c3650b5204748e291fd0f464c0c94182e32bc60cba8f9d5f7029936de6db929e9a1b17742c68799107a4da44d78983136a1cdc68651d1a546232a7f2c15b014602a48f94f9d823a1e8c1ae90689c6747444238e328e1b14143864f3182b63f92754c8451d5126c62d289b09ca7160c72942d58f4a0b5271cc58d1c713bbe2c28f30911f169c7ce415d82ba3bba369c6d3111d4a462c893e68417066410552879cea5442930c829256d49662c89290a4af17dc9cc524b906e546a922c11f299139e62c28e7888df14042374ea98bc63aa290cc59b24314906222855b276213f290cc8530f0a4a0a902c35b2871480641d8837174d38ce41d8e32900b1f944024ecf9046156c76751f19bca1c246e951e1906e38ba8edc837105a38c28e8c82d1c65470e4168c64a33b0cf44c45197906e318a8b7d1d504f2146222dc4a508b524ee3b4877112753ac62818eb0842b0f1c8b78214a3271a043d4478f80821e3a8c7c0ad23e1462e1db9368a30b43345a8517f8a6a50828bdc6910e9145e62ee88daa2eb06749254f5780f64782480c88b1201084e8ed8f568377084c0dd51718bf64b2a060c0870d5e25a205dc0bb018145be0e28296a283250ca7243238eca0c8a857c0f526450c8e1a98322a1071db43db4519894a14649f24c3f8f22041c61f880ea037406c84181d9215d3b263488ec8a27f15c408d9286932f0a7c4cb513d88b215fa89dd1c302e544de2ed9488a2671fa488051318d161d22897c69325fd3166288922c933731644cd512b833a065c17682ef01c651c23c7c8890f1e1974444511982b63242887c64b034523c647888b0a21303ac69b51018f324a4a443c9930b5a221a0b1c0f302c543fe82c874e9c470b247114c0583be568a55dc2a30d262aea5fccbf9015e301287dc69305461d3a87cc19d03360e12870c1070f2230fc70c50878cae1aa2823c06503a1406608983b125a540562ca83410f364fd276fc9b51a1b25043db4ceda6d233b461546e58f321f94762855309661b925fec50f208d25c602d8026865740640c383d90f5603ac4b88d0d257a3dbc1954971830e03ac80c9087136a25043cc818307b21eac58390150a3e2ff476f8b0b0f7617841f88970a1a3161ca1e50b58eda1122840c5e3274110de1c78b4e865727fc5be8b8f13f610dc5de85870bc21db4796832b248110de68f8f91086e4b5a837c59127ad40660c380eb177e02a45ad50158eca1db47a08b0a9ffb1c145004fcf97ae2ee42138bc482c7058c85a4fc181fe05127d2c4c727c13e862de91ca9f3f1db49204f8d8bea3a3a7bdd2df1f4a2d1263bc35518ed3dbe2f58e8e9e87083c1c64eab8ca2219271ac5eb2919388e1e394a09c3702542554e0581c6512a6fec065018937d625b8f7b100135b628093dc9a532bf41508b0e9a33056c7f74d0d8bce3432615c5e11855343642d92e497fb216ca754ac18b221a44223852d27e92aee98b87b8954b17849204a99953238d434b8d3895331a4c3488d289403179c28d8f4326b9246628d8608921f168c304443988723a923dfc8f1114d16de2ee85538b1a517a275c4eb0afd1126287890e81d711242db92590892154c2db84ad0f7e03ac7c885a301fa12b468f85eb0c1240643308475028e046c0a28765084a107c27f88b51d1e4aac8ef8aa51576)))) (q (q (ReplayFast.packedGroup 6 0x47459392851615492e1dd923c9897036c5d183611726312c5e88b8124962c2c980938329870efc20853019726056c6258bd11702492c585858f01b62e8c3ce8a09140e209c4298bd317ae1f942ee930116de0ecc4d7818509fe14442858b27177a2f1c1df817b27fa129408194dca6032e049258b0b01b62e8c1b08b9318962f445048a07077a10340c28b2725da52c405b826b0206530a925cb9301b62e8c5048a072496058c1b092992a9a552c20a803500ba0ef401380a10569492e98080db17462e4c76c8b27076a058c3ce836118962f445048a0710a61f245e98bd70fca17749258bb100f603ec17a9229007e392a980c0db17462e4c76c8b270b520d846258bd126022f5c3f285dd105a4ac44d98fc72a9615f43ee876517a620043718f8d17794c064299300a8d7056c42987ef25b651ac939555599de2c9a625c0db1cfa2e8a5c9c0db174628245038c4b17a22e4cab28bd52aaa2f5c4158bd2aacb2e4ca14c83117a52e4eab28bd525a62e4c4da89410f322d646258bd101b62e8c5048a070bd650a43de85950b222c2c5d8835f01f601ec8eb54299682312c5e8833f06922e0495e8b0aa5a72d043498bd2972755945ea879917261fa406d8ba316b24c1440f942917020e645b7835325a5559e1a091eaaacb036c5d18c4b2ac955562d0885706c217a473587872a86261aaa6c35f0821551e0b5932d82064cb2625cc4b106e2f4a625cbd31726312c5c093051372252caa68b27030a2c2caaa94e30b1a551c5ea554daa9a2ef4a71858d0b1e2f54ab08b0aa5e70f14206529ba33a2d02625c0db17464a6c08e80db17460d4c5c9928d01f64a6495d8b272112169c1d792f318960f045b7529ba5362c2aaa4c0db25362e8a9c1c185164d4a6e0c2929aa66f3e8c593529ba51a2c9a942c0db17460614ab24fa3830a2f42625c0db17462e4c7d18bd70fce2824503835f01f6551c5ea8c4b164e483467593fd295a2f442c085a7177a175c3cc92851761312eaa38bd501b62e8c94c803501f60d7c7d18bd7172628245038b59015202845de85e32536312c013529b81d6163406d8ba306be01ec5d8850d0c06250c8d2931a9f47036c5d18ed517a23e8c5ea858d172655345de85db17a61fa43cc94749f47036c5d1823706ca214c7d1933708213e8e06d8ba30b520d9408c8149029a00dc08c8a09140e55349c191f701e202844b84cfb9f461b54856476fa34a33ec46980db17461e647669429104616d43f18b930ede2e04aa48b271db20efc0b08b0b25360e223b7c0db17460eec3b7912caa93234c066811325be09740b94cfb81b62e8c4298bd319f62f5290bc7e5242d3d4e388849d2a3a54c2131c1611ea5036e06d82628ab324d4490855909c9036eaab882701b65524593555781b62c9c2ff955717ae29445ea954d01d62ef2aabd56701b62c9caab956d17aa16840c192bb161555b63fb80db06562c9aab3cb9301b62c9c0c18f6f16153d4e1e591d281b7036c7a98bb081b7036c5ea8bd3109605542f5956717022824503851f0c163d6c5de8bc72ada2f5c1d08fb9015a05e40918b5901423dcaab6c3d90fee216a7a9c0db17aa2f4c425956717021e6c19d91eb1326469442581550f360e8496093d11da22dbc5eb8b93079655347a9556781b62f545048a07024a055479d91ab23ee33bc5b78399015a2e4c7688835136e26ec49088f7257a2c2c1a3956708060e3c5ac8bd7015202845de8f73017e2f1c3868bd2a6b70a84a4340dba6b62e4c06d8cef170140763d1901c81b72f4c3ce8a5117ae20bc3f2935b172605845048a0716b217ac0b580a1014a03d4054802701b62ef48fb85e30dc602fc74f8bc6a6b74d6c5288bd6aad701ac0e7535b905e555c092839f0b422f4cab589b3136e3f1c4908ea9177a17ac8fb86091e76147c05684ff0a362dbc5d88bc70e164d6aab5c7e91042506c3848b6f267a2f1aab4c85b280d555e5c0839b27a226cc7e3955717a5559e14e8b40aacb39f45e855479412281c5ac91bdaa96029405091bca6af168c9ab4263aa8e098c5e955618232552e07d917986c6487a131cbd722f22e041d08262a2f32f445eb85dd0fca0624585954b22f22f543cc924b25c22ec27ecd2b71285098e5e88b8110764f444db88bf13663f1c7ec8189161604648fb80ad2ac23df45b7870b0542098c0d98b40aac32e4caabcea92aab2d640548bbca2f30f6442f8bd717a220ec3d18fd903123cec6778b0b16de2e4c1ae92ff28360e3c3b289b31f8e45e2aa9c3c9268d551e5e89547030e4fac593554f824a46aaaa5c399074a552a8eec7ef02b6553a4c3c8110fb21f6c33d931080f7046c03d91dc910f16343cc88370d22261c44387b6aa9f0c4496d48f391e64c12aa6c0a916b1552e9a38b26aa93501c0c18b0aaa8f062458555438f12194c3ec55418fca20ac40e54e5824a05ea899c3ad22654b2e28194e52596250a10ec21b077a0872a9ec2792a6713bc38d5249a49225daa92c05f09161abc0439609243e04741f1551f84fa476e33f9238988f14d429b85c90b96311a714d1db1c5220ac716551b8cae1102a8ac4b308ca10b221dc47f0875544e910895488f311e435753e78ad60c6ca8751e1a3c220c49f35511891a25faa87c37f03a201a42bf550da422219257acaf52a132ae4575884115d1541eae291a2aa03) (q (ReplayFast.packedGroup 6 0x183427f94010b02182ca0394eb1662523c97b95d10a3623ac29695cd1b0f1e6c4188c191b0e04440379386aba3209c2f5860b16624bdc3fb940729d617fc9f088eb2b9a06344188d7eab9b20c46b948eb9062363a0c6cb31084e45441cb88eb1136571c037818cab8f109c0439016ab8b109c80b55c186a657026cbc35316a12246448813a996b32d46cb88371b35570e2f5860cab832d7c41a8b50ab7f131c61855bd8cae4eb2acec2732b3956ee2bf831d1d09556e33781e70d36556c44a55b7927a1c4aad9c36905ad56c601a8093204e09e4ad6851901551f4601887d0ab5f017409e807eab5b09d4a4a55ab84e6073a750c4811d420202236c0d708d910fe020843f24362222ad3d4070a51569601d94049203240407755a18dfe1bf42fb87ed0129567e2a0803110e3035c3ab8870ab33167c42d9400ab2f09c46fe5595a812063aac9c035010154be42580eaa4ab4dac2bf4fd98f4616a498192550fb516ce7ec8a2e8b5720cc2c685070b5654bc48d8921128626dc30185ad1d9916ae2c687990b6616ac4d755918be203f4a565589a3ee17f400e80231a5a3cec0645587a6ae04648fb8523253602e47f19392a8c71db43cc94629db73c9479082fb1db53cfe79487ff1e7d548e3f5938c987f17dc3c881070aa230fc267880ea717548c38889431236469475fd38b1d7d4b8e2f492e28bcb17947ad558185361032abfc3cb270155ee42a860caadb215c99f5565828a4224245953eaaab20ec1d19136aa93168442d54dda81e13da7a9c5db0a063d4a134c155077e09a2a58c3ad0e221fa4412548b968a20c44158837168e2d245288b429a0b15fc23e814c98db0eb41db83b318da4a346825483833a066419452af906220cc6a646438c864aba30bc617037d001633986bd04a20012a35d2312442225430a8976a86315cc2b3857b0ada51ec23e86aaa85353fcb048149010d506641a8799104550561d18711106a1e64a4153838ca61be299bd16b2196094485452b38bc21db495953018fee0caa969c82d17b545e608b80f322f14ab6032827d03954a6e08d93a6a50b20dc64544338a4a10cc2934c8990a639ac3ec84150dae50c263ec39919124a1463e941518fe0e7c5a8835310aa1042942c3a107322d4442a841107564ab463f51f3884e12ea010c01b004203228f3c5df1cd1473e08e8331029a052402f9608a27f2f7c595832b17c13dee7bd8b50a0332c7c7d1c0eb173d3e4604e80c89dbb1a545db4e47823630b271bc0eb16792a6654c8b471c8e1a5471b4e1b9c361752750cf91087939e60e8813d102d372e0cc819b052533ee08b913e98971c443858cd895b705d456d48ef8d561aa43d188ee97af04741af92bb253215a48f34bd5a8d64a9a5e9d12720fa075c8544bd185c64a9a5e3c0fb09320bb25dec0eb1b952ec63cc8edf26352e8e0f781e320b52e4e84f81d720e92e06a05842c96b315f4aa54b41884e39e2503c13f140d2c2e015959923ea468a503c0370c8d246608c8eb889c71c24271938e8edf246c8d292630eb3156c40e42698bd6551a06dc8ff17aa50a43ac8bd711fe2f5448c8b0b01b62e8c5c9826907762e041a083bf164e0ef45b78399034a1dbc4c991b10eca49b42f48fa28eb32e4c06d8ba304d223fc5ea891916160eec5c08111077e2c9c1de8b6f231626d446b929a84d323fc5ea80db174606945c9841116821d645b783531702104c1348b59164e406446b89b52316281a5accb4117022dbc0d981a511fe2f545c980db174605840bd856b076633ec414883317ae4a545e8475981b62e8c0d28b9308222d04209829b066a23fc5ea8919161616545e986930eb22c9c0b0817d02f6519c135856b178e533c418807925f2142c5e8475991fe2f5406d8ba3034a2e4c2088b4117a61a4c1a98b8112322c2c3ac8a07a55a2f5a3acc8ff17aa20f4a4587589233036c5d181a506be10445a080db17462e4c76c8b2711fe2f541cc83bd07762dbc5c0901911ae26d49b48b58834b2e4c50381a51ede2f423dec5e7123106960d287bd11fe4b4c5ea41a591fe2f540d28b81067e2d023dec8ff17aa16340d28b810f36209c3de8993234a036c5d18b93140e3b6459381a51702209c9588b59a5522f5a503cb0b1dba2f5c6258edd17ae23fc5ea8a0717a22f4c3488bb10fca2f4c47f8bd5034a2e043cd88270bd63d6c28f8bc7177a28262f18ea0940f2e4c06d8ba3161628245038185164e0efc0b08b589dbb2c2c5c980db17462824503885517a2061459383bf265a52ba625c0db17461f945e988ff17aa06945c083410b2a1e6c4138b930f7a44044c983b5076646945938b6f271e0584a338bc696b34bb4a58817b0126048c01380a516b122fe1078026834b036c5d18b9307760d4c76e82c924660e140d2811d065a1e9c206826723e506965c980db17460eec164838506a648cc0d282ef04cb487420641a59726036c5d188ff034a187431494190f2906965858b9301b62e8c1328855034a4cda132c76517262f5caaa88ff17aa16545c980db17460eec1a9923303620b241c28827117e55241328bd0917f2e4c06d8ba307760b241c283532466099c206426591fe2f543cc8bd303fa2dbc25a83b71dca1c2c4da89b7128222fc3db82650d2202b40578bb1239e2f1a47fcb9301b62e8c1b08c4b07760b243d1901d11fe) (ReplayFast.packedGroup 6 0x1e74543845d078a308c57e8b750232168c42b956d0c1e0d9420a85c10bce148c9e39429017e05e2611c5850d22420a543d3511e920f0c1e28dd91b4e2a245438ddd216e48346114ddd905620c46ee8a511bb542de3ce9305136a2504ab38e7d1bb522462c288911ddd41462b594009eb30b9c3eb4f49878a0efc5b2410186be04049624ed3a7fa02e405f92749d5b4d4406d4dc1878a2dc26cdce7d1bc936469a88dc08ac320c46d58dc51b9a374c6ed81110f3a111c903852d0ac13626419882d1bd1361617395050ea9360e3f48c1e9b0304cc6764d7f86be35d26bdc82928c535e6203940692af064433989569adf3f4c0ef905a9ad70d8420a4d638b0626ba641c6931905323e05691f69907142c9e74c7d8a161c242d94a75876644da500c69122010a065b08a75190631f49f5855d10aa2d44528818d05022bec5af8b5d074230d4382870914022d5a140ca5110aa15742f485ff15f62d44647818d0b262d7c5ae8b5507421a4461a850f22021c2c14087e916961b045a74c7d96c231f453a8c8314a2358c5a892950ad649f42c0855d25f6063457d8b5f169e0d041d587e922021a445ae4d63a5f629442f4818d07b22bec5af81110aba53ac30680db0a5a2d743488d630a362d5c22390149ac750042b591ab23ee158c2f4860d0c1617e429192571ac3030c1e74c8f86720cec60d4c8398fa2d3253ac55d16c2294463e85e919063b542d18b510c1213fc2ff818d16be2c5c5a6879916ba0cec8f58a751326146c7678b5699072d8463e8a510aba17a42ff818d28aa2d4442a940129d618342c08b5f162e2bec53a8b4d16ba036c3cd8341021a146c348852d27ea111c5ab4c7d96c231f46414c81888e142438494d52a5931f695e8afb18fa060c5a8885507824c8a237c5df08dd31f679d92bd1e9231fc3f48a51191a2f9c2ae859308ba17fc0c68c8118fa440419a834716a221541e0841099171dfca914c8399064af457d4c8396c2322c641943c99172d845a585e916a221541a9841508221574528860d05360e6427f8b5f290e2d72641cb5d024a47dc5a58c8309fe3b4c38585e9031a1574306885516a20e8c5af8c358f320d1c61a941899072d2c38585e9031a15746778a512766320c5a8885507861834a99917d21a60eb411d824d1ade442c85b8691244a4662641c55d16be30561d1935a94ff4a444da49d589161f722aec55d1ede275253ec5050dc61f94a3787090ede268a53ac18d249a2d524eacb530a3e15744ea8a750bfe063473e8d9b1afe29f453f80eb241a322a53aced50a3e06342f58e7d1eb62d7c5aa8b6114122d5a4eacb530aba2d745a78a7513aa2d442f593572ad23d6c27f9561031a2d5c5b08b171d9e268c7544a758a3e2d524eacb510a3e17fc52885e91eb606345aa8b4f16be2d5ca97839f1f722c5c05693cc93a301eca60492b82323df236dc6e3093a1c243b793f68abb15745a946c181864ce22aecafb16ba147c2cf8a750bfe17ac7ad860909fe30545288280889f09e413b92ec850306345aa8b5716be03ac3cc8709162e0a048d292b7104602b41cc92ec85031e645a88347093a06344c9891112f644549998765050216b43f1892a85031d94347868d16a21c240c690fb162e1e6424e89d513a254b49d489b5136e157422788d71242529c05691f725da04941cc8b4d061e0c343ab82810dae1b6c45581bd238e08dc1e742818e12127479b82a125ea22ac4578939110a0a043604c158b3e17ac30484ff1eb6147c5a8818d16c22d548288b570bc61f94384876f12f6268c79b83f528dd304e8fa953894eb2d4c641859f252a147c0c685eb1cfa4a3453a8f5b1b0235846098d831afe35e42ca83410fca1c24a6587650eda3d046bd4a759906167c94a85eb1eb62d845ae85e3251a39f40c686e314ea359c6c48a778fca1e7474f4a75a51a06345048a7514ee30546c88d6304d216546b583ab28c64d446c24a098f321f945044c878bc63a7a641c59f252a147c0c69285191e320c2f58e7d0bc63d6c6468c8b1eb232149db938f0fca321c4d9876d1d594a1628f8b550bfe063473e924d81d62d7a0c6c18d10622d720c6c18d16bd36de08989309b23358c1a08c149903322c6468691190106369a0818c99e7122c294418d9b222d6c0c6878719e506366c888271b6e06326c9c3c12bed36465ad882d16c13066088919c831b30640c68b511072365260cc18d10762d420c6c18d16b51dae3f5924d0ed5063660c818d104e104420a82b5078a06149424c19906e30626c7c3bb0821361e908818e8c8700b43214d7797463f7a6bac0fb22e935a68469035049e42e265ac2891939305e18a8c9c831b209c60b8fd70319305e65a8b51107635a40c68363182d35ce09f87e1092935a65ad8cb503122d4265ac361031b063465a4cf390662d7a475d2a7295e0f5a0e6c1cd2c52072c315800d23d10636ae08827031a0f64a038366831b209ca7595c11662501c2f594010c1618342c084ff11d6523c6798d691ae635d4296818d0a36361c5af418d904e53ac6ba85eb0c1635cc67994070bfe2cc49f0818d1b1e20f460d8d771b01363e5988c191afe35de03795c69aeb36446c9883d1b1d35ce6ba8d77107a35ca0c6c18d1b0535a66b38d69107a2e129a6c155269a4bde01e816a88df109c23748eb96be57045a688270bd6))) (q (ReplayFast.packedGroup 6 0x20cc5734a7b8736008c00e856b23ee34348d5484d8f920e6e06789f1109a374453d8cf1140a285c4258a110b3e36c44e589e315c20cec1cd89c513c604442ca85eb26921f8c2cf841f084256646e18d9f220226d4071868b1126371e9ce813a9b6336c44e54cf1942e54bc7538a1095d3142c50b4ae18bfa371a53dc9f114f6213a53fc59929b529ee42689f1019e169c6c88dc8909b213420f8d1f019e27c453f8a7b15d2213e0c489c4909b27c453f884f019e29ec50286310c6a18e43158623109a2b1c56f8c3b0d222b82426c9f114fe213c5028cf115922b2c285884d1b9a28ba678ca7f13e2213c71c8a0519e221342ec85070c0637364a191a51da133c653f80cf14f62ba667886350c72188c318862b15ce30ec5028ae18e2a21843849198909f033c5028aef15d2213c2858ae1145e250c8d28dcc9ba7044480a4dc7823234b253fc9f114fe371c6e8c0cf1439371e50b80cf140a371c1cf89c50e12212c61a89f694ff285c0678a1d139627c44fb8183140a27143488509088e212c20f85a31a3e555c76887990a5a29fa6e3c5a31b230464ac44bc7820e4ef254dc06f202d293e2cc8eb4873b0a2c06441a5940a18c431a86390c56188c61d87090e2a14948c840cf873a27c406781a50b67278c94689ca834b2a6c0678bc71396158497680ad0756293c50286310c6a18e431586230e2a285c61d850b0e1216cc8be854f03492f1e5278a109537033c54d89ca819f293c0678e6495374a3406789c5140a278c088879d296226d446b919d139d1f2608c8d90819f2a6c0678bc701f60d941b480250c6a0bdc16b82ed05e212643e48414978f2a6c1b28369004a18d406782f705ae16a400a8631004618ac311801d0e2a552c2be81190fba031c07d82ed178e3fd41eb81d11d661d526c8c023003a364254dc39d13e10a3ea7b85070a162ed2067c9e3002a188c65780cf0eaa0a3a527c39d149b39f44f8439d873a371c5288a22873b293c1ce89c4944b127454d439d9b8e17e46578a4d144a0f641b48a050c6218ac1e88715142e0e741c78dd09b8f371c5084a4d9b8e293c1b49561146a17f429a85eb02aa294462a4a3f866e0a8c2014a259b8e291c5288dc7148e293c5128025002a007401185f9195e28fc1cd8369149a0e3c52583d9140a18c4315871507a2374638491489b8f371c6e44dcd873e37026e4c1871395371e41d8a4f06d2281431886351b8e1fdc3f385dd0fea55841cf8155269217c42fa8a331462160c281849d1ea651b496489af1452250c515855b079a246c6e64dc7907617f45278dc7147a32bc55193051372252c5028dc90a162f826e4c41f145e347c5714dc79076293c502841f2a525584519839f1b8e28bc4a191a51b8228e26e3ca050a1628e2527ca4f1b7f060c4e54a4f8c6a0da43188a4f0fee1fd49a485eb1b8d293e1b486310c6a060c6e48a4f0fea4d242f58dbe9b9b137c092939a9b9329446e3c1891421371608893f12609370e9828b851b831fa438488209b7f06245754db58bf217ac0ad917e9b63008c00e81251e7603248fb4da78fde369a6d6c3470f3243426d5c15b07a1369e2fe816122fd36962fc8d8a8dcb1db42ee883f0b1a1b926cdd1ab23ee0f14a604d91a68e47dc686c3c5019132263d185fd024a4392613c5cb0b8a15fa5b7c6b50c961b9c9089538952717047314a8784e248e24d8c64108d21f4242bc221066515861e183c516c60f141df8b65078a15843ce885715fa55845ba4857950e215c41687e70bba0f141cc858f135e2dcc2888b6b01522d2a2b0c5611b820efc1e289b116c92a3e3ce91829363215c4d887e7078a0e64686876d26a22dba4d8c3c516e5215e9a883c516e60f1442b8a8716ee20dc1df83c3078a26c45478da7152636aa4d8c4ff0a22144c4ee89d916ea2dac5b4885306c239ac3c385f30b4a26c44c34a8f906e2a3c9828db11b6a2a4e51783610f0e25244c08c88951f26dc4dc8981129628bc6ed8a8d86c21e1c6444a878ac237024c1c8531ad5215e1e285611306215c7a449838b1a161c6eb4857873220c49a589b512820f0c1e28b63225e2cca2b0c3c50ac2167c94a8b7726a2215c1e183c50732260c5c28a8d151e3764414858728c60d04613498390ae158454383c507324da44d986a1130630ac548c0e32725260e41e8dc90bd628247ad8dd08ac32a1c42b8561078a0e646e18dbf10622a446e386e30bc6260c3b68d9095230e647a48561078a215c6e18831269626d44a083c31b4a4a542c0912f19f12a1e2b083c50a3e2da242bc561078a215c2f3851f2ada371242bc3c510ae39f49a88dda90af0f142b088571cfa37146f4859f2529215e1e285e11b360f1442b8e7d1b99215e4158f490fd215841e183c50dc639f42f58dc51b563d6c3ce8e9f1ba5183e41e90b48ac30f145b9860f078a20ac4188857078a0f0c307882b106236b43ce88271e921fa454385850a5a4d441cc8a511daa4a542f48c290ad6183408885610a3647c49b18dd28ac30f144188c2915222a4c2c2845d078615840aa91f7269a028405f8f729b5b36b45288daa8c1f0f0c1e28b63078a183c5b94c27a41a309a307cf49260a26d44a0879d0c1e559c73e83c513662a1c5a586a102aa17ac0b580a901c63bbc6e648579cfa37a2307c3c50c1e2bf476a8b768c1f3d2498289b51282) (q (ReplayFast.packedGroup 6 0x105ca4693fd25862b4c15e88290eda0d042ca8f150e1e1f942f0852d0f3643447628993132a10a43568fc7089a236c29893ec8e3f138c26f89cb0bfa362c57581a50dca28d42ca87ab157254241a3871f153e1e6c3d487c915ba474486847c98bfa362c575841f0be215443b291d11e591ea651a8a9f0f362ae41a387ab2a122bac071944b020e2b7238fccef1395138e4e58cef1396058453b86e5034a1eac502871f0ad617aca008db51d6a182441387e309fe216ca59948d015a038c2718a3d15462bcc57185950e1229cc29689b72756248422394a7159a147c56c44e38f521f24271898514651f264c28a9c89c716543cd834128961c242718a092996111c568851f100d1ea63cc8b8510162b7c51c83410bc239a238fc9cb004600747be80c91d711b964e585fd034a1eac08c871f0dca168c48c46e593961c7c76c811909be17f40d287ab140a108c29a8ab90f3220d4677892b11aa2a7c6968a8b07320cec2c0859d0b4e1b943888add159226dca31892115d635b46cd471f9396137c0678aad0c5606943d581190bfa168c87286350f52055408c8023003a05ec0bc83cd019116ae48f89b51901137e4e585ab0f92033c26f89e88d5b1e6c088892e89bf0efca5e8cef09be008c00e80c9002a02042ff81a50f56281431586230e3e09c415786ad139e21342938ae90eaa406a38fc015003a02043d5862b0c4610340e886ad139e25a416c94a10ea9137e26f8765083e29fc52c84df034a17f406d876d14f5137e52789c501b629641df81a5297a4a345268a050bb2163426f85470d4226548d889e289bf176405680e302664ff42eb8a2f0aa6250c2ad879b1236289426f45d78a0627fa2d5c9cb019e175c5538cf1019e272c2eb81a5140a04649a391f7073202b438f85ab15511c7e4e585a7034a1eac6c845d7949a069450285d70e3e1e645148ac30bba3ad42b5859915664e2c7be8a82945317bc6d3471f8bae107c68f884e8baf06942ff87ab0bae369c42e89f11446069431a87ab0c46369c3ca80db149a06943b6871f031228c47478a28946324ac4e245d78bfa362c0d28a050f3229e42eb8ac32aaa28c454a45d7949a28140d2858d14f251b44a191a50bae15ac9864a798c6a06943d586230bfa362c3ca85ff10ba17d45268ad9156a2b443b6871f150a28c61e59347109d1c7e50286310c5608dc388871f23411b9638883a31045175e2fa85d70b7e29340d2858d0bfa28143cc8d8b0dca2ad4561850328da1f944a189af1d620e648c28a828dcb17f46c581a50f32175c2df8a4d0b1a28143728ae315a21f942819555135e2a241cc90cd14f11b960d285fd1b1633bc2fe87ab1a5a04640c48a3d145628c419d86e4900f201c5634a4d9066069652681a5139529366d885eb149a27c450e956d1b6129de2fc84230a6a17a46ae4a4d819e27a46d88f6f030627120d2c1a51422293450e8a510b42322450289e31446285c56786e30bc6211453b4a4d943a29346d8c1a51421366e75d8ad299e3062451645558a06176c2aa855b0c064f24931439b928628ba0d2c39b034a287240ec5db093a54743b7881d1286155430141a5834a285a53dcd8b1445069650289ff034a288c47fc5db093a1f9478c41a5940a27fc28180cf13d217fc20f952911fe069453d885313e129ee31a86390c4617fc318862b1876140c517894312361c249e2855b030e275c4e5955504c627721cdca1d073633c453d8a23073624344e54a7b873629ec678cdc913e129ee1cd89cb14b217fc5028a7b13c63994565c3bb023a407253dc82d083e4ac44dc894b030a271468f8ae9145e23fa1cdca59084614d475d8a23004600741cd85dd140a213c4e289f10b1e0efca5e882d015a2ba450b86031e0a250a4d0c79d134129ce384879d1039296606789e893431c2475f491999de34b21cdc91912560322067c0cf1ba10a3e3cc858d0fd220cc9b640cf8736033c1478e648737033c493839a909b2134348869714d12136565869314b1202e56f876d15e5201e3b68acc851f107c68f80cf0736281449387990fd2054c20f84231422036c2c685d9106614b491692cb2636243427f89ff1366288c2fa84d31f8e1db44d040cf87360da429a801d019e17e42f589cb02aa05de62a92950ad6366a067c9cb109a29ec1b480250c6a0e6c94682d702aa17f4067862b0c46007469686a903a205dc40385f7295e4aac172828f0816005400e807f1cdd0a3e06786230c561aa41b48a05083e005400e880f0d6601fca5d852719e20a3c7fd480787364a340678369004a18d416b81550bfa18c429a80230c46007442c8c550bea1be440392ed08260324157826b14e642f2403c6310a6a0da40aa85fd18aa17d41cd928d019e18d442c8a7b1a5a009416b8023078a087c06786230c561aa420f8015003a01fc29294bb2252285c4188ffa82ef0e6c946862b003a07440678a7b140a05dc42c87e91d6a51fc2088399078a36c4943417787364a3406785fd14f634b420f85f72692202c20a840d100e05dc92e8dc290170e6c20f928d019e17f453d8d2d0c4618ac354801d002a01fca5d85270bee4d240e886310e2a108c0118dcd02ee0324208880b1012134a6e6d3511b8717dc9a487e328fe28149768399142236c657488330f3226bc686c5d901b533c631886350c7218ac3118c3b15c3) (ReplayFast.packedGroup 6 0x3c1c0b883db1d2505361a687050302001c76b83350b9215b42b885631e3a2064783861707e648945028e9309fa399c0a681ef026e2fe21f9c5630b763c7497c8f0307e60d340b68f0f0c8a07c433487b50e521a644af88dd085d0d2e09b834a869b0d34439c18105711eb642f87870fb9185e0c08f03000e3b5c1f986170f5a19fcafb8e6703de33dc3888d1c8f5b209c19a856f0ac63c3c3ef87b51baa36ea30bcf0307e6209c38280071dae0cd42e4856d0ade158c27e92251e1e1f7c3da8ba8869b1c140038ed7066a17242b6856f0ac60d3478384091e3a185c27e92251e1e1f7c0f887b5168d185e0c080071dae17342b8861702f2482cb144617869a3c1c0c08c4b0ac616ec20492f91e3a2dc441b8c9a869b1c140c085cd0b9615c41cc838b02f60d341d68617192e1c2464d4617800e3b5c2e4856d09fa0f6e0499596869b324c3858cba8303001c76b826f04e23c1c7498171000e3b5c2e6826f069a0abc2b88271030215b42e4827309fa0f6c642443d8916407a1edc0071dae09cc78b82711d26136478685710b9a09bc0c083350e1231d40f881ef1e1e5494733434d9e06001c76b826f1e0e0f6c2e6857104e20604749856d0b9209cc27e8f1702e2330a195cf1b066a15bc2b18f0f0fba1ecc5a341bf88ba11a42358f0b1f4a3c32097c4691a61001e29981bf0c2e229443e843d1e1600cc09782fb1dfa067400389711cce013c195400783ae185c21e8f0b00663a4ca838f17000e04bc17b8f0307e20d3477c824309bd0d362b8834d0d3b522c78e442f9e3a0cd42b785631e1e1f7c3da8d5a869b09dc20493648657075cabb412f9e06185c21e8f0b0066228c46e81d707e20cac1a6834b1d5e04a409b8139025e00f473385cd0ae216ec2b1842f1e1e191c043817909161824aa8442f914a496c44e9231066a14ac2f687ad00920164029808110e63a4c22e86a112e210b4895842e86570fc4195443d914e24fc452887d03ae14cc020843d1e1a2b4478795272a36399c22e802b009e04dc03a443d808214ccadf84c71e1e4f0c21e866f1e3611743d9869c95a314cc17f8f13008219bc39b869b0d3211743d993df1e35185e0eb8611834614cc0df40078a66001c0dfc6510c963c2c17f8f12800f001c455889f03ae068a003cf0705fa075c2998007035e227430b85ed037e3c3c3089471006600ac78595271ccd185e0eb85330002013ca3893531cce194478795271e15001e7818f0705fa15bc19a857103620cc40eb85cd0b9614dc29c838b05ae3bf41b582c10586001c30b4971806a14d429c809312e115962b1856491e319ccac288f10e252b3e0c180708c3f187430f871686331eac18c40c5803a008c0624319958e20cc4148e2c862f0c5c18c8c26959b14345ed4ac9975a14445d944f18bf615b427885d4958f20ec41a882f1cb12b164178be2957719cc585498d831e1c7c8a9438187060e023d2c7a513192ae65b882a117b12abe23188d4955b2ab48828735220d2ab6391872922052aae4f88a170542277243cc87910c90e4e1a6839305ee56ca554c28116ba1b8c5aa439d812613bc032839c954f15f49f34a9f84ae522254ec24b2a012a5e01693a094e7212c5394a3d8bc228f246ac03311a91936326959e952b1924a8a4a8b90724b02218c65108612a26114923a950b21449714a838512305a3e8c64d0fa129fe41493848e3b0a0c38e48b390a622ca2e3c5c7019d1e2e119878a813f027c7a34a7b958a033a10acdcb042929e6088940c80f320c403c4a778a264962539c345157529662c38bfc949f20c47b24a4d8f323cd251ec5871d8928c64248ec8945b14d462a4a2990623ee20e3c1c7039528962ef9374919b0e944664a09820e48fa218c0330861281633f8d9307c526fe3d0867f2a7d1fc61ac840c85ab1fc416a491987d6490a46dc5f50be2222246ac651296a063a456c05f2b39201e1e7856107ad1f2602082ff099e5314a0247a98516551238fc64b2345090611e808d04811c3e69b8d0b1a82353467e879d07663ed2372c5fd0baa15c40bd46ad8a062f2a310d4e71619175e32595388b7f4abc6a945318b4e01f40a344e3967a2cfc5a28b4311fe2d2226fc1d5054a231490788ad2346184497a4417850a558a195c133069508063109330834b08fc35e836f040105de42283a3242d033e19580cf082e399426f8a591a32105c0ad8177019e069450280150046288c50889ff01b620fc2c685d728da1de44a180e3234a52342df80ab289e462c4ee44df9f1a296220bc927019d0cae4f88177019e06941958a2282ef05dc0678417030e284220bc0cf121a27c20bbcda514b1033e0d286e5019e105c5168177154e0d1c4e584df155a17ac9a487e302aa16542fe8a05083e14d42108c55106a138c2b5810b024a2a5c6cf8aaf074240440718709220226d461a868b1126371c55444e3819e105c0bb8aa7034a20d43cc89cb02aa137c55685eb0dca28b41a393490fc628148d58179073202b476689b512822abc8f58fb91552147c55541779396033c26f8417155a17ac0aa85fd0a6a00740bb44178dca137c4e585fd034a138c51a8d8b15d61c7c946927d153e15ac3cd83411d6a2b7420b80e3085320a4a25441789be138c0d289cb0bfa362c38f927d0ad63ad456e928d153e0efc1ec8aeb0dca28d44df80cf140a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c77f817b1cce00ac2e685cb037e48943ba8ed71e0e07640d0889d246210bc15c838b18da2cca0dfc1bf021e3be403c80071dfe17342b88e930492101420581791e0e3c740b8883716510926733810f1df20ae41238616837f06fc749810f1df2001c77f85cd0ae22d14123840502f23c1c0b88b2a848f399c0878ef9000e3bfc0bd807905720f74ab98f1c837f05ec0878ef9000e3bfc733802b0b9a172c2e485bb244a1dd476b8f0703b2068444e9231085e33fc12d86e525723c5a0bdcf0f1cce00ac0f981a1114a21f40878ef902f63c5c0df80730096013c7498ed70d062a1a0dfc1bf1ccd05ee0038eff1cce00ac0878ef90c8a07cc0d088a510fa229c49f889d246206fc33480730d36012c3948e931e3a10bc20582b8821f399c01580071dfe07ac0d0889d114e227c918893f118605ec786810f1e2e1ccc23f82a91dae08dc1248f070dd63c3c322846b2b19043e733817b1e1a00ac0f581a1113e230c453893f114a248c43e852b048e3c3c3a2846b021e0a96156818900ed091e733817b1e1a00ac0f581a1114a21f42998679048e0d440cc80131dae013c039845d08ca546c78542479cce05ec786802b03d60684452925b029a14cc2b685631e262a54785865700821104054849682f7399c01581eb0342227c46188a510fa228c22f889d246213fc0bd845d037e3c3c1f084e51d26012c0388593054a091c76b42a5853605340cf852b25ea090c33b867503720a941548111125e25ec11a8f0f0cf21c140038eff0dae3c041a887490f561f3c0ce88451e3656e477e44e582f60f8422e807909de149a1f0ce6702f606fc787845d09ca3c5a0bdce6703d600ac0d088a510fa572c749889d246201e40038eff02f63c3c29e83e129523c3c27f8e67005607ac0d0889f118622749188079000e3bfc2998f1708fe145c76b8f1d0cfe019474881cf0fa6351c18a82371a9a354c2ec8f07054e206ca7e43e1a9523c5c23f87310e4e3b5c78e8f130cfe1f4c162417b83d600ac0d088a510fa572c74988a7127e1914ac68f17073a181a03cce6700f205ec78781bf1cce01e477c81eb167601e4733817b029a067c299856d0ac6125417f823482f73be41f085150c223c5c31e851d005607ac0d0889d2462184478b847f1dae001c77f867f114a21f4ae58e9300ca074418a85cd0ae2024c0bd80c68c7b139477c461183d600ac0d088a510fa572c74987a90c0f3b5c02780728a7b12b426388d51e15145622e85148a2f00ac0f581a1113e230c44e9231000e3bfc23f89191dae3c1c14386ea8a2b3be42728f170cf2493c0a6819f0469091e0038eff073a2a0c3578e931e0e1f4c1238f1d07d60a92272c02b03d6068444f88c3113a48c423f8ed70cfe493c7898727055208dc12592391d2511fe1228c0487c300ac0f581a1114e24fc452892310fa17fc29585330b76158c7868607021e3c3c1f0845d08ca3c2c020951a87c3001c77f87d3005607ac0d0889f1186229443e95cb00e63a4c0278ed70cfe1ea491c82c51e2e08dc78987250551043e0f5802b0c8a1d1423595cb0d361a7c28a807300ee145c334866d0cd6165424e810f1262247c2724079800e3bfc03c85bb0ac6102c97c40798536399c0038eff0b9a1724299856d0ae20ae41f0861109fe185c0f981d91e1e3b5c3e981990cfe4894139826f0d5e40846238e9302f213f4783847f0caa05c47858f1b01b62cb45958b250a7a01e230bc02b0b9a15c40d0889d114a48c443e842f1d2605e40258b15159e2ce2308ce670056068c0d08f0d0b9215b444e88a5246221f42178e9309ee012c59f8b450a1201ca217c23704f209c478b95a31dad0f8615c814d0b9616ec78e83dd04623c0c78988130ffa3554693872307c23c5c13b8f0687e719e41a843dd83b23b5c139826f1e2e206478341a39cce001c77f856d0ac607cc0ec8f0f1dae1f4c357867f210e12420a6c1a3057605321edc8ab113e4d4a0dfc533037d0e4e22e807286330c645638e331c550d362348a968347068c3b2814d000e3bfc2e685cb0b76158c202840b1e0e0e2c78e881125f23c0c3fd85370a720d4c1b082d71dfa0dac3e541a39e36001c77f85cd0b764aaa0a6cef9029a3c3c0f68b30829b053476b81d51661053678180071dfe2cc40f58e6707c60c5478383dd1b2d001e0cf80071dae0664781814d1df20fbc0f481a30cfe0d3444f88c3054a08dc8ed8e9304963c5c18f83518a6e14d43299412869b053477c81e90c21068e0a68ef903d23c0c1f78f0f0c8a068c44f88c3069a3c4c39c82ac869b053477c81e91e063c3c32281a3113e230c1f780071dae0ab4152872d046e3c5c1a5c68324450606299803305fe3c2a0a6c0071dae066429b8535029a3c5c34188ad1cce00ac0f7887307b20604361863b0c7a194c32d91a31e1e3c6c45187b311ba04dc1a8418190e60f640038ed7029a3c5c4568e6703de00ac0c081a1114623741a6834b09b50d360038ed7029a3c5c4568e67005607bc4398f030342228c22f88e911ba3c4c1ec834d0a6e14e478783db1e160fcc78d87b30ffe56e41c98efc87e714cc2b193c30082131c7e593de87b7001c76b814d1e2e22b4733802b03de0684452925b1e2611a454a8f0d073a3a4c02582ca869b053478b81810e350d2e17b834a829b060415c814d069a05b40038ed70812) (q (ReplayFast.packedGroup 6 0x47c2928155251a02944e789cd121e02fc05c80271ee652e41cc8b45151e2be2487c15502f202849b5411f859a05540528a6702f2048c08f89cf121d299e16683dd14ce4a6407d8dfe959f169c6754a6787ba299c05280a909c6191c5a1948b15f22b4c89a81372045299e16680a5081246aca5c89cf0246243e4e68e4a89c70b341ee80a9014a39f42f58b47014208b448784e30c1a18242048ace921f0554976817908124142271c5eb02aa05ac07a8e7d0536138c487840910aa46ac09189cf004e067431286371999243e27f841126860e642b08523017e273c013948714ad138e5338a69004e4cb405f84092686148a166c2cd0152522c58542cd921e0f741579551023a4a6407d946526324aec5eb954b045a08c40548df905da0bd42d38409059a138c549929e89c714a43ca861f09f6138a575c2ed1f5e05ac00c8f30921f2cd458a82af16660ec45a2829b29163bc43ce89b5137225044a58aeb1616179c28f956d16762d1cab3948715f213fc4874b0b962a2cf42ff8e7d15e703ac5a34aeb939e2734aa88b43014a02a496b8ad3145e036a574c15b15bb1fbc6d14ad9968a2cf43718b4895a72d142888b3c940f281c6aa88311aad2b4667f88311a012a3e9378b3516862d2459e858f0bba1444547470fa55e354c41b8d4e87bb101420582af06c20d7c1a98ad10e1e0f745a38ad32aa24d0c35786b122ed2b4eaa885ff28b10f76ae483dd19e91c3e1a98361168e1e64568840508160abc05491ab014a4bb42b59401139e2ccc38789cd166a2cf49b58a7501722cfa387c0ad0e1e298c05c936a95a32d141b08831168d2b3e2b591aa958f0d7c0434ac582363d5a194c2c903860ca254bc6092a921832503c82928c1209627a84f70e0a02b489d8824940b0e84964498faa824b643a4497b8a36179c306496f8bc21f9441783470f321db498f90d092bf1ff45fd8343066e30da4a6c5f7238d248e14e8402923f05549b593a71ee5110e9888442808b3a94022902a91d33cbc474818903062ca2474cba511bb061458f481b850a016c277881a90e71c84aae481b813603223fec7fd17fe2fec60647fd8ffa341c1a08d248ffb0ce45fd8d0e8ff713bc29147cb8c8a07cc8d147b38d7a094410141c18c3a0702319c6331bf225c40ba91e28dcb17a47ad469d8b3615fa31ec063131d185e32c86a88c2316942484607847a0904a2182a88bdb316ca3f85830b12317a21cc235031910d67528439086a148a29ed14d22260ddc86544e589ca3f7a29ac79b1c4d14ae008808289cb13948504517929a42a228ac24f04ae4292283cfed03ce43b2272c1f320b5117e74580ce88830f64598844105ee0cdc7bd82bb1ede0f64ab083632b6a0f4486d444181f647f45a6443b8c965434374442f86aa052a1f0c13101dd0f761da8c6886d738c44148e2e86a3195c21d432b84960aa2181c835158906fe0cd85370a6a06fa124cec103da3e0a123c24703da07ac73f42479cc207e476542338ffe3ec20dfc6c925d506860f081be833f0c54143962883031a0c14481d282f71ffc739414d847e563a097c54101b500de92d896f12c2241434d4007806e3be40038eb70b9616ec781810f05d60b9478d8eff025e08cc78988150ffe053473381f51691053609780071d6e043c1728eff1e0600dc77c83ef0b76172c1758233102a3c6c78987ff17560b7c0c085cd071a05ec5028f0f03ee0caa097c0071d6e043c1728eff05d6053409741819dfa3bfc01b8ef90ade15c476b832f03ba557a0bdcefd1dfe15bc2b88f07065a0be41b58df0829b00dc77c80071d6e0f9c59881f71e1d01e60ee82fb1a0d00de0038eb7045a001c75b8499006e3c6c03c812f800e3adc0218f1b1cce15b42b7856324260b943aa8f0b1dfe196478787dd092a1ecc0fd812e80f3001c75b807924523c3a03cceaf000e3adc9098f0b0a8200dc2b88563028e15b42b180370d1612547338f0b08d214cc0988c48806f001c75b85cb0b7601e41758f1b006e0ccc32f8f03102a3c4c3ff8b6080f3001c75b822d1d5e01e477f80071d6e14cc2b7856306660f9c90986631e1e3c2c78d87dd0a821ecc6a481e51dae4244a124079800e3adc1738f1b05ca3abc01b83332426197c16c8f0b1e263c0c77e87ff0c9900de003822d1d6d001e2e685cb000e3bfc03c80371e1e05ec757813f05b63bf41c6814d140e50947498ed703b619bc0298eeb113a48c42f681bd05ee0c0c11b8f07080a0f3a0a6c0071dfe05ec7578f0305b63bf40a6819f046a060401b8f0f1df207b40d088a311d20fd41c8836b1e0e0ba478d864510f21fec78e8407167106fe33792f4834719140ed866f0d3500de01b817b1d5d00de03c85332a4e3c2c3288033000e3bfc0a685cd0ae216ec2b1813f006e021c03f864708ba122c02f88651e1a3b5c452925b085a12cc78982311df218240bc81d52aa105ee071810f8b9a4f2a03cc5c90ada16ec2b18e6702f606fc78680790ca6195c78984d31e1612442598465175901e60bd8e6700f2076476b867f037e043c77c80071dfe05342b1824703461aa415787cf2506136a03cc1bf1e1a399c1248e93009615b42e484f700f200ac0d08b3f168622942838f608493399c0bd810f1df2489476b81d9049200ac0d0889d246210bc15c4249821e3be40038eff08161a720dfc10f1df2) (ReplayFast.packedGroup 6 0x2fb676a8bed17df03ac5df4bed9daa2f6a1f4c36d1daa2ca21b6cbed06da0fa4a038ce5197233846ca8aa91982268c8b48409234a53ec67192fd08252fb61b683e9280e2aa42048bbf01d6395470a8e59075e3c2437189a322d24694a7d93d1082a0d64700440986ca105420882af08120f5a40fc6e30eda45a47f8916c86db2fb41f48f95280e331c6728cb919c233446ca87e514fa33041cf89a319ae45a48a691a506da0f449b4881f023a338c3cb85a906ba4cac7ec4bed87d2501c257914d07a204747ca8f97177e03ac8d785a90f464c0c1ae92ef1a0a3f62554c6ff192a45a2464d157100b2fbc5f8842717d918be894852322bd18161cf8b1c8a0b14148ab44df8bc6201223cc47909bd15a6358916489bf33241cf8cba88f30e941d78e0a87d31814464847929d617ac9a193e125f2455c2d084df07d23fc48b680db1f9e1db4273cbc3084e2eda1f4c5eb25f21684a75934327c218348b483e91551137e5e084df199233a46738cbb1ebe337226fc0eb1c5e060c63143e9a2d2148c8ab90f50e721c9c8b2916b0cf24d8435387fb09ce314c32c861f208a159483e8235046e059c019828304fe036c1f484de88f3232423c94fb22d111e62f592f90b4215ac2b494eb26864f848ab860d155234c41168d330dc63e547cb808708f2403c63a862f22c934ce7ca8f97010e11e48078c7522ca11a46994d319f2a3e5c23c8a9922c918164648cbd22d2366487a94eb268639f49f08605010e459480786b1153250840fc80eb1a61366637f910d023e4d0c73e8605010e31d265ed3431cfa2aa427180870d5e43d4807916503f22b62271c4e3268639f404386af045a31d2464c8e9197a232226fc4df215132f6a798bd929f6104c20a8cbd07822e0c98289b31f8e2f747848bbe9b2b33947848cd0997b0cd458683d706b63aca464ccbd22d11b4e11a8d990da623226bed12720fa2f4c0f788ad201d330667086e319a132f65ee8bbf0dc62f6264acb611b2a1b8c6be4759997a4c146564505992a330224ec49d0e1214143ac4c938fd23d8c4d98c92923b381c706876d1c1d1d6649a891d13661d6426e44098812471275bc3b327a13ad642c84109b171c246c54eb3972a2f6c5ec8b4316e2165434991329d632ce40378b9c9d5f26d446b89889d4f0eb41d98dee8a13142464bc5930f3a325a3b7c5050edd325e3848447192d3a9614f931c8aaf0cfc2ab42138f321c24752844704253a963cc86910b56111c9484e93973a147c5cf4e8b8e224ad273fc3c528ce030ca694e6fa53a1c3228bd16b0a2e4112734c799286e4a8c8974e678d5e43b2731c447126216aa51fc2dd07d1248e1a2892291eb212c89788f5147d38ce1508a8b07464c4a370c70b0dc12076281881c94fb178c53e48738c7e21ca4afc3d912bd38b62f08e329c531cac7164d7b8b0e35ea553c571154d0fe61fc8e289cc3079c9d247cb80561f2a54ac02d152938e602095be9ae70284ad04d058b4e341267dd0f92659268641b89a094fb20bc53e4141828235ca61ac831186915de2bb8cfa95b717ec56d4cab8fde32aa611c83d184538ce4208f9e9b5b20a46d641cd833207323b5c76b101d38b612b8f4a885f04742174dff859e4d3a3d3c5fb0f4e44f2678c421084633c26fac087201d155638885552aa937c63d183570fb93776a8c84389bb72e146ef81b31a99376627b80ce9b4b1b8c6d24cc58b82174c6624dc79b8e0bba6eac211041e18ec01387a72b51374e1fe911a835703fc0d582ec9ba30e8c1d08b629b9b0e8c1cf8db2996332c42138cb29b973e848594dc7a5d20bb26e1c57f102e55aa6c9c0c31b2523ce4798a3e9b83195c3554dbb879a53926dac127133e05947a143f9907220bc1fc4ccf912e2f3210dc427199d003e10d800f0ea936c681a92692171213e4278a1085fb436487382fd2119369e1518b429b4b14443a64da38dc61d2a6cdd403017e009a640c5631901155e0d98557225d365e3cc8a8a9b270464abf4d91818647526c5c505294d35b63cd83410d2214248f584471326374c48d94d69abb075483a4d5b8e161d324cbc693132d35064a58ace990f1e6437187e51056321a696c5cf0ba2513a370c6e10e9934761e280c31eed156624e87112a6226cc2ac89b694eb1e7453a4d0ba52e1492412c1530fd20ebc4124d0786ba1e8c97f4d01875a4dfa67ac6590cc61f72678c4fd019d33ae0438ffe999b214c9254cc384620ad22d7c85326510ca6a95811b23ad084e2d885ae83770f1c1ab90af0652084c0dd9246993717a4abd409f813e0e022d7c5af2751325e9d485af27551dbe38487e50bc61b8c24e876f1222268c6fa4c93875e3702642c09f0ba932062f3917089e3019c2b685d509e23e42218d595086131d6807907d03e64592636cc11101d31a685f824f2071316e41d88351bc131563cd93ce9897013c33794aa989343241259032984f1fbc1c64c178cfe411a606c421084613d40674c0586c250d25ffc0330ca2541a5fdcbfb283a0eb464c4bfd8486422a5fdd41d19712fe605b91e897af49dc3ed4b0b8a1e47ca567c83729c52a3e361926686631e8c198432d8ae215bc1964a67823e1032487c11f16610f760a481171f5d0b3611194ce82bf016c06580c902be4d14a68411f89c60b341ee80a9023e14a448780fb159d243e16680a909c6))) (q (ReplayFast.packedGroup 6 0x8f411c81ff20890cce32f822f066511cea5488ad208a42a40ed946b113a063a10cc22508e6495ca7682191f521d7a282c463085913ce2798511246913ce5e08513175913a6235846522ca56f48ab4181a08a48948544139a01e41f463a81d90ca64a2485440b5816a060409c44e385be415225fd16b03ff1ea485441819f2a3e5c0c092570dfe45a40ff82bb1ef643d20ffd407197906060c081ff268612fc87a9407010e403c27181eb03be07e483e90a922ca197c94444e38c5e12fc87a8209219617ac0ad8369139e138c3f7927312fa44643ae878b236a13cc33384e91139138ea0380870bd6056c7ca8f97244e4e0c3f9916528422cea25fd0f5041245a496d82352686501c043900f15b2077c0fc90a922ca19fc99341ff8302082411b83690462432ca03916912aa22dc9079343010e403c116907d0c9600ac4324181a80e3e547cb8181056a495c87a86ff1ef632f48b44181a80e17ac0ad83691f2a3e5c0c090f503fe432c25f92272686021c317900f09c61fbc22f92730dea309c88c875d0c76199c274889d0f1641f40f584f3a0fa063c603915689d33e547cb85d509aa488449e9451208a13cc274916b22be08fc35e87330e25138e8078f951f2e489c9c187f322ca50840fc8b3a897f060487a940722d24b6c9a18087201e2b640fc81df03ea459485491270d5e0d5c26d44af87b20a749fd41ff8456060487a940722d24b6c9a181ff044e41f20ffc087201e07ac56c4181a80e138c15c40b58272060425786d10d4a243426a816d06d208dc1e58d93018608249c090452196048c0ff808d014a22ec44280b5009601fc80744af8da24a341df94c32616453487c91ab297252f408f82af0d4a048c05c96292152376c1b09457014a1a4c0138e7522c9086e33b80590379060609c821b030243d4198cbd91b4e2e920c0c21b183a060210dc6d10302056c15788e9043645348e984bf04e21fec25783a5023a14141ae83308ff73394660823122d112fe368821b219a173c104914d055e432c11b86a509aa0da48229297011a07fc13988bb2152221402980b51c4612be1d28df284371b4410490cb0d4a135413a827704de41148b590a900a62a7a0c0c181043643d455c8ba484370ae40c0c6d103022f6410d90f516e20a7c5a1421b823e086c8a68411097e0d6c25744bf970612fc1d98c9884370eec5b88b830e1606cc8b58cb5215106060c0841516520d9410d41818da2047c0c090452a9a0eec2029629045a2f4a0c0c7fb030214a48af881f91c22f623fdd14d082205c41ac8c99076632a20c0c3bb16e2101403d81808da33e547cb92571551072e01a864683032e0c5a181cb264904e609c8f9502aa0604a0095c30bd615ac2cb859f235605e49f091570c5e1fec0618adb22d61b44865881f132223ca522d0af004d264611f8b6b01b6109c5b4481fa51a1584b1493368da31b449e041818d4a04e45ec881f267a0604486cba5157223ce15c90f491c323cc5df481f83022e940aa881f01862382479c50f159123860be8399172a2e0c4798b42903f0f3c8a68dcd1d4e36e20c0c1810d4b2f64292915f1f862efa0c0c8e102aa519c0c0915f17b22efc2878a11172a28345b88ac9283626cc7e383610d4a3c245ee418182aa519c470881f0a52060498a8ae515ce384c62e8ddf260a26d446b83610d4a3064486841483030554a33928d03024534753899083031584385916b09de41140bc8123030242a41278243219643d4a768221080a35f408f490d823e2aa2470c3d911c2207c946890d1c2239047218df7189a0dd43498d36921b0554a33881f251a2f6c486915f0c422e0c1a08eb2921b0554a33928d07b20ffc48692ed229a52a48b5870b132336cc1d58da8921b13fc1cc85610e16265c8b584ef208a05e409181812152093c12190cb21ea047ca76481faac20f6440f88e18a4a457c5df8fc307fe395240fcbbf17b60464a01929b2b220f641ff8a11141a036c7f194af103e2f72464cb6900de2cca402c367224d141670e80eb1c550f4607d88e886db44245a340af96d602bc5dd421b97de2f6a09cc36d07a204e44748a5104350de677780da84370db41e8813911d2086c1bc81830ad10de67d18ba8843714142f4899129d6182c1bc858111ce455c464821b068e201210dccd50436337a464ccb1196d20161cf87e90d624402282c5e929d6182c47385048ad32c440758b0686f317a4a75860b11ce232209cc36d027229441b6813907a20de49a194010b2e4f84357808722ca508454c80eb176d0de69a194010b2e4f848ab8c9b06f2449c40281371be90de6a009343291e15a209cc3d106da2f64a7984af0272145c1bc890d177e2e0c98289b7130228341b086a529362a321bcccb919c233441bc8ca88a2f0f041ad841086f329145239305136e26041b086a5151a143c6654139895e2fec8a683d724320d6c893841516e204e4a798bd90fd21c2ca0d815322d626cc4dc88e111320de4586810d026e05cc807824f115a42a209ccbf3197233846688cdb026604e4a0d89b30d4251f477787651996169494144af87d22ca2204c239047a08fc28b43e9977e03aca2d43d186da3f9c1f4836d081216a459484af229a4c1c1e8440996522fbc8d743e986da0fa47ca8f970812314a1f4c3e917da0db2629c5f7253e4a642e980352711) (q (ReplayFast.packedGroup 6 0x22c0498077208a45ac11e93bb0a521bfc7e8845d025d04c62ff8cf322ca07b427f86d70456432c03b916b295214a4822845d090208f4046812fa2ae51dc33888d5113a17645179221128a080c48986bf097901de67991650c8a07b403b845d090256348ab895b113e51da03bc23f19e6459439681ed0a42569426a9157237e1efca3b40418f16010203ac2311ae602aa020c12f22ca31d403a915f201e01dc1188f951f2e507ca08814d0926010432e87c911b64e2422a86c526221c02097c07522be403c03b82311f2a3e5c32994fb01be35cc2fb922702ce415409885ff09e602ac31080410b4e3ba42484075a01e41f4015807704620a6c36b85ff1f2a3e5c27f81810a521494a7d81c108ba114c10c85f7219601d48b28645025e1c14a5486c3277641147e89157092a160438b823704e642a4aad834d0e9a4164a71412fa01e00ac22e84531f2e3e5410c94fb0bee01d48b28231025e196c7e8916d1022455c2e79297012602ac01e90550c9e50244d8412fa9f617dc1188f951f2e35cc37e80ab244e00f40208155297614c4aa8407584623e547cb86532776037c8b59227094e059c912905521524cdc098804f2b46228403a40778f16403c03b812e829b11ac59d412fa1ea41f48af81eb15a501de80790f520fa07ac01585ff00ee4594322852908ba468c32281eb00562294453887d127e572cac69045295245aa03bd07d21ea38e48ab86510bfe14a422e84ff03d600ac36b95390ce2235444e88a50bb228bc918922110fa2514ae58913208a12f4a5484a122d6053423f90cb215209f465f400b816a002c01a8077025e08b424c80ab242645b4a7c94d122ae117409480fb20aa15043e88031120104be01a91691f2a3e5c83e812f040245940f881db224e42a4ad7942500be050c152c3551d0908062ff907d03fe457c325951722ae00cc25984f308ba2e020ffc0351f2a3e5c679916503e2076c0ff412fa2d217fc154803529b2432c3258cf322ca14a422e848122ae11cc0c7916b010b229c49f805080ef002c01a9169016a17fc87a8077010a08048af82a522ca07840fb90a9224e017c173916d00fe23e409f8047025e4152152c73f006a545c1f39157044e192425990cb0d761ba44b3896b244248541209045204e191c22e80fb085a00c482a4201806a3e547cb8cf322ca07840fb81ffa152449c02f80d3ab5e020c23d84892b7502162ff82a921ea00d48b48d2f219614a422e848b059645948228739011a07fa03bd0f500163e547cb907d00ee07a40f681d5224e4594854805f07c6525c18d9511006a0d540424077a2d243d483e800b016a01dc06982a8825b1a0c13f84b481af12cc46a40d388ba192c7c984ff0902122c8ab91650066063c33887391146229c2c18a2f111621d449f8943128e1a6c34f89410c2a19ac33686e7125e1de4868812d01a603a203bc20109e6457a026d2e72151002e807804d007e01dc116922b22ca0a940f381fb0932484c3aa90a9224e45b48ab861d243a0b641728419005a2a1c865911320aa41140c9808d01ae26c4025800a854b08b45984077809a403c05a90f500ee07e40fa9165224e196417282e7141241548b6843f025f04bc8ab4077a1ea403c8b485ff00ee459439c839d22be0a9424980470b323f2c233c6ad17810e768b491650c7e43d439c852908ba0b2c8228f1f0c0e42a48658097044e50ac8b5958d24a20caa165d16922ca18fc87a8739007e024c055822721961aec16590a9073a45acac68669047e14944ac84d52b6d0b2e11c866f0d3624fc4584077a2d201dc154cad322bd0a9623384e922ae12cc5d64077a1ea00fc80785ff1c72455c016852908ba0a9482295cb10f648841208076854b17fc807852908ba38e48ab802d007e024ca54916b0e4e0a948548a6901210a9602788a908fd02460cb8065148a305a03bcd2f219501368079169016a41f4015864b009a43d40f585d7114a229c43e893f054a1174ae5904500ee459439c958d034612fa03bc02b03d6175c452887d08ba192c048915f0e7e01dc0c49354812300ac0f585d7114a21f422e95cb208a227491085ff1f2613fc71c915711aa19c42ed84b1145e250ca54916b0e4e2dbc15490cb029a08fc04893f912a90aa601581eb0bae229443e845d2b96411444e923108fe547c85442a5a01e45a483e80b5009a43d40f585d7114a21f444f88c3040243d48b4915f0e7e13a4152404da2d241f4325900f005617fc154915f0302175c02688a5114e38e443e893f22ca0b2c22e805122d652a4ae590448597457c100c5ff0a51060683e900f1f2a3e5c63a81d903de42a489385250a5219fca478aa708a615fc3e3831d040253a2028c7212b1501368ab915f0bfe403c325818f114e24fc294845d0ce228bc4a185831f2606048b282cb009a012c0289045125e52a4335916b0e421a6a0c0c2cb0096013c0c042a9a0fa403c7cb84ff0552455c020861318ea07640f795bd0cae120c23b90a9224e125c33f8aa71d8e1f1c354461389fe192c807802b0bae2294453887d127e184c30e865722ca11ac39b8e610d3601cc8548669009256ac8b546138082403c9d6888908ba166403980490096013c82290a9244a09c47e594c0855341f4325900f0056502c54a41ffaa6a45ac0ff82a9118a23044ae92210406184c30a869a83ff) (ReplayFast.packedGroup 6 0x3548af915724b61cac23189610345035632284ad0996133c8af915700661412045d16b00ae4594334907d0c8a001401b800b095a022c86584cb099e457c8ab872b0066118c21688fb24b624f44b08e290d36411406a8c748117053c0024057a0fa015c002916b006e002c256865302b242a404593370996133c8af915702ca403ca18935d025e0ad45e995b1208a136459f41658ca200cc0ec804f08ca4e64ab841598ca645ac2568f951f2e489433f9289208a117428c80cf02b2432c12b808d0996133c8af915709b200cc328842d11f622040b2900f28620f8ca12811d11dd059602580b282b3408433f81990ca61b243d8826724be3c9c26d8c1105a9053e01b8267197d04be15a82bb2b62101414c408b800a015c0058f951f2e1b24045925e8133483c755408ba3ba1aca02bc005046200da020c1e5224e0b9416c805720a900168b591690d6a00dc00584ad00824594334872110e6259c4b59221127a48540028099201e00e409790a9029e432c99b92650f661c4c822808b09aa016cad694c0829f215c11086630cca2cc48b6915703ca0acc89382e520a904be01c8f951f2e487402f90cb24ca411454382710c8e020caf6811d0b4e205a04cc00522d6002c256887312d648543219157006e08b49094005a2d6002c256887312d6483c4b39221246200dc83e87cb201e02648659265208a035485481db00090356138805b298214648134099801612b4439896b241e41f43e5900f12ba259c91887210336026485481db03461c7cac2818f08ba00bc8229157012e415402d841f1fc64e7a04cd07d0f96403c01b826706fa01de1119426808300dc915804080af444c1598757285901068b4916b006e002c020900f20fa192c35a84ad1f2a3e5c02b90cb00ee42a43398099208a499492488bd17a621d4a4894c922be122c21e8d11010e1f1c72340998c96016c813843d08ba12148af9157299200cc43b842c80ef4894026904522be49948a194c880af41f432586b5095a3e547cb8223012e2cc42fa814f046e09ac133904521522f4c339805722be1c94a6484d92b6e259a02bc48b1a220aec1b28086808341f4325916b006e0104865805721524cdc02781d90ce6304c0de40578056192c91280572089010601b8223008242a40ec8b308083025c01b82230016099c598821709b607bc893831506263f9201bc0370f16010201bd07d21ea00dc8b281ed0132457c020800b095a01da01bd07d0016010401b90f501aa42a40ea84ad099e455c46a845d24a5035633c86c324a61ea48ea8714816b134426286b307021b240cd8cbf006a02d414b805b02ca0c443f7925e816b194c0cd8cbf00be0f8ca8f80d4806f01043c5809922be010487a800b095a41f401b916503da01de2678aaf22ad00de83e809922be43d48b58733016a411401b88df215100de04c915f21ea41f405a90450082194c8b58733006e19fc1f195f7025e01dc14a81e9062a449a097c03700be066404c8c0d0082035601a86b302ca085205ad0f522d6010401b800b095a02d485481d5099e03548ab90cb11aa117409740d584562cc205ac099181a010401b8f951f2e0f8c33f81990ca600d40499027133e11f44774099829a0102029d21322ad01068b4804121ea459439c8098808300dc029804107cd014e8b490f5016a45a487a907d0c9600dc00584ad1f2600d426391570066014c8b2873903da1c7c46a8431113a228c453845d2462222c43a893f10e6241437686e922d61a642f086bb0d6e1ae486588031036268c4d69045126e24b40d08c2b21520354074805f02520202029d07d006645a487a864b0d16013485481d50e3e2354218889d114e16149188875299a45ac18f84ff00da3e4c04b881b208a090c02992f5043606e433a8471121224bc1838305229a1c74889404d80be10f201bc0370f1601320a6c4cb001500de8b490f5006e02d68af873f013301045ae4037a2d2013480790f5001612b426391570c92010491491650e7207e4a1080370c8501d625684cb099e457c8ab846511a90136020907d21ea403c0f58b30808302a4005c0b5001601040268075066641f203acf971f2a01341188041006a02ac0a691650132024c0ac94d9219601d48af818129f613cc0e085f726fa47ba0c0c64522be411400b8f951f2e45ac39584d904ae46fc4ba895d030207c40ed808329a2449c85485a7027a0a920c0c6690d361174a7c414d8ca635ca03ac04d0462010401a80ab0126411404c94d9219617fc7ca8f9719e607fc03a94fb0a4a45947e8929722ae22b401990a90cde0f6c44a404d8f16013203bd0f52ade432a026c04100ee457c026813196aa14445ae404d808201dc8af907d21ea00d411580a1219601348b2874503da1914279845d0262455c20f82ff0cba236c0c0814d215106060f68239000105360cc805f23be04240b540018c8a19bc0d1895912b648c444f81bd0002468a098d0f5006604c411c840904764d54854914d062a4182026c22b219600d47ca8f972a2e455c026916b09e611f42468ad303d23b8c89387c70299013601a8f951f2e1ccc11f804d08fa123409881e903aa449c8549497029b56bc2bf4131a8ee227cacd404d806a04bc0ea804c825f51dc44e922124ca409c8224077a0fa43d401a86d70bfe13fc679916503da04c436e80ab2196)))) (q (q (ReplayFast.packedGroup 6 0x10e40f681e903aa01c406990a1212e428ca8b909d00ea018621e848b00c2021ca03813f0a424ebc27e40d3800a10e4000808d00e207a40f6803500be01348b1903f04923e14890808522b2136404191cd1795021602f803501a5013602f80050872066c02683e30cfe3034afb820d04f600d403f94070fe20fe463691e080e307540f481ed006a025c02d902700fe01c485090a32a2e122c03bd09d00eb034484f4071aa3e4ab40259121062a4d1a028c00100a241ec0f5900a80af015c7e981f920ed015e0f681eb200d0146000802b000a10e402b8fd303f207d4028907680af0014000802b011a10e40f681eb03d2401c7fb804100ad01468358075008309ec375402b9ade07ac0ea8fde801700d436e8438800300dc002800b1fda063400090eb015243bc878872320ca00ac876951721d212cc69c402ba1de43c4391864b0cd201dc874802b12b60ee402890f308ba301a015d0ef21e21c8c325889f129e1c7c038802f0fc24132000c005001600dc7f6803521de43c439186b520ca0354020903501ae43b4015805f211a0974478800109aa1174291402b8c963a8401590e908ba02140c740d79c7201348748bff2119035632584ad098e1ba46c390e88083002c01b8fed00b600d487790f120ca192c75090e9031e229c49f804108ba122c02890ec81a312cc5e040998c022f6203bc46301ad01d640c907080af40041f58413174d010602d802bab4e0202005c00b005600dc256906521de43c487587250d6a0102029c0a9031900ae0158005001643c4256906521de1ad439180418c9654dc2eb402b800a0634002800b095a131c26184c900560234020402b811a10e404b802b1d863b0483c90730d6a1924374896710ea48c4463847f0656246482d902f00ae41c2015c08d0872025c015898d113a229c44f923110ea230c23f832b123201dc0298f871f12428c8a38057809609f41c081750da5014e32594cc809709f46fe400b800a002c01b906521de43c48768aad0c962dbc2eb87f9114e43cc49f805108ba11a460390e88083459c029907a801700140058041009e012c875906521de00ac2eb88a524b621f454a90e9072656f2025c04f011a012c8b3915d20f600ac2eb88a524b621f454a807322aa1174ade404b88fe09144344041800a002c21c803720ca43bc846802b21d6175c452925b10fa2a5487495bd08ba547cae59034806f0124002400b800a002c01b90f10ce643bc39186b51c7243a420c90650c9600ac0d88191087201044c68b6f1576436444e88a30ff20bdc17d82fd0c36222c87990d50ea60b8c1bd904d05ae04d406880e8806f002c71c80370009010671c803720ca43a487790f10056263432584190e461ad445188a712ae2dbc44588750ea61fdc03886550f9e1e54174853b07c2413201bc0410e7a00dc020d16720f211fc01591f5131900de029907320f6192435a847f048a22ac918894f11821b9c41782a6801700140208037000a19fc024906521de43c4005872316de1fe40d390f2809302345a240418872547c02b908d0e7a428a01bd08d214642943938074801738e4002800b21d240d487790f100961c8c020400b811a00ac0248651006e002c81c408d8e7a1cc48b3408ba8664c4491b4077a07a40d482190410ca2533203ad08d20b6428c85290310bae0c041954071a1de43c487986b50ff21b9a020c18f114a21f4015804080af10e4a8f908d20b6428c029c5d7113e230c20082ac808301c40208137207101260159153223a43a4325800a808300dc09b90d8806f063c44f88c30ca200ac195935507fa4492005c3fd26a90016020878b000a00dc020800b1f2a3e5c83e80491afa014c80788ad2152076c8b286532862494c771848d0f8e15fc01a95ae80a741f4361806d03b231d409c90a90cf248948ea87188093010400280370016015c807804900a6432c45690a920fa131403a904500ee459433780d5272a225203bc6c30ca619e4a1884f70e2901d611882790569015e83e804100ea002a029c041000a00dc1368cbe80930534020c005006e002c8b4805722ca18fc25680772196064c35d808b20fa08b40248499242645b48ab841900a6403c45690a90cde0102029d21322ae079c0fd86432152449c47d8a8305ca0b640d79055222614f42364049811641f4116807721961aec2568049201e22b4854866f056a08b49099157093245b445690a900ee432c11b95b104ee4114046889511560d3c47e82070566138c29e4049811641f411684ad009242a404c915f1cc2256c47e864300a5026603b90cb095a131c8ab834d049e54f4822404980da09cc34181cf242601248ab94210c8600b443f408b80ee432c35d84ad0116403c45690a903b622b4854866f00ee432c35d863f2492411413c805b298213bc8af87370dd255f44b5408b8c7e12b43e588a5114e496c43a86430dd2455c39b84c722bd015e00280370016015c854867922d248ac83e807721961aec0458d7d03b2403c0ac904512ee22dc0a780330131056601a827900b6409c6fc86470eea10f4a608485268a12942e084d2811748ac83e8077219619e4045904528d622742eb818f201e053e8ab84851b81022e13c890f057101de13686cf00ed015e0028037001609cc05482b4800b00143c5800522d6002c83e805722ca022c85484cb099e) (q (ReplayFast.packedGroup 6 0x6f4805408d811a47048644215843645442359002840f0854103421b88c61194803421998d2425a10bd15920ea07cc8024215842a40c41269032842b0964129908a840f40ec84d824f2185080e831905b049e40ba0f2c1e502e10806804900b0a92401a0fdc20120ee3f4c0fd906a840308040f781f1200d080689081f31fed07fe4af8ba883f30f440b541e583ca076c83541eb83d607cc8058fc504be40020f5d07b205e097c83841b989ca06e40ed81e71fa507a62de85d103874bdc05541bd9fd249947e24089811253020dcd077200e076485041818a661a720acc18102b2429412690c88303430c8a48251213505c6850905b03e2425a0acc25b04aa422a046c6b50dce1524325907680930124852908b04ae40c2024c0490a2a09448214049a192097481940378fd650cc4334031a1b2103c0f28289211900060008d6b000a0234000c037000a000401891e1030200c48f090ef02b205c48764031a3c210e40188048834f07647f64049887243bc02492db096a010433c873521d9012621c86cf1bb900de0008005009200da06bcc3b0121012602485f710261b2c96d84391bba0a0c209880f03721e0c2fb92db0872204c3658ddd04fe0a0c20b819b0fd6035c0d381b11689035e365867910da219c3e7871501ae372c61d8abc837317dc40986cb25b6377421c827f0506105c407841323c206e40d381b11a4620d46a941b98cf21c546e591b8836306c40ea81e120ed06c682d81ed214105fe62d8d5881a320ac5d54037800a03447eb8036827f3d643ef40d180020014068813f02b2069c0bf41598cb221aa09fc4390d9e09fc14181590bd606c40d38413027d06c633c86af21661c520acc0410e7a1c3c83c81d52145034630f81b102b221ac0d3813f0082105420995c305ca2a0c1a980d11c6a00fc40341b1887212d433c813501c2015c50341a78e7a1d0c8b041a3aaea2dda0d0c5fd24a9064e9b591f682b3089ca8540d1a572055420a81350bd6290a01fc03f206608e48184097851a104a01fc23d17f900c61418412805b063c8879152800300c401f85e7000a0004016933f0092472487790f10e46025c733403f800a034401f408d95020fe201fc031005a0014000808d101e198c01f80a90ea9023687791e1082a05648768e5b011900c600280311fae0346540803681232af441d8ae6806f0fe41b08036806300b4877800521e21c8c000803121da064ca038097012243643b387b50342354a04bd4071cb643ccb1080d1012e06863da8e2f0686318a0c9d0ef23c205c40c0c091082905c672d962121e5025e17390d8806300c49a186ae806300b40008659000a43bc04b82e500620b9c21f90e882cb267c1974097882a4782046c2e721e500c6172904d0c9200c417382d921e6025c86a402d805a05c40b28361000a00040168171011a00fc0548d8502ff52645ef4171882a05c20bacbe1105a2f620b8c02d02cb02a47bd404b80962e9a0acc0a92451053e6aa882d1a9905369eb8d4c827f0c0c1b54139ab5e105209ad4ef01d34b4c5f140d787d6374a016c02d000200140468049007e34bc06b80e1008210541b2807f0c8e397c0058b7281c3501c9a1808681af035ca0383f881af01fc3238e5f00164fec67f40d5982249dc3ef85670d11034e04180870b52391a068cd551a4621046a940499526203c17582d2806f10541fc402d806e0014024802d00c6401c0f08fde80c707e40ef90a0805b00140008037009200fc046802d008e30c461f854f134e0102030c063018d00b60168fdf200607747fb82e705ca0b64030900d1f9219347f9402d83be07d4851909d212e00b432482e705ca0b64853904b212a025e2a087f910e10246173880e80eb36246d78de280e32f644198bde80832f845ec883f17bd00de01b8001000a023402082e7101e012c5d38be1293220b45ef8e7d17b1012e4178be0808300fc697804b0016023403883d90082488446082aa808301040fa9125217e499481c4071880202345d34061a0121fe4806404d83862912025c03f1a5e0234049804d05ce067c407804b08260182025c3eb00962f82030c08d007e024c173880f033e01940cb8abd1c62009c02580f505b24d3c1c28478809b02340268061200e07d4890406183f207dc7fb404d942e0242025d14b0ff2451a020cfe9201209047e2400b989208fc11e904280030014029804b00c243ac002804121de43c439186b520ca0004005908d2a0643b4a8b90e9006612cc21d400b800a010401a8439012e0184606804b00163ca479590650002066c02f804d00fe020c01391df21da169c7f180e1022e07c4742831321b10186020804b20ca0004038908d2a06075c87690d9087a016c0304071800a012c020800b1e523cac8328001009a021487681f121b101060258fed000a012c21c90650002076484681f321da07bc86c80412a3e3cac33f8aa7206a05fc873841302e20fb458f40519fc64f52025c005031a02a4002818d011a0004028807120f2012c82d950303ba41dc835951720e60344030807481a3545c839907900b610f403ac0d120e9012e002818d00a201c483d90790d6a3b04761808d000210e402690770cd207dc835808520ea012c817824b09b21c4c49e88c108020aaa025c05f006a025c13e92ad00fe012c1be9553043d01c6002808d0002) (ReplayFast.packedGroup 6 0x2038c071047107563a0872f22c506c69008bd882b3342c0ac85bd0b9e13320b8c77b0ed5056637e81418d8e342a046c08d24d5031e9378237082215849bb9550811b0234015803501da585411080010272031c11e81710282056477081d51d8105c6076802b2c2a18b41628d1102e219f40d889711d363ca47c584fb153908f6110808d0829031e72f843d018d05c616286af091a51ea097c833232d01c641b8070811b0884000823102e20234a7d925f0996189c16281c3025e097c300823b97b220ac5ee408d800208c40b88653056a088411d81c3025e56c4678808d04be180411e84d10dde08fc2d286a3141a30444c3423fa6ee021a11ec2310b864ddc99a4171837204bc0b8423b8462433c2658099025e097c3008239a9462f6a100c0a300a10266100823b0e5e0262063c03505260a441e28e5f0126409c32380c708fa51e42de85d129261052110c05304064784015803502824804198414181da00acb0a8f29211a41940ac8140836343ac6ae909e81db06c4846950321d900ae076802b2119087611882b0843330449bd405380a620e441d8d4c811b194ca18808c840f1f3c4084203800207be11882ba811b33cc24584c10119050e02f813d06b2050c74241eb9c7a38fc41f8e3a83d319fca78400b801636c202bc05720ca3fb40f990ec827f54ec09f41e381a6341a0e9d303137e074a0e7c601042d06f65b98711179506a62b08b18834f0874209416980ba30b201fc03f1ad1034e3e187cd01a505663e387d52b5e034e4bf80d2829f141c0f081df200d05260a481df03ba3fda0a4cfed03c643620a0c1d703aa4362076c02b034e4192046c4fd0a4d022e17c83771bd501de1038cff106e33f2029cd23106e3482020c52708b614a201bc67f0c2d00b63ef85a5010d00060028053000200b411681ea805b022c01b808d0d06000445680410a4a17ec294823f07b232740e782f700d201dc3d5940f06b61e8c6e184570fbe3b047398f5d06a207bc0d4802c80ef1a0c03b8001115a00143418c9d0c3e281c35480e986a607ea046c08b011a000402085250bf614a411f80370332001415a80a1014a05646858cf10b7a17242e7881301da03a4a0786d5133e1e8c6e140e981d208f2076c199284a57b4afb84890aee1e9a074ca0701d207eca7f81bc81d319fc7de84db090e03b40348dc3063a0c9c177408d811600dc046868300ee000445680410a4a14a411f8005193a073c0348141281e0d6c3d1932b029e3b0473981ef1eb902360458001008214942fd8529047e00dc0cc82b5014202940ac8d0b19e21724074940f0daa1e8c9bc408b80020104292852908a608fc01b82af04e609c46858fa903d1010611f8037000a00041278041044208e49128258808300040028037047e093c0458683115a01dc02087a9193a09641ad81fb029d01060008005006e08fc127808b0d0601dc020408b84a600040028037047e093c15a80a1014a088c0ac808b284a017caf6953b2575022e04581750009022e60687f70bee203c40987850f06022c2e7888909f2124c894808d229d03a60cc8001056a0284052815901d2509402f95ed0106169c7f18359133e0522074c00501d201020acd629251a565a074c0050002393404585bf037a10140fd408b833219fc04540778bee096a024c03525cd00de000823f006e095412e804900ee14a42458245247901de000800506c2047c12f873b20f2428c0eb91228093097411f800104aa00dc08f80490a52122c0f2404984ba08fc00082550446029405080e9006e012403b8b73049a081a03bd5f9044602940508405048a19e4a8b8b7300ee191c31e921f02d218cc38b40778432080c0eb80772145012612e823f0002095411180a5014203a401b804902b22dca024c005080a097c5b9804928be409c323805b0c7a18049f2921f15ca259212fcb93223d097611f800104aa047c11f81c3006d096e40986cb0e2d096633c871b0e2e187c366937d10d9095607482b50001093e157818c83870d8412040e9800208fc15781ea806f070c01b80e900090806100900481d303a4424883d17b908f611e8de1108637a211ec849107a378a0e1c0370283010400240378002001411f85f710261fb412981c3101e2a4c01b92db0ec2173c2e285cb02822b4411e92ab02e108f60028cf3286621ac11e41c3844208e433c94f0828314942948453000a0ad412780a1014a121ca19862d01da39d4435867b0486342a01bc5250a52114c2fb8005055e170c01b870f037205c401a807f028205aa01bc2af283e5044292852908a617dc01b8fa90385094e0388004849f0ad405080a5048a1c3c10381b9049b016c03f934705e509162028171023d090e0d09270847f00141fc8a81047d09061208d77212d090612081d9174641aa120cfd303ae3fda11fd1e1000908f611d872320f2428c0ec90088477429483d81d9201508e611c915b0e6a456211cc73b0e824582110c22122ba1c8c8ad42218e5e1cec8b341e586c205c60b881e52242075c83b421ba0d6076484b4201a0ea076484f41eb831a00120dec1eb22c640fc12f9144831f232457e408d831e0804046916722c241e4863904108d207cc12b8cf8811b1924046418f92ce25ac910920f037a086c83190c503e6063a10dc21b0f9641ec932902e8437458c932903e837b))) (q (ReplayFast.packedGroup 6 0xfdc32986ab0b4a00ac18d87cf21ca110a015c01300920714000878b0062014c02b86530d5616943d181990fb61dec406802b0de20632024c0010f16004c005803100ca3a4401fc05700a500c6009800b005b10540cf8412801f57dc342805f1f7a57b41ad81d30059002e0078013001600fc00080312bee1a0c024961b0829012604c817e8063004c005805f007e57b47de8148801700c409a800b001f00fc661800080170124018803f00260004678819924de068c00586c9001e0fdc02b867f0ca63ef426d8f23037e1e9400b80691b86087c3e682d4806300c40384049807e026a018c1b1007e00046618001002600fc024806b0f16015c0188b4480d7132c6849209281e0bfc29992190da9012633f86531f7a136c355800d003a01ac90c835b0b4a034c54786ef0de2056424b403f800201dc11882bb002601dc1398cf104de00fc00082af0122509402485a7010a1bfc09a84cf099615e4949408580260124a1285a70002066404284cf0996123c2b685730d0e0dfc0a191b7259a1d743b54085810a0d64208409180ee0abc0098273007e000404886ff0f16133c265849301aa1c3c10b81d5042a07aa06ac001055e004c1398138812301dc0098273007e00043c580d50e1e024403b803f00021e2c06a870f03f60abc0098353010904e63c5926b03f60d6c04280918996085c0e781d517b102160e085c303a101de03b91e100ee00fc00980010e1e024402f878b006a4cd404292e70272169c0a0814328723a120a0c2491e5102167c28f2b03da3b0a03bc07702820fe203bc013007e01dc0a7805f000200d499a92e72a764c0c1bf81d10d0a26fc3eb878505fe123c68484cb010a1724685414f80be1dcc0a4d30326690506009807700be00fc90281d10d0a4a4c99a40d5807e3012048c78b00ad01de000803f0f16015c935403f8002194c009867f03321aac16285a5012209cc678807705760fe4378803f236a49dc06982190a6e0c4c06a40778002004c33f82c50292000404882af02821bfc009867f058a194c3558077099e184428b837e80ef000404882af028201da0a4c51707c50506009809104e619fc00082af033233c41628171236e170c28b8e9081af119c5ec409183620004009867f058a194c3558199240a0dfc74883e3001a007406b861100c63f7498880911021035e00980010ca619fc16292050292035c26581410df1035e33f82c5240a0524748801d0996081c2e180d705290526748801d0cfe0b1432986ab0b4a066436183f32af249dca87413f976e2b345e140ed86b607ec93740d78de21bd40cc867f0d5607a406991b50432169493b83150a6e03562dc950e81a7066433f803b8d56169401d40c780be16a473c400f8d9208a432f800e8137004c1a58000813332fc005403fa4ee304401f40978bee055c2ea407789961bfa031c14f02e900ee6088bd680570fe406b82188027000401586c300e200ec00981b10132025c031805b027e0d843d08e81081d018e000802b00e200ec00981b1012e018c03b40998362004c01d802b0002025c076926a812f025c54740918f0a0bfa018c0310e8e1d04876403fa6221d8c8da4031a1d61d0c8ac401380e206c400980770002024400981b1007601c40158361180a00c4544803f0345024600981b1007601c40768077980a49ba009c1b1007601c4000802b0d86194cabc867924a61c5422991d50df2004c0a4926a8027194c679803909ee16f42e485cf04322044009813901a500ee01580010d8601dc13c87170d021c6c22c9533012201c415c82b501324a4c01d81b9023d00ee04386470b4a00ec2474077800200ac36180710122080c04c81e50136089412282af00ed026e00080710122080c01586c30132079415a809b06ca113caa8409b800200ac038809104061b0c04c81e5018e0ad204cc65f045e301437d4091800200ac3618653151e19e4929871522de08c49dd4031847a00c4876408d82aa36aa01cc42108463762015c001011a08ac06a802b0002023436480390136069a01cc30b052e32fa015c02b01aa08ec000808d0d92066c8f083f9012202641fc800100a603b403182290072361206ac08d00020894364824d038604d406a86fa83870884000808d044a09344818cf100561b240cd86b304821bcc2f9926d00e2070c93b8c1126de08fa126c08d0002089415d4099aa8602620d8c1b1240220e45d242418dfa196c93940df802e50ea06ac3612a8502d62fb8d64813303543ec402b80021e2c000808d0132367401540998056023400082250d92037c32986fb0d660c2c2f9926d02b64aac208402b800200ac115808c8057478401580010ca60234126862b00a60aecb0a86530d921bf47bd8f29016900ae127824100560264000808d24de081e32986c90d6608ac18587ef0dfa103c2f98206849f09040158052849b0fe4364819b0dfa05c406b91b68483026412081c3838649aa120c08d00021b2404c82250ca61bec06f85f300a609043e788110fde1d8204cc09900561c3a04cc001011a089436480df09960264387423b849a093a0a7c837047505261b08148827f00e409f4063829e018c846424fa1e21ca4876424d8e621d0c8b14063829e018c7ef414982923f7c84b81f5211908f611e90a103ee425a11ec1dd03c2448211cd4a518bd023604682218f16) (q (ReplayFast.packedGroup 6 0xab41af80a902b605ac0718b13066a39f45978be30bfe04345e280eb104e4d0c0a48bb8855b0ab417fcf6b01b50ab61a980750bd6056c0b580e31cfa0cd415d82ad05e720ac5ef42ad855a2e1a15dc79908510a5e58982f316210a565c28b0f16e60a945f0427d8bf23d6c642407580ea0aec50882f880eb08241b0829507760e6413e85f50be20aec19a82ff060201d45ee8135052d0c066718ce51af6336a162cc5f18c235ec62b4297852e0c1214ac36106a60a52153cc5f17e603ac626429584fa17d415d82ff04fa4b0c16d82c5054e0aec1858294854f0aec13e92c3057a533c153822308250a9e19a8827062a17d42f88075076e0c0415383059c0235ec6fd427d857609f41dd80a9291a0d84071833505fe0c4c7b58305052b3264671829519c90c165ee8075026a0c1217fd5cf05fd0c4e189831586be2fca189c0e3066a01d41af8f6b18c2317c4148305852e0c14700430b8576209c183c0a902520fa203acde100ea2ef213ec27d291a0d841834293852625a4aea95af185a01fa183c0e305760cd47b582db070a088c2098827060e2f7214ac29519510c1e094945b060b1e64a2580da84fb0aec182835906b631845f98c5f105209f2182c2bb066a0d7c1b08f6b184a31845f98c3318be315c1d88d7a860339140758e5885ff0db463942bb857608261de8209299e0e1416d948c85fb2bdc7f58afe85770aec17e8a2305f10bf61b082fd05764a3417c89dd139e278c14a8a1c85fb0aec1b0928d1db20cd49a882f913ba28cc51583b31af628ea17cc0a524fa15ec2b8856b24fe0efc87c80a103410bce57f8afd01b60ecc6bd42bb86a60aea16ac3ff1a710aee16a82bb05b3061459742d585760b52162c2c508250b561af8b1285770d8415d42cb9086470a15dc2bb05960b360c28b1a85970aec094945b025255440c2829516310aae2ee883f28ba0aaa162c2cd29190aee19a835f15fe2be4159c82d15fa0a5c57b42b196c60edc58d42ad96ea0a5c59642aba25e0ffc627400f8f32163c2ee800f0eda0aa451e83911e2a16dc35a84b30c9250fc47642a98f321f94414876d22224342153c113076a49ec95842a598320ecca2693d0852f044c75792b0852b30641d988d7136a4da2149d5ed0abd0a4651b8b8285072c6c0758b7c84ff1d94443427d81d602a462640c5818a171a13bc7ef289d09ce00c852a845f1e1c735836105ea260c11782b484df1d943ff91310fb909b63b6926084cb0b241dd83532466491c1328dc684d720dc5954267833a065c6e342618ee21b7a12fc62b0c621c5c60641e983d23bc212ec39901c633b212dc19d25e1096694585130d2a43fa074c3c501d109568d98edc82832d945b1814116e9094e1758c20849f067431281970c6e1e54177424d96ee2f8c6808b9a84932ddc5a48c191711091661b83a71851090614f83a7211d06e65cc9305170d068e0d181b8847f177c5a0423d818e012211dc5852181089641c8e32844300e492241b5906e31f208ac1150369034e1a080d2812f14e404b421f90a6301210ec19b1ba90866a468aea842f31dc1ee421583ce312a103c82b131d080e2b984f083f720ac3b741f1886a10ca05bc0c3019e02da0a0c33f028107b61d98e6883d7210c6d241e9a5a23a920f2c40d08260d8442c4001800243d20f1c827000101f62d3807c83ab061c58b41d38e220984a9841d1962606245d541cf96ee030c5e7400f8fca20b4494800e83970d2496a41c58d260dd20e1c187165507063be938c836b1e6c19f81b5061d06fe29685e1126903fe41e80ea80fb0d5408e80ff00fa052a0d3c6e317090216415808481a31614237404b8096069c06841b998c6068c4158c66834f20e402540d5ab6a03520d1c829106231920cfd0692b0605920b8c10701b5037e0b88c66812302445e0401b81564e24049857123ed0036006801d2b250036ac980df001a006c02d819282ff054c64941758bc2036a0b8cbf701d631420afc0e3130905662d193c6829f4dac8d5414980de22420a1d019175101260248b1e81ab233406a41418fd204e61d58c1e81db164450040e9a9722fe206acef71941034e3cd932e81971db406d405380a64092063c3a50c09027609290691b3605e204dcb55249a2c5a04cccef00ad02465ef80eb1655021637184de80ef2bfc0c18b1a80d7060c58e405780d2015c5fa406983062c3a02bc1831655014e74c84c70e0501261d78b8a807f1e749cb88ca806325cc3fe402d8bd646ac2b5860880572edc0378b10802715a457b400f8bc21db42c389a4801714445cf4005800a0006009800b005609c415c8013001600ac01682712bee1a1caf688ad0002003c1e1815f09ea1744905400f84e2032cacb809d09e90006009800b005600b4138800f026a000415a86f70e1e0194af6803f2bee0ccc91285250a5212243d38353006100fe092811d235201fa018cf831d8207c47ae402d802600ac005800104e2087401682210026002c0158271244a58a40768134805b0884005802b002609c49129629005a03a4387402d802600ac0059225180900ae0158013001600b48f081cb033225c401a9559006204740f193028063072c0cc89712ab2411c06389be8057004c005802b00ca3ef401880010f1600fa015c03107f200c48f080490f46004c0e280010f1600c40cc805300ae) (ReplayFast.packedGroup 6 0x8d40cd80b682730d8406080a9027209ac7439295193621542cf948f11ce2c545968b2b1646036c11c8b2084d704e4054833516522c545968b2b164609ac3cc86930a224f7209cc35f018201d419a81390bfe3a1c94a8c9b10aa02a406d85810b3e523c27f80e111ce0a3c15d829701cf0aec1878b0f1782039c5da80eb0f5e0b52187c2bb04aa0c16418878085ab01bcae242bb967a522c579429797be00ac11f428f97322e5c1478b8e82730d7c03a833501520a441a980712aa2061409c429184ae2f6a126c51104990a3e41880ea84af01c45f78b28849b176ca5f4249852e0934a2682488483036c5b183ad1af5073612280db075635ea0a6d4f5054d037e07e88b504ad03061b0807501be17f494680a902aa05340e685eb014205ac5169351014a03d417280c11a9234ec6ab8d5314d6343c2f086e30fca064c9b58d9b10561e7474f8d4281830c142f5928d018107360a68b47029a2f8c09a80df014a0d7c0a681cd262a2bb46318aef01d20a946f241cd81be0d7c9a8814d039a4a3403a8241080a15841e28209853e082484981b3170d090605481750bda4a3403a8413055e2e643f38241170e09161528b748483317c3108245290a26ba0e6c0df014a05349468075080e102c5cc8a19143a2e1c0748b75039a09020a6c0df02aa02a42fe8075029a0a3c2f5816b145a029407a8b49060a17ac18595c325f24d0c27f856b0a4646ac8fb8d9b073215844cb8af0851f053406f80a900ea0a449a880a51a96354468b8a6f1aaa29c469e85d901d214441478d02855b176c1474291826a053405483d90522037c054814d0d264d4494683351712036c5ee8bc50f36176428893ce829b037c0aa80a90bfa01d419a82ad029a17ac050816b145a0294071935101ea34d415d8d4714be009c0c98c87017e34fa0a6c2ad05aa20f40a642d581be4d4405482ad251a0cd41ec82d5166a2d0c59e8d2b0a690ab606f815501524a342fe8075055a17ac0b58a2d014a0c1417280c18616570c97c93430ad6148c8d591f71a3a1014b1480c086170b94203840b25da4cb432381990c5a25a2182cd79268d0ab605483d9055a04d415fc3ff17810ab615680df015201d49a88175107a0afc3f3883d015205d4946833501b61db482f89951f8e200437181c516f90afe349928d066a2de45ca8b8f0a223152156c3d901be4a34054835f26a217b43108aff05562c3206fc35301bd0a461ff8e48836f33940758e4481ff1a4c34b8bc10a3e2ed206fc0ff01be06dc5f18bdf0b2e3a640548793275a17945e181fb179906de07f835f28b503fe06f80ff036e53ac41385ff01520a0a0dbc0ff16360d7c14880ff81be01d407f870309fe06dc15694eb104e3a647a080a9084a1d948d88993234a1d648d889951f8e244ca238cbb210232ca156c0750bfe53ac41380eb1e8202a43b29447171d06de06f94eb104e0d7c03a8335036e2fd45f59305136a25045f28f410eca417a0dbc0df29d6209c2ff835f00ea03aca758827066a3d040548765189e30f4601944520bd03fe0db8b29036e2f745ec80a901fe2efa0dbc1b701be061419a8b2b020e165442482ad128e02a413442ad909216542f8894114ee46c48978e0918e109a6a718b22836f037c1af8107066a0f6405481b718c2317441e82a6836f18843cd858d1626177441f85b705564f3c3b28c0b2436300206fc0df04d20d7c5ed81b7104e2f7c2f5860d25f2523c0709343168e00ac05493e1047f08fc06d41b781be2cb406f8bdf01be2d1c03a835f01be09a45ed80a901b606dc563802b0d5e4f8411fcbc3176e0954ae241b78bd63d6c5cc8bc302fe2f3208ac83d1711037e08a8be101522d241af826901be068c413869317ba17ac97c860d26860384a4793e11f9e2a6c5dc411581be20f40548b4501b6037c41e835f04d2068c413876d17b217ac306934309fe039e5e08bb50d2e01bc11f40df80ea0cd406f8b8501ce32b46358c9f194e1f9c349876d0bc21ee44ca80a91f8e3f3465140e781be09a407580e581522df206fc26906be0ab406f80e501ce31e40e28ce881cf036c3b6944681cb037c156833517ea2fdc5f8876d0b0e510206fc2ad066a037c05480eb01b62f1429683a90226054c3cd87e728961db42f08a3d21a2039407384191326265406688d3126e3f1c59e8bc113f24ec408a830f061a2004130808f036e0afca1740df855a0ea419a80a901be0b766bd80da855b01d458e807501d602a45c7426986be09a42ff945a84d30d7c19a85ff026a395c13482d9162509a61348b2b164e0a4e3cd876d1c4e09de0548b2284d3061406d85dd0f3617fc3b685530152188212bc88f23bd08e6418906c838b20c40e2413996022bfc5888b0f161a1fa42c68138841325e464e96292176442c12b9036834f31740f68c3280eb01d40ad8277034e08241dd840711d64b6c1718caa841301d43f781a702b60b741c441a782b601d43f7894d24e6101c115838a825f04bc11c414990622d1203ac20900ea0cd40a48cef1db205841df90f924fe49f42b585711cfa09a47b585eb055a02a40b586230c5600544ee82e50d520a4c5388a6d14ba069c5304301852a07b45c441a78bc635ec15483b3034d052603a80a902922d2473e8b150bfe2d1c17fc8291c6d0ab62f5815b02d6101411182db0709052617f80750bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x11d406d8055046a368414d811f27a2066c4db8bc317be2dd44c086e31ab5023e0d1801280ab01d400785eb1cfa17fc9f180a9291a069c071814901224f444d98fc70d42244c3f2879d0bd639f402a85e30dc63a7c4008765011e036c3b68eef179a3d6c5db408f8b2e1c0c92e84ff209101569e889b511ae250473e85ff17862c8c5b5855705fd003e02a8b8300aa2e24047805500ea003c5c280a90556210c5b18b7d0fca1c2cab08aff0b1e538c4a18949234a260441081eb07325602047c0551706015400782cd15fe278c4ef91bc80ab085c5ee8055042e0a5404782c50ac1023e155812900ea075c208882705a90156007854f052a085c16e80a902ea1f943ce82370222282c5078b2900c62f645df80db25621b8c2968589136626dc4dc93f31f8e260444c844504c220043b4830b172a054c0bf93b11f7e2f240568055011e126c24f8825252e02cc27f870511061d24336895285bb085c14a8b71058b018c1528b42852b003c10b8293961a284450691bc842f085c15580a9052a163c149879d16ee2f840318bc507661c2c159c5db0a22469a14ac293054e003a10bc293042e2cba149c82d001e085c149854f2ac20acc16e858f055602a43ce85dd058a0eaca5f8ad3052a0a942888b6a85bb0aac1df82f903ae0a944ee42b3855602a43f2882d0bba18843ce80db05662bf2149c54f0596163c3ce882d0bba2cac06d852d05262c741d594bf0a2209da149cb2b1396271c088858f0fca1e7441685dd01522c8c149826911fe0ef469694a112862c9416791a5125e029405d924085972bdc4e389cb23790b163ce8b8f172e2d94288870b0766469a159c3b31ac5037e06f8fee8527052459594751645085e0c2800f054e0a4c00782b3001e153c2ee829300ea329406d858301520b143ce87e5042d0b1650b8a6528e627fa149c30b05250ace413813505950a4e0c2800f05260a9e5898a1f144646f2149c00f105a02a42a780db0b0617640b68075018a1e743f283b5042f26bca7384f3014a35fc8bc807b1c95075e03a8a66839b01d4074833d00de33aa09ac0750b5203ec20a822d042d03a603a811f0829003e0079351039a003c9a894ef01d22e0c074800f00ea04d40eb8ce505260e641204293a6d226d4124c10714f1075e09a80e9060d04d612480e9826a075c16680e8848301d475a41d7801e075c0c28075020e3dac58e83ab26fe29e44da41d783ae2c4c2c6800f0be201d40838f6b0152152c3b2955116024c843f38993234a0bf2074c1d715fd003e09a81d7001e03a47008e5918be07341558de1054a353a074c00f03ae090414982ab01d237bc7018dfb18660ba411ccd811af503a6155829301d20d040888239054e378c70b934b136a235c4c48d50855701d415792f2854f0d0411c8d7b1bae0a946a2429380ea2164a6140e9814a01d41278a3505f203a411c82c5067e3022120c00f1706003c5ee800f03ae09041a08b29076a0b72124c1d7048302a4153400f801e2e1c0078be303ae01d4127800f04822c440528a1d01d209161228b468483003c0e6c1d728b5003e0e68b89039a003c1498075049e029406d89e301d20be45b18b7904820eb46c041cd801e0a4c0528075049e075c1a081cd144603a417c8248839b003c1498341015201d41ec82ab055e047c42c82bf039a530c18742ab8526036c96e8993234a01d4206839927a10a4e0eb8aff03ae2c4c05481d70bda01d41ec88590c420aac20a400f87b20acc16c8185059a036c1a0876d0526511c00742b383ae2bfc0eb807510b21054157811f16260cfc15942ab8556047a18dc0a9160d075e0528d7f0152075c18ac5f11d2a4b5a0ebc0a101524a646bf80fb014a01d418a82af023e08b41398859026a57b410c82f51d7a3b640b185bd2786188c30f8df9252e342ca349129210a44d40eb90b0862b01d44724313978620745e6427380ea08b410b8faf0b4e09ca187c0db166e2de45c7876d0f360cfc713414982922c641d982b0861701d49f1421b84363fda180c349067a2e1a179cbe316ee165418042d585aa2c32174c3ab075a36a216acb83054a2dc215dc0751b1d0ab65808afd161e0ab4588426b965a2cac58c87990692165413542ad875a265a135c6930e1609aa14bc3b72201069ea4c81a684d7520453f423987660eac6d941e987661c2c0f4423587ae1032104c5871af6038419f86931709066e2c3819b170a08245c4419b8b0e0cfc6bd819a84131a4c07041a785e62f8a0cdcbe103da2dda0a4c3b5056104e6371879d0dc104be5e18bdf199e2dd2070c7990eda3b7c9b4407586c201d2060c621160e2c041568b1080eb030409c94af0bee4a3403a833504120d7c9a882e905ca066c407881104621f8c20983990ac20f14097929519364d0c070856b0b02523c8fb962912d22d1c5a28b3b02922802097c5ed025e2f6c5ec8b43172a07145c1412f9812317c09781a6833704e41af8209018202942fb80a1295e101c42a819b23564d241858a6326d5082609c80c1014a52bc054928d00ea0cd41ec85ff06be4d4417485ed046a1f8c0cd880f0462104c1cc8561078a17fc03880db0bb208e45ef8209168d08e62ff82bf0f3226bc880869315a508d6a5782e90bee4d24408830b080e2734996419b818252bc17280f505d202942fb80a1080e102c40492ed27a6) (q (ReplayFast.packedGroup 6 0x2a41484051801e0104059807505a201440c285ff15fa02a406040518bfe003c02080b300ea05b416880c507b2029496380db015e17643cc858d00a22d94916851100f702a45b540518bb21e642c685ff01420edc3859437234e26d44db85130a2225044c080cd00a202a4564405180f62cf44e68050819b14442c680a1053e1a4c05487b70e9613cc4fd87650dae01ec9878f72816701d41dd815b15ba4a3a031cc9b10aa13fc4cb80e88083003c2fb816d008217fc76a88550c1602a4031404187b20104057c0a900a9010603a804117b6286450e8185162202bc9f181b9015226e45e1894b0a2243745178bb701be036a057cb87030a2c440b6807516ea3bc44dc894b015e0f5c20680fb04e64a62057c0a91a322f0c047c0db0b062b3a020c79900ea01049f180a902da0a442c6808f16f22df42ed8c58811f1e64652808f0b1a2cdc98280919372252c5678b3c811f16340898693067e44bc3c09101132616d42d680cd234a293464193cf02e6208c2228b9109fe463a020c16d00821e645c18b630b1a1c2c15888231372252c56780e4808305b402080a904ad01060c2804103ae02a4047404182da05242c6811300ea003c0628799014223ac1eb815b01521fbc64880910bb6144456789af234e250c2da85b10e0a1c2c38480cd125e05cc57e8b6d088a02b47f184fb00f60102048c0fb160d023e2c6912f03da26746a08b6a80c7004c0cd8283170d015615f8bde801f015473e81a700c6003c9468b2f00c6015473e85ff01662f8a031c0551cfa069c007928d00aa39f403a82d1257a018c57b826b1629018e02a800f00ea0b4473e8063011e0a6c08f80a90bd61f940488bdf16ea2f0c772870b136e24844c08e8d1b462f347ad8254812317fc0758595069203fc14b8b6a811f015403a840d073202a4007928f00c6043416885eb1cfa17fc1478153011e2f7c5ba8bc3025e3b9438586e31eb626dc5db89810a1e1d3414f8b46811f054c08685eb0bfe03ac2ca879926d22f044da89b9128222640b980af1eb62eb43488c2317620c8c06d406380aa003c95e8e7d0bfe4a34054808e80ab003c9468063165e018c007928d00aa02444158ce0812320b402ac063001e4a34594800f00ea0b44048805500c602a42c7800f251a2cac58c826912864694a0d8115163902460318055001e4a34165405580c60154007928d1659018e031809117ba003c03a82d1012205645ca8127021a003c02a8bdb0f4601d45b880a9177e178c1d781530fca2f64a0d86e3112e26cc4db89b917923f1c4c088991e1220040b980ad0a9e036c0df849b029a068e27f850f26fa2b220acc09100aa04545ed4127812201541498bda81230154048800f251a2f8c16c82a6822b003c03a83bb2906049a048c091030a04520a6d2970e0a09bc2b394dc824f003c857928d077640749238e23018a049a08ac54f01b6160c0078075022a0b4473b8b0f15fa2c04a0d89b91296538c18d4115801e045485783bb1596407492389c5024f049c05288be826735044dc41159f3a2702048c18500aa2c4402a800f00ea0b445ba85dd10b22f7c074870b053e09649708bb680ab53bc1ec805501520afa02ac7ab001e4a340548055036e2164074869305b22c4c048852909e61abc8c64091a5c2003a02ac0a90f56003c94680550a52216407486930d5e4634279825680ab02a400787ab251a216412080e905760e6434992e100aa16541a494f30fce440202ac7ab029a18842c6952105c2250a007c00f1cfa01545c3800f0bd60154048815502d6038c5c28b89130a3ab2048c00f00aa2e1473e8091022a2e1a048c00f00aa39f45c380551712003c02a8b850122068c05481cd00ea2e143f285eb291a3de40ac82af081a0e6409941a3801e01540d141cd81c626140b841a38bfe147c141413381b626140998d7a82b316540d183d70692075a048c055001e01d40ac8aa3012230e20acc00f00aa2e1473e8159104e20f4a038c3682b301d400780551cfa05645508c370123029407d809082b3003c02a8075170a17fc0548159014a11d406d898501c602444938a40812354ac08d809082b32fa40758c2e80ab003c73e81a7001e01541558159039a04a473e82f3169107365898a1f144648320acc00f1cfa069c007805502b207341558e7d048907362f5815502d6038c3cd834128963ab20acc00f00aa029415580751cfa07ac0e68159162107362f58f5b039a2c420f5c00f00aa1e6c05282ab015201d40f58159161e2bf45838b050e161b8c348850f040d05669e6928102b107ae2f58f5b039a2c3c5838c87161107364e893cc80ab003c73e8055039a52645f141cd80aa003c73e85ff17c62cbc059c0eb01522f12048d1e522ea477a02ac00f1cfa17fc02a80a90166023c0d380911cfa1f942f581cd165a2f0c5cc81b90bc61b8c4d989131f8e20043b28f4101b605fc5e68f5b16162eda0e6c7e500ea0d042ca81a3055e10341cc93d11af626d412480da834701d411a8da1183e047a0cdc0e9067a1abc03a81cd22722edc8d98bb4816702a402a8075001e39f423a940702ea036c41387e501660abc206839927a226cc7e3819b034620043718bdf165631045cb41a381b617ac73e80750eda093c07d8a1d0651066e1cc882701b62f0c1048b3c8167003c73e80a9280e209c9ab84ff00ea) (ReplayFast.packedGroup 6 0x46945a6807b02b600340c680e5030a4ac40598afa81cb2c5c03d80e516c2033622f80cc81cb2d343ce818d01c2250c8d293911d6e2d2c3828e7f18f5038603d800d01c2061407280a70146274c4eb949d162d0396006818d026228ba070c07b15f62d740c6800d0b06538c7c68b54815f251c4a089451f8e250c8d2826c811f1fa43ce808e80f701ec5ae409b9132044c0a9817309ae241a047c11302a6112c412407b969a2d3c3ce8071001a160c2ec818d260a0eac4dc94bf1132144428589d313ae2d545ab8b5323aa02b49d88ed3162d01c603d807116ba2d3400685d9031a4a2c4a191a5260a2d3a03dc071001a17640c68b5d2516250c8d2891b02b601ec0478b4b01364ac44d08b1728ce2d5a04dc0711699023e0c68ef1169901ee038800d0bb206345ae928b129226044a286a112864694289858316c22f5495380e30a8e1d944a686d700f60ef45a58ef10e1645ec6b3407b88ba056c5b0800d0bfe1d944a686d7254e00f422f80cd0fde2f541c58cbf1f324a7c29f8e25010e516c59886af0622091c518407180e200342c185d9031a2d7494580af128901c69468b1716ba00342ec818d2516250c03891a50a2611742c18b4f030a4c6c9168b4b15f62d7c3cb83c10b520d948e74071a34a0634a0d8b4e80a70614006c05316b600345a8855d1cfa16142c8859301b601ec60d405380e20e640298b5b001a2d4473e85eb031a274c4eb809b02aa551a029cb5b001a2d442ae8e7d05022d7c5ae87990fca014c6118993128246942d5952d1ffa2d5a038c18d00e22d6c029855d05022d7434880e080e32d6c0068b511cfa2d7a006c07116be00345ad844115f500360c18b5b00e2023c0069455022a039c57d8b5b0bd613fc140815502d6038c2ae87e5031a10dc5ae8cef1ed62d3406d9011192e26cc5ab86a10f7a039208ac5eb0c12039e2d08b5e801b023c5ad85eb001a05ac0aa9454801b023ca2a80e716962d6c2ae845d07b2003457d82b716ba0a849848fec81d352e405b92ec81cf2d6c01e80e3020e03d406d855d05021f9479d818d169a274c4eb9011016e26cc0c986a1014603967778b54811f2d6c03885eb08824a94646407180e20d1c5ad828100a625bc1ef8d7a80e32d6c14080711ede4c04513815b00a617ac1408be702d6097467d407196b601c407285eb011e4a9463f408f811e0a02072cb5b0502303c047c39f071e023a038c07116b503361df8cfb295d03060aa80b3a53e2d82057c6a104c902462ee9182811f0a04959805380a6036a03dc0fd0aba01d422e8f7880a7157422e805280eb1c0c263854c80e34c0414040638bde1e3201dc187138d00ae25c8eee801f00ac01d88271bce003a028c4f3103d00ae00780711daa014401d8827187e4d0c07480a927c2021c015808e80a301ec01d8827001e1fdc03a83d900a201c476a95c328024d0c3b380e9082213fc2b586af010e0abc156834900c64a342b091f7046208b4b149533064a397410d8723072e2e1447681b310ea152484c405180f600ec413800f00ea01c42ff8ed5187e570ca0093430ece03a405484ff0b024f843578087055e0ab41a4805101ce036a038c0710075023e357823f17bd01ee01d8827001e17dc6c680751b79018e4188b2a80a32e5c4188b988083172c2e2947b262100ee007805114a2018c020803b1651018e02880630077003c03a885308220efc2d78415055e1e1c735822f043e096c12986f50de2310c31486350075018e03a800f00a2214c20a82af00822c6400780510082018c03d8ccd243202a452894f31656506c4dc894b011e2c8a03dc075001e01444298415055e10445ea83d680c7003c028885317aa04d202ac59503950146020800f00ea015402882af05561d9c594405180aa003c2fb804100a201ec031931517b23b5442a860b03362c3a03dd28d00aa003c2fb8a19143a2e1c5ed920d10aa182c0cd8b1080c7003c020805500a2029403d80a9251a028403a80630ece4a5464d8ed5023e160427f82ad015e0502031c799142228345b88b83177e064c1d980ad1f6a247c5e44055808201d402a82af05a20aac9f1840d01522c6c5968b2b163a0e64591879b0b1a093202ac5ff001e02841ec8063251a02a4a578055014a01ec0488a19143a2dd40dc8b991786064c38589b90fd214444a58313145e02fc08480da8123003c031807b07b217fc0548055251a01042c68091035205040eb40918f321634007806300f60f642ff80a900aa52bc94680fb018202bc0eb8399012250da057c69303da0c048998b7880f7117c17c406380822cb45958b190b1a1e640318b1d283626e44a58acf04ed018e0208b19001e2cac38580a901662c8c0a482b280a301d40078b2d16522cac58c88550eb6018a020c00f02da010403a88530822105415780510732294406d852d01522f541eb91c500f62dc45ec8bbf172a2c342ef815328361fa40bf810d136626dc4dc89351792260444c849b02e602b40d18a8c80f747e42c1818515fa05b40c294f3160e04cca0d4051916648641eb404180a2003c02080b30bee01d41688b7517be2e64385941b136e26e44c0894b00f62f6c3b38c9b10aa182c14d811f09fe09543a7407b97be061458892c701b602a42c18acf1785014602880eb00ea0104168807b015e02a45e040af82da014400783b700c6))) (q (ReplayFast.packedGroup 6 0x479c050876502a6047c0a0894d0406016c5e586f101a250542558bb50d16159424a412b82e64bea034c15b253e01a2068c501084e177c29680d123b2244448a92a11abe04ac77741a980f62f645f0885b174e2f7cab48799161e0d1c5ef913f29d64e4c70280da834f078c89341a3824e52ba0d0c3a1296d067e595956102e72cac72893eb2ad2218a0a8c0a702e503f61ec80fd10be4fac59540fd81fa03ec9c940fda6ae0f644138a4900ea337407d92bd032a066c94f8b8508f232ec4288d9f02a21fa49828ce7136626d419d858712824404a0b87650326132c6698f630d621b9466c407591f2347c07e800f00ea301a0cdc0fb10be55a42f591e52a964ee42e98035025d06567b792a910bd064e2f4881481bf4e4c06a400f801e037a020c00f008102ee00780ba8323003ca6f418d801e067a04ec00f013905fe007824282e7003c100404d801e01320b2c00f02c9056600781a082a7003c0c9414f801e08720a6c00f1b69052600781ba8283003c48f4139801e49da09ac00f27b504ce007936a8263003cac3412f801e15da093c00f265904260078108823f003c7b94115801e267a080c00f23d1039e007931081cb003c7f140d7801e477a067c00f23d9031600791b48183003c31d4027801e009a055c913161502062d487dc8073028c053800f029d009606b8fc3004a142c5df40259f862eea011c7a3079d00763f79118802b0284006400f802a003c74e8a10802b0054007841f1a3e17fc0734015a6a2003e01c800f002a02ac422884115dd005600a80250189005606780c10046501c00a801d0bd642cc04086230c5600e43538635004a1e5420f919b205a461c23489f6818b288c01c80cb1439008e012800f07b200e442d400f804a0314561800f0046030401286310c461bec53d4023818a00940118ac2818b03140728023156903960608025019e18c431185e714f6146c37d800f152d031631184ad018200e40678023018a39d473d40c580722afc55b8ab30c1e2af2060c02500f603045618039157e2adc3b680a9156a2bd431a86230f2a18c437c886324f22af2060c0ab020227740548a11018a00e4012807b15ea18d43118795083e18c437c8863022a2bbc56f80c115aa16349809187233e12cc3018a4b128e03944a08dad1471045605580a90c46009431886f90c6a00e43ca8e75139e28744ff80db0d261b8c3b69194820308dc318862b0e2e00945118039004a01ec57a8a11018a04044318623015218c437c86350f2a036c2c68c0d09fe180c4a191a50eda467c08a817715a904563718a16820300e450e40c5804a17642ee8ae2815302a400640c1804a00e44058aee8157288c012c07b13e2009406080ab0bfe00e40678a1d01d627fc28d818326ae2712012c0251395030603d89f10202009622f816d015600e450e80db13d21e6408a934b136a2504060802313e24fac4e28189222a2844012884c818300e450e845f13d205b408a934b136a25042c385f726921f8c50b80c113ee28049f589c5068e415c0624115873e0eac062c5b313e1030606786310c5614646c88716804b033c00a8423004a18e428e80c52395008e00a8023022902ae4138039018202ac5778ad515c225ec06740ab8c5618e431a86230c6230ec0678827015625ec01c8ad710962ad2055c0cf002a008c00795c30a3602aa060c015004612b450b80c113e2045600780aa818300e44258a1c8167162ca7040398072271450b81150bd6168406080cf0bf6047c0aa940114a2322451687bd0c12209c27f86c113ba02cc4f88a2313c6374409c89fe823f03046df89f0822b030401c884f13e1031605b825e818339f401c80e7018a030400780cf0bf600540118155145a17d405540c5818a003c0ad80cf056a519c73e803901cd03160078015004602ac0608e7d007218c431a85f5018a1fd49a480e79cca272a062c0c11cfa03141df81e4818b030473e80c5077a0792060c983019e003ca0f862b0c460ad48b786ab043d00e606785fb195e18d401280390bea030474782d6818300e47c68363019e00e405480e7002a17d42fd8caf145a059c73882188073030407280cf002a00e460681150a3a16a41b180fb0cc1045601180150156003c4f880c101ca04066e48a1081cf0d8c07d878705e1039600a80250c7202dc9e640398046005405580c1019e17ec6578635004a0d8c07d803904f213bc145828d050a039c22f878701c9039e067935706c6003c2fd8caf10be0fe407380d5299e3a3a073d0fd215a44b48b9833103ba2b4a01cc03901f60d8c2d480cf002a108c07391cb0cc1039e5ac80fb06c6008c00a80ab001e16a400e85292772559421e87ac81cb0b5c17840c1aac20312059caab00f7003c00640718f1233d417a405383220654184400d80a6036c0068071030a4d4458b407195f601c45a8805301b6347c20f80fd0b3a17c44e98101253205ac08d91bb23bd01c602980db0be200340c3810702d6055458b405380f602cc038815b00a62d449a2839901824aa45b080e1a5660fc46bd40c1aac22d7a038c07116be02cc03d8b4f00a62d4476889b31f8e38b406040b380a62d440ea800c80e301c403d9561162d01ee006805316a2062457d407180a62d440c3800c80a701c45a9805325c201ea029c0b300a62bea059c07b251a2c5a03dc0e11286) (q (ReplayFast.packedGroup 6 0xe8450a80791386501c9ab84ff032a279c3f48a4f01da280c28e89f480f301ec4f78a15106a00dc4f0879b067614bc20d81110b2a3714499893113ce23644da81a115160af44ed8183041a2722021c183139100de5078037257a270a01bca0f00f627bc50a8799106a106c20e8347030627246778f3b2a9e04940aa89e713b60e640bc87e90e1602b407692b513ea1b945014009801214cc0548046801317342e5810f05ca0bac16f807b0336010c01b812b00f23ca47908f3f033a001c1c6836f1c1e345c1ca83370012238a03cc10f05ca0bac16f819b008600dc09586d70132065c2e685370b7601e404581f703ea077410282270cfe03040bd95f7025a0344623417b82f63a22096c67f07c657dc144832c811701e4021803700f602a40458d1b0dc6348a045c10f05ca0bac16f819b008600dc1fd812a80f302a408782e505d60b7c0cd8043006e04ac03d819d000e01e41fd8d2680f301ec0fb81f507f6388404580791e9a3d4473684b309163d3a045cf7f011639cc259848b1f0104ae7ae8f251eea3d143ff8079033a001a03cc07b0b9a172c0fe836f071a383c68b8395053a544c4714043821e0bac2e585bb0f16205201bc19b00f2001c0958f39021e0b947b68f8707de0bac7dd856f0ae20b7c021832f00f614cc0968fb7034a15d40fb80371f5506960cd8079000e04ac79c810f05ca3db47c383ef05be010c196856f0ae20cbc13d807b05d6158c3ee86a32a3e57dc7518e83049607d467b4079821e0b9416f804305ee066c03d82eb032e17342e581fd071a06b403c8f5d1eea3db47a2875706de091c16183f3119e3dc445c81a4835b1e2c79c4079821e0b7c02180790f163e1a045cf8f0a6615bc2b187dd01163e0a03cc2f700f21e2c7aa408b83ee15d203cc3ef06de00244b640438336026403d810f05be0bac17281970b9a172c2998043000e0e343c58f871f763ce47b68f5507de0dbc0458245123a383c6f58f9b1f561a8c17d8c47196a089a021c19b013201ec08782df05ca010c0958f871e723db47aa83ef035a01e477641ad8a6e14e42b68563035a136caf68494848f3dd4299856f0ac61f741fa891c848b0fbc0fb8d128487005401341f98bee07e2080d4b90322040203fc16900fd09060939392847f00d47e0409b87521e74982922d013626e211cc83b0aa908d64ed89e7139227849678a0283ab4ed40ea4091905a0242076c83101d908ce2f082a8806700cc755406583320192109c831042508c603d8cc4809b0664026422f874a0e8c58c422d9ed2036a0ffc049047100c601881fe83b7076c7f0422b9d622c0a114c3c7248d089e7768ef30ffe3b82102c5cb0b92089c1198f82821304241c341af83062c52004d221035e0b0416180090c320812032c09300ca009a113cfad1f561752040c7a30101088e06d8b9d084e2e7a10fcb8b075a2d9a10ec5fb09d5086e05b815284332e942888ba6842f2e942858ba0842b04bc0a341138a064502047c79d022626cc04789b4820b20dc2858ecf0735019e08285330212054c0338158842302dc011420fa45e036a011c57d004646aa106c1610796527a090cdff02420f3a105c79d1d15082667a878905dd01d692380750229081e64087bc840326d446b81a083db14e49f484ed02b107ae00a815301ea02da0f2c3bf0071077e0c3805683af4e4c09291f701ee041404991fb00ce009a0eacc3f0a9e218207ec07b174e03f4073c5ff00ad03163cf87a101ce031440a40fd83aa075c07e41d5a80e07520ebc18717b107569af81d517b202a40eb93eb0385075e70f83ff1c5d0756413807b26be4782047c931088a023a0e6c155268a4f34a5683cf017a03920e5c3cd01d10036622800c837b2ba4006406380c600320ddd4a1001906ae0d5800c829f053c006414d829a00320dcc263001906de711800c836725f400641ad841600320d4d1ff00190316062800c833f1bc4006419d844e00320cdc22d001905fe118800c82e708ac00640a5814a0032095c229001903fe111800c81a3083400640c984220032050c6f5001902660d6800c80eb083c006405780f62f6400d8ba7009620d45288bde803701ec5ec8057003501a60ce819701f60d8c17640579426015c528807480af01a45428be1174e38d402b80991709015e5878a1300ae049c1e58b73054a2d12034ca13174e2e5c1cf8a5117c20e3c0348b85119626d44dd889311ae23dc03a8b0f02220ce496f840300ae153c9c980db01c6162409d81df168901d60cd940680d301a495e8b0e80d32e9c3d18a5117c20e3c50985a10bf20d5c857818316564e4c0aa8f3b024a00f404e871b23ee06f404980c900ce3e2c0bf401b80f62f640d485e9174e284c5ef879900362e5c76889b500d2168c9728075033e036c075852d0b0e2f0428f87bd257a2ed45e58b85088e36da034cba7172e3b444da89410f322c3c88a93330c822e9c5cb8ed1161e060c595939301c6284c09383470b2a26dc49089b511ae224c4d986a1073e17a49da80db00d22f042ef8eef0a8a2ed4215859f1eb6182427f80a11e762e140698111042a04ea050cbcb079e06f40928c8f294d01a625680ff1689006e0d4807b174e2f7c5ec85e90bf201a45958cef170a0cec0958b0f276a02a406d859514264a9c09383cb16e600f407187ef02b61e645e0878f0036) (ReplayFast.packedGroup 6 0x35840ae4171854a2ce2066c79d00f227b42818a75019a0242096c79d06821db41198a3d096604b2083c17101c61eac18c8bab0eda30ac350899501f6031447491b116f633bc79d821f19d902be5d380af014e032e0548b9e815f2e9c5d58f6b01b6057c5d28bab0f560c645d38f6b01b6032c2ee858d015e538c47493fd173d032e2ee858d015e538c7c68b9e814f2eac2f186e3095a20f43d58b8b0fce27b40539569174a08642c68603128a3f1c0528801062a032a053cbab0bc61b8c41e8b8b0fce03142ca80a7174a0864a71894512263f1c40087650eda036c2f8810720921542053cbab0dc612b441e87ab171617fc0a180a702e24e4a053c7e715222ac2026c0a7014601320d0c0790285059e1718167071106760c4803a832f065c85581d92025065e0f981da82f705ec83f41959686061c58a417ba0ba079c7ea413f85c605aa096c7990bb220cc2a9412ba68e09d49e64113818a0d0c19c8b34821f12bc1508b328217060c062c0c5011702a403c8013162600ec5868b0f0bd61f940458b070bc61b8c085948d1ed600f406d8f9904522bfc3ce88cb1d3e26cc58480ab1eb62c12085c01316262c041c78013162601e401d8b0d161e2c1c04285eb14fa2c247ad8b05135626041ec8a9709fe1b8c8c487510d2a2be2045c01316262bf403c807b160600ec58685eb161e34a43858177136e26040548b070dc6022c3a640c580f62c0a009c07b1606004c2ff80c511d1031e00a80a50281004e58680c700f229440548012818f01e4586801b0bd627049c980c714a2049c01e8aff1622521419d810b16020f2c57e8ef1136a26dc4a0892123d62c147ad851f16122c1c3868015015a054a085c079161a006c0638aff14a22c4419d89c12726049c1cc803d0bd61fa498280ed136e00540548b051242054c5838f5b015a362c58440c780f2270409280c7161a4e4c79d8cef007a47dc57e8b01015a024ca0d89b3136e02a47e38921160e3aa43868b1302822c22063c03b16260316063801502aa3da406d82d30206294458689c10282054c58480ad021502562cd81530422019a031c59b0f0a05542fb816b0bfa1fbc04a8063018a019a063c155045a2c4401d8b130bee05540b580e3007a270409383d90bfe03d40638765021e044c1e78121816e00540a9411390c249ca087c03b162617dc0aa816b01ea270401e812523ee02b40c88b09021706d458740c79ca63c44492833b234a2bfc7688cef160100ee054803b018e2bfc46589b9129601e40c38af702aa3da406d94e7145d031e01d818715ee3cec57e812523ee270485780a9014a2c1c0c88239161100ee01d80c7268e4f34ac8839901b60384ab08a1901f642bc07cc355012608fc0a2805b80b6009a063c03b030e39dc59680c72632038406d403b830e0f642ff807901f200ec58d879d119626d44a0810b235e0176aa5917906c64ee402e823f0485042e2c6833b1e5a434410740f98bba1f940aa9347279a56441cc80db0b06558407d8ff927fa16f4070811907b217fc5c38a191786281427f8503027e2f34298845328f204840c840d182d2035a063c0c7036e08ba066c399018303a45b3407980f606c403d807914a2012a03cc5ff00ae010e03d883910622ea201bc03700f627ba01bc043030e00da021c037019a27bc02180c113ce03344f7803701a2288442380791406272420d841d268e4f34aa9892b073202b44f0820b13b5030606089c3019a27bc4e4812b2ac2286a060c0cd018227ba068c0cd13de00dc02193eb139103364e480cd1442034472889c2819b03344f389c9006e4a344f0852f083620b472889c30b1e3712066c9c9006e4a344f08079140626f4297841b1db203340f2927d138628844fe810b0f3a163c416892f022501e601b8079143616344e481550a5e106c41980f913b6030c9e6933b138627846e286c113cd03e603c8a1b0f3200dc419858d139205544de841901f227bc06089c3268e4f3494d80b901ca04ac4f383c9254e2784510833b147a043a095c1551da226cc7e393eb144238b4087cfef01b503e601b852f08364a344f08e51138604446e2810f13ce03345104079939205544de807913de519c4ed812b138635c49e680f901e20642095c037251a2784297841b0b1e04440688a21021f1e741d9882d27de4f42068c0370b1e4a344f0852f083603344f38dc5106e2852060c189006d01e64e480372ac2010e0c489c2806f26f420c8a0f00f627bc2f580371436168450a807913924e4c5289401024e2a5c5108827073213fc3f280431406146c4fe86e30976244448b91a513564f440bb8ea9046901e65078037143601e45288a2080f32854507807b13de17ac3fb88450fca0e9403c8a030086022e27f8a9680f301ec3fb8a0f0bd62a5c50a8037143601ec4f78a0f137a1064297841d09fe146c4fe85e30dc612dc48891a51f66232c0bb89e713c205244ed404388361074384937109b900de03c89c30b2a01ec4f780371442210420c808b0f36278406080db0bc21db42a18d5f13522a944f38cef00850306045879b13c21e5c03c89c300f627bc50789bd03ae010a045c07b13de01e44e18347006e28844208a0f083228f406d808b139202660839392811701ec4f780372602288203cc0370f5601ecab48a0e806f01ec4f78a0f0836107401b89e10676)))) (q (q (ReplayFast.packedGroup 6 0x3c09485ff00c6017c83390f7005e00cc451888b284603bc51f90d680bf012402f4063a0a60fd482740619a4a2e7c0758c6e80bf2d1c59e952f162900460f7801f0b4600e407e800f280e4d5c2f585f90572005403080fb1ff23dbc95e92bf002e02946cf80a927b217340ab808d01fe066c3c7877f002206640e3805f0429004619a82991dea464c031813d025e52ec0088a5314d6295c3f480ec80c7051c10e857f08f6148a030d2bd0072168c00f8775037a501c15c8271002a04ac07e800f104e17ac06a80fb257e02946cf80a927b212643b2806125023d6ca4a40618b46051c09780610c5a3d6c0088a5f14b629ac2248a56803f35d400f40498546002a01cc00f2ad1007e07d85a30bd617e40b590912112051411f80d0802f03ec7b792bd01bd00460cb817a801f17ac1b180fb1ff2552c8ba85d3047e04ba005c079001617fc0078b1f015217ac5cf8143013629442a78ba716f62eac06d81750dc61e741da87e5256214b44d980ab173a3d6c5d0849d02de3ed2007c00b001e026c01c80492ad1003e0078039034a01e45bd800b272627b40938399001e00e45288bab27a226cc350891313721f942f585a10c1213fc06281110f3a17fc0b6818b11362e9c07189eb006e14b429d85890bc2241c2a2854700222e84284844d173a24ec28f86d9094612f45cf40119eb61ef4111400f96f6002c9c9803d174e01e44f693cd01e202b405b8b6703d22ce2005c00b003e0042005c9ed11d2002c06d80a9001d002e005809b009202bc5d4400b974a160c2ec852d11d22c7c5bd80170f3a0ed40478bab171602445d38f8d0015004600895912ac2036c5d48017015d00464f680a5014e018c1e580110241018e05280a716f6028c5d280c50b1e00e43ce89ed16ce0f3c06580b5032214e40608bab012e018c06d40c1818a01e40b840b58bfa27b40a991f7095215c411080b509fe02445d540a793da03a408080ca814727b41cc83b30181026e2a780db0136028c5d58ba7163e01e43f285e1014e2e840828ba50b4217ac0548609173e13fc36d40a7819a17ac0548f5b014d033673b88e881371e8c03c89ed02aa049400f8cef1b7647dc9c985a10bd62e2c5b3821f015a024c01e8ba70c121fa40f680a90322048c5cf40398072055404d822c80732ea401c85ff0309026e02480c517522eac04d810d03fd026e5d580c51752026c9c9815f174d026e5d58079174a041c00f93fd16f604b45cf404993da02a406680490136036c007c8f91a3e003c60340cd81522ea401c80cd173a1b945d08103023d03364f6807901522e7c5d480390bfe06840d183992726038c5d3879908ba143c0ea80db044600ae2ef802a80932e9c5d489ed019a04c45d28861035a054407d92a7111e5124024827f173904c69ab84ff02f103364f68b9f019a17fc081935703422e8428e8130819b2ea43cc8079174a08640d685db0b1a033458f401f99de007a0d6d553003d033691680cc82072e9c2ff8b9f00f2040c5288142820704946778f3b14a247dc10f8ba9017702b451440a7973e2e9c5ce850f0bc61b8c0538ba10e1223fc2238999174a07ec11140a78fee2e745d38b9f014e02ec05788e91cee2ea205dcb1f173e1b8c28780790bfe17ac0a185a10a9e036c055890b13663b945b380bb02d6056c024937326ce1d942ad8df10d1608ea05dc5850fca01e44f680e3131628943b2849b215e040c6f880bb0d16490477d40a7974e27b479d812519de007c8fb9403014e17ac9c980bf17522a5c01e80270b421e8c0f641a58a9e036a0c2c0a9034105e62d187bd0a3e2e841098b9c824739bc5d040398f5647840578ba5174e031443080390246007c46e4123815e047e0ea801701b500e63cc8ba5018a27b4939876511d233bc5bd83412362389c4c98b9f234a3bc45b383cb007104360628b1f021a1e643d585890a5a2e9c474818502b617ac0d0816b0a3e038c5ce898517561fbc1038e631741005e04d80c5012e2ea42fb8b7b00f227b40d28b1f02aa068c0b58399007a047c0918017003205e40a0821b015a2e840658b670e222e9c6b68a291d25047e0d28b1f02aa27b400a811e834b2ea406283410222161c3ce807902da06141da8ba50342147c5d38b9d0d2203b456083050fc62e845c5815b040d026e04b8ba90b0e2dec03c853b0a5a27b4954809b17164fac58f815102863434047409b812e2ea45bd807925522e2c98289b5128203ec4478b9d20de2ce204bc5f7012e026c7478b8a819b4aa45c5409b812e29445d285830bb214b42fb89ed06d2028c5bd808f163e4f3404981cc811f1fa403c83ab0f3a26bc27f93050136023c5d040a39cee025e5d38a51174a176404b80c50b122e945c589ed00f21fa40c28b1f0346004400f80a507322dec1e7879d043626bc051800a812f03142c485f713da29449538097174a038c4a189450bb246943508547174e1d9493991c72052209c5bd81851de22c7c5b383cb0345025e5d392a7007a29443f78079174a03142c489ed29c628bc5cf88e9042e028c25285fd02a6025c0c840cb96ce2e845bd8ba500f229d4065401f80222e2c0aa8ba513da3cec0928079043e2d9c0bc87e9014a06445d08f5301950046857801f003205544f6811f02aa03d40b58bab16f600445d285f50be22e7c06d8583034a03345d041a5a972) (q (ReplayFast.packedGroup 6 0x2cc9df8a04816f017c7c6808e80bf287c047809116ee1e7406a805f17c22a2c4d989b70d422484054939301c600f45f085eb011e287c5e28015009202b46c58bcf1eb602fc009810906f10246495808b00bd023e50f80d517361fa404780c5001e2f747ed9591268e4f3406d85d90b0602445c480a7140a08dc05e81cf02a2140c5e24091811e031400780d51fb6287c05b408f97361fa406a839f00f2287c09481890306017c59785eb272603bc5f0803d011e2e2479d805527462ddc01580ad0126008c2d081ed015206445e28e6f179d023e06a8183165e04a402f9393007a287c12082f703d6029a045c3cb0481015602a8bdd26022ca40aa8cef1b762e546e6838f256608b202ac7ab0bd6003c0628183011a0c0c0778057268653ac27f801301b6035c5978799182a05546dd80a91336373a00dc7911c322f1c26790e0800b002c4258b151b062c72000c0050eca1eac000801b00aa3cec120808b04b5015600581e30002031402a834900361eac79d808b011e446c06781b91e79015600d8001018a03444e682410121006e00080c5000a1d943d583cd0116002c12d801b01224e4c018c03d03d5006e1e6879900161eac00080310732031400d85ff00ae212c151931700a9006e1e6808b0062032c0d34001800a1eac0078f3b268e564449593cd0256078c005839901b60a1c74b85870eda4fac5cd80cf16921fa400090a903c24402002c7ab0036003c002401b803603cc074800b018a03e45c289df14e60e640c48241170503e600580c5003603cc07c8a1301fa090400f40fd87962e5c03c9446803703cc00580e9003601dc07c81df165503e61d08a72803703a4005800f00362e0c0c38b1a803703cc005800f03c60e8400d40f3801603cc58a818703062d0c00780c481e72d140748b3500163a5c079800f12562d0c59b858d288103ce0748b3500160e845a2884b1d2e1eac062808b288e446c1e58b3681d3002c074800f1e7603140d7800b01d23cec2ff805714e606dc07840058196001200dca730386006a074c0e90f56032c00583551e76069c1a2819481d33cec04d40d78fee00ac06d876d01ae4e4c0718c2b0d42265400780c50bd617fc015800b00ae20c404683470f72182c8d940d781b6003c062802b1656035c1a382330dc602a4591409981522e3a03ec099138d01ee007810a805701e403d80e70bd628640748b2d04824e4c1cc8015014a02a40718153178602b401587970f3a2e1c6778f3b03ae2e645ba80db0fd2506c73789b3179a1a847ad807c805703a4596807b014a286400a8153015a02a45e1939301c609041cc807901ce17ac7da8bcd03223d6c07b801301b6109c287802a81d301ec00780c5030603a2066c0a5039501ee5ed80e900f606745f1402f81f600bc0b5407b81d22f6c06691ac80b701ec02d408f80f6023a007c07b001d03c603d823c812b01ec04a401180f60042018c07b0061008e03d8022809701ec02540ef80f62a5a075c07b057103a603d8ba881bf01ec5bd40d780f62c7a06ac07b1755034603d8b38819f01ec42e40cb80f62182061c07b07a5029e03d83ce811701ec1b3408180f6393a02fc07b00bd01be03d8013045601bc045407d9dde004a017c0fb1aea2b1406b807d014e06aa00bc07b03f1004e0178017176629445db8013171a005c5d98081272603d404080a9002a005c5d99393007a03541cf80c313e62eb40688152810303a403d801701022eca061c057002f03542ff80c2802700bc9548017002600ba00bc02f254e03d401e8f6b003a17dc3f780d5015200543c780cb01d2068c00b815302820e645d7871b22522ed4384918103122ecc5d680db14a2034427340cb805e005405492a7007a0074291814101d100be03d80d501d6037c0ad80cb0bd62a5c0b5803d01ea033c0c180a9002a148c59089f3005d033e03d8081019501d63d182c906ae08240ad816b01ea00f400a835705921e8c0ad80b500ea05940e480ce815f13fc36b80ae81d7035441788391c7d037e06580df00f6003c06280e9a406035206fcbb901962e34054807b01aa27cc2ff80570bd62a5c2918bad1d52268c8d2941b01462da2065c0cb01a901d603a82c906ae0e0c0e0814d029d01d603a901c809b0f1c87c8357222e01340a440d580f62e72068c0ad032228a45d74017879643e41e5815b03760b3c0528015002d030e5d980c3019603360c493eb0189032e5d9819d1771030e59081871765030646583390222080205bd0af279a03ec07c40b5814a090a057c2a127fd029e0ad8d148147005406180a502a5009e03d90d91fda024c09b80c5001e03ec294848701462b1401340a3822e03cc0a5409b80f623a204bc187172902460c48b42811f00c4402408d80f6216a005c07b0015020600780c480c702b47da4061823605a40a5405f83a22f7202dc0cf070a05841ea404982663ae2023c0350126016a01cc0470a3e2232019c35d0101006600c8f3b29820572017c19102a5007e0c48bd8802f04cc09a401187aa059a007c0fb001e17ac0b592bd0119003e00b8039003e003c07d82e71b3e1e2c0c9400fa68e00442d1803901fa1fdc0079407104e17ac2ff80fb257e367c054878f006600bc0248060805f439c833904f21ee194401788788067168c01c92bf01f6367c2f580a90f1e007c9a3801101fa) (ReplayFast.packedGroup 6 0x80c02380650a4a531c012871b1c3604e40c08ee70aca00a47d3800704a2125c94f818e802f00243c380170056002400a800102b600642fb81b328a6209c054876502d6038c7b5929f01b603140058799022606248f38bbe802f0024000815b19de005a00cc00117a20022002ca8b16c5000e06592728003001400d80db2b22031400c802b0002002c00183470b2a01e43f4839f220206240048b430d2e21bc009401b800a055400c802b00f2000400580090bee05ac01e93eb018a03d40c48b95141a2d0c3f4839f269626ec47b80a9002a2efc0a9821b0282177c0568b7115722f24491855906e6074a002c00100160014078801900561e6403c8001001600249a589b51282006c06d81950b0e0d143dd87650462005a00dc01b001100660008019013601a402e401980320004005800902aa4fac062818905a6283401e80f5004e049a00cc0190f46000400580090bee02041ab8c8b04b6007c010811d0b5200cc07d8071008210bc17a80a9005e06a440a8083066600fa010c0010135007e004835700321e8c000800b27d60314010801f00160004011818916e1008e0758155215e002c38582a103122d0c1a190e3014a027438d402186ae096c06640198f0e0022002c0971639000e0c48b948003002c00780c50306000400780c500160024528802b068e17fc02b80430f32000c11280051e7a2c6c4ef8b632726028c01e80a9002a2dfc5be806302a5001600780c500160024528802b068e17fc02b87990006089402180052a9e4e8c79d8399015a2d943f480ed0152004c5b586e51f6a2db2002c00f018a002c0048a5100560d1c2ca85ff00ae03c40024003801e0314005800914a200ac1a385950bfe015c02183df000600140048a510056003c06293a31e7602b400c8b650e1630d400986e50a3e2e445148b8e803300249d18093272600f479d8a5100561e6400780c5068e165476887e9136a03b488080a91282004c34587bb0b3e1b943b280190042517c6f684952a9e17e42fb801b0f1e00e42e5831706420bba001c0011636277c9c980310045000600780c500160024528802b068e17fc02b804305ee04443cd8f3d0002000c58e8ed10fd20dd44d989b50d62235c00d86e50a3e0c3406d8b2516460dc47b1400385ee000400583f51e7a002452885ff00ae010c001802382aa0024528802b0bfe015c00580a7034600b40be89d9004213fc60a86e50025000e00485f7002a4e4c01e80e314a200ac00780c50fee00dc11b800301322794051815301762e42001c79b02220d1c2ca8ed1038a1fa41ba9441136a26dc076868f0d1a224c46b89211302004c09d805301a60c342cf804f12c61d5c30488ab115e13fc4a8893910fa22143bb870700e614b49d5874d0006114435c80b109c10006011800914a200ac17b800b001e03142ca8f3d0bfe015c47a80350002029a01ac009139a068a011c00b05ee3cf400780c50012294401583470b2a17fc00280568013002c02f8009006a060c094809b165621142f5802300ee02a43f288cb0f3a2c8c4d985e30dc63a7c5928f5b0026409405580da806b0314007803b141a00d402e802a8077002c01d805e807f0184562852900a23ccc7c083ef1ecd00d6004800f1652002c980805e8047008c0048e770136008c73b80c50016002401f804b006a16849ac85eb1cee0d5c3d1808713aa5344857808100fe04542e6813f031900fe011800b1cee0314004803f0097060c4e3403f8016008c73b80c5001200fc1a181ae807f0024005802306ae015401f80a5002a04542d08e77215e02043d1805f00960e3c026403f81d600fa02ac5a10bd601d2026c0231cee03140058009009a01aa025c0c5001600247ae8ff70afe060c6f6806f162900fe06183e48047002c01580550016067402f40098016017c0ce804b0046055402f80091ed2036c1d080e10056558406280c10b1214b401f8339119626d446b811125be19dc02c8bd90bc2282c46589b7130226cc7e387e5006e02a45df80850dc63aa41fa8f37100202ac228876911a224ec163849f01b206fa004c02300be232c4da889313661a840b6800f2726031401e80e30672044406082bd00b6036c06b852d0bc216242d08fd7007e04ec2a2844508c200540368425002612543e987c504ce05640048dc680b74e4c01e85eb01de008c17b85fd02da14cca75859701ee01f40468241015200540a98067043602540c887a10f82027c0f8805a809720bc02f40278242029a011c05f009601ec005819d00163cec02f80550056008c0138b9500163cec5b88057071e05dc4d980a91f8e02145df4027824a00ac04485eb01de009c073408986ae41a2013c0a9024a47dc0499393007a16840058f3b0bfa07b40c8804700ca0d5c2918089065e0b8c3ee80eb021e009c1f88f2480f7012c02f80df16f2277c1c7807b018a06245c18241170a029c0548b7d14fa028c5bf407b81be017c007819d1705012e02f8cef01be067467789df01be017c5c185eb011603bc025805716c613fc150870b02ee26dc4c0874d0dc602a45be405f811e01ec677805f171101ee06a8b2f00f63f6a02fc08f143e03540488b7700be003c9e6811917ba02dc5e28239179e4a6c05c80e5016614c40b181908167017c04780d5001e2f7405b8bc502b63fbc06d85830bb201e40098fcf0a1a))) (q (ReplayFast.packedGroup 3 0xf43f7801d05c606cc0a08010800b000c0048001003a294401580070f3217fc02b8043001e031400583470b2a17e400a80a902b617dc0b5803d0fde1b9400691c70eca0b8c3dd81b3184e264c00880c901fe09f48d2804921be001403292ab021e3b6a006c7ef033e05cc0bf8e1b184e0b6c52a8f5c800f000c004800114a217fc02b8043001600ac00780c50bee1fbc677800d0f32060c1178b191b2e1c2c4da89b7186a25044c080132666167c37287650c122c94057894c8007000400492a90136000400485f7003a056c0b58017129a05cc61380dd016a02840cf8015015200f43f785fd0372012409980bf0006) (q (ReplayFast.packedGroup 2 0xc2ff800f14a20314015800b00ae0d1c02180070f32001400991eb132646940c1800d0e06036c52c8b2316fa3bc40dc8b6a801b000c0048001003a2944005802b001e03140ad85f702d6038c1a385ff00ae010c00380050026060c0548523001a2534050804501b629640638b22801b00540ad85f702d6) (ReplayFast.packedGroup 0 0x485f70002056c0b580e30152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41983 : (runProg 6 (evenMask 217) (s41983,get4 s41983 0) p41983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [18] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h70 h72 h78 h84 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3179,(R Z6848 u94 94),(R u1 Z3 1)⟩,⟨(R Z1064 u22 22),(R (R Z4022 u8 8) u72 72),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u16 Z1645 16),(R Z4943 u84 84),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u16 Z2455 16),Z5699,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z189 u72 72),Z3382,Z7464,(R Z189 u72 72)⟩,⟨Z1188,(R Z4364 u22 22),Z1188,Z1188⟩,⟨Z1876,(R Z5213 u22 22),Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z6012,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3637,Z7674,(R u90 Z501 90)⟩,⟨Z1369,(R (R Z4740 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2050,(R Z5337 u84 84),Z2050,Z2050⟩,⟨Z2785,Z6412,Z2785,Z2785⟩⟩,⟨⟨Z776,Z3829,Z7820,Z776⟩,⟨Z1506,(R (R Z4843 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2242,(R Z5485 u22 22),Z2242,Z2242⟩,⟨(R u90 Z2982 90),(R Z6578 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 (R Z3235 u47 47) 63),Z6872,(R u65 Z29 65)⟩,⟨Z1122,(R (R Z4043 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4969,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z5766,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3491,(R Z7534 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1210,Z4504,Z1210,Z1210⟩,⟨(R u45 Z1899 45),Z5248,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2654,Z6152,Z2654,Z2654⟩⟩,⟨⟨(R u107 Z554 107),Z3684,(R Z7736 u94 94),(R u107 Z554 107)⟩,⟨Z1398,(R (R Z4775 u8 8) u72 72),Z1398,Z1398⟩,⟨(R Z2097 u72 72),(R Z5377 u84 84),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2841,Z6450,Z2841,Z2841⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z3868,Z7852,(R (R Z904 u22 22) u26 26)⟩,⟨(R u63 Z1579 63),(R (R Z4861 u8 8) u72 72),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u107 Z2274 107),Z5521,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),Z6624,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3277,(R Z7141 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1153,Z4208,Z1153,Z1153⟩,⟨Z1781,Z5007,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z5828 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z345,Z3545,Z7593,Z345⟩,⟨(R Z1275 u26 26),Z4582,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1972,Z5269,Z1972,Z1972⟩,⟨Z2705,(R Z6314 u94 94),Z2705,Z2705⟩⟩,⟨⟨Z607,Z3756,(R Z7769 u94 94),Z607⟩,⟨Z1423,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1423,Z1423⟩,⟨Z2175,(R Z5398 u84 84),Z2175,Z2175⟩,⟨Z2857,Z6488,Z2857,Z2857⟩⟩,⟨⟨Z962,(R (R Z3974 u8 8) u72 72),Z962,Z962⟩,⟨Z1603,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1603,Z1603⟩,⟨(R u109 Z2317 109),Z5553,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3079,Z6708,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3315 u120 120) u127 127),Z7408,(R u65 Z118 65)⟩,⟨Z1172,(R Z4292 u84 84),Z1172,Z1172⟩,⟨Z1841,Z5049,Z1841,Z1841⟩,⟨(R u113 Z2556 113),Z5970,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z455,Z3591,Z7648,Z455⟩,⟨(R u90 Z1342 90),Z4684,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2020 u47 47),(R Z5303 u120 120),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2746,(R Z6366 u94 94),Z2746,Z2746⟩⟩,⟨⟨(R u109 Z660 109),Z3799,(R Z7787 u94 94),(R u109 Z660 109)⟩,⟨(R u90 Z1452 90),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5446 u22 22),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u113 Z2937 113),Z6538,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z996,(R (R Z4003 u8 8) u72 72),Z996,Z996⟩,⟨Z1629,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1629,Z1629⟩,⟨(R u45 Z2335 45),Z5578,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3104,Z6798,Z3104,Z3104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3186,(R Z6852 u94 94),(R u1 Z12 1)⟩,⟨Z1070,(R (R Z4028 u8 8) u72 72),Z1070,Z1070⟩,⟨Z1660,(R Z4947 u84 84),Z1660,Z1660⟩,⟨(R Z2483 u80 80),Z5712,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3415,Z7480,(R (R Z193 u72 72) u84 84)⟩,⟨Z1192,Z4400,Z1192,Z1192⟩,⟨Z1881,(R Z5217 u22 22),Z1881,Z1881⟩,⟨Z2626,Z6022,Z2626,Z2626⟩⟩,⟨⟨(R u90 Z505 90),Z3652,Z7683,(R u90 Z505 90)⟩,⟨Z1381,(R (R Z4744 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2055,(R Z5356 u84 84),Z2055,Z2055⟩,⟨(R u63 Z2795 63),Z6420,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u16 Z796 16),Z3843,Z7833,(R u16 Z796 16)⟩,⟨(R Z1515 u94 94),(R (R Z4847 u8 8) u72 72),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2246 43),(R Z5491 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2987 90),(R Z6588 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3265 63),Z6877,Z35⟩,⟨Z1128,Z4068,Z1128,Z1128⟩,⟨Z1748,Z4976,Z1748,Z1748⟩,⟨(R u113 Z2512 113),(R Z5779 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3498,(R Z7538 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4520,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u109 Z1931 109),Z5253,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6164,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z565,Z3710,Z7742,Z565⟩,⟨Z1407,(R (R Z4779 u8 8) u72 72),Z1407,Z1407⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z5382 u84 84),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨Z2845,(R Z6458 u94 94),Z2845,Z2845⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z3876,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1584,(R (R Z4865 u8 8) u72 72),Z1584,Z1584⟩,⟨(R u107 Z2278 107),Z5527,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3047 u127 127),Z6672,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3281,Z7168,Z88⟩,⟨Z1157,(R Z4238 u120 120),Z1157,Z1157⟩,⟨(R u43 Z1792 43),Z5023,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),(R Z5833 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3553,(R Z7602 u94 94),(R Z349 u72 72)⟩,⟨(R u90 Z1281 90),Z4604,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u70 Z1984 70),(R Z5273 u120 120),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2714 113),Z6328,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3761,(R Z7773 u94 94),(R Z614 u80 80)⟩,⟨Z1433,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1433,Z1433⟩,⟨Z2201,(R Z5405 u84 84),Z2201,Z2201⟩,⟨Z2861,(R Z6500 u94 94),Z2861,Z2861⟩⟩,⟨⟨Z982,(R (R Z3983 u8 8) u72 72),Z982,Z982⟩,⟨Z1610,(R (R Z4884 u8 8) u72 72),Z1610,Z1610⟩,⟨(R u109 Z2322 109),Z5560,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3089,(R Z6755 u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3320,Z7429,(R u65 Z128 65)⟩,⟨Z1176,(R (R Z4300 u84 84) u120 120),Z1176,Z1176⟩,⟨Z1853,(R Z5194 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z5980,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3602,(R Z7653 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1349 90),Z4700,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2026,(R Z5308 u120 120),Z2026,Z2026⟩,⟨(R Z2757 u22 22),Z6380,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3811,(R Z7793 u94 94),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1466,(R (R Z4817 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u107 Z2229 107),(R Z5452 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,Z6548,Z2952,Z2952⟩⟩,⟨⟨Z1000,(R (R Z4008 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u16 Z1633 16),Z4925,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 Z2358 109),Z5584,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z6809 u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3207 u94 94),Z6857,(R u65 Z21 65)⟩,⟨Z1077,(R (R Z4032 u8 8) u72 72),Z1077,Z1077⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z4956 u22 22),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2490 49),Z5727,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3433,Z7507,(R u1 Z211 1)⟩,⟨Z1196,Z4410,Z1196,Z1196⟩,⟨Z1885,Z5223,Z1885,Z1885⟩,⟨Z2645,Z6116,Z2645,Z2645⟩⟩,⟨⟨(R u43 Z522 43),Z3671,(R Z7701 u94 94),(R u43 Z522 43)⟩,⟨Z1387,(R (R Z4748 u8 8) u72 72),Z1387,Z1387⟩,⟨Z2063,(R Z5361 u84 84),Z2063,Z2063⟩,⟨(R u63 Z2807 63),Z6432,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3854,Z7841,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z4852 u8 8) u72 72),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2250 43),(R Z5496 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2991 90),(R Z6596 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3269 63),(R Z7086 u94 94),(R u1 Z44 1)⟩,⟨(R u70 Z1137 70),Z4092,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1756,Z4996,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z5784 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3506,Z7556,(R Z321 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4548,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1949,Z5259,Z1949,Z1949⟩,⟨(R (R Z2680 u84 84) u120 120),Z6188,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3718,Z7750,(R u16 Z576 16)⟩,⟨Z1411,(R (R (R (R Z4784 u8 8) u22 22) u72 72) u84 84),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5387 u84 84),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2849,Z6468,Z2849,Z2849⟩⟩,⟨⟨Z936,Z3881,Z936,Z936⟩,⟨Z1589,(R (R Z4870 u8 8) u72 72),Z1589,Z1589⟩,⟨(R u45 Z2307 45),Z5536,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3065,Z6682,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3302,Z7253,(R u1 Z92 1)⟩,⟨Z1161,(R Z4260 u84 84),Z1161,Z1161⟩,⟨Z1807,Z5034,Z1807,Z1807⟩,⟨(R u49 Z2532 49),(R Z5853 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z406,Z3560,Z7623,Z406⟩,⟨(R u90 Z1287 90),Z4628,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u70 Z1989 70),Z5287,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2725 113),Z6340,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z618,Z3767,(R Z7777 u94 94),Z618⟩,⟨(R Z1439 u26 26),(R (R (R Z4803 u8 8) u22 22) u72 72),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2206,(R Z5410 u84 84),Z2206,Z2206⟩,⟨Z2866,Z6514,Z2866,Z2866⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z3989 u8 8) u22 22) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1621 u127 127),(R (R Z4889 u8 8) u72 72),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2326 109),Z5566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3095,Z6781,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3326,(R Z7453 u94 94),(R Z162 u8 8)⟩,⟨Z1180,(R Z4308 u84 84),Z1180,Z1180⟩,⟨Z1862,(R Z5199 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z5992,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3613,(R Z7657 u94 94),(R u78 Z486 78)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4714 u120 120),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2035,(R (R (R Z5323 u22 22) u84 84) u120 120),Z2035,Z2035⟩,⟨Z2769,Z6392,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z732 16),Z3817,Z7803,(R u16 Z732 16)⟩,⟨Z1472,(R (R Z4821 u8 8) u72 72),Z1472,Z1472⟩,⟨(R u107 Z2234 107),(R Z5470 u22 22),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,Z6558,Z2963,Z2963⟩⟩,⟨⟨Z1004,(R (R Z4012 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u16 Z1637 16),Z4931,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5661,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3150 109),Z6824,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3220 63),Z6867,(R u65 Z25 65)⟩,⟨Z1090,(R (R Z4038 u8 8) u72 72),Z1090,Z1090⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z4962 u22 22) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),Z5750,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3465,Z7526,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1200,Z4476,Z1200,Z1200⟩,⟨Z1889,Z5230,Z1889,Z1889⟩,⟨Z2650,Z6132,Z2650,Z2650⟩⟩,⟨⟨(R u107 Z545 107),Z3677,Z7723,(R u107 Z545 107)⟩,⟨Z1393,(R (R Z4770 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2076,(R Z5373 u84 84),Z2076,Z2076⟩,⟨(R Z2836 u120 120),Z6440,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3861,Z7847,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,(R (R Z4856 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u107 Z2270 107),(R Z5501 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6612,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z3273 63),(R Z7128 u94 94),(R u65 Z64 65)⟩,⟨Z1149,(R Z4108 u120 120),Z1149,Z1149⟩,⟨Z1774,Z5000,Z1774,Z1774⟩,⟨(R u113 Z2520 113),Z5802,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z341,Z3522,(R Z7569 u94 94),Z341⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4572,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R Z1965 u6 6),Z5263,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2687 49),Z6300,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3724,Z7762,(R u16 Z584 16)⟩,⟨Z1419,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5393 u84 84) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z6478,Z2853,Z2853⟩⟩,⟨⟨Z957,Z3885,Z957,Z957⟩,⟨Z1593,(R (R Z4874 u8 8) u72 72),Z1593,Z1593⟩,⟨(R u109 Z2313 109),Z5546,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3074,Z6692,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3311 u120 120) u127 127),Z7399,(R u1 Z104 1)⟩,⟨Z1165,(R Z4280 u84 84),Z1165,Z1165⟩,⟨(R u107 Z1827 107),(R Z5043 u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z5866,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3579,(R Z7643 u94 94),(R u1 Z423 1)⟩,⟨(R u90 Z1335 90),Z4644,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2006,(R Z5294 u120 120),Z2006,Z2006⟩,⟨Z2736,Z6352,Z2736,Z2736⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3793,(R Z7782 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1445,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1445,Z1445⟩,⟨(R u43 Z2216 43),(R Z5419 u22 22),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2916,Z6524,Z2916,Z2916⟩⟩,⟨⟨Z992,(R (R Z3994 u8 8) u72 72),Z992,Z992⟩,⟨Z1625,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1625,Z1625⟩,⟨(R u45 Z2330 45),(R Z5573 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3100,Z6788,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3341,(R Z7457 u94 94),(R Z167 u8 8)⟩,⟨Z1184,(R Z4348 u22 22),Z1184,Z1184⟩,⟨Z1869,(R Z5206 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6005,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3620,Z7663,(R u78 Z496 78)⟩,⟨Z1361,(R (R (R Z4735 u8 8) u72 72) u84 84),Z1361,Z1361⟩,⟨Z2046,(R Z5331 u84 84),Z2046,Z2046⟩,⟨(R Z2781 u120 120),Z6402,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z772 u80 80),Z3825,Z7812,(R Z772 u80 80)⟩,⟨Z1490,(R (R Z4838 u8 8) u72 72),Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R Z5481 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2972 u26 26),Z6566,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z1008,(R (R Z4017 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u16 Z1641 16),(R Z4938 u84 84),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5687,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3169,Z6842,Z3169,Z3169⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3181,(R Z6849 u94 94),(R u1 Z4 1)⟩,⟨(R Z1065 u22 22),(R (R Z4023 u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1647,(R Z4944 u84 84),Z1647,Z1647⟩,⟨(R Z2456 u47 47),Z5700,(R Z2456 u47 47),(R Z2456 u47 47)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3385,Z7474,(R (R Z190 u72 72) u84 84)⟩,⟨Z1189,Z4384,Z1189,Z1189⟩,⟨Z1877,(R Z5214 u22 22),Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z6014,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3639,Z7678,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1371,(R (R Z4741 u8 8) u72 72),Z1371,Z1371⟩,⟨Z2051,(R Z5338 u84 84),Z2051,Z2051⟩,⟨(R Z2786 u120 120),(R Z6414 u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z783 16),Z3830,Z7822,(R u16 Z783 16)⟩,⟨Z1507,(R (R Z4844 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u43 Z2243 43),(R Z5486 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2983,(R Z6582 u94 94),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 (R Z3236 u47 47) 63),Z6873,(R u65 Z30 65)⟩,⟨(R u70 Z1124 70),(R (R Z4044 u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4973,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5770 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3493,(R Z7535 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1219,Z4508,Z1219,Z1219⟩,⟨(R u45 Z1904 45),Z5250,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,Z6154,Z2662,Z2662⟩⟩,⟨⟨(R u107 Z556 107),Z3694,(R Z7737 u94 94),(R u107 Z556 107)⟩,⟨Z1399,(R (R Z4776 u8 8) u72 72),Z1399,Z1399⟩,⟨(R (R Z2098 u72 72) u120 120),(R (R Z5378 u84 84) u120 120),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2842,Z6452,Z2842,Z2842⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z3873,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u63 Z1581 63),(R (R Z4862 u8 8) u72 72),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u107 Z2275 107),Z5522,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3035 107),Z6626,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3278,(R Z7142 u94 94),(R u65 Z69 65)⟩,⟨Z1154,Z4216,Z1154,Z1154⟩,⟨Z1782,(R Z5008 u120 120),Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z5829,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z346,Z3546,(R Z7597 u94 94),Z346⟩,⟨(R Z1276 u26 26),Z4584,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u70 Z1973 70),Z5270,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2708 113),(R Z6316 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z611,Z3758,(R Z7770 u94 94),Z611⟩,⟨Z1430,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1430,Z1430⟩,⟨Z2176,(R Z5400 u84 84),Z2176,Z2176⟩,⟨Z2858,Z6492,Z2858,Z2858⟩⟩,⟨⟨Z979,(R (R Z3975 u8 8) u72 72),Z979,Z979⟩,⟨Z1604,(R (R Z4880 u8 8) u72 72),Z1604,Z1604⟩,⟨(R u109 Z2319 109),(R Z5555 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,Z6712,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3316 u120 120),(R Z7414 u94 94),(R u65 Z125 65)⟩,⟨Z1173,(R Z4294 u84 84),Z1173,Z1173⟩,⟨Z1849,(R Z5051 u120 120),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z5972,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z459,Z3598,Z7649,Z459⟩,⟨(R u90 Z1343 90),Z4688,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2021 u47 47),Z5304,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2748,(R Z6368 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u109 Z663 109),Z3800,(R Z7788 u94 94),(R u109 Z663 109)⟩,⟨(R u90 Z1455 90),(R (R Z4814 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2226 107),(R Z5447 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,Z6540,Z2942,Z2942⟩⟩,⟨⟨Z997,(R (R Z4004 u8 8) u72 72),Z997,Z997⟩,⟨Z1630,(R (R Z4901 u8 8) u72 72),Z1630,Z1630⟩,⟨(R u45 Z2337 45),Z5579,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z6800,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3195,(R Z6853 u94 94),(R u1 Z18 1)⟩,⟨Z1071,(R (R Z4029 u8 8) u72 72),Z1071,Z1071⟩,⟨Z1669,(R (R Z4948 u84 84) u120 120),Z1669,Z1669⟩,⟨(R Z2484 u80 80),(R Z5713 u120 120),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z194,Z3417,(R Z7492 u94 94),Z194⟩,⟨Z1193,Z4404,Z1193,Z1193⟩,⟨Z1882,(R (R Z5218 u22 22) u120 120),Z1882,Z1882⟩,⟨Z2628,Z6024,Z2628,Z2628⟩⟩,⟨⟨Z512,Z3653,Z7686,Z512⟩,⟨Z1382,(R (R Z4745 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2057,(R Z5358 u84 84),Z2057,Z2057⟩,⟨(R u63 Z2796 63),Z6422,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z3845,Z7834,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1516 u94 94),(R (R Z4849 u8 8) u72 72),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2247 43),(R Z5492 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2988 90),(R Z6590 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3266 63),Z6879,(R u1 Z38 1)⟩,⟨(R u70 Z1131 70),Z4076,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1749,Z4991,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z5780,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3500,Z7541,(R (R u70 Z296 70) u72 72)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4524,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z1939,(R Z5254 u120 120),Z1939,Z1939⟩,⟨(R (R Z2677 u84 84) u120 120),Z6168,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z567,Z3712,Z7744,Z567⟩,⟨Z1408,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1408,Z1408⟩,⟨Z2102,(R Z5384 u84 84),Z2102,Z2102⟩,⟨Z2846,(R Z6460 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u90 Z926 90),Z3877,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u63 Z1585 63),(R (R Z4866 u8 8) u72 72),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2299 45),Z5529,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3052,Z6674,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3282,(R Z7206 u94 94),(R u1 Z89 1)⟩,⟨Z1158,(R Z4240 u120 120),Z1158,Z1158⟩,⟨(R u43 Z1793 43),(R Z5025 u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2529 49),(R Z5843 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3555,(R Z7604 u94 94),(R Z350 u72 72)⟩,⟨(R u90 Z1283 90),(R Z4608 u120 120),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u70 Z1985 70),Z5280,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2718 113),Z6330,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z615,Z3762,(R Z7774 u94 94),Z615⟩,⟨(R Z1434 u26 26),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2202,(R Z5406 u84 84),Z2202,Z2202⟩,⟨Z2862,Z6504,Z2862,Z2862⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z3984 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1612,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1612,Z1612⟩,⟨(R u109 Z2323 109),Z5561,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3091,Z6758,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3322,(R Z7444 u94 94),(R u65 Z130 65)⟩,⟨Z1177,(R Z4302 u84 84),Z1177,Z1177⟩,⟨Z1856,(R Z5196 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z5984,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3603,(R Z7654 u94 94),(R Z483 u26 26)⟩,⟨(R u90 Z1353 90),Z4704,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2028,(R (R Z5313 u22 22) u84 84),Z2028,Z2028⟩,⟨(R Z2759 u22 22),Z6384,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3813,(R Z7795 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1467,(R (R Z4818 u8 8) u72 72),Z1467,Z1467⟩,⟨(R u107 Z2230 107),(R Z5457 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2957,Z6552,Z2957,Z2957⟩⟩,⟨⟨Z1001,(R (R Z4009 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1634,Z4926,Z1634,Z1634⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5653,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3137 109),Z6812,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3208 u94 94),Z6858,(R u65 Z22 65)⟩,⟨Z1082,(R (R (R Z4034 u8 8) u72 72) u120 120),Z1082,Z1082⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z4958 u22 22),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2491 49),(R Z5743 u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3434,Z7511,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1197,Z4412,Z1197,Z1197⟩,⟨Z1886,Z5224,Z1886,Z1886⟩,⟨Z2646,Z6118,Z2646,Z2646⟩⟩,⟨⟨(R u43 Z531 43),Z3672,(R Z7704 u94 94),(R u43 Z531 43)⟩,⟨Z1388,(R (R Z4749 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2066,(R Z5363 u84 84),Z2066,Z2066⟩,⟨Z2810,Z6434,Z2810,Z2810⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3858,Z7843,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z4853 u8 8) u72 72),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u43 Z2251 43),(R Z5497 u22 22),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2992 90),(R Z6597 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3270 63),(R Z7098 u94 94),(R u1 Z45 1)⟩,⟨(R u70 Z1140 70),Z4100,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1768,Z4997,Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z5786,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3517,Z7557,(R Z323 u8 8)⟩,⟨(R (R Z1249 u84 84) u120 120),Z4556,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1955,Z5260,Z1955,Z1955⟩,⟨Z2681,Z6204,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z577 16),Z3719,Z7754,(R u16 Z577 16)⟩,⟨Z1412,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5388 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,Z6470,Z2850,Z2850⟩⟩,⟨⟨Z941,Z3882,Z941,Z941⟩,⟨(R u63 Z1590 63),(R (R Z4871 u8 8) u72 72),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u45 Z2309 45),Z5537,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3067,Z6684,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3303,(R Z7257 u94 94),(R u1 Z100 1)⟩,⟨Z1162,(R Z4270 u84 84),Z1162,Z1162⟩,⟨(R u107 Z1815 107),Z5036,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z5854,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3572,Z7631,(R u1 Z408 1)⟩,⟨(R u90 Z1290 90),Z4632,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z1990,(R Z5288 u120 120),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z6344,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3769,(R Z7778 u94 94),(R u45 Z634 45)⟩,⟨(R u90 Z1440 90),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2212 43),(R (R Z5412 u84 84) u120 120),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2893,Z6516,Z2893,Z2893⟩⟩,⟨⟨Z988,(R (R (R Z3990 u8 8) u22 22) u72 72),Z988,Z988⟩,⟨(R Z1622 u127 127),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 Z2327 109),Z5569,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3096,(R Z6784 u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3327,(R Z7454 u94 94),(R Z164 u8 8)⟩,⟨Z1181,(R Z4340 u22 22),Z1181,Z1181⟩,⟨Z1863,(R Z5203 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R Z5994 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3614,(R Z7658 u94 94),(R u90 Z488 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4716 u120 120),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2038,(R (R Z5324 u22 22) u84 84),Z2038,Z2038⟩,⟨Z2777,Z6394,Z2777,Z2777⟩⟩,⟨⟨(R Z750 u47 47),Z3818,Z7807,(R Z750 u47 47)⟩,⟨Z1474,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1474,Z1474⟩,⟨(R u107 Z2235 107),(R (R Z5477 u22 22) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2968 u26 26),Z6560,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z1005,(R (R Z4014 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1638,Z4932,Z1638,Z1638⟩,⟨(R u109 Z2363 109),Z5667,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3151 109),(R Z6830 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3229 63),Z6869,(R u65 Z26 65)⟩,⟨Z1091,(R (R Z4039 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4963 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),(R Z5757 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3473,(R Z7531 u94 94),(R u65 Z232 65)⟩,⟨Z1201,Z4484,Z1201,Z1201⟩,⟨Z1890,(R Z5231 u120 120),Z1890,Z1890⟩,⟨Z2651,(R Z6134 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z547 107),Z3680,(R Z7733 u94 94),(R u107 Z547 107)⟩,⟨Z1394,(R (R Z4772 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2077,(R Z5374 u84 84),Z2077,Z2077⟩,⟨(R (R Z2837 u120 120) u127 127),Z6442,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3862,Z7848,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,(R (R Z4857 u8 8) u72 72),Z1573,Z1573⟩,⟨(R u107 Z2271 107),(R (R Z5503 u22 22) u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),Z6614,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3274 63),(R Z7137 u94 94),(R u65 Z65 65)⟩,⟨Z1150,Z4112,Z1150,Z1150⟩,⟨Z1778,Z5002,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z5807 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z342,Z3524,Z7577,Z342⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4574 u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R Z1966 u6 6),(R Z5264 u120 120),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2688 49),Z6304,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z589,Z3733,Z7763,Z589⟩,⟨Z1420,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1420,Z1420⟩,⟨Z2155,(R Z5394 u84 84),Z2155,Z2155⟩,⟨Z2854,Z6480,Z2854,Z2854⟩⟩,⟨⟨Z958,Z3886,Z958,Z958⟩,⟨Z1599,(R (R Z4876 u8 8) u72 72),Z1599,Z1599⟩,⟨(R u109 Z2314 109),Z5548,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3075,Z6694,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3312 u120 120) u127 127),(R Z7402 u94 94),(R u65 Z115 65)⟩,⟨Z1166,(R Z4282 u84 84),Z1166,Z1166⟩,⟨(R u107 Z1828 107),Z5044,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R Z5869 u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3582,Z7644,(R u65 Z434 65)⟩,⟨(R u90 Z1336 90),Z4656,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2015,Z5298,Z2015,Z2015⟩,⟨Z2737,Z6354,Z2737,Z2737⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3794,(R Z7783 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1446,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1446,Z1446⟩,⟨(R u43 Z2222 43),(R Z5420 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),Z6532,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z993,(R (R Z3995 u8 8) u72 72),Z993,Z993⟩,⟨Z1626,(R (R Z4895 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u45 Z2331 45),Z5574,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3101,Z6790,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z176,Z3351,(R Z7458 u94 94),Z176⟩,⟨Z1185,(R Z4352 u22 22),Z1185,Z1185⟩,⟨Z1870,(R Z5208 u22 22),Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6006,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3632,Z7665,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1362,(R (R (R Z4736 u8 8) u22 22) u72 72),Z1362,Z1362⟩,⟨Z2047,(R Z5333 u84 84),Z2047,Z2047⟩,⟨(R Z2782 u120 120),Z6404,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z773 u80 80),Z3826,Z7813,(R Z773 u80 80)⟩,⟨Z1503,(R (R Z4839 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u107 Z2239 107),(R Z5482 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2973,Z6568,Z2973,Z2973⟩⟩,⟨⟨Z1009,(R (R Z4018 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u16 Z1642 16),(R Z4940 u84 84),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5693,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3171,Z6843,Z3171,Z3171⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3182,(R Z6850 u94 94),(R u1 Z8 1)⟩,⟨(R Z1067 u22 22),(R (R Z4024 u8 8) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1656,(R Z4945 u84 84),Z1656,Z1656⟩,⟨Z2478,Z5708,Z2478,Z2478⟩⟩,⟨⟨(R Z191 u84 84),Z3388,Z7478,(R Z191 u84 84)⟩,⟨Z1190,Z4392,Z1190,Z1190⟩,⟨Z1879,(R Z5215 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z6016,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3641,Z7679,(R u78 Z503 78)⟩,⟨Z1374,(R (R Z4742 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2052,(R Z5352 u84 84),Z2052,Z2052⟩,⟨Z2787,(R Z6416 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z784 16),Z3833,Z7826,(R u16 Z784 16)⟩,⟨(R Z1513 u94 94),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2244 43),(R Z5488 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2984,(R Z6584 u94 94),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 (R Z3237 u47 47) 63),Z6874,(R u65 Z32 65)⟩,⟨Z1125,Z4056,Z1125,Z1125⟩,⟨Z1731,Z4974,Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z5771,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3495,(R Z7536 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4514,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u109 Z1918 109),Z5251,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,Z6156,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z557 107),Z3707,(R Z7738 u94 94),(R u107 Z557 107)⟩,⟨Z1400,(R (R Z4777 u8 8) u72 72),Z1400,Z1400⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z5379 u84 84),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨Z2843,Z6454,Z2843,Z2843⟩⟩,⟨⟨(R Z906 u22 22),Z3874,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u63 Z1582 63),(R (R Z4863 u8 8) u72 72),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u107 Z2276 107),Z5523,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3041 107),Z6628,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3279,(R Z7144 u94 94),(R u65 Z70 65)⟩,⟨Z1155,Z4234,Z1155,Z1155⟩,⟨Z1784,Z5016,Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z5830,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3547,(R Z7600 u94 94),(R Z347 u72 72)⟩,⟨(R Z1278 u26 26),Z4592,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u70 Z1979 70),Z5271,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2712 113),Z6320,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3759,(R Z7771 u94 94),(R Z612 u80 80)⟩,⟨Z1431,(R (R (R (R Z4795 u8 8) u72 72) u84 84) u120 120),Z1431,Z1431⟩,⟨Z2177,(R Z5403 u84 84),Z2177,Z2177⟩,⟨Z2859,Z6494,Z2859,Z2859⟩⟩,⟨⟨Z980,(R (R Z3976 u8 8) u72 72),Z980,Z980⟩,⟨Z1606,(R (R Z4881 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u109 Z2320 109),Z5556,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3083,(R Z6739 u94 94),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,(R Z7425 u94 94),(R u65 Z126 65)⟩,⟨Z1174,(R Z4296 u84 84),Z1174,Z1174⟩,⟨Z1850,(R Z5052 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z5976,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z463,Z3599,Z7651,Z463⟩,⟨(R u90 Z1347 90),(R Z4694 u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2022 u47 47),Z5305,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2751,Z6372,Z2751,Z2751⟩⟩,⟨⟨(R u109 Z664 109),Z3806,(R Z7790 u94 94),(R u109 Z664 109)⟩,⟨Z1458,(R (R Z4815 u8 8) u72 72),Z1458,Z1458⟩,⟨(R u107 Z2227 107),(R (R Z5450 u22 22) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,Z6544,Z2946,Z2946⟩⟩,⟨⟨Z998,(R (R Z4006 u8 8) u72 72),Z998,Z998⟩,⟨(R u16 Z1631 16),(R Z4921 u84 84),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 Z2356 109),(R Z5581 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z6801,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3201,(R Z6854 u94 94),(R u65 Z19 65)⟩,⟨Z1072,(R (R Z4030 u8 8) u72 72),Z1072,Z1072⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z4949 u84 84),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R Z2485 u80 80),Z5714,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3418,(R Z7503 u94 94),(R u1 Z206 1)⟩,⟨Z1194,(R Z4406 u120 120),Z1194,Z1194⟩,⟨Z1883,(R Z5219 u22 22),Z1883,Z1883⟩,⟨Z2633,Z6028,Z2633,Z2633⟩⟩,⟨⟨(R u43 Z519 43),Z3654,Z7687,(R u43 Z519 43)⟩,⟨Z1383,(R (R Z4746 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2060,(R (R Z5359 u84 84) u120 120),Z2060,Z2060⟩,⟨Z2797,Z6426,Z2797,Z2797⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z3847,Z7836,(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1517 u94 94),(R (R Z4850 u8 8) u72 72),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2248 43),(R Z5494 u22 22),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2989,(R Z6592 u94 94),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3267 63),Z6883,(R u1 Z39 1)⟩,⟨(R u70 Z1133 70),Z4080,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1754,Z4992,Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z5781,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3501,Z7545,Z300⟩,⟨(R (R Z1227 u8 8) u22 22),Z4536,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z1943,Z5256,Z1943,Z1943⟩,⟨(R Z2678 u84 84),Z6180,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z568,Z3713,Z7747,Z568⟩,⟨Z1409,(R (R Z4781 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5385 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z6464,Z2847,Z2847⟩⟩,⟨⟨(R u90 Z927 90),Z3878,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u63 Z1587 63),(R (R Z4868 u8 8) u72 72),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u45 Z2300 45),Z5530,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3061,Z6676,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3283,(R Z7229 u94 94),(R u1 Z90 1)⟩,⟨Z1159,Z4246,Z1159,Z1159⟩,⟨(R u43 Z1801 43),Z5031,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2530 49),(R Z5847 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z351 u72 72),Z3557,Z7608,(R Z351 u72 72)⟩,⟨(R u90 Z1284 90),Z4616,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u70 Z1987 70),(R Z5281 u120 120),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2719 113),Z6332,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3763,(R Z7775 u94 94),(R Z616 u80 80)⟩,⟨(R Z1435 u26 26),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2203,(R (R Z5408 u84 84) u120 120),Z2203,Z2203⟩,⟨Z2864,Z6506,Z2864,Z2864⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z3986 u8 8) u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1615,(R (R Z4886 u8 8) u72 72),Z1615,Z1615⟩,⟨(R u109 Z2324 109),Z5563,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3092,Z6760,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z141,Z3324,Z7448,Z141⟩,⟨Z1178,(R Z4304 u84 84),Z1178,Z1178⟩,⟨Z1858,(R Z5197 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z5986,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3604,(R Z7655 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4710 u120 120),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2029,(R (R Z5316 u22 22) u84 84),Z2029,Z2029⟩,⟨(R Z2760 u22 22),Z6386,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z724,Z3814,(R Z7796 u94 94),Z724⟩,⟨Z1468,(R (R Z4819 u8 8) u72 72),Z1468,Z1468⟩,⟨(R u107 Z2232 107),(R (R Z5460 u22 22) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,Z6554,Z2958,Z2958⟩⟩,⟨⟨Z1002,(R (R Z4010 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u16 Z1635 16),Z4928,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u109 Z2360 109),Z5657,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3139 109),(R Z6820 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3209 u94 94),Z6863,(R u65 Z23 65)⟩,⟨Z1083,(R (R (R Z4035 u8 8) u72 72) u120 120),Z1083,Z1083⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z4959 u22 22),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2495 49),Z5744,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3460,(R Z7513 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1198,Z4416,Z1198,Z1198⟩,⟨Z1887,Z5225,Z1887,Z1887⟩,⟨Z2647,Z6120,Z2647,Z2647⟩⟩,⟨⟨(R u43 Z532 43),Z3674,Z7708,(R u43 Z532 43)⟩,⟨Z1391,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1391,Z1391⟩,⟨(R Z2074 u8 8),(R Z5367 u84 84),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R (R Z2834 u120 120) u127 127),Z6436,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3859,Z7844,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z4854 u8 8) u72 72),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2252 43),(R (R Z5499 u22 22) u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2993,(R Z6598 u94 94),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z3271 63),(R Z7109 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1143 u94 94),Z4104,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1771,(R Z4998 u120 120),Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R Z5792 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z326,Z3519,Z7558,Z326⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4560,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1960,Z5261,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z6296,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z579,Z3721,Z7758,Z579⟩,⟨Z1413,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5391 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2851,Z6472,Z2851,Z2851⟩⟩,⟨⟨Z944,Z3883,Z944,Z944⟩,⟨(R u63 Z1591 63),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u45 Z2311 45),Z5539,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3070,Z6688,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3306,(R Z7264 u94 94),(R u1 Z101 1)⟩,⟨Z1163,(R Z4276 u84 84),Z1163,Z1163⟩,⟨(R u107 Z1818 107),(R Z5038 u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z5863 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3574,(R Z7634 u94 94),(R u1 Z411 1)⟩,⟨Z1293,(R Z4636 u120 120),Z1293,Z1293⟩,⟨Z1996,Z5289,Z1996,Z1996⟩,⟨Z2731,Z6348,Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3773,(R Z7779 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1442 90),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2213 43),(R (R Z5413 u84 84) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2898 49),Z6518,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z990,(R (R (R Z3991 u8 8) u22 22) u72 72),Z990,Z990⟩,⟨(R Z1623 u127 127),(R (R Z4891 u8 8) u72 72),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 Z2328 109),Z5570,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3098,Z6785,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z165,Z3328,(R Z7455 u94 94),Z165⟩,⟨Z1182,(R Z4342 u22 22),Z1182,Z1182⟩,⟨Z1864,(R (R Z5204 u84 84) u120 120),Z1864,Z1864⟩,⟨(R u49 Z2590 49),(R Z5996 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3616,(R Z7659 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4724,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2043,(R Z5328 u84 84),Z2043,Z2043⟩,⟨Z2778,Z6396,Z2778,Z2778⟩⟩,⟨⟨Z764,Z3821,Z7808,Z764⟩,⟨Z1475,(R (R Z4823 u8 8) u72 72),Z1475,Z1475⟩,⟨(R u107 Z2236 107),(R Z5478 u22 22),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2970 u26 26),Z6562,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1006,(R (R Z4015 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u16 Z1639 16),(R Z4933 u120 120),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5668 u120 120),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3153 u127 127),Z6833,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 (R Z3232 u47 47) 63),Z6870,(R u65 Z27 65)⟩,⟨Z1093,(R (R Z4040 u8 8) u72 72),Z1093,Z1093⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4964 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),Z5763,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3488,(R Z7532 u94 94),(R u65 Z233 65)⟩,⟨Z1206,Z4492,Z1206,Z1206⟩,⟨(R u45 Z1892 45),Z5233,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2652,(R Z6136 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u107 Z548 107),Z3682,(R Z7734 u94 94),(R u107 Z548 107)⟩,⟨Z1395,(R (R Z4773 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2080,(R Z5375 u84 84),Z2080,Z2080⟩,⟨(R (R Z2838 u120 120) u127 127),Z6446,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3863,Z7849,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1575,(R (R Z4859 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u107 Z2272 107),(R (R Z5504 u22 22) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6616,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3275,(R Z7138 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1151,Z4116,Z1151,Z1151⟩,⟨Z1779,Z5004,Z1779,Z1779⟩,⟨Z2522,(R Z5811 u120 120),Z2522,Z2522⟩⟩,⟨⟨Z343,Z3525,Z7584,Z343⟩,⟨Z1254,(R Z4576 u120 120),Z1254,Z1254⟩,⟨(R Z1967 u6 6),Z5266,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2694 49),Z6308,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z599,Z3735,Z7764,Z599⟩,⟨Z1421,(R (R (R Z4791 u8 8) u72 72) u84 84),Z1421,Z1421⟩,⟨Z2169,(R Z5395 u84 84),Z2169,Z2169⟩,⟨Z2855,Z6484,Z2855,Z2855⟩⟩,⟨⟨Z959,(R (R Z3895 u8 8) u72 72),Z959,Z959⟩,⟨Z1600,(R (R Z4877 u8 8) u72 72),Z1600,Z1600⟩,⟨(R u109 Z2315 109),Z5549,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3077,Z6696,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3313 u127 127),Z7403,(R u65 Z116 65)⟩,⟨Z1167,(R Z4284 u84 84),Z1167,Z1167⟩,⟨Z1837,(R Z5047 u120 120),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z5898,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3585,Z7645,(R u65 Z440 65)⟩,⟨(R u90 Z1337 90),Z4676,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2017 u47 47),(R Z5299 u120 120),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2742,Z6356,Z2742,Z2742⟩⟩,⟨⟨(R u109 Z657 109),Z3795,(R Z7784 u94 94),(R u109 Z657 109)⟩,⟨Z1449,(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),Z1449,Z1449⟩,⟨(R u43 Z2223 43),(R Z5443 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z6534 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z994,(R (R Z3996 u8 8) u72 72),Z994,Z994⟩,⟨Z1627,(R (R Z4896 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u45 Z2332 45),Z5575,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3102,Z6794,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z182,Z3357,(R Z7460 u94 94),Z182⟩,⟨Z1186,(R (R Z4354 u22 22) u120 120),Z1186,Z1186⟩,⟨Z1873,(R Z5210 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6008,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3633,Z7666,(R u78 Z498 78)⟩,⟨Z1365,(R (R Z4737 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2048,(R Z5335 u84 84),Z2048,Z2048⟩,⟨(R Z2783 u120 120),Z6406,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z774 u80 80),Z3827,Z7816,(R Z774 u80 80)⟩,⟨Z1504,(R (R Z4841 u8 8) u72 72),Z1504,Z1504⟩,⟨(R u107 Z2240 107),(R Z5483 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2976 90),(R Z6572 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z1042,(R (R Z4019 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1643,(R Z4941 u84 84),Z1643,Z1643⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5694 u120 120),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3173,Z6844,Z3173,Z3173⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3185,(R Z6851 u94 94),(R u1 Z9 1)⟩,⟨Z1068,(R (R Z4026 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1658,(R Z4946 u84 84),Z1658,Z1658⟩,⟨Z2482,Z5711,Z2482,Z2482⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3412,Z7479,(R (R Z192 u72 72) u84 84)⟩,⟨Z1191,Z4398,Z1191,Z1191⟩,⟨Z1880,(R Z5216 u22 22),Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z6020,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3649,Z7682,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1377,(R (R Z4743 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2054,(R Z5353 u84 84),Z2054,Z2054⟩,⟨(R u63 Z2789 63),Z6418,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u16 Z787 16),Z3842,Z7832,(R u16 Z787 16)⟩,⟨(R Z1514 u94 94),(R (R Z4846 u8 8) u72 72),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z5490 u22 22) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2985 90),(R Z6586 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3264,Z6875,(R u65 Z34 65)⟩,⟨(R u70 Z1127 70),(R Z4064 u22 22),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1742,(R Z4975 u120 120),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z5772,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3496,(R Z7537 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1223 u22 22),Z4516,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u109 Z1930 109),Z5252,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u120 120),Z6160,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),Z3708,(R Z7740 u94 94),(R u107 Z558 107)⟩,⟨Z1401,(R (R Z4778 u8 8) u72 72),Z1401,Z1401⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z5380 u84 84),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2844,Z6456,Z2844,Z2844⟩⟩,⟨⟨(R Z907 u26 26),Z3875,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1583,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1583,Z1583⟩,⟨(R u107 Z2277 107),Z5526,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3045 107),Z6662,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3280,Z7163,(R u65 Z71 65)⟩,⟨Z1156,Z4236,Z1156,Z1156⟩,⟨(R u43 Z1789 43),Z5019,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z5832 u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3551,(R Z7601 u94 94),(R Z348 u72 72)⟩,⟨(R Z1279 u26 26),Z4600,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u70 Z1982 70),Z5272,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2713 113),Z6324,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3760,(R Z7772 u94 94),(R Z613 u80 80)⟩,⟨Z1432,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1432,Z1432⟩,⟨Z2178,(R (R Z5404 u84 84) u120 120),Z2178,Z2178⟩,⟨Z2860,Z6496,Z2860,Z2860⟩⟩,⟨⟨Z981,(R (R Z3982 u8 8) u72 72),Z981,Z981⟩,⟨Z1609,(R (R Z4883 u8 8) u72 72),Z1609,Z1609⟩,⟨(R u109 Z2321 109),Z5557,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3087,Z6742,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,Z7426,(R u65 Z127 65)⟩,⟨Z1175,(R (R Z4298 u84 84) u120 120),Z1175,Z1175⟩,⟨Z1851,Z5054,Z1851,Z1851⟩,⟨Z2575,Z5978,Z2575,Z2575⟩⟩,⟨⟨Z474,Z3601,(R Z7652 u94 94),Z474⟩,⟨(R u90 Z1348 90),(R Z4696 u120 120),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2025,(R Z5307 u120 120),Z2025,Z2025⟩,⟨(R Z2756 u22 22),Z6378,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3810,(R Z7791 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1464 u84 84),(R (R Z4816 u8 8) u72 72),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2228 107),(R Z5451 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2949,Z6546,Z2949,Z2949⟩⟩,⟨⟨Z999,(R (R Z4007 u8 8) u72 72),Z999,Z999⟩,⟨Z1632,(R Z4922 u22 22),Z1632,Z1632⟩,⟨(R u109 Z2357 109),(R Z5582 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3115 45),Z6803,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u94 94),(R Z6855 u94 94),(R u65 Z20 65)⟩,⟨Z1076,(R (R Z4031 u8 8) u72 72),Z1076,Z1076⟩,⟨(R Z1673 u94 94),(R Z4955 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2486 u80 80),Z5715,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z207 1),Z3432,Z7504,(R u1 Z207 1)⟩,⟨Z1195,(R Z4408 u120 120),Z1195,Z1195⟩,⟨Z1884,(R Z5220 u22 22),Z1884,Z1884⟩,⟨Z2639,Z6112,Z2639,Z2639⟩⟩,⟨⟨(R u43 Z521 43),Z3656,Z7693,(R u43 Z521 43)⟩,⟨Z1385,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1385,Z1385⟩,⟨Z2061,(R Z5360 u84 84),Z2061,Z2061⟩,⟨(R u63 Z2801 63),Z6430,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3848,Z7837,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1523,(R (R Z4851 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u43 Z2249 43),(R (R Z5495 u22 22) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2990 90),(R Z6594 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3268 63),(R Z7073 u94 94),(R u1 Z43 1)⟩,⟨Z1134,Z4084,Z1134,Z1134⟩,⟨Z1755,Z4994,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z5783 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z3505,Z7552,Z320⟩,⟨Z1229,(R Z4540 u120 120),Z1229,Z1229⟩,⟨Z1944,Z5258,Z1944,Z1944⟩,⟨(R (R Z2679 u84 84) u120 120),Z6182,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z571 16),Z3716,Z7749,(R u16 Z571 16)⟩,⟨Z1410,(R (R Z4782 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5386 u84 84) u120 120),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2848,Z6466,Z2848,Z2848⟩⟩,⟨⟨(R Z932 u84 84),Z3880,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u63 Z1588 63),(R (R Z4869 u8 8) u72 72),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u45 Z2306 45),Z5532,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3063,Z6680,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3284,Z7230,(R u1 Z91 1)⟩,⟨Z1160,Z4248,Z1160,Z1160⟩,⟨(R u43 Z1802 43),(R Z5032 u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2531 49),(R Z5848 u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z352,Z3559,Z7622,Z352⟩,⟨(R u90 Z1286 90),Z4626,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u70 Z1988 70),Z5282,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2720 113),Z6336,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3765,(R Z7776 u94 94),(R Z617 u80 80)⟩,⟨(R Z1436 u26 26),(R (R (R Z4802 u8 8) u22 22) u72 72),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2204,(R Z5409 u84 84),Z2204,Z2204⟩,⟨Z2865,Z6510,Z2865,Z2865⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z3988 u8 8) u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1620 u127 127),(R (R Z4887 u8 8) u72 72),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u109 Z2325 109),Z5564,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z6779,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z161,Z3325,Z7449,Z161⟩,⟨Z1179,(R Z4306 u84 84),Z1179,Z1179⟩,⟨Z1859,(R Z5198 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z5988,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3608,(R Z7656 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4712 u120 120),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2032,(R (R Z5317 u22 22) u84 84),Z2032,Z2032⟩,⟨Z2768,Z6388,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z726 16),Z3816,Z7798,(R u16 Z726 16)⟩,⟨Z1471,(R (R Z4820 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u107 Z2233 107),(R Z5461 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,Z6556,Z2960,Z2960⟩⟩,⟨⟨Z1003,(R (R Z4011 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1636,Z4929,Z1636,Z1636⟩,⟨(R u109 Z2361 109),Z5658,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3141 109),Z6823,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3210 u94 94),Z6864,(R u65 Z24 65)⟩,⟨Z1089,(R (R (R Z4036 u8 8) u72 72) u120 120),Z1089,Z1089⟩,⟨Z1678,(R Z4961 u22 22),Z1678,Z1678⟩,⟨(R u49 Z2496 49),Z5745,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3464,(R Z7522 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1199,Z4472,Z1199,Z1199⟩,⟨Z1888,Z5228,Z1888,Z1888⟩,⟨Z2648,Z6124,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z542 107),Z3675,Z7722,(R u107 Z542 107)⟩,⟨Z1392,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1392,Z1392⟩,⟨(R Z2075 u8 8),(R Z5371 u84 84),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6438,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3860,Z7845,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z4855 u8 8) u72 72) u120 120),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2269 107),(R Z5500 u22 22),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,(R Z6600 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3272 63),Z7117,(R u65 Z63 65)⟩,⟨Z1148,(R Z4106 u120 120),Z1148,Z1148⟩,⟨Z1772,Z4999,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z5793,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3521,Z7565,Z340⟩,⟨(R (R Z1251 u72 72) u120 120),Z4568,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1964,Z5262,Z1964,Z1964⟩,⟨(R u49 Z2686 49),Z6298,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3722,Z7759,(R u16 Z582 16)⟩,⟨Z1418,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5392 u84 84),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z6476,Z2852,Z2852⟩⟩,⟨⟨Z945,Z3884,Z945,Z945⟩,⟨(R u63 Z1592 63),(R (R Z4873 u8 8) u72 72),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R (R u45 Z2312 45) u47 47),Z5544,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3073,Z6690,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3309,Z7289,(R u1 Z102 1)⟩,⟨Z1164,(R Z4278 u84 84),Z1164,Z1164⟩,⟨(R u107 Z1819 107),Z5042,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z5864 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3575,Z7635,(R u1 Z414 1)⟩,⟨Z1306,Z4640,Z1306,Z1306⟩,⟨Z2003,Z5293,Z2003,Z2003⟩,⟨Z2734,Z6350,Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3774,(R Z7781 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1443 90),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2214 43),(R Z5415 u84 84),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),Z6520,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z991,(R (R (R Z3992 u8 8) u22 22) u72 72),Z991,Z991⟩,⟨(R Z1624 u127 127),(R (R Z4892 u8 8) u72 72),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2329,Z5572,Z2329,Z2329⟩,⟨Z3099,Z6787,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3333,(R Z7456 u94 94),(R Z166 u8 8)⟩,⟨Z1183,(R Z4344 u22 22),Z1183,Z1183⟩,⟨Z1866,(R Z5205 u84 84),Z1866,Z1866⟩,⟨(R u49 Z2591 49),Z6000,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3619,Z7660,(R u78 Z492 78)⟩,⟨Z1360,(R (R Z4734 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2044,(R Z5330 u84 84),Z2044,Z2044⟩,⟨Z2780,Z6400,Z2780,Z2780⟩⟩,⟨⟨Z767,Z3823,Z7811,Z767⟩,⟨Z1477,(R (R Z4824 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u107 Z2237 107),(R Z5479 u22 22),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2971 u26 26),Z6564,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1007,(R (R Z4016 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1640,Z4935,Z1640,Z1640⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5682,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3158,(R Z6839 u94 94),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 (R Z3234 u47 47) 63),Z6871,(R u65 Z28 65)⟩,⟨Z1094,(R (R Z4042 u8 8) u72 72),Z1094,Z1094⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4968,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5764 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3489,(R Z7533 u94 94),(R u65 Z239 65)⟩,⟨Z1208,Z4496,Z1208,Z1208⟩,⟨(R u45 Z1898 45),Z5247,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2653,Z6140,Z2653,Z2653⟩⟩,⟨⟨(R u107 Z551 107),Z3683,(R Z7735 u94 94),(R u107 Z551 107)⟩,⟨Z1397,(R (R Z4774 u8 8) u72 72),Z1397,Z1397⟩,⟨Z2086,(R Z5376 u84 84),Z2086,Z2086⟩,⟨(R Z2839 u127 127),Z6448,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z883,Z3866,Z7851,Z883⟩,⟨(R u63 Z1576 63),(R (R Z4860 u8 8) u72 72),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u107 Z2273 107),(R Z5506 u22 22),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3028 107),Z6620,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3276,(R Z7140 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1152,Z4206,Z1152,Z1152⟩,⟨Z1780,Z5006,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z5812 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z344,Z3540,(R Z7588 u94 94),Z344⟩,⟨Z1267,Z4580,Z1267,Z1267⟩,⟨(R Z1969 u6 6),Z5268,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2700 49),Z6312,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z605,Z3739,Z7765,Z605⟩,⟨Z1422,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1422,Z1422⟩,⟨Z2174,(R Z5397 u84 84),Z2174,Z2174⟩,⟨Z2856,Z6486,Z2856,Z2856⟩⟩,⟨⟨Z960,Z3954,Z960,Z960⟩,⟨Z1601,(R (R Z4878 u8 8) u72 72),Z1601,Z1601⟩,⟨(R u109 Z2316 109),Z5551,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3078,Z6700,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3314 u120 120) u127 127),Z7406,(R u65 Z117 65)⟩,⟨Z1168,(R Z4290 u84 84),Z1168,Z1168⟩,⟨Z1840,Z5048,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z5960,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3586,Z7646,(R u65 Z449 65)⟩,⟨(R u90 Z1341 90),(R Z4680 u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2018 u47 47),Z5300,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2745,Z6364,Z2745,Z2745⟩⟩,⟨⟨(R u109 Z659 109),Z3797,(R Z7786 u94 94),(R u109 Z659 109)⟩,⟨(R u90 Z1451 90),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2224 43),(R Z5444 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R Z6536 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z995,(R (R Z4002 u8 8) u72 72),Z995,Z995⟩,⟨(R u16 Z1628 16),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 Z2334 45),(R Z5577 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3103,(R Z6797 u94 94),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3359,Z7463,(R (R Z188 u72 72) u84 84)⟩,⟨Z1187,(R (R Z4356 u22 22) u120 120),Z1187,Z1187⟩,⟨Z1875,(R Z5211 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6010,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3635,Z7673,(R u90 Z499 90)⟩,⟨Z1368,(R (R Z4739 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2049,(R (R Z5336 u84 84) u120 120),Z2049,Z2049⟩,⟨(R Z2784 u120 120),Z6410,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z775 u80 80),Z3828,Z7818,(R Z775 u80 80)⟩,⟨Z1505,(R (R Z4842 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u107 Z2241 107),(R (R Z5484 u22 22) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2979 90),(R Z6574 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z4020 u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u16 Z1644 16),(R Z4942 u84 84),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2435,(R Z5698 u120 120),Z2435,Z2435⟩,⟨Z3176,Z6847,Z3176,Z3176⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41983 ok41983)
