import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 352291) (lf 954846689523826712) (lf 352291) (lf 352291)) (node (lf 1116998273120780440) (lf 123158187999296) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321745) (lf 828760198708920370) (lf 6510321745) (lf 6510321745))) (node (node (lf 84122371432583) (lf 107212987383838) (lf 84122371432583) (lf 84122371432583)) (node (lf 94569476931722) (lf 7527136360068471586846) (lf 94569476931722) (lf 94569476931722)) (node (lf 97926681115943859833552900) (lf 6272631650169745866760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803273) (lf 1071946878650515492) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44533509398543) (lf 12886237248) (lf 44533509398543) (lf 44533509398543)) (node (lf 96218744414351) (lf 15033172008) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 87970326347788) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 8560226095687728234544) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 918813493921480720) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339638579221) (lf 13690830900) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906966672) (lf 8560145012202737745934) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 9150449835259330035736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244535) (lf 8265069198701746569292) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892581) (lf 1071961175657136190) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 900827139401121836) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 9150666011339979096094) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512007) (lf 8560036922513145774088) (lf 13490512007) (lf 13490512007)) (node (lf 62129856700463) (lf 855775192826740774) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059465) (lf 13825761358) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189333009) (lf 136350985551916) (lf 26941189333009) (lf 26941189333009)) (node (lf 114363102445710) (lf 8560054939110678544396) (lf 114363102445710) (lf 114363102445710)) (node (lf 1121531562716496056) (lf 8560145031993947045938) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 119307817394313) (lf 8855337954478412857360) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104730989123407757334) (lf 116560447045686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 7674584206371291693076) (lf 729111) (lf 729111)) (lf 3326257))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 105565935550638) (lf 9150593983432754987092) (lf 105565935550638) (lf 105565935550638)) (node (lf 15638241445) (lf 765702103854563364) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758734477) (lf 112161125400628) (lf 13758734477) (lf 13758734477)) (node (lf 1433647) (lf 123151745187880) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 7674647250169005228040) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584211053) (lf 801734199408476202) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 7084234350616960499728) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 9150485876150976970798) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418185) (lf 1044912086612508684) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293449) (lf 882809985133166652) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399830) (lf 9150666003643397701648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9076653869361651925158) (lf 13422362682) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1044916484390223892) (lf 8120901717) (lf 8120901717)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 1080953530431176720) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061833) (lf 6715398556030482104350) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691389105) (lf 639585917903945736) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 8781478931584518651940) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955787) (lf 107215269134394) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770711055) (lf 1116998268757737512) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 7674728314962298044424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192074449) (lf 8781695107665167712298) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080579607) (lf 900799095143464976) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497320592) (lf 1116992771199516724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353743) (lf 765690009226657806) (lf 132506252353743) (lf 132506252353743)) (node (lf 3424537) (lf 8560172060188781084734) (lf 3424537) (lf 3424537))) (node (node (lf 88521357598865) (lf 864774695634141208) (lf 88521357598865) (lf 88521357598865)) (node (lf 66524816023605) (lf 8855337980866691924032) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564270233) (lf 828753601639153702) (lf 14564270233) (lf 14564270233)) (lf 3457357)))) (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 7084369463003828371480) (lf 1400995) (lf 1400995)) (node (lf 34638710399027) (lf 8265060189303468556360) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709555343520) (lf 97867273175090) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 7379382255801213173892) (lf 1116999920575774750) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 8855301933377975222302) (lf 33538393350187) (lf 33538393350187)) (node (lf 117111478853765) (lf 7010501413119470108680) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117020816129425608) (lf 6567833615037838524454) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44533509398537) (lf 954873083104755784) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384971407) (lf 95669054717996) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758922892) (lf 6789140486433576091660) (lf 13758922892) (lf 13758922892)) (node (lf 2039929) (lf 1071953475720282160) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560971784) (lf 900799095143612432) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33538930286629) (lf 1080987063388209204) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 747685509006147604) (lf 1744981) (lf 1744981)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 8855337958876459368472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211743) (lf 8855446073854818779212) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892515) (lf 747687702123823140) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 95662008385582) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 94561892663336) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 7010528434717234380808) (lf 1646665) (lf 1646665)) (node (lf 13503521126143398363182) (lf 91266713354278) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 114908697043081) (lf 1117009268907638868) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416605737) (lf 11677368366) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 828739301277106188) (lf 1712209) (lf 1712209)) (node (lf 7584096321) (lf 936846586276347954) (lf 7584096321) (lf 7584096321))) (node (node (lf 7969822190145161576596) (lf 8265060158517142978576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135802102669491) (lf 136351656640566) (lf 135802102669491) (lf 135802102669491)) (node (lf 974871) (lf 6789194534027151147028) (lf 974871) (lf 974871)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 131951596797976) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015575691422) (lf 136353669906516) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 8560081973902582349860) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 131954482479156) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994343) (lf 864791188308672552) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455614601) (lf 8560117987306438590472) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856913489) (lf 855777391849996330) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 8855121781696298680336) (lf 1220629) (lf 1220629)) (node (lf 97318524526737) (lf 8855355985369596788782) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843418129) (lf 855771899660582926) (lf 62127843418129) (lf 62127843418129)) (node (lf 3244301) (lf 1071961172301299772) (lf 3244301) (lf 3244301))) (node (node (lf 88521357582479) (lf 6420178589958019465240) (lf 88521357582479) (lf 88521357582479)) (node (lf 9076653868811560468630) (lf 13825065018) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 765702107344224292) (lf 6510288921) (lf 6510288921)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678565896) (lf 95668115193886) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 869299194036617376) (lf 7674512142180183867400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642281) (lf 1044925280483246116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198828687) (lf 131952334995514) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 954873077803057192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 936823496532164616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507124957392) (lf 7674647272159237783600) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10671562903) (lf 1080943082922639376) (lf 10671562903) (lf 10671562903)) (node (lf 92484965266054652776169490) (lf 475188) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 132505178579145) (lf 801718803024461838) (lf 132505178579145) (lf 132505178579145)) (node (lf 3359007) (lf 8781695118660283990078) (lf 3359007) (lf 3359007))) (node (node (lf 123708011454623) (lf 1080947480969150488) (lf 123708011454623) (lf 123708011454623)) (node (lf 35737953443865) (lf 8855355995265201438784) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 801734202898137130) (lf 761931) (lf 761931)) (lf 3440975)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 900803493190123544) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026805) (lf 8855365006862502707272) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 107762877497404) (lf 843877) (lf 843877))) (node (node (lf 900803498022609028) (lf 105564055535656) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 24741897609229) (lf 9150485867354883948574) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 738665112927502344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742763) (lf 8560081975002093977638) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750792) (lf 13423108168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131404458745999) (lf 105564659515436) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 7674584201973245181964) (lf 61028331806735) (lf 61028331806735)) (node (lf 13872496543862660726840) (lf 828760195219259442) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88520954929289) (lf 7600923328666862616592) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 16107044916) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731860) (lf 87970862825492) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 8855355973274968883224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 131955086458956) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 747687705345048612) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940491) (lf 927837191689322542) (lf 9731940491) (lf 9731940491)) (node (lf 97318390292621) (lf 900815587817930792) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 765686710691774472) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143362735) (lf 8560226090190170095654) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 97317584773257) (lf 1117015865977405536) (lf 97317584773257) (lf 97317584773257)) (node (lf 62126769446957) (lf 864786790262194222) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523155985) (lf 936825693676208140) (lf 44535523155985) (lf 44535523155985)) (node (lf 3227907) (lf 936849882932019256) (lf 3227907) (lf 3227907))) (node (node (lf 10805747853) (lf 8265069165716397735952) (lf 10805747853) (lf 10805747853)) (node (lf 101717107859607) (lf 954868679756480570) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 7010564470111323176980) (lf 1777815) (lf 1777815)) (lf 3178813))) (node (node (node (lf 1105927) (lf 89619861766160) (lf 1105927) (lf 1105927)) (node (lf 57728185999399) (lf 819741997224230942) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592317) (lf 136355548954736) (lf 4362592317) (lf 4362592317)) (node (lf 16040927463) (lf 7010564478907416199204) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 878307492667850806) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123601455) (lf 105557411708968) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912455598217) (lf 936823494652952584) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856716849) (lf 93465736609834) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 7379409277394614468624) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849681) (lf 116559910174766) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192721) (lf 7674584203072756809742) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293455) (lf 1071964470836232252) (lf 3293455) (lf 3293455))) (node (node (lf 104464343359638) (lf 7600770210677578252312) (lf 104464343359638) (lf 104464343359638)) (node (lf 31339772813337) (lf 1080987063388209210) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272277) (lf 90170691387428) (lf 15101272277) (lf 15101272277)) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 1080971123154092056) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884532267570048622626) (lf 1008893184392462366) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115221553312) (lf 801728703729385480) (lf 106115221553312) (lf 106115221553312)) (node (lf 108807456308923179341512744) (lf 8560145024297365651492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600842271574581174410) (lf 900827140743299136) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403519221931) (lf 1080976068271767592) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162629) (lf 1071931485487726600) (lf 59928820162629) (lf 59928820162629)) (node (lf 1085498367650955440) (lf 8560118009296671146032) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 92487031319406406267060242) (lf 12885426228) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 132505178579089) (lf 7674674275065304383502) (lf 132505178579089) (lf 132505178579089)) (node (lf 3490079) (lf 1071984262045859944) (lf 3490079) (lf 3490079))) (node (node (lf 12953329809) (lf 8264916047727113371672) (lf 12953329809) (lf 12953329809)) (node (lf 94300641436780481776877608) (lf 8265069192104676802624) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 12765570287955020955674) (lf 801737501433020464) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 7527136356769936703512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11658630518499585720364) (lf 8855446071655795523656) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 942183) (lf 130852622024764) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 131954482479144) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 112160789856286) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 6789149491433807593480) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144652) (lf 828753594928267302) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 97316511015053) (lf 1080976071694614604) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959233624260750) (lf 8265096202707324796972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 6494019602851450667020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712016089) (lf 97863783120946) (lf 16712016089) (lf 16712016089))) (node (node (lf 101715631349909) (lf 7527172381168909221904) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638307680295) (lf 9150449851752004452406) (lf 34638307680295) (lf 34638307680295)) (node (lf 118761551593620) (lf 6567779561946705330196) (lf 118761551593620) (lf 118761551593620)) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 9150512885654113337368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115691372719) (lf 8855446074954330406990) (lf 106115691372719) (lf 106115691372719)) (node (lf 7315693605) (lf 765702100633337892) (lf 7315693605) (lf 7315693605))) (node (node (lf 11611021453) (lf 11678277678) (lf 11611021453) (lf 11611021453)) (node (lf 96768634470564) (lf 1080959575597105192) (lf 96768634470564) (lf 96768634470564)) (node (lf 99135754527527676485877828) (lf 8560081958509419560968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131957436039342) (lf 792726996932493354) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 62125695639569) (lf 7600923345159537033262) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192783) (lf 8560145011103226118156) (lf 62128917192783) (lf 62128917192783)) (node (lf 3547567) (lf 7674701319752812838968) (lf 3547567) (lf 3547567))) (node (node (lf 1212556) (lf 116557896908816) (lf 1212556) (lf 1212556)) (node (lf 135802505322675) (lf 12885426234) (lf 135802505322675) (lf 135802505322675)) (node (lf 135254427353238) (lf 7674674278363839266836) (lf 135254427353238) (lf 135254427353238)) (lf 3277119))) (node (node (node (lf 9597689991) (lf 107212047859728) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 1116979577059868702) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362575929) (lf 7231754255613330292744) (lf 4362575929) (lf 4362575929)) (node (lf 16577847527) (lf 7010591500505180471332) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938927759) (lf 1080963977066709046) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049810471) (lf 918839882200645672) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 7231979435594699227144) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584194609) (lf 855777394937020458) (lf 7584194609) (lf 7584194609))) (node (node (lf 14295441557) (lf 79168327188496) (lf 14295441557) (lf 14295441557)) (node (lf 132504104607889) (lf 131953073193006) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595533) (lf 765690006005432334) (lf 132505178595533) (lf 132505178595533)) (node (lf 3457297) (lf 127550597431356) (lf 3457297) (lf 3457297))) (node (node (lf 10805829785) (lf 783709901133512728) (lf 10805829785) (lf 10805829785)) (node (lf 66524279136297) (lf 7527172407557188288576) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 1044925284241702948) (lf 15101272265) (lf 15101272265)) (lf 3457353))) (node (node (node (lf 79790579942186610048679940) (lf 89620801290270) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218878664843) (lf 7084369466302363254814) (lf 96218878664843) (lf 96218878664843)) (node (lf 1613893) (lf 882793497022201864) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 936838889694953508) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854093) (lf 1008913531800387648) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015240155279) (lf 1080980466318344232) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947140) (lf 639588120148426764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1876181) (lf 1044931877553012784) (lf 1876181) (lf 1876181))) (node (node (lf 6715326495144419672198) (lf 7527055287578597376016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12013813906) (lf 1117002666804314164) (lf 12013813906) (lf 12013813906)) (node (lf 132506252353681) (lf 936826793187835918) (lf 132506252353681) (lf 132506252353681)) (lf 3227941)) (node (node (lf 123708011454609) (lf 7600842268271616311320) (lf 123708011454609) (lf 123708011454609)) (node (lf 136901614297241) (lf 8265096213702441074752) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 882802294725836848) (lf 794719) (lf 794719)) (lf 3539285))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 417827) (lf 1008889885857579032) (lf 417827) (lf 417827)) (node (lf 136351858475160) (lf 131954281152576) (lf 136351858475160) (lf 136351858475160)) (node (lf 12986944728738600517712) (lf 97867272781874) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 878307491057238046) (lf 110511187370119) (lf 110511187370119)) (node (lf 95668988559498) (lf 7600923336363444011038) (lf 95668988559498) (lf 95668988559498)) (node (lf 117111747322053) (lf 6493992579054663139336) (lf 117111747322053) (lf 117111747322053)) (node (lf 9150666052579048063176) (lf 765703200144965670) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 26939175837705) (lf 13087801408) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971431) (lf 1117024657037197352) (lf 131403384971431) (lf 131403384971431)) (node (lf 13960323268) (lf 6125057699778824273932) (lf 13960323268) (lf 13960323268)) (node (lf 16712130743) (lf 8781587024572645507120) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988180) (lf 1008885487811067920) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 33538661834789) (lf 13825065012) (lf 33538661834789) (lf 33538661834789)) (node (lf 8855446076609906933904) (lf 8781505941087655018510) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 105563317338136) (lf 125355399856260) (lf 125355399856260)) (node (lf 35738356244527) (lf 8855365009061525962828) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876163) (lf 6272640672762163413028) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 11544059948) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477755949) (lf 131951999451166) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503843527) (lf 747672312182259720) (lf 15503843527) (lf 15503843527)) (node (lf 13503521126143666995246) (lf 882796790993616934) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 114910844559503) (lf 13826023502) (lf 114910844559503) (lf 114910844559503)) (node (lf 62125695688745) (lf 819750793317351470) (lf 62125695688745) (lf 62125695688745)) (node (lf 130855844044942) (lf 765688909715030028) (lf 130855844044942) (lf 130855844044942)) (node (lf 8121098337) (lf 855781792983531570) (lf 8121098337) (lf 8121098337))) (node (node (lf 119309428072601) (lf 9150485859658302554128) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091763) (lf 8855446061760190873654) (lf 105015777091763) (lf 105015777091763)) (node (lf 680007) (lf 738671709997269012) (lf 680007) (lf 680007)) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 8855446045267516456984) (lf 31338833174565) (lf 31338833174565)) (node (lf 105565935550622) (lf 123159530176596) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876165) (lf 6789194542823244169252) (lf 1876165) (lf 1876165))) (node (node (lf 7527046280383705464964) (lf 123156241842228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 131948911951912) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147973) (lf 828737102253850632) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856946257) (lf 828755793951522858) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 7526956208386795044880) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 109962840309806) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 44535388905489) (lf 666610814203101198) (lf 44535388905489) (lf 44535388905489)) (node (lf 3326217) (lf 936853181466918972) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399822) (lf 131951059927056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9076653869361651925142) (lf 1008918473160097850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 81371108704276) (lf 5973385241) (lf 5973385241)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 1080971122617221136) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 783713200473751582) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691389089) (lf 7674485120582419595272) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266164902) (lf 855774093315112996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113811198697611) (lf 113260637044794) (lf 113811198697611) (lf 113811198697611)) (node (lf 61027123585063) (lf 12885426216) (lf 61027123585063) (lf 61027123585063)) (node (lf 7969930299079227113608) (lf 8560172030501967134728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192074417) (lf 1071950177185398826) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691192343) (lf 918813493921382416) (lf 3691192343) (lf 3691192343)) (node (lf 1080969475564880016) (lf 12214255668) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709085573265) (lf 6789194530728616263694) (lf 123709085573265) (lf 123709085573265)) (node (lf 3473689) (lf 8560226103384309628990) (lf 3473689) (lf 3473689))) (node (node (lf 106113677910169) (lf 900803493189976088) (lf 106113677910169) (lf 106113677910169)) (node (lf 31339638497305) (lf 109964048269376) (lf 31339638497305) (lf 31339638497305)) (node (lf 16711884953) (lf 91270203015206) (lf 16711884953) (lf 16711884953)) (lf 3539277)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 34638710399019) (lf 8855355999663247949896) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101264032) (lf 1071954578587369522) (lf 15101264032) (lf 15101264032))) (node (node (lf 900799099506311300) (lf 10940039198) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 9150449838557864919070) (lf 26941055131661) (lf 26941055131661)) (node (lf 125908377247941) (lf 7231862342004387381256) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664621465800) (lf 6789194543922755797030) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10035389073414974177288) (lf 954873085252239432) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015105872015) (lf 11543150636) (lf 105015105872015) (lf 105015105872015)) (node (lf 114362968211596) (lf 738667308729532428) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121147497) (lf 828760191998033970) (lf 8121147497) (lf 8121147497))) (node (node (lf 88520954929301) (lf 9664151568) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286613) (lf 1117015860944044084) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 792721505279934484) (lf 51132995510293) (lf 51132995510293)) (lf 3457321))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 9150485864056349065240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356146207) (lf 9150593979034708475980) (lf 35738356146207) (lf 35738356146207)) (node (lf 1597603) (lf 7010510435711887654948) (lf 1597603) (lf 1597603))) (node (node (lf 9887797121270329483274) (lf 107214061125678) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 59926403915789) (lf 11543085096) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 7231889363602151653384) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058063) (lf 1071947978161750054) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 97317584773261) (lf 14228414548) (lf 97317584773261) (lf 97317584773261)) (node (lf 26941055115281) (lf 819750793585803310) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523156041) (lf 828739304498331660) (lf 44535523156041) (lf 44535523156041)) (node (lf 1729448235124916288) (lf 1044932977333436466) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 7969822186296669536392) (lf 8855355968876922372112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 900825483422728250) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038938879508502) (lf 792714902304587796) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 136349643374616) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 9150666047623862812768) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 792723701618835492) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863553039) (lf 1335348) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189316623) (lf 1008906378532012072) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 828737105475076104) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856913457) (lf 882798990016872490) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46730922074131) (lf 9150269686876188377104) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030849709) (lf 112161863598126) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 936836692953399310) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293453) (lf 936856480001851452) (lf 3293453) (lf 3293453))) (node (node (lf 105014166282383) (lf 711652307498156056) (lf 105014166282383) (lf 105014166282383)) (node (lf 1515577) (lf 1008922871206674490) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 792723705108496420) (lf 8120901705) (lf 8120901705)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 819741997224329246) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115624272048) (lf 738678308946083848) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129453998121) (lf 90167201726500) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6420178585566483398790) (lf 131954482479162) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 1008916274136809512) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 8781587002582412951560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507124957360) (lf 828759092486406192) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10268893319) (lf 9664004112) (lf 10268893319) (lf 10268893319)) (node (lf 92487031319406406334308386) (lf 918839882200645684) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724066449) (lf 7010564466812788293646) (lf 114912724066449) (lf 114912724066449)) (node (lf 3408159) (lf 1071961172301676606) (lf 3408159) (lf 3408159))) (node (node (lf 10805780625) (lf 1116976278524985368) (lf 10805780625) (lf 10805780625)) (node (lf 66524816023593) (lf 9150503900445091135552) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 93469226270762) (lf 761883) (lf 761883)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1008889885857628184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026797) (lf 113263120072776) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 114359947362364) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 109964249595944) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 109961766567966) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 8781388844198808289288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 6789203551122010554406) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605734408) (lf 13423370312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7010555477762724118670) (lf 109962706092076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 8560027917512914272268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130793) (lf 8781478939281100046386) (lf 16712130793) (lf 16712130793))) (node (node (lf 101715631349911) (lf 8265006115321614434320) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930803) (lf 16643981364) (lf 34638441930803) (lf 34638441930803)) (node (lf 12544182333624451366932) (lf 855771900063236116) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 9150503878454858579992) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638307647519) (lf 136353133035596) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258181) (lf 8781397866791225835556) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 954858789453594670) (lf 11610988683) (lf 11610988683)) (node (lf 95119232770189) (lf 927837185984806952) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 6789194527430081380360) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436235982) (lf 1044926380263669798) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 114909770817673) (lf 15033983072) (lf 114909770817673) (lf 114909770817673)) (node (lf 62125695672337) (lf 954858784151781422) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412361) (lf 1044912086343712780) (lf 53331750412361) (lf 53331750412361)) (node (lf 3252619) (lf 1044936275599523896) (lf 3252619) (lf 3252619))) (node (node (lf 10738630796) (lf 8855364976076177129488) (lf 10738630796) (lf 10738630796)) (node (lf 135802102669479) (lf 1008911876090232890) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 7674647256766074994708) (lf 2023623) (lf 2023623)) (lf 3244349))) (node (node (node (lf 1006706695) (lf 107212047810576) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241161) (lf 900806791724859422) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356228145) (lf 6051162634893771505672) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577798375) (lf 7674647265562168016932) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431691) (lf 900827140072210486) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026184060943) (lf 109955995090984) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906181) (lf 1044909887320457224) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194665) (lf 1071950177185005610) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268876947) (lf 9150296708473952649232) (lf 10268876947) (lf 10268876947)) (node (lf 106114751766673) (lf 8855446057362144362542) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901283135817486237712) (lf 738668411462385678) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3375377) (lf 1044949469739221052) (lf 3375377) (lf 3375377))) (node (node (lf 104464343359630) (lf 8264852997332330070040) (lf 104464343359630) (lf 104464343359630)) (node (lf 66524279136309) (lf 15033172026) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564368585) (lf 855774099891798052) (lf 14564368585) (lf 14564368585)) (lf 3375433))) (node (node (node (lf 40133852274697) (lf 1116999920173121560) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 1116979577059967006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 565315) (lf 828750301493657608) (lf 565315) (lf 565315)) (node (lf 108807751488355205487591464) (lf 855774096402137124) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7600842271574581174406) (lf 918841539252813888) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155303) (lf 13690830888) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 6051171644292049518604) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506722107568) (lf 855780690384879664) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10671546503) (lf 783705503892357136) (lf 10671546503) (lf 10671546503)) (node (lf 100067571941522) (lf 918844280247222324) (lf 100067571941522) (lf 100067571941522)) (node (lf 132506252353737) (lf 8560117990604973473806) (lf 132506252353737) (lf 132506252353737)) (lf 3522847)) (node (node (lf 15100813457) (lf 94568200896536) (lf 15100813457) (lf 15100813457)) (node (lf 94300641405253634983526424) (lf 8855365002464456196160) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321749) (lf 828759099197292592) (lf 6510321749) (lf 6510321749)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 7600923333064909127704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658630518499585720364) (lf 9150666034429723279432) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 843843) (lf 882809991307231294) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 1335336) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 113260301500446) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302198343) (lf 747672308961034248) (lf 5302198343) (lf 5302198343)) (node (lf 13429734148749317144620) (lf 7674674288259443916838) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697059469) (lf 1080976073842098252) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 765688906493804556) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712016057) (lf 1071954575231516722) (lf 16712016057) (lf 16712016057))) (node (node (lf 101715094446217) (lf 7600959357463881646096) (lf 101715094446217) (lf 101715094446217)) (node (lf 93694038668630720082395158) (lf 105565330604086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729171) (lf 6789140490831622602772) (lf 729171) (lf 729171)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 113259898847256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115691372703) (lf 123159127523406) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 7010528450110397169700) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758505101) (lf 13087653934) (lf 13758505101) (lf 13758505101)) (node (lf 96768634470540) (lf 11677319208) (lf 96768634470540) (lf 96768634470540)) (node (lf 99135164195684672269221896) (lf 792708308456046600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131407076245678) (lf 7674638261661448142890) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7674638247921714299016) (lf 16644595832) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 62126769446929) (lf 105564793733166) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412305) (lf 855760902262603788) (lf 53331750412305) (lf 53331750412305)) (node (lf 3178761) (lf 8560226100085774745656) (lf 3178761) (lf 3178761))) (node (node (lf 10738630796) (lf 8855446040869469945872) (lf 10738630796) (lf 10738630796)) (node (lf 135801968418983) (lf 1008916274136809530) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 855765297222090772) (lf 1777753) (lf 1777753)) (lf 3326271))) (node (node (node (lf 10134560903) (lf 878307490117713936) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 10603528222) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362575921) (lf 7674476113383164837896) (lf 4362575921) (lf 4362575921)) (node (lf 16040911047) (lf 7674674287159932289060) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 1080971125167358006) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770743823) (lf 927847081589604392) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311039013001) (lf 7674701293364533772296) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584161873) (lf 8560226092389193351210) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295408773) (lf 819734300642836496) (lf 14295408773) (lf 14295408773)) (node (lf 864788446912544912) (lf 136351119769646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858316945) (lf 7010528438015769264142) (lf 114912858316945) (lf 114912858316945)) (node (lf 3522833) (lf 1071984262045827132) (lf 3522833) (lf 3522833))) (node (node (lf 10805829777) (lf 83566373699608) (lf 10805829777) (lf 10805829777)) (node (lf 66524279136281) (lf 7600959383852160712768) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 90170691780644) (lf 16711950553) (lf 16711950553)) (lf 3539273))) (node (node (node (lf 79791760533807327459983364) (lf 107212987334686) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783720904639398026) (lf 100066161770526) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 46734412161093) (lf 936836692550746120) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 8781587017975575740452) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898509) (lf 1080969474624847936) (lf 44531361898509) (lf 44531361898509)) (node (lf 131404458762415) (lf 14227767336) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344237589254090412032012) (lf 738678309214519308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16644866260) (lf 96764271493168) (lf 16644866260) (lf 16644866260))) (node (node (lf 1253401) (lf 7600842263873569800208) (lf 1253401) (lf 1253401)) (node (lf 100067571941522) (lf 13422362676) (lf 100067571941522) (lf 100067571941522)) (node (lf 8855446076609906966728) (lf 1044913185855340558) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3309861)) (node (node (lf 8265006124671624741008) (lf 95667712540696) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136902151184537) (lf 8855392024062220468288) (lf 136902151184537) (lf 136902151184537)) (node (lf 778319) (lf 936845490254381104) (lf 778319) (lf 778319)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 1116976278525083672) (lf 1351843) (lf 1351843)) (node (lf 1116998273120780440) (lf 136352327729216) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709622460577) (lf 855781796473192498) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110511187435657) (lf 918841536971112478) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 7822284265248361283614) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 6789140484234552836104) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117024664621465828) (lf 7674611237864660615206) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 44531361882121) (lf 918844288233209928) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015105904783) (lf 16107044904) (lf 105015105904783) (lf 105015105904783)) (node (lf 114362968211596) (lf 6272631652368769122316) (lf 114362968211596) (lf 114362968211596)) (node (lf 16577781943) (lf 1044931877821808688) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054252196339615170568) (lf 9664102416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538661834773) (lf 1080980466318344244) (lf 33538661834773) (lf 33538661834773)) (node (lf 8855446076609772716176) (lf 8560226076996030562318) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 7822320290746845429784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244511) (lf 113263388508236) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 6494001601647080685604) (lf 1876131) (lf 1876131))) (node (node (lf 9887652990688889487364) (lf 13087637548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926672416781) (lf 136350046027806) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893165191) (lf 8781397851398063046664) (lf 13893165191) (lf 13893165191)) (node (lf 110620845065368920025317422) (lf 936839987327369254) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88520417976457) (lf 1008922877850550356) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416622097) (lf 918829986595897390) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071971074416623758) (lf 792710504258076684) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121098305) (lf 7674728338052042227762) (lf 8121098305) (lf 8121098305))) (node (node (lf 119309428007049) (lf 109960827043856) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 747678906030800916) (lf 974919) (lf 974919)) (lf 3227955))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 123155503644696) (lf 22542605918217) (lf 22542605918217)) (node (lf 105565935485086) (lf 9150666041026793046100) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876133) (lf 792723698397610020) (lf 1876133) (lf 1876133))) (node (node (lf 1171471) (lf 123158389325876) (lf 1171471) (lf 1171471)) (node (lf 34637904994347) (lf 136347495333928) (lf 34637904994347) (lf 34637904994347)) (node (lf 110514274869385) (lf 7010591485112017682440) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856946225) (lf 7674674290458467172394) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 7822104113566684741648) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645356941328) (lf 7600977388355065577518) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192781) (lf 801728704132038670) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 1044939574134423612) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777367054) (lf 136349106503696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9076626847213796245654) (lf 1117004865827602490) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 7674701299961603538964) (lf 6510288969) (lf 6510288969)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 1116999919636250640) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 7084333437505344225310) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691323553) (lf 666607515668217864) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 882795691481989156) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 123156241842234) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 918844280247222312) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 882780301003620360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507191877809) (lf 6789203556619568693296) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691241495) (lf 927820693310341136) (lf 3691241495) (lf 3691241495)) (node (lf 1080969475564863632) (lf 112155286782004) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178595473) (lf 792711603769704462) (lf 132505178595473) (lf 132505178595473)) (node (lf 3490073) (lf 8781587032269226901566) (lf 3490073) (lf 3490073))) (node (node (lf 123705863954585) (lf 918817891967893528) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524279119913) (lf 7600977398250670227520) (lf 66524279119913) (lf 66524279119913)) (node (lf 9150593986187708924056) (lf 855775199403425830) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9150404799263056248856) (lf 1351717) (lf 1351717)) (node (lf 33539064487979) (lf 112163608428616) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101198496) (lf 101165807665208) (lf 15101198496) (lf 15101198496))) (node (node (lf 900803497552822404) (lf 13087522846) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416811) (lf 105563719991326) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747289221) (lf 7674584199774221926408) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621449416) (lf 792724797909237798) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 82209907429028706310520840) (lf 1080973874818842696) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131404458746023) (lf 100067101294636) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 7010501415318493364236) (lf 1695823) (lf 1695823)) (node (lf 8121032793) (lf 7010591508201761865778) (lf 8121032793) (lf 8121032793))) (node (node (lf 84122774184073) (lf 7379562399781945344016) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638464533) (lf 15033172020) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200349672429731908) (lf 801728704534691860) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 123158993305676) (lf 34638576148527) (lf 34638576148527)) (node (lf 126459139604642) (lf 7674593222366639472676) (lf 126459139604642) (lf 126459139604642))) (node (node (lf 9887797121270128132100) (lf 900815593925050414) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 59927477723149) (lf 95661001654312) (lf 59927477723149) (lf 59927477723149)) (node (lf 40136939708425) (lf 7674611221371986198536) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058031) (lf 7674701309857208188966) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114909770817677) (lf 14228676692) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695672361) (lf 7084369475098456277038) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412365) (lf 855760899175579660) (lf 53331750412365) (lf 53331750412365)) (node (lf 3162371) (lf 855785088431390776) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 9150503874056812068880) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091735) (lf 918839882200645690) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 6789203541226405904404) (lf 1777863) (lf 1777863)) (lf 3211577))) (node (node (node (lf 13221666949) (lf 3211649) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 783713199668396062) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356260921) (lf 131956428636256) (lf 35738356260921) (lf 35738356260921)) (node (lf 7047274535) (lf 6789203550022498926628) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 1597492) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060967) (lf 1116992771199516712) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013061) (lf 855758700152324104) (lf 119311039013061) (lf 119311039013061)) (node (lf 7584211025) (lf 936842186350624810) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801122323) (lf 83572547584016) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783057) (lf 8855364992568851546158) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750363153) (lf 6272631653468280750094) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162383) (lf 1044942872669356092) (lf 3162383) (lf 3162383))) (node (node (lf 105014031999119) (lf 7084261376612771282968) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953558581) (lf 1117009263874179130) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973286937) (lf 801730904363253796) (lf 5973286937) (lf 5973286937)) (lf 3227973))) (node (node (node (lf 1122313) (lf 89620398637080) (lf 1122313) (lf 1122313)) (node (lf 32438747488267) (lf 86865311334430) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115624272032) (lf 747685508200841224) (lf 106115624272032) (lf 106115624272032)) (node (lf 66527500509225) (lf 1071946878650122276) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600770206283894702214) (lf 1335354) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155307) (lf 1080973869248479272) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302231115) (lf 1044909887589253128) (lf 5302231115) (lf 5302231115)) (node (lf 1085498367650955440) (lf 7010591507102250238000) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12282175639) (lf 8855211853688846254096) (lf 12282175639) (lf 12282175639)) (node (lf 92487031301390908245950482) (lf 927847081589604404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132506252353741) (lf 828740400788733966) (lf 132506252353741) (lf 132506252353741)) (node (lf 3440927) (lf 936856481880997956) (lf 3440927) (lf 3440927))) (node (node (lf 12953329817) (lf 10200875032) (lf 12953329817) (lf 12953329817)) (node (lf 66524816023577) (lf 112163071557696) (lf 66524816023577) (lf 66524816023577)) (node (lf 680011) (lf 855777398426681386) (lf 680011) (lf 680011)) (lf 3539279)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 10201022488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064504365) (lf 9150539933640156676168) (lf 33539064504365) (lf 33539064504365)) (node (lf 942181) (lf 127554087092284) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 123156241842216) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898317) (lf 8265060166213724373022) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670170696942895236) (lf 6272640657369000624136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564993069) (lf 801731997163995174) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 79724190736521) (lf 927853686511222860) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715651726) (lf 112161729380396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100948774286038799349235726) (lf 738667311950757900) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712130745) (lf 855781789896507442) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715094462601) (lf 8855301925681393827856) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772796967) (lf 864791188308705334) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368533) (lf 1044923084413141012) (lf 14564368533) (lf 14564368533)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 112160387203096) (lf 127005875364007) (lf 127005875364007)) (node (lf 11732417495893935570990) (lf 9150539936938691559502) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 7047258149) (lf 6494019616045590200356) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758472331) (lf 1080959579020197934) (lf 13758472331) (lf 13758472331)) (node (lf 97318390243469) (lf 954858784151683112) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 792708305234821128) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436235950) (lf 8781695105466144456742) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 114910844559497) (lf 1117024662070427760) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416572945) (lf 1116988373153038382) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434569) (lf 76973062193164) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293443) (lf 101162318004280) (lf 3293443) (lf 3293443))) (node (node (lf 1310868) (lf 9150512881256066826256) (lf 1310868) (lf 1310868)) (node (lf 105015642841255) (lf 1080969471201902650) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 828743699323617300) (lf 1630359) (lf 1630359)) (lf 3326269))) (node (node (node (lf 2617319431) (lf 878301992559493136) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061861) (lf 918821190502776862) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592313) (lf 630578718649188360) (lf 4362592313) (lf 4362592313)) (node (lf 15638257863) (lf 8781451909986754379812) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 918841538581725238) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770743847) (lf 475176) (lf 34637770743847) (lf 34637770743847)) (node (lf 119310502109321) (lf 74774038937608) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722695761) (lf 7231979454286396899370) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 86871082516496) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607917) (lf 123156980039726) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858317001) (lf 747675607495917582) (lf 114912858317001) (lf 114912858317001)) (node (lf 3408145) (lf 114356457701436) (lf 3408145) (lf 3408145))) (node (node (lf 855771900802154638) (lf 9150296712871999160344) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35737953558553) (lf 16107044922) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 882795697656070180) (lf 16711885013) (lf 16711885013)) (lf 3408201))) (node (node (node (lf 40134926016521) (lf 10939990040) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 10603626526) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1614019) (lf 87970057519112) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205353373736) (lf 7674728330355460833316) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1187857) (lf 954870336271843392) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 1080977167783411752) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928820162573) (lf 639588116927201292) (lf 59928820162573) (lf 59928820162573)) (node (lf 2040037) (lf 882802288551755824) (lf 2040037) (lf 2040037))) (node (node (lf 12282224791) (lf 7084333429808762830864) (lf 12282224791) (lf 12282224791)) (node (lf 12215279778) (lf 1008916274136809524) (lf 12215279778) (lf 12215279778)) (node (lf 123709085524113) (lf 855761998687207438) (lf 123709085524113) (lf 123709085524113)) (lf 3178789)) (node (node (lf 15101075617) (lf 783709901938868248) (lf 15101075617) (lf 15101075617)) (node (lf 106115288719513) (lf 9150512907644345892928) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 96767761154096) (lf 6510321741) (lf 6510321741)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 7822284261949826400280) (lf 94569074278532) (lf 94569074278532)) (node (lf 1423172670715232300) (lf 131954818023496) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 942187) (lf 1044939577892864062) (lf 942187) (lf 942187))) (node (node (lf 11476770955) (lf 1597480) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 116558836432926) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893181639) (lf 7010510420318724866056) (lf 13893181639) (lf 13893181639)) (node (lf 110016382146554406048989228) (lf 8560118003799113007142) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 88520417992841) (lf 1117004870861127756) (lf 88520417992841) (lf 88520417992841)) (node (lf 26941189365777) (lf 123156845821996) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405532684431) (lf 7010528436916257636364) (lf 131405532684431) (lf 131405532684431)) (node (lf 16711884985) (lf 7231979458684443410482) (lf 16711884985) (lf 16711884985))) (node (node (lf 119309428007061) (lf 7822320286348798918672) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 112162400469046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778329) (lf 738671706776043540) (lf 778329) (lf 778329)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 8855392002071987912728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691307167) (lf 131955220676686) (lf 106115691307167) (lf 106115691307167)) (node (lf 1908965) (lf 7674611236765148987428) (lf 1908965) (lf 1908965))) (node (node (lf 11610988677) (lf 100066497314868) (lf 11610988677) (lf 11610988677)) (node (lf 95119165653132) (lf 109955995041832) (lf 95119165653132) (lf 95119165653132)) (node (lf 99135754527527676485877768) (lf 801715504489578504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1974385) (lf 792727000153718826) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 6420151563962208682000) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91880723694654925561987088) (lf 7822320302841473335342) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843434513) (lf 8781505939988143390732) (lf 62127843434513) (lf 62127843434513)) (node (lf 3211529) (lf 936849884811231288) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 9150593946049359642640) (lf 1302559) (lf 1302559)) (node (lf 135802505322663) (lf 1080973869248479290) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 882786895388966932) (lf 6510288981) (lf 6510288981)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 918841536031588368) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 94568603549726) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362543153) (lf 630578721870413832) (lf 4362543153) (lf 4362543153)) (node (lf 16040911015) (lf 8560118002699601379364) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198713999) (lf 12215148598) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585067) (lf 954868679756480552) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035209) (lf 8560145008904202862600) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161841) (lf 936842188229836842) (lf 7584161841) (lf 7584161841))) (node (node (lf 954846693886673028) (lf 79168729841680) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1080969475564880044) (lf 100059450884148) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709085573321) (lf 7674611224670521081870) (lf 123709085573321) (lf 123709085573321)) (node (lf 3375385) (lf 130849266565180) (lf 3375385) (lf 3375385))) (node (node (lf 12953329823) (lf 819738698689347608) (lf 12953329823) (lf 12953329823)) (node (lf 35737953542185) (lf 7822320312737077985344) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272217) (lf 792724804620124198) (lf 15101272217) (lf 15101272217)) (lf 3375437))) (node (node (node (lf 79791760605864921497911300) (lf 819744752982736926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95669055742114) (lf 864777994169171998) (lf 95669055742114) (lf 95669055742114)) (node (lf 97926681079912863791333380) (lf 1044923083607834632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 1044925280752042020) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 26939175854089) (lf 1080971125838446656) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403519221903) (lf 1080987063388209192) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 765699906978791436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 1071953475719888944) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 8855220860888101011472) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538930286643) (lf 1008918473160097844) (lf 33538930286643) (lf 33538930286643)) (node (lf 8265082710607389065360) (lf 78072573820942) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326245)) (node (node (lf 303139) (lf 864774695634239512) (lf 303139) (lf 303139)) (node (lf 105565532897432) (lf 116561118134336) (lf 105565532897432) (lf 105565532897432)) (node (lf 778271) (lf 1044931881311469616) (lf 778271) (lf 778271)) (lf 3408215))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 10200973336) (lf 1368227) (lf 1368227)) (node (lf 136352328261784) (lf 7600977402648716738632) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101264080) (lf 1044932980823097394) (lf 15101264080) (lf 15101264080))) (node (node (lf 684626317392527492) (lf 1080971123556745246) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 8265006123018195828766) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713432342661) (lf 738665109706276872) (lf 112713432342661) (lf 112713432342661)) (node (lf 1080992019110461640) (lf 8560054953404329705510) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44533509398541) (lf 927851487487967304) (lf 44533509398541) (lf 44533509398541)) (node (lf 131404458746027) (lf 16643981352) (lf 131404458746027) (lf 131404458746027)) (node (lf 13960323212) (lf 6493992581253686394892) (lf 13960323212) (lf 13960323212)) (node (lf 136356019617974) (lf 8781695110963702595632) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10330573028832560988168) (lf 100065222246416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 29140480991253) (lf 14227767348) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 738678309751390228) (lf 696403) (lf 696403)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 8265042148516679974936) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211759) (lf 116561923440716) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 6789149506826970382372) (lf 1892547) (lf 1892547))) (node (node (lf 9887797105876965343236) (lf 95668450836526) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538124849165) (lf 94561490010152) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 765686707470549000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503521126143666798638) (lf 1044926379994873894) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 97316510998665) (lf 1080980471888609364) (lf 97316510998665) (lf 97316510998665)) (node (lf 62125695688721) (lf 1008901980485484590) (lf 62125695688721) (lf 62125695688721)) (node (lf 130855776862350) (lf 792710507479302156) (lf 130855776862350) (lf 130855776862350)) (node (lf 8120967233) (lf 8560226096787239862322) (lf 8120967233) (lf 8120967233))) (node (node (lf 7969714099905612644488) (lf 7600977371862391160848) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107957911) (lf 131953610063926) (lf 101717107957911) (lf 101717107957911)) (node (lf 581655) (lf 6567833605142233874452) (lf 581655) (lf 581655)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 9150666008041444212760) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144030826654) (lf 131955623329876) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369543845) (lf 7674638258362913259556) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 131952334995508) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060971) (lf 426024) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035271) (lf 7674674271766769500168) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584211049) (lf 828755797172748330) (lf 7584211049) (lf 7584211049))) (node (node (lf 97866602414227) (lf 8264825971336519286800) (lf 97866602414227) (lf 97866602414227)) (node (lf 106114751783085) (lf 8265060175009817395246) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 87970460172302) (lf 53331750395921) (lf 53331750395921)) (node (lf 3195149) (lf 104460852903996) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572064459407374) (lf 711652306692849688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361651826838) (lf 13690830906) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 747687708834709540) (lf 8120967257) (lf 8120967257)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 9150368773764572102686) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115288670369) (lf 7010429355525432049672) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642313) (lf 936838887815741476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955783) (lf 123158389325882) (lf 113810124955783) (lf 113810124955783)) (node (lf 61027123585039) (lf 927851479636181032) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262138234951729288) (lf 8560226073697495678984) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789224625) (lf 801737494722134064) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893331) (lf 954842291477217296) (lf 10268893331) (lf 10268893331)) (node (lf 32439284441139) (lf 123151745237044) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085556937) (lf 7674638246268285353998) (lf 123709085556937) (lf 123709085556937)) (node (lf 3522841) (lf 1044939574403203134) (lf 3522841) (lf 3522841))) (node (node (lf 123705863954577) (lf 954846689523728408) (lf 123705863954577) (lf 123705863954577)) (node (lf 66524279119897) (lf 8265060184905422045248) (lf 66524279119897) (lf 66524279119897)) (node (lf 778333) (lf 792727003643379754) (lf 778333) (lf 778333)) (lf 3408207)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115755) (lf 8265069196502723313736) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709555343520) (lf 104464342564924) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 900803498022609030) (lf 10939170856) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538124898341) (lf 8855337962174994251806) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172896167502018) (lf 8560027915313891016712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 7674638259462424887334) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 1117002671837872200) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131403384938639) (lf 11543199788) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 7231862344203410636812) (lf 44535523139599) (lf 44535523139599)) (node (lf 8121032761) (lf 7674674294856513683506) (lf 8121032761) (lf 8121032761))) (node (node (lf 101715094462613) (lf 7527136352371890192400) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661720085) (lf 1117024657037197364) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 828750302298963988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 8265060162915189489688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 9150666036628746534988) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 8560036937906308562980) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270329483268) (lf 918829992434565166) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 95661404307496) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 8560054936911655288840) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507191861423) (lf 8560145025396877279270) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114910844559501) (lf 1080987068958376032) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416605713) (lf 100067235512366) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434573) (lf 882782497342455820) (lf 62127843434573) (lf 62127843434573)) (node (lf 3187075) (lf 882806686598266936) (lf 3187075) (lf 3187075))) (node (node (lf 3959676955) (lf 112159850332176) (lf 3959676955) (lf 3959676955)) (node (lf 135802505339063) (lf 927847081589604410) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 801722101559345172) (lf 2023641) (lf 2023641)) (lf 3277113))) (node (node (node (lf 13221798021) (lf 783715955024183312) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 86864908582942) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356260913) (lf 136354475212896) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449927719) (lf 801730897652367396) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723237347941498886) (lf 864791194952532022) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 12214255656) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107132035269) (lf 882780298319200264) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584210993) (lf 1044928579018129450) (lf 7584210993) (lf 7584210993))) (node (node (lf 46730922074117) (lf 7084261372214724771856) (lf 46730922074117) (lf 46730922074117)) (node (lf 132504104607919) (lf 113261375242286) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843385361) (lf 738668408241160206) (lf 62127843385361) (lf 62127843385361)) (node (lf 3211535) (lf 107759387836476) (lf 3211535) (lf 3211535))) (node (node (lf 87971601760398) (lf 7379409281792660979736) (lf 87971601760398) (lf 87971601760398)) (node (lf 31339772813353) (lf 14227767354) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901657) (lf 828752502127525924) (lf 8120901657) (lf 8120901657)) (lf 3293509))) (node (node (node (lf 22541129293831) (lf 878307490654584856) (lf 22541129293831) (lf 22541129293831)) (node (lf 90067113590792198824411146) (lf 918821190502875166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115624206496) (lf 792721504474628104) (lf 106115624206496) (lf 106115624206496)) (node (lf 108807751488355205487820840) (lf 7674701308757696561188) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7600842263877932630150) (lf 1597498) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 13422362664) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 8781695088973470040072) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 7674674293757002055728) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10671546515) (lf 9150359758868735950864) (lf 10671546515) (lf 10671546515)) (node (lf 92487031319405306755432466) (lf 1116998268757737524) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556881) (lf 7010591488410552565774) (lf 123709085556881) (lf 123709085556881)) (node (lf 3473695) (lf 1044949470007853136) (lf 3473695) (lf 3473695))) (node (node (lf 15100813465) (lf 7822194189957278826520) (lf 15100813465) (lf 15100813465)) (node (lf 66524279021593) (lf 7822347334334842257472) (lf 66524279021593) (lf 66524279021593)) (node (lf 614427) (lf 93469226663978) (lf 614427) (lf 614427)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 7379562404179991855128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221977645) (lf 116561655005256) (lf 35738221977645) (lf 35738221977645)) (node (lf 876647) (lf 10738303036) (lf 876647) (lf 876647))) (node (node (lf 2885787659) (lf 131952334995496) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 9150503881753393463326) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670172895966150788) (lf 6494001586253917896712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722466349) (lf 7010564480006927826982) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 88520417992845) (lf 954875284275494988) (lf 88520417992845) (lf 88520417992845)) (node (lf 8781505959783715618958) (lf 113261241024556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 747674507984289804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905775456441) (lf 936846584397135922) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88520954912905) (lf 105562780467216) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930791) (lf 12214288438) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295802005) (lf 6272631656766815633428) (lf 14295802005) (lf 14295802005)) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 8855364980474223640600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11732417495893667069982) (lf 116562057658446) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7315693637) (lf 6789167521225479897124) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731940485) (lf 1080971124630487086) (lf 9731940485) (lf 9731940485)) (node (lf 792728653582860428) (lf 1008901980485435432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729796874249) (lf 7674638242969750470664) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080995317645164718) (lf 6789194546121779052586) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 114910844690577) (lf 16107724912) (lf 114910844690577) (lf 114910844690577)) (node (lf 62126769446953) (lf 11677417518) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523123217) (lf 1071933684510588940) (lf 44535523123217) (lf 44535523123217)) (node (lf 3350935) (lf 1071957873766400056) (lf 3350935) (lf 3350935))) (node (node (lf 1310860) (lf 113259361976336) (lf 1310860) (lf 1310860)) (node (lf 105015642841239) (lf 1116998268757737530) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 7010591491709087449108) (lf 2023575) (lf 2023575)) (lf 3211583))) (node (node (node (lf 2617368583) (lf 89619861815312) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 1080950779504033822) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592305) (lf 7010393326728413020168) (lf 4362592305) (lf 4362592305)) (node (lf 15638257831) (lf 828752495416639524) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431687) (lf 1008913531129298998) (lf 113809185431687) (lf 113809185431687)) (node (lf 25841409253391) (lf 900825483422728232) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 1071931485487333384) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194641) (lf 8560145027595900534826) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268876933) (lf 783705503087001616) (lf 10268876933) (lf 10268876933)) (node (lf 132503030833297) (lf 9150666020136072118318) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 6789167509130851991566) (lf 123709085573325) (lf 123709085573325)) (node (lf 3440913) (lf 1071971067906097212) (lf 3440913) (lf 3440913))) (node (node (lf 104464276177038) (lf 86871619387416) (lf 104464276177038) (lf 104464276177038)) (node (lf 31339772715033) (lf 16643981370) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 936838893184614436) (lf 14564368537) (lf 14564368537)) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 819741997492781086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630403) (lf 855771899257929736) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 8560226089090658467876) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9346855575561) (lf 1008911880586788928) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221927) (lf 13825065000) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 7674485122781442850828) (lf 59928551661581) (lf 59928551661581)) (node (lf 2040021) (lf 936845484885508144) (lf 2040021) (lf 2040021))) (node (node (lf 12282159239) (lf 7379481334988652527632) (lf 12282159239) (lf 12282159239)) (node (lf 100067571941522) (lf 1080973869248479284) (lf 100067571941522) (lf 100067571941522)) (node (lf 132505178546321) (lf 882783596854083598) (lf 132505178546321) (lf 132505178546321)) (lf 3195173)) (node (node (lf 106113677861009) (lf 7379481339386699038744) (lf 106113677861009) (lf 106113677861009)) (node (lf 136902151184567) (lf 113262583201856) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820749) (lf 855780696961564720) (lf 6241820749) (lf 6241820749)) (lf 3473749)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 125355869642914) (lf 8265006119719660945432) (lf 125355869642914) (lf 125355869642914)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 104464342941758) (lf 942147) (lf 942147))) (node (node (lf 11476787339) (lf 900814494413422636) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 123155906297886) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503794375) (lf 7674593206973476683784) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 828753598149492774) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 13691805772) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416622121) (lf 131952938975276) (lf 35737416622121) (lf 35737416622121)) (node (lf 130855844044998) (lf 7674611223571009454092) (lf 130855844044998) (lf 130855844044998)) (node (lf 136904835801273) (lf 7674701316454277955634) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101715631349897) (lf 8265042144118633463824) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123407855638) (lf 113261912113206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 7010501419716539875348) (lf 729159) (lf 729159)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9150539907251877609496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015642808479) (lf 136353267253326) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638241477) (lf 8560054952304818077732) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758472325) (lf 107215269134388) (lf 13758472325) (lf 13758472325)) (node (lf 96768634421388) (lf 112155286732840) (lf 96768634421388) (lf 96768634421388)) (node (lf 99135754527527676485861384) (lf 7010564463514253410312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856946281) (lf 801734196187250730) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 684626312090026000) (lf 3422724115) (lf 3422724115)) (node (lf 91882494649641645491191848) (lf 8855337970971087274030) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53331750395977) (lf 936825695555420172) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 1044936275868319800) (lf 3227913) (lf 3227913))) (node (node (lf 10551960965571011592206) (lf 123154966773776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7010591510958326464662) (lf 1117002666804314170) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 936830091722719252) (lf 5973385289) (lf 5973385289)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 927831143100301328) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 783713200071098398) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806208975238779568176) (lf 6789041405042750504968) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 828752498637864996) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 13087719478) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810447) (lf 1080969471201902632) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906121) (lf 8781505937789120135176) (lf 128107668906121) (lf 128107668906121)) (node (lf 7583965233) (lf 1044928579286925354) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 864770297587630096) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328720) (lf 1080963973643681844) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595529) (lf 8560054940210190172174) (lf 132505178595529) (lf 132505178595529)) (node (lf 3408153) (lf 7674728344649111994430) (lf 3408153) (lf 3408153))) (node (node (lf 15100813471) (lf 83566776352792) (lf 15100813471) (lf 15100813471)) (node (lf 35737953542169) (lf 8265042170506912530496) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711885001) (lf 801732003874881574) (lf 16711885001) (lf 16711885001)) (lf 3391821))) (node (node (node (lf 79791760605869319544422404) (lf 878301993499017246) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 783720904639398026) (lf 10603675678) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 97926681115941660810297348) (lf 6125057697579801018376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899593) (lf 8781695104366632828964) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44531361898505) (lf 1116999922857476160) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015105904807) (lf 1117015860944044072) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114897932) (lf 87970325954572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147447) (lf 7674701315354766327856) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428896601853558792) (lf 95667175669776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638579237) (lf 1117004865827602484) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855378520966094717072) (lf 1071934784022216718) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3162407)) (node (node (lf 319523) (lf 918817891967991832) (lf 319523) (lf 319523)) (node (lf 136352328261814) (lf 8855446067257749012544) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 96767761547312) (lf 1843297) (lf 1843297)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p31286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc1da8238a0930ac462d8285209233a2825c069047541263a28c8d03fa18e401983a9198e33441c4821b0ef220e43d98fa30839411e0fe824305c608aa822c745191a0bac1768c9f19b6090c7fb5023813e408a821c65509c540f67e087748f9f201c3e7502385de09fa7eccfe70ee90dde10583769f43091c64f43a99f420ea4233820b06f2050c0da43a9a07a082c3a28c8d03fa0dd41c883a3074a336c64f8fd90752339c31a864d048e085c3ba88450efe08bc115805705820b546318fdd19590ea61ba83a9074e082c1bc871b0c7a050c37d84070bae408c2cc4fd984161d1464680371fb141067d68ce8a07f0a3c668503d99a240ee3a28c8d055233a281cc6530c5940de1588280a06b1afc8135033894200a27d0ccb70e8a32347d08241193e0e94105825919ce195c1b9c3730479409610583729fd302647f44fa19f420e941ba4f7599d6336c3498f7486f7082c1bd4fe98e8a323414d81fd04e640a4349840b1fd233aa1bdc01f06f53ff61b9823e9f4332dc1058c9f1f420b041658fdf1f393e8665b8ffd108a1dd4668820b0e8a32340fe829b204a33a431c8215042e3e84015803b00663dcc0a18ce118b6190c2cb815d0df606c47c24ffd993e32dc7fe8374a06333a46758f77204f1a3c34d4ffd8f1a1dfc1058745191a07f41c890270452185c327800700ae33ac631902f04e63ff4656502f8e8a3234816c29b19a10dd61058374a0571de420cc8390f661062814c1fd050e09ba813c745191a07f41c883a5193e0904115437380320dca812c3a7028a0dda811c4c30b72195434450218ba616e280fc71b198d407631e8686a0371d1464690198c7233a2809d01319c1405e034823ca02b19842dc50138e8a32341c38c69202301347cc500f840e1d146468cd11f420e0c66083a51ee5206e3cf88391035403636e833ea01708043bf878d045a402600382728e8f211c3a35007867e1b64674500599d60c446314fc99f9209ca801c7911fc63ea2800c69319d51cb6396800a9fff0b4419f4ff985823fdc02b8cdb1ff208b27fec09f06120a0a0e6c1cd01d53fee0ff82c1045608b41cc805719b60c146314ff98c9e0c1c6754ff7858207fc1cb822b0452193c02b8ceb0612318a7fac6cb0cdd3fce41c88249fe321143d147398e721d9a7f4c30d19b531ee63d84069fc301942dc449788ea125a7dac0690b712d963288686964b194434247338e661ecc20e49818d360cfc7f688228e8b33447f48fab05662d947f48fab0566316c67486451f6a1d1465b8205164a3f941118ce10a16004427b83791982102466d830518c604ec07c8980964b3f847f48fab0566316c6748fb51fca338428584f716493fbe031823a9fdb211c3ce4fe19fd208141608fe1193e3fb411d801705053f861608745196e08147f04fed85821d1465b82050cba0a0c675809f05a6318a5b2c645040a2d941114feb8cae339a5b2cc5b19d23ed40278ce10a1613dc5b2421f840a087a7f4c645040a087c3228745040a0aec02382228e6f1cdc4144fe7908a1dfa7f2c205009e191c1114fb5840a19141118011009631a466883851f691cbe3bf872f10421a6a7f1c7330f053f861658fdf98c63f7604f828298f7066463d451d88ee019428e865b094d3f6e1be8cd09fb331a47ebc14306f13f5634882709fa70cfc7e8c77f108a1e6a7e7c79b06813f363c08fc5908e1e3a110c20505d63f1411086211f793f2e175827c9f931a4467447458e8a3eaa7e3c41904de3f043d84225840a08927e2c00f04fd3f0e23a804f0c8e124a7e0c8450f193efe62d81b118f53ef611d801704fd3eee0a481b88e97201c3a54fb990721f323a2c2b518b633a466882af195a1d147dbc2050c8a088a3a2c0970d2208041428205002200ac0278ce109ee02b43a2872f0f1a09d42068fb586f233027d5c2051f5509ee176827a843b081410e4fb3840a013c32382209f6320947d7c8390ef13eb631c803704353eae322821e8c1317443044fa98402015c16b822c9f4f1d4c079c84b0ed103c6078801701e53e866468cd1071e31a2548cfa71f422a442a0852b13653e9e7d38a91134214bc4cd4fa79f4e302c2988c109f4f152429e8c069f4b3e9479c84511e613e9622a84591e853e8e6688459198d3e862a785430a6e308a548c9a7135614d44cc4a8f80aa1934116468d8d1a294c5488669151d3e7e41b87d89f3b327c65b82c319592a862ec85750c11035606a81ce8d1b1a3452c866714ad1a36335866d15411a2e34686210d15323e1268241191d3e6e2ed860a8d6f155c29044d386061ada261c4d3098616e2275c7070b71139627585ad09c93e6623a85970c86125a4e8c2c1018e272406589d09f2f17840d6467590921fd2339c6750c2219ca7cac4ed09f53e4e2ec855d0c0d3e4624e85550a413e3e24e85249f1b159c3034f8b992e32cc1288cb89f13061c7c3c76910961d727c2c3f90bc606b27c1c7050c591fbe3e588470fdd3e06348869a9eff192c34986a49efb18f4341439f86ce0e7a7bdc16302a206125b0c4291ef1179e36486c31eb116762c3859d0bce1642506ca0d16c22e641e88b6e941b288450683cd14092d861ef83d516c13de60b281c09eef33ac67486c5196d3dd610082dd081609c27b9c14306ed343e0fe82169917322c019802f18b1322e687802d1915) (ReplayFast.packedGroup 6 0x1e3c423879d0e65001610d800506dd1de60fe86cf06861e7c3cd8839108a1de43d2882b0f06086c002836f0c3a186630c86a28f07184430986a28e670dac65b82c10e8a323419e83430482096435e86cf193e339c675865d0e36185631e868487271de441c88250d350dc60158cdb04de33042048cd086d70e4c1b842118c2a18440fe87830f4a08ac108836a8727185c1c98ceb154e33a21c9c68f19d10dc60158cdb04de3304416864906e20e441cc8393193e331c17b8ceb0c96339c31e871b0d0a0d3c3dc43718c9200ac66d82c104de33043a28c8d03fa0dc467582f105ee0bf46568c9f18c6103c32680570132339c13b863d0dc61e4441c87830452090c80f868486e318640158cdb058209bc6608745191a07f4327864b193e339c17582f5195a318c207809904ee1e443c78839108e1e943db837106d61ccc09f837f18d2331c38d8c7a905b33a4553882d19d52a9e0158cdb058209bc6608745191a07f417882f705fa32b464f8c6315520e6402b87911fc608c2416cce90056336c160826f19821d1464681fd105a211c3c78aa9195a0bbc1758c63193e015c1cc82310f0620e44178aa6955307f420782931fa920b667482c1105a2a9e36086a29053165c37d430d8d8e1a8a162c783107220bc351402b8e8a32340158cad207e0b12015c02b0e8a323417682ff196e090464f42c580561d1464681fd058a20e43c88aa7196e090464f830d06163f1a162c02b05821d1464681fd0f060b1417982f905f6327c6318ceb0486091c02b864f198e339c118846107221ee638d83fe858b406c0158745191a07f465b8241193e0c341858ceb18c63dd43cb87bd105240c2015c745191a07f41628c9f05e60bfc186830b196e32b46758c63050e1a4c7ba87910f2e20e43de8779105240641378cc10e8a32347d1838718d207f410b802b007633846748f771f3213bc34e42c5858a33421d4c1fd0ef21e0c10b800104510b161628cad04de33043a28c8d07060a3c1628cad0e8a32347d1903d0eea318c42283111f9233aa162c26f19821d1464682ed060e32dc675864f1ff61dfc42288210eea40b4675826f19821d1464681fd1f4633a47bb86390d1e1a7410b84ef0076404a137c745191a07f41d48cc704de32dc12a90491fbe2aa43ba88450efe0b1464f87b9155a336c62d8cad060a3fe46314c5b955a336c3dc82c5193e41247ef8aa90eea21141d48cc70e8a32341378cb704aa3f2481e9004955b1ee416082c5193e41247ef8aa90eea21143c6877f0752331c3a28c8d04de32dc12a81fd072e3fdc1158229195a185c80447b98752331c3a28c8d04de32dc12a82c50f723e748248aac8f731ee47ee8c628f730b1464f90491fbe0ea46638745191a09bc65b825504160b2c81e8cad0506027462d845d1fd10b168248fdf15521dd4422878d04161d1464681fd058a336c1da900106f63ff41418c63195a3dd43dc5001858a336c8248fdf15521dd4422878d0e8a32340fe82ff061a0c2c7e38cac9ffb018c11b4fdf84de40bc65b42c58752331c1378cb708a641243a28c8d04aa07f416282c11fbe32b41818ce91eee18e414f833f1fda08527f4d0490752331c3a28c8d04de32dc12a90009fbf0b1416083a9198e09bc65b845320921d146468255050e2aa43ba8777108a211c3c6879d067e3ddc1878c631fd23342162c3a9198e1d14646826f196e09547ef8cad058a114c143904915521ddc423879d200d3f7e1d48cc704de32dc22990490e8a323412a8fdf1fba318c7fe809d18b6400614e80f915523fb419e4ffd84160a0a7eec20b1fb93fb67f687769fbf09bc65b820b059e3f7a7dec3970c9e411a554c3a9198e1d14646826f196e09547d143738e1e19ba137ccd1207609bc1b9427b813a09ea553c2fb20021d1464681fd05820be4139809918c51ee6675865d1ff909be13783a9198e1d14646824304ba327c8058ce68f271ee441887928e67112c21a444d8bbe16e21b9d0490e662a9a137d04919b6334481d826f195a411439983a9198e082c3a28c8d0486097464f8ce70cae3ef2137c20b20760ea4663844d0e661d1464681fd08162aa4121825d193e339c32b8feb18c60b6c04c826f0f1e211c3db8373072210d21b9c20b06e541167d18775108a1dfc8224fbd85d63ef2822c7330752331c105904504f941261d48cc70e8a32341c68fd718d1402e10583b50cae0bcc11c4fd784163f5a7e4c69320153f1e6758c631eeb1a4c16f809904e51cce3998c9f1f8e018c17a9049195a0a146688fc90752331c3a28c8d07123e8c3ba88450f1a082c11d82370cba0ed47ba4feb85ea195c7f74fc98752331c1058745191a09747f5823a9f8f1ccc64f9049195a318c7e382db05be336c675865d20993f1e8248cad01320a141d48cc70e8a32340fe8cd107123f1c7d18775108a1e347e44fa38e8a32340fe8fa29f8f0ea46638745191a33441c48733193e4124656828503fa09746738657209a336c226840b1f8d40f602b82d703fa414411686110c2e085481e904ea0a307f43bf8781108a211c3ba878f042a184c8274fa3a0320852399c3a9198e1d146468243050a0ea46638745191a07f46688fa3071233a431c82150e661de23d6c0eb00c216e21f8c1fd0c6a1c3c10a83f10eee211c3d6504f81320b5c139500b85b2193c805504d8416)) (q (ReplayFast.packedGroup 6 0x12022c9c5870b2508560fe8214843707f410d45158bf614522c8c5870b21071e2fe81c6837f17f40df41c58bfa071228cc5fb0a31144e2fd85128a2f17ec28b421983fa0862109c1fd0425002e41c800a8e7f20e439f47cb908e1f2a3bbc8470eed201e42388228fc320dc3f04759906e1d623c5c8370f151ff642087fc900b210441f47ff90921ffa3efc8490fbd17c642585f08f7b1ef441a48038f7a207a3e8c7bd0fa11d4640387508e83201c3a047af90621eba396c8450e592006422882a8e9b21143a645f1900617c23ffc8050be116ae40085aa8ffb1ffc2d547318ffa16aa005c73100154226326822f83fe08ba843c165038317f40e050858b92180e2fc8602874f05141d38376a10707640b481d096c317f45b050558bc641520f0c5e103c11de61fc87789eeb08047ba50238412408a7f7c2071fdd420632286fa89a719742694223840a088a247c475091d125623a8494847b081c11e423f840e08fa11dc207047508e61038238846f081c11b449188ea1242249c4750925129e23b84a685070824141427d841209f2140c209050109fe104827e991b1d146464cc184de33021bcc20b06f13dce1058f729f0b05b47c2507f83ba204a7f5c2071fd5088615782209f1b17647c6507d805220b40b381a6a00b07cc802507b817606da83cc175087e075a83bc6430c5941d624f85b8a0e700a40b781cea0e306fc2f785148feb202c42487f50b1b161c2c6506f807e0234836c01902b93f7e0b184198b9217e40c38fdf08313f560b08fd4a0d700f404350698266023a833c1510f1d418e0da81b702b6055483150658ca61a22831c0b10051418624e85b88997132c2dc4ff387ae058c3c747cd8d3a3fcc3e647a389363e5425d87a30fbd12e63d284b88fb320dc2d287d90979406680c8710a0bf155c281505d8bfa05840e0505b8ec2061a828d05116411f5e3948b1e8f8721043eb47718ee21f0c22f5059887e10120f0c16903c202140d3505796421c9c58e50558e060fe439041e783ce4012826c0752099414e3f287d28b1f161c2c750518e4a2c7a826d03b02221f5c4208756a097126c25e50498fca1d4a3d4c7210caa16e21d0c76d0f520e8239ac00b100e1cd2823c1610305411603881869ef317f42198f788f8f12f47cf87628eb71f1c3ad504182fe32963b08756992733bc649824719491f9642587e492db19b46644189866e0cd44b6417f831216840bf47678ece17ec28b87c70fd940fe0f29012a07719b42e58075093614dc25e50318cee1baa817c7a710113e2e74882671f1540b62af8f8e8f3320dc3cc502b8cce12f21e0c34f08d50efe1df85b7078140a60b0878ea03f05640b685d70351406e28d80f0a03319d441e501786b211c280ac58708f616323d3c84b0f4d404e2ee860a8ff7212c3fd85aaa01f15cc806c5d90c0d402e1c18dce8f8b1f1c3e247eb906e1faa804c0bb0ae2141a803c073030d0e7e37f83d3073d40162bc860ca003195c3434ffd816206da7fdc5650a493fe62b686069fef01cc0c04fe98b8a153430147738f8e1dca3d4c8410f513f7e406876190821d827eec7010c5933a60b1842f1fa933862fc81af0c0620244258161086233823b4cce90ed13f562e485f9035e3efc0e04fc98176156c2824fc783e6182a7dfcf8703051ee60b087b88943076c0e8409182e612842dc408f811e00340484fa38cca0f2c3904f9d80e612ea3afc5f30b0e05842e485fd0ebd3e661b38f149eef05240da4ceb8bc60fec0b481cf035a026c02c882c99d3212c4044ce18ed20702409c43b02ea07423bcc5e30ef103560b980d481a303440e7478f8b86161c3c7481190221f0e40987c298f707bc7cd4c698e06316e2ef86810e412ab62ed8aa6955305640da4aa783ea182a416c15702a600a23eac49d09d11ee62fe8425035e07023afc5910fea21243b5875f101606fc0c080ff0c051ec625f87a58fea1e8e42487d48f1f16440c1878d8fea21243af477f8fea21243b5477982da06a23b2c0c90221187637a862c889f204c3b8441b8ed2212c3df44198b92180a10bc03b042d0ea62e9859886e3120c2cc436b87da173c0c3433d80fa1dfc422873a84e3198432f85b88423081c33090168057081c01583b30b721984825402b840e08e41ff8701202900163a28c8d06d632dc816836b196e08441d487650056336c668844f067a327c1b882c104de33043a28c8d03fa1de46348419000a106c3d888450f1a09c4656830118c603e47df400583fa184c30e800488330dac65b83a90056336c668844f06e210643d2477987521d943a28c8d03fa41023b2c3a90056336c1b58cb719a2113c1b8902a8e67204c3b243a984de33043a28c8d070633421b7c457201908461b58cb70056336c22b8210867b0dac65b8745191a09041378cc10056336c1cc8371058207f47d18775108a1dfc3d1822900120da2108c37106d632dc0158cdb058209bc6608745191a07f41b78c630422327c187830119d632b434982710f1e211c3ce86cf068508461cc8241067a1e7c41c821107510dbe1b58cb70056336c160826f19821d1464681fd06de327c1cc824100ae0cf47e8822886df1ccc1b78cc68e670dac65b82c104de33043a28c8d06fe095419e8fed1f450dbe807837106d632dc160826f19821d14646877919d60c0c65680992052) (ReplayFast.packedGroup 6 0x91c703519fa366467c68d82931a15467e14c919ea36734d473582911da146c68d88295054e39028d8cd23051e34528d7c2991ea946b6123824d1c8946ae8d591ad1db20a5469d51ad852e0ab468e51ab9e8e3b2414c8d2ca353065c04351a79d420b6c6aa50938b7a424a8d2c75b1029468e0f181d08ed316f43b451a18aae181a8cfc2ab1c713bb6023821c94bf10bc2168a5e9d6f3b94776840f1d6d4676178827ca337094c7125199885a089c6f25197879e39324a1c9430a8e15445184943929215144a1519583ba06da8c9c6ab0dd5464628b918f8bd2180a831c0d520c54636025804f0b311ff62b486f28bdb1dbc3f5876d0bfa032424d87fd0bda14521b8c5d306e1462e0a380288913174c2448598a31320143885187808a01242cc5185813603ba8c1c6712303200c3be517f83e206d28bec5b10b6a139a06bc4a501ae14828bdc047037545e60088376a2ef02e40dd5167a2ee459c1c383851ba145de6c68e03071e3732882d10508f945d60ee81b482df05bc0e8517383e211ba8b8c67100fa20763a0881ca2df146c2c051658e462922227d165089e436284dc173213545b61c18db0a16f17ec24d90b6a033170480c8590a2d715bc306516980da138a8b2c16522c9113e22787aa89ff17dc23d84fea2cf36441c18d86a2cb10bc1cf5163861209fa8b0cfaf0e91457e2d8860aa0db41b48b0915f1d720a9c68c5161850e0a7414d8d1aa2bf0a3c1488d24a0db41b47228d07052a38d2836d06d1a0a0a8471c515d850e0a7c14d8ed0a2b70a3c1498efaa0db0a2c1448d0aa05305040bc4fbf801a41b259ac04b0439299e5d48fbf166a10bc5334fbf886610b453f483d801e007c0ae483b86ce3812257c5f3205112ae2c384ab0fe61fe433a87fb0e7220f40c284af0e2116760b08fbf20b9164e026849689f301cc20c44ad8bee13b425c86d309f112ae2c3859d0b2612b40c2875d0e721fec42184aa895b12b425a87fb10761c428acc5f70b21455e26c84c70b71455632a86530b71454e2f98590a2a316f42e185bf144d453e31e86faa29b18f43165149a2922e4a8a5c723154545265c687231721451e0b1839ea28b058c0c1514388f6163a8a0c5610c1944fe022815ca27b15b4306513b9f8a1e7289cc48902b60ea285dd00f0ada42ea634c3f718d11da63b49118a26f01c40bf51358bbe1a042705133801e0222898c43908d544be2df84f8a25b027c014512b864e0442894c5610d5e1bc2893c7610301449621c83c0a2470f440c1504587de4112890c09d04fd447e0d78b0ea23b017483544ab89561c4288dc075022144662f98602a22f17cc2fc475f962207d43af511582a22c2a889c47b1e95444621980c70389443e21781af101203cc84351098862070a3afcb110ebe2c724f8c3f70e061c8433d867f0c591d7e58d89f313e244245878b0b035e05443af510d808e0892885c07107de10622f7c0c90bde145a884c1dd14b9441e064810a963303240df49f183e225c24f7c9f113de172458c49f18b8616f44f84ce180e23382882c7d10ef9440e07081cea203129c2dc50a1819242a227fc58d214213fa87fc5f71f2a42842c650dba1b606fa87ec643091d43ee24e851ea1f313b42f850f7809212423fac47b0be616f429f87f50c0543d63218494a1e7126c28950f181be039401450bf893642fa877c5590a0543b63b4860281a305a406880d5105943ae2d685b50355191e3238496a1d3151c30150d78ad2435a873c10b21cb02840dc50e38dea3f72870c5b70359437e0b481aca1bb163c33a880b0c05436e2d3851489f711e427d50d9885e06bc84350d7816a141a83ec16b20f917be2f781bea1ab12742c0476782c203243b381828f6311ec2fb87b10b1d434e0248492a15f1d8485750d181ce073a867c09b018543362af90aaa12f15cc84b50cb8936032486590aea09b41342c850cb8f8612f2864c5d90c15431e23c81490b3143162d38186a187028428450c180b2022285fc0c9108d42f63f5876ea177141c2818049092942e63c6817ea16f16ac7cf84bca16b201c40c50b3807e02223d2c4bf0f4a1632858c0b50a0942be3b687e9108d42b601e80c3002e0222855c49d0a4142a624d85149093010c248417782ee2122853c5db0c0d42962d68606a14703cc0df44f988f6163c27c90a18fc21fda839c0d5023602c405b9072897317dc23d84b90b1d427e2e8860aa13b176c7e3509b82de00a284cc5b1039d425e2ec860ea12b190c2494fdb9fb63302849c6031016424633a8590868b343c7f68344a11f13b428a508d8bde1452845c6351a1d41c60b78146a09f18fc249504d8f1a060281bc5d10c0d40d638784be8a2713b42894fe98b661c827efc04d092513ee05084fa9f971e342c74fad8c7e123a7bdc49d09c133861eb8fde991f00fc0218598951f05dc425c05f0b7121260b88028908f17ec83848458a6e41321f8c25d07e121062e48ce0861b192c186483f8b863dea0c4c329031117e62fc8fe8842f18ec10b48398c6240d213dc2b104f520de1049036906b07fc82748318496323a415c253151d208e1038fca903f07f47d641c38bfa070a114c1ff04510db6101836c86d3080c1b4422d83fe08b2118c1ff046108ae0ff822a84e708041394275840209d213bc20104ed11f6239847c88ff11cc23f448188e6))) (q (q (ReplayFast.packedGroup 6 0x4ab421889faa55b253450a92ad13f54af6063831d021d4aee0648bc8a5730d3c23752b787960f028afc55f22bd236e2968bf282e707440e9809b02e5236646c88db0051435627390d509c94ad602e808aa567148c293849d0b094ac64b4807315d94abe29f89a0a55b06bc955c0c70385439e0a4817d21cd4aa6333866912c14a9e2148425172d4a069408a7ea54b003400780ea8fab17642ae87d4a17b13b406481bf217a1452951c37907914a862fb9066a53f05540ad802886d710940b092331f0e0daa94eca5d162e03244b8513f836a44fc0db529b9c96456c75e4d619afa354c1478d609e4702cc0db4ec19d823b64791840d1e8d3b0694d8ed108123b0294dc40f08163c6294cc4770b714a5e84a919aa0fb16c483e529585da0bac1e3414782ce051a035c16b00d54a4e105820707894a461bc83c4a5031094940528f89d2138c31f8496a51b016401e808a936315242a2852f13614a2e2c385f70ffd4a262a086670f61457e35790fa90ff237c46e882c81c7038c293487d90fa21fc01441d5a2be0752943c5ad0c1d12e60a884b8a50b05d421f81d0a28717dc8a1417382e6050401452838cd2199c4f15281884229ea903c207240d48661039218a39b09348e650458b9e4112839c12d20e503460ed80d08f6316fc3d844b98b7e12e2608cc071821471629c91c4a35300fc8d450938be6424a8adc28722b544460b29110907f0f4441f524f8c86493a8d1c169234540a602d9028a4ff010410e421783fa085a13dc20904f549f60a885c90be616443f980f320b943762de85f321b949ee2e88598a4f307bc80940d583b6035293bc1d903692a860f98aa0a25701cc895527589da4722939cf351a5213dc797527181720aea92fc1f1036e07c480b925f24df18ac313862324db3c4c49b525f8c1a04bc238505f83e211d48cd862b0c4e188c37d85e322fe11c4236834d24be06dc09381ad02d21122719c1ed202533be23a905e992733bc649825304be38ca89ac4750176142275ac6b50a4d39fe31186fa99df33bc75a82451cfd31fe2bb8084906331fc89a88311c5e095c650526b88ea11dc2f084e6a4d311dc38e87150b71499e1a39130a4cb01c420c45718ae24972931c20d233e0aa48d852618a8613fa48ad1b70571241e2ac925c920b14a4848925d120a14b429f8906920b24542998904a4bb11d4281519b8bae466a042c47508ee02142f084e2a4b7240c393893aa22714ac889513598fe32e472482451d21424623a847722693c6e0d787689e273c4c394862d24b6240c78d81b50c5a1af400a8027029224ec46686f7125a05742de85f307f6178c23684710636088c0db80a124ba1ad492f8377089239540b486cd039e06b4062811900da21ac08690910ea9497e1fd870302da3f5c90383c4a4bb2334013847705f610e41a6843d05f20ddc46f886b11de223429383671a8a248a8cbc5e308ee1c0c0b685b89e3718b4481862d03e207b449d88cd0dee24b42f9886b10ee15440a890928ed31da40e04d4581923512789c9330c5939861b391969cab39547898e6107063cda789c37f06fa39b272ace551e260e2478d525b8e4624ca92cc8f308f623d292bc91f122611ec4965255853e0a4c1558eeb1d8634a441bc09d106d034e0698520a4a7158c928c1f30c193dee2af8f7aa49f165c24a524d8ca218b28b1c09f22c5492e0068017018549264c98be70a862f7a923c6ad0c5949164c5842f130d393602b8e4c905707fc415511d824e4472921c05d010d49068c0866ea47f1904886523d8e4e2a7a91dc72717a548e62128a14a46f0eac91ac657047148ce0d7905ca46319040208224a45f1d043bd522d89ba022a915c657047948a64aa8425131548069008a8ca44f195c02e823ca44b10c454652238cba08e2910cb5b243f2d643918b54a43b02e40db4b3980c608da4bacb39019225d290dc68f0d393dfe2888f7ea433195c903521780ba08ea90ac05d046d484e02e92118cae08ea907c0f70149483607b805300f1482e52d8433159d48267ec91f097bb17145ee5205a40a1dea903c23b003a18b2902c74b0149480e02a91eca40310bc5dc51ff8cba08ea8fec397045547ee02a822ea3f33f6410a51f78d2609ca8fac6cb23e7192c33851f180ae0b948f651ef8d1e1b0434d51ed8c9e08b28f5c099227547a622283c2a3cf026c07651e5813e0a0a8f1c809223316f488c51e1845a477e33891dd90061e228edc05901d9476632e8feea3af00cc109439d8bc61c821cdc39d0b520e6a814c18d205147560178d0ea3a701a40318520a3a300cc68751cf89a23f0a89dc693058e0d0489d8272a39b015c3268e4d85960d047e8822c9b5b184430b869c9b37366c6d6838f1c99366e1c283831b35472e0f681baa393126c2998514a38f471c6dc8e5b070e3c3a608cc11181614cc61151c7a38e36cc1c68e52a38f0dfc1c08da0980f151460351c58a5e14d46044c078a72152c6034c118a5a14fc60851c380b6063404651c18d56128c28f51bf89ae18fc0218494a37b07bc84b51078a62441a27fc5bf09fd46ee06081b8a373349472282ab1df546de13e8283013a0afa8dac0430c7e135c249519b82b216628b9c35922e5325e5618667157931fe64b8259049a099463f4c97a336097c1238c96a337466c641408d807e02328d9cdcd1bbe) (ReplayFast.packedGroup 6 0x1ce40df905d018a03fc063841f219a061c95b8b4e8a1f497428791c10c5a24441b8892a8be328ec43b88750a27156487791c120ed0c4e0d781610a26031406385f11242248c5a7834f0f8e436482e8b9f083e05dc1e08313074a08cc8c547c78eda1d848228af68be3241c2ac90ef23824cb432188b90c59144e0b081bf0ede03cc3ac8809021e042c88c831b00e6143c483855921de1bbc37986430d5e4934451831d1171143e6098371186d13e627c85290a8e15346128a350a1e303227cc513018a031c27c8a3b10ee21d44fd834f0d5e149c251862d0c7a1baa27cc1af0b8e05842f8905d083e1f1c2fa910b15ee2aec86683c115de0f2c27c47c7984a2d2c86686af181a149c57980730cda12643e390448be3171c3b680f30ec2202430185f5184a43345c08c0d07ce401a289c1af0b8e144c51a8a3b0bea180c404880d01e61f0c0df92ad0b4e457c51689ed00ea19b425e45138b8e05840df876d01e61d8440490450c0617d4579450f8a1e03140638f8f0d5e2d2a287c161035e4dba174c43105d10c560f680d30b8e17f49b8898b129a06bc0b08513135e4a8405a80c103620a0418a85290c0214cc28189a508f20dc44dc85870b1a1fcc07985f10a1e06fa18ac161131606bc2e3928b018a03344bf83151372424c0a88984862b0d3c433886b0df22614923844f062a10e44c3528b837e1dbc07987eb1012180c88c85e9137247241b889a48a2705840d7886710d617f42fa84ed0a5a180c4208809101625fc079851325160d3c86c81bf20ba1a7c4dc8987018a107c18b82350df218b29b8c1ed0a7603249b88a1502c24ddc95080a126e606fc2f59374a6ef058429d8bc70bea4dd68858ad4a6e3032429d81ed035e4dc495080a1017e03049b981bf02c227cc4f6832b108a28b47db8a070ad2083c20a8e66a6e714ec2e3876d0ede03cc20c87610fd61d64404869f021e180c18d85e90dde14548e485690b4e28b48228aeea6e3171c0d790db019228d40b0936f837e1db43b0904515e54a86283856923234d7c0dc50db8a7617d4301880901e61f9486d50e98bea43a2884c5eb0c05436e27690098192436a282c48306e206c428242e9863a09ac17444fb9012421220cc76f01e61fac40491908277031c88440d381a607c43938b9b16e2113c5dc40d383e2034c393872317da402460140d383e207ac3938a2302c21c9c2fa8bb9035e034c59d92a102762f8c29f8b7107ce106403b8ae282771c9c3918c0306a205842fa85c70aee4d945fb8b7109da14b41f3860308322024405880d00da03cc3ef8761037e411c0628149027613ec1d452a18e4e2ff40b092a0a6cb12747fd40d38e4e2ee40b089010e12496c2fa88410a5214fc2968be317ee034c5fe92a1a6ca4a845b840d3893a034c37c913902ee3e0c8104fbb81423eea758c077083139de1f392a099cf339c73b82451d614db625185b8a6d7455434248db8a8a236a870c5af21c14da606291088273028409c53678ae223f24fed36513c20f944fe536587de2b8a9b1cdd126c30a4c6f5535f8a12493e026924ea68b10a49a2535d8826105c5b4535b8f7a1e221f5c42515a904f61f083eb07da276a09cc139027a03142948514a6b310945e053578496480a9aac42b13f54d4e0628f90a6a3190c24b4ffb81ba1abc7fd4f79893614ac25d43a182ca10cc7bc822707414d3e3f68773037d4d362188b3aa69705847c481bea6933e9c08853478c4600a29a2c42b16554d0e31d821aa683018c075531188f64c44879c52b21e54cfe241919a95cb2b94605866d15e12b96334866715c94cf61f6859ca50f4a1c28f533b8aae183a99cc0c1036d4c469889334a66f11ec99a532589da4c925decad30cd22ef299ac5c10bee1632977d19b252e056497753338e0a41d2998c2b3259d27e606380c913f14cbe2b090368fc73f8c3a444fd8a92028c3f184fca65b1abc291532b8a623e52994c325021d4c9e7a584f71a614c962988514a647150c27690a0a643176424e855d09c540ce23b9032a63f158458b531d8a86044a3f1c10f0eb61f8a98dc75302214c663a9810ea62f17448c392eaa62b02cc0bb44fd8a92028c34b84fc8fb31f643b145a38bfa13b40648531217a06fc2d187ff0ed54c4e05c9120a4e30d5c93853118fd61fda289c4ed0fca17c42d18512a61f2f4c2128c009b6b011c7db4d9b9b36395c78583871b694c36138823ca617188c31386849d6b189c23b8eb4a61311b4238834f08914c1e31286290d09164e3108592a60b0034061530381364bfa980c16700514bfe02c80ea928b279c03a8944a5fb01d46714647809e191a97dc49121ee01340dd52f980e62b4a97bc1f508e14bd60258222a5e7137434552f1813603aa977c04903714bb611b823900ce09c2975d09524f54ba62688c8f092506162e7816103094b9e1028209056d4b965e9842f1749282e2278a0a9dcb3bac1c28ee4a5c701c463e52e18d7a19a464b504f899e413a96fc35508e14b762d785b107854b6e21c8282a5b3016404352d7948211ec51652d58c8a0ad488652d394920fbc5824171877e0f1c0b88378a5a3190c02484968773058458c43b787720edc2dc52cf813a030a966cfe509c94b2e5e9843116a94b262528526a58f0d5437752c5886248ca961c1f1202d4b0624f8662a57f0d5423552ad942a)) (q (ReplayFast.packedGroup 6 0x1db43b780f30ec21e6440485051f220c4c3e380c522c61a7c3af82e90baa15445ac937b062211ac1fb93788bab15541898f912232311c5a8833326f60c4477f8ebb08163bda282c5050aa24e0a282c0f310121dbc3ac85c92232311c61b80c908321b3c088807115f50dc637b8161035e06fc06280c91f2230f461b85510be62bdc5c183e324c90c560c085c902aa219c0698c510aa24d4c3b680f30ec2202488c8c4906e205245c9904707c62c1a0c0c1bd0bfe03d40fd85c902c20554433844b272e141437b8b3d0eda1dbc07987610eb2202488c8c17188e01cc18a8181186e05243e385d50ebd2cf69cb86f702c204ec86c92332732107c59e83f717421c0c2ff86f5270a05c4623892b16a208d47894ba18b922e445c39119101a20543b0875b26e92cf62e4816117422d8c89391189213128c2934847811e0012282c0d3183e01cc0aa8c51272e17240b088670a0a1db43b783150ec21d6461f81810f8e052459085d5866643940894505983e314407a93910f8e2c845c9808f0d162c1c20a866b19a5055643381af037a17fc07a81fb01a605542828a4b10ee21d452085bd0a264dfc51d8a2d01920c540e190d9255a107c50783f7078114160aa8867037a17fc07a81fb0896034c2e492a10362030405f875f0a0a15a42ad925d08f217543408c6926fe1ff41ba821d1196237423383d11b35175662485d50efe439a282d2a1017e02842e48161108e1bd424a90ef0a061414294876f01e61d6440492bd2232242418a8c36908f034c49c893b1892307c28985f3108e30fa2eac13b2722457c5ad450582c206bc9c981bf0ec203244068c13222e30da0aac0d302aa1bdc525415590ce034c2e481550dee24e449d8c1f0a264e4418a8c3e82ab058407a85690baa141449c93911f0e0552484c90b12122cf4316834f248e40c22e9c5c506290556241913906e2174c858814902aa40cc8b48180862b1534064831490cf06f42ff80f503f6034c50a88ef11da2f5c9cd8bc126fe2f542a886f7179e17cc88c939517923e440628866a6ff177c2b4937f0c394e6e50a85c902c2034c5eb854d00e61bdc5e79119101a1d840c0815116d14e66039807115dd4e5e2a8854d18394e562a880c90be6219e4338ad495a701c45695393835e05842e481bf0192304c61b8073030205445c14fe98b5a3fa22eac5d50ad21a04241837109ca138402f91a8a71f0fdc8925353a7224d4c9c75391987e03249c7c1af037e0584525538d932e1ca44e1538b8cba1ad28f1d38b0aa22fdc8f18bfca7172fcc5fd93898a76478e9c391e2a69f312499f8c1e8a2f03249a78516862b126c18a53878a764cda9c2c1512125449e4068151224d3f6e7ed8cc6908f14ec06485c50bf2126c40483150fca211a9c1c53b18794e062fc853b18254dfe33b87010e42119c379537d854a342a574c027002a05724b3c96700e62ba26b3c67b0e4133de67b81031acd4dee7c882fd06254de65829371174d428e3a985eb21454dde29c80cd0d4210640e2537180e24dc29bac181029206e48dd80a102260ce41998aaaa6e716f48a9537187ae061a9b7c6430a05219e2e48161102a1d6c406876100e2219c9325369803a008c23b80eb0a414cde3f280f3019242360e281c30b4e4232998c16103894cb62e39152a6530f841f689fe8e0f196438352d3818e4ca28e4c67d23914ade0239330a51717848be81aa89f3171c27c4b9588622e528e4c6790c59463e251862ca31714ec5ed510ba21626342a88be0a21715342a589948ab715a428140dd81ba156c29150e78be61632758c32f066a2aaa282c5550a09261e0a49092862f08d418b49218f9620622f7c0c90bde169c28c4867a1ce0602420c073000904ee0d7813a8a1f01d425e43138aaa43ea069c7230e4e0c4c601831303da1c8c524816101a6270c2878bd5035e21042a3854d186230747c880c5037e1db43b0904516092106391831303da29240b080d31386210461885f522162c12420c3130e4607b452480d313862f540d781610a1e171c38487c7163e2c149698071208a0cac9a58763018a1e2c3ac8f9102263074047868b0cda334c15382688f8f03042838555232117c603981108a1f07b418980d30e4629244e18c3d0a1e06bc5ea450f819214ec0b085c721b606fc618876d01e60c543b088090936446460e8c4706e22e440a484f987ce411a189c72701a60c4c4cb89010e12496c27c8bf70a262fb42a38727062613e45fb8bb901a606f42ff81fb0b8e2fb42fa86031012202c07986750a1e2f8c5f692ef266e2ff2287c1af22be43349b48b3a89f31c9c1898bb9035e034c4cb81bd0bfe07ec2e3853b0192436c5f692a10142030458884f9102a1d6c087832b15c513e629d872722322ff48cd848317c614ec39385c70c0617a48e487e90f8640ec57143158ede03cc3f58809231e1452189c0d3062a0c4c4358867136e144c0f680d3062625340b08315136e262c433886b0b8e26bc2fa850f0a52470431686f909f1143e0b08603108220244bf80f3069e457c91989a5083e11ac4b583cb1d6113e64c28e7713710c4e18a81ed0626285447688ef1792144c0b08bc70bea151c9ba4313862a07b406985c7035e13e495080a1017e02d406081b1050217c40b083130a5218042a6850308f2190c28785890b1a12543f987f901e6) (q (ReplayFast.packedGroup 6 0x439e0ed81ce98f313bc2c4847b25f631e22f7c0c90bde4c62872cc6f0dba31f285cd0b90f31435684b90d50b09438e24f84e6a187008c00a80c2a17f008400980c2a163190c86950978bbe176c2c250638032007c077504d980a31443948c4ea067300c818c7250e4e313279fc09f05753cae91782169e372c1c75fcb010e462c12749d1a5021d398610293470445325e04f827e96ef4b8464b866d16ed341e0f9909e82e706c40b949f1a10607748ba816f13e12e8e029802d01ee01f25afc633105611f43e5878091b3067c043429d853a341a44fc44103a121fe08a809b010e051c0144419849247f213dc1ed07f611c4236841904f60d5480b834f0dea40c446c84a918b62eac8ba8169232a073c45a827d06ea1c04041809b230a241c316887f113d23660f683fb08e20d3c831846c916f059478d48b583da45d40b481571141106621c841884f707b41fd846d08e2178c93c86f5036a06dc0ab81531fae088c13d834706a63c8c20c906325da05a40e781ad00b214d48c290610e021c4c35a8b5f11b22e8c45b861d116a23a47308896916f226445b88eb1cc30f3c11383671d252e8e46488c70c392d7e78988cb1caa1b043638f591e7e0df4795427b83da0fec23886f5036a055c111846d036e09ec7eb81490dee49e4826903316bd21fe43f88b9119623b4135841506ce3afa5afc3fb08da11c483182fb08720d341798ba31cc22f545af8aa29cc3425c72a86cd1cc2424c5e74e619caa1b0420a8e611d522b3c79a83951e31425e4c28b870aa2424a5d1cbd317462c045c68e619caa105410786c11cd52e8e5e88afd17122e8c1078e60970b10541b3820f1c9d2d7e5af841526c6385a5afcb5f170a43643bf9372a09b07b41fd84710dea06d40ab82231fae06dc236904d20c60bec21c8b0b161e2c7c5868e5506ce1b04704506388321122826c1ed206705a421e81cf02320d7a818c1ed07f611b423885e3069e106422481b702d2073c29a81aca03f07b41fa901e9143465486781ce913f16bc380889f0d023dec23a8643114618b244fc89f1142438a252c51f0a46129407550098082397632082229c87015c165822c9a2b390c72e824d1c4d0a7668a900905360a7469a50099a2a349c15391b89a2b0aa4155829f1a49341e68a90091a0e0ab48dc500985464df268ace4b1a2a0a847354f9184e244027c2c1db243930de1a592470dd52eae0b481e31f2d2e863f280f320112e7e2fd85f521f12d8696b8a34967b153c89545f18a9a17c257dc54721da44424f8d13f232a056c0b940dd8d5e0372467c1df212d219e40481c48f7f077c0e845a187561682300c4b508f9168618582368aab01c497c450f81ea442c5ef854f17fd10661fd816d1f0a1de438190551fae484c1e241c3835e10940e14155883206fc07a80d3037a05540f6850f0dee15545fe91190aa2300a2aac5590b8a4704312801321de12548af85548a1f07b4602441982aa07b4287880901e6168486c84190bc620543ad880b0cea06fc07a86f70f8e2c442e28b9b02da0fe43df910b0c011efe38190608c03300c1998bfd21261e8c0a48479035601b486181128b8b241c2894419919e05b438184188b4305540f68bb88a1f05540f6848d81a630120dfc86702aa06fc29d848d0b42143c3008425035e15442a6853b0b8a4e0461e8b610d0203cc3fe8b830f7e0c6c20883cd08bd16864338155037e14ec2a68551101203cc2d090d90b8b304c61e8b9f0d0241522d0c1bf0a1f14ec5e4448d83da2fda20cc3f9252506fe43381bf0832446437b8c36883305540f681bf05d2219c404880d01e61f0c20c81af21b207042d085a717ee2e7c3949055187a19943408af70a1e304a20cc1bf17910ba65e4842517ed06fe0aa81ed10ce03d406486f7037e44645e7848d038a174c20c869f182e0ba48f1859f8e52311a174c5690d021ba20dfc0c910ce05542f181ed01ea2024406881501e64cdc3e1875b0b3e06bc24690d9084a06fc2de8b9b02be169c38183f915c60ba45f18c5b18060ce4088806d130e06aa2cfc809266e219c0aa81ed0b3e1c0c1fc85c518b62ee43948bd48b8b20240aa81ed266e17144f8448d884a10bc5fe848d173507160e281c30b4244222f7c7e501e617ba2e2c809266e032424d85c5102a1d6c57d83eb066a446a57dc8150eb620343e182e915a127c69ac8baa891b0fe4381841f02da0f0c2f1919b267e0564246837903560064045459fa54e2ee220cc76f08321fac2cf851885d301d408582e90975219e0aa80d317ae27c429d886693e3034c61f486781a607b44f88867101244642e9934e90cf03240d78867038527c699b8867884a30122aacf910aaa4da430e801b004203aa3d2d2a725011e8e2de90e68f3316fc8a14535822a4a321bdc3b505fe0dec14144ab8b9a12aa256c535095917b629b85ec8bab076c83145058a6e42fa25fc5bf0f490dc62e1904c862b14ac3d141818bfe49ba0aac1bd0bfe03d40fd80d310ce05540c08a4b10ee292443a8551062a1bdc2ef8a412232202407990d913e2283a18aca490aa20c54079880922321bdc5204315945a1714524855101ea43649568a0f07ee10e423589ed063601d433586f71482446440688150f861d6c25f811305d311e4861418182aa219c0de85ff01ea07ec22581610b92060418a86f706e2) (ReplayFast.packedGroup 6 0x1d7407981b502922c3c7ea92c5083e4ae458444ab82a24cb20c2d3ef07ea27cc7bb8b1d1642173c24493ef20fe2aac1e5860d27d614a452e85fd02c22c4c336807709561f640c253eba13e2c6a244d3f321922c749f793eb0746107c83f93f314ba0fd41e589f30b922c2c58781af1faa4e8c0a48b1b091208748b353eba7de41fc9f990c914ba4f841fa8aab079645cc237834f163a27cc2e48b0912e2031c03893eaa7e74fbc83f8b2127e307d452e80d316394fbe2038b1124f2415a9f6c07126954fae52e8b0f269706bc9a54f998ada40da210c4211f314fa658886f727cf27cc5858b1b161e4f962e193a4a7c71c9459053d7a7ae2c829f0cb21163e1c8c58e53df83be2972408c45f102244629eec41108bd4f6e0a893d98dee2c6a9ebcb0d14ba4f562278b0e894b1294078504f8a02413a869c63f21a54f4e326825100ae0b5c8ee53d185ee47fa9e7c5b907664c329e6c64b0ce2205c7f382d910554f2e373812f06c94e0602980310c6e12cc30f80ff27014f26142923ea3bf094c8ef51b9807a049c04d853505fa46e418980c2a3bf193425a80310c6e2d7c415869723bd4f0e6f793c326c14f1e02393c5850a08729e1c2851dda30329e0c2851f6508be02a864d04a608ba93fc28524fd4efe02d8195010d46e617c91b8a3c3091c326805723c14ef626893bba75a02229dcc71b080d33f61428faa981b303467f8cfd052e34029b0cdc91bb60a5c6e84def9bde0aa49b04def9bde0a3c70b53b5a4f216129d9c64d23b94ec60cd8406843f0a1410f53af89e604144cc4c0d981a37bc14a8e16981b0ab414c8dea908b21146068def0512385a606c2a3051a37aa422cde71bfe0a5c6fa4401a75e4ecc9d889af24f228d45e3840115321c9c1b58c2d00e6403c60644018e4e30b40ef93b1135e10045a58325219230343928c3122823094065884515e5100620081df276510065e39285276a28d41f6870908962e0420093b7882238329d8c727276230b29dad03f27671c9c61653b1a00a4ebe3928c30a74b10940d793a4a75b4a5c248508d85ea4d021b4c1ef06d11f9e3f3876b21194eae37b913e836742cc044803d03654e9e039853702154b4e84d85b883c3407482a4139893613b409c8f94834f126c29b851881a349e45c681a702b22e1c0f081a7119a232c068898483c307840d381490a76424a0f0d2d31705069e8ba81a724f248220d3d279171a07640b485e3034e01b496981cf018a078406c898517062dc4563853b066a04443ac880f22322aa45c341e182d207642f181a725a6073c9d581e1274d4eae02c91850365037e06f917508814ea60ac9276a5a7233446581d902d2073c07090d1105a4b4a9d3c1d902d2073c2f181a70a6a06ca969c1d902d2073c074927903b2420c8ba84410ef2482243fc059007a21fa955c335022143b69558fa725a504ee09d854721d94aae21592aa8837117c20d87b8a74b0f7c9d1c1510b394e860b083e91f114e7e0fa909ea73b177c274539b8a361ae29cccad50862296a9b5c64126d54e5e32292f4a24f082c10383be8c0318cc3004fa98c9e1a4c16c9126906b3f9c7e08fa90c2e20d29cacecf1d4e0b5c6bd5393a72638b41298ce6a727083412f8ce6a72307640e751dd845a47743374c8b8062322a9c1c0c125414d160318301046d43460b590d08043006c01080ee94ef05a48734a63865e218a530c0b90501109e9a2842714ee108c53044278842109c53153818fa21d0c03d537f8cd6268a9bec16b10954d162129344894f132402f84a6965b2cc4532842f16594de62e6911a8dab01cc1b5444d8d0e1a14381844c8bcf1b542f38f530d7e3d5236acf571eb61b547ae515ba6f245748ad8eb8a6f33914735828d1c713e2603885c31f1248ca9bac14922e94dce12d824f1c514dbe75282431ccd12fe23d84bea59b15dc34092cd10614d8e0f28368a6a7068c0c985b8a68f066c9a3534f805e47ec7ec8d0ea68f00fc08f92d880574bb41d8802a9edb18e415591d09ceb3db473c86371ce93db631d86391ed9037e0b481d9039e037c072882d24ed05ce0228172a67f10f495c4469887a0774234531983d23e6a97cc35525ed4b862b090a6a5af01a411d52bd8bb64ab60ef860aa54f05d43df4f9782d6020c7cb528d82c60f6c0c15281831648be0a0815ca17706bc64750878ada4dbc85d50038e6a1e52647c3cd0ee2421a512cc8f25d52676801883492cf0c0432b8fee928b25144b3807700e226724a2c9451449478e31f84948c3f13c4259847c86d31774307426d8d8648ba101c387027e080c8f187751fe20da41b6826d0c3e1cb2917c5110aa541362d883b1047940ce90d8e0f0812103c6f55031a09a40c481987231801486e204840d1bd909d63488274847b084411e80670b7148265c98b710e4e2e3210cd2090431478e149881ea363005c007808aa33f37d41208de29b7b005c00780869a0b467c8d882ad052e3412362c6c5243500e601c8037007636f201ccd9d007239928dcd2d900b2420c07651698336067c0da44df834a137c04751458e3e13643454f2b80623cac03e514381323dd406787510f2944e631a8218a2571e243cb9127845a001c139511b87aa451288bc63f0d11401e2e69006a10b17d42a39084a22303048ca51098d5e1bba880c059230943e66c78f731c01))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc4b88b1b200a45ac58f8b150cce12e458548b581aa07cc4b846a183ee035445193df0d41228e03985cb02c2432c38786f08d4301cc24d81f70b961a843f487c3097a12ec3338b1f01aa427c45a847b16351a8624d8a5d01aa182c2d881f70e121efc0e780c50a2a146427688b50d422c2421e88a28d431a8458f48b581aa44f458a48a3a0a22c4209ccf7900da04e20fbc1f71641219e1ef80de8faf0f7c0a890468f5717347fb46f1819214dc24d8161215e401a300c5af154d13e62ec8aa6838f05840638601038d0f662e68073219507de06a85db255a297493c81f727d10f5e7da8f9083ef2ab406ac3d901aa07dc1eb85e30f8a2294451861c87b307dc58e83d704f61f5c58841f783ee415c5888b1d114a228c9f083d701aa07b496189710de2151c0da8f97162a435c41641f7a0ae2c449f080d509f24f8458e81f7162a415c58888a511460f5c06a8b2103da4a8455481b5016a2aac58d86fb029220b4321932d1f2e43bc3fb8b13162e3e7c81d41f7a0ae2c441eb83d9161a07b482b8b1101aa07dc23843d9963a415c5888b210b8e17d41eb8603101619d41ec901f16350f669968149044f07b40da41f787220f5c06a93e1164207dc1a7897116122aac11383d926121eac036807517562c4a41fc7c50c391ff60b68fd70789174e06485d3270e219a3e2c7010cee1c823afc75f1dde3a6c1208e5a8ebf1d7c72382491c591d7e12182551d1d12be6598c99048232121ebcb1d07ae2c443af90570e5227cc58d8b1f0f8a2c2c9ed84af12e2424c378853b0bbe1a047bd8b16895f03544f98b0b27b612bc52e83df03b64edc58744af93e62c2c1ef84af16351f161eb8b1113e61ca458f875f163627bc82b80d508f21f142f98b0b07be4f6c86e858f0ff21ce488d8183161a057c3818c5b16261bc429990e701b62c5a3e2c3d716221d7c9f38a5c8ebf1bdc82b44f9a58625c21ebc44b07ae1d7c37b83d703ba13e41c893d716150f5e27c83d713e62c2c9ed8b0b07a203541c88b0f06ce43e21ebc0d508e213e41c893e113e6405c1a78aab07ae25c45848071044e1eae63992151bc113e627c8b0c8e6738048058e0c89f313e483f8a5c87870de41e146f192e2153458944f989f22c72300cfa7167913e606a8b0d0c021bc458d86f7224a2c2458789f3258a1db43b089f316422c2c27c814901a606d2378d3d927c1180622585890ebe27cc06a846d083e2c3c0d7927d161507de0fb90168bfb3ec410b45d58bea2bea214c0310c0105e600e802702f24a621cdce9d04b23a2a191d37319350c5623d8314863f089c9f84185835e167206ec03f02b903560c280dd16222ab406a418982c6401a06fc1512171037606e818501aa0f2c5898f9b213a077c93c897114ba27cc0b08323200d037606a818501ba2c3c5558f9b214e403c294855d0aea25c40c481ef03be27cc52e929d0f7201c49a440dd81aa06145568b1081ab061455580d516220e6c58e8729163e229445189f30dee0fe45858b1b161a037c52e80dd16261a042ea8b15161e05942148411035e323c3b4831b063e14a42968b090de21abc58b45d588521ff4587831b082242ea06ec16508522aac2ea8b15161e10440d78c8f0ed20c7c7588533161225c406e8b168bab14fc88f87688743066c80884e681bf420c06f816903b2073c841815302ae43c4220439b963a061458593db07361fe49ec85c922a50e6e0c280d516220e845868b0b27b60e6c52e817515560f2c3e2873902fe01c44b881db09424a1420f8b09161e0c7c9ee43a182f60e441fe439b962217241e58b0b27b6411c191c75d01e61ee458740d5830a0fdc586818507f627cc58e80d5030a0f2c52e8b0b27b633a458740d5963a17f40c283f707f62aac1e58b0d161227cc5858227161e10b41b3839b03ba1eac399870b12e203542ea8237163e0e84191846127f63dcc744470b8b92058c9b845d596160fec4f988a3114a0fdc5868aab06b2175406a8b1b046e20fc0368077259a2c4a2fec43d114a228c4f843a182de0ddc74b4185a5722c7459092b927c24f54555866d162619949f783a116120d3c3fe8b150bfa06149b28577162e14b46fd82591f56375a0c2d2b927c24f54555866d162619949f783a116120d3c3fe8b150bea2c3c0c28b0d12e212244f98b0b089e22d452e43a1961e4f54555866d1626229495c88a3030a2c349f093ef0cca17f4160822707421c2c4b88321233211849f95199961a4f8455587fd1bba2c5497685f5091217844f9470b858219941ac85770de2488c9ff919887432c3c9ea8aab0e16061458683cb14ba06bc1d053f3a7ea46629eac18507fe22942fe81b5155606149ea93f711464ffc586840313e206740a98b0914ba0ddc1138433280648d49f95403a5da3aba9ffc46127f6100c7d5815903364ffca00d14f0dd54ffe911883127fb18f492653fba2ea11229fcc19d031e16e29fbd2b927c14f5695c93e10bfa0d3c2378b21030a10f458693d514b94fd659c81d2a7e7089c5878b0b06ce4fc62168e96a7ab4f5458553eb8abe43ea95cc18524f2100a450d19511423f5602281b499c311ec67147d983ea2c422fec1850bfa2c4420281ef20ad17f60c281ed080512262a38ce0830b2c849f7907f27e24fbc244907f07ea2aac1e581850bfe27cc2e493e114ba2c4c0b08077030e) (ReplayFast.packedGroup 6 0x4b2c54f45978e462a942cb8b5a8d4f1c0c1de865f0b6e40c46008c050d4e2a344fa81d68d5346942f846a79772034c2188b3b05d60d2c9e180d4886b1c0c195907f086a314455289f70b2f10c45eb443587660ef4300907f086a313455180d308d910d632f83b3077a10d4195860120fe1b9c1a7835513ea08ec00b827f0b2e1a9c236459785ce0b742cb46a796aa034c53446018c021a9c35e8703077a16dc2d787bf1f8e1aa45dc922506562cec4b883648d531c9421b46a78c0210d438183bd0b6e1a9c6288c050af215cc2b087bf24f211544e28c1f187e2a943788a4a8d4f180419584350e060ef41d985b70b5e1efc7e386a70907120c60146a7a4f214a437385730ac21aa422a897f12aa2a4c04786a68d5327cc54646a793ae296c039896c86570cac36786c10d8e3c1435e8b0c89431a9c30b86a8886f2a942128bd686571a7c21a87930dd60eec38183bd0766197c2db85af13f606f483f92ad210612840eb8a5d155e288c4cb8bb91fde0e441608301086e2b8c3db87bb07de201c3de89d91d6e1e0c347832b0d352abe22a84570e4e2f4c2118eb706022d5252ecc0517ae115422b84231d6e0c045ad49fb8e060ef41d9865f13f629742358aaf15f71094987872717ad2abe103890322992a9e1f3906694bb2a9454f872708d62a324fdc529076616bc2bc85730ac22a9c93c89fb151a275c4aa8a9308aa115c039808f196527ee381897e93e730145f1899713e62fda4bfc2e912fe30145f1899713e7228c511497f88aa4d6421292390de2262a3c9c703077a0ecc2db846b2062300c3df8483954610945ea44358d3e1c0c1de83b30b5e10d43778792886b197c4fa89fb0d3e0eec38183b30b6616bc29284830dd22c3c52e8afb08960d3430384350d9a30f4626853b138510d6175839112fe1c3c7938f6f1b0a3b6c3478099081e10d24bfc2eb13e63b124b8c2eb068e25c44bf4a5d94ba2aba587c48313f60ecc16082e705ba165c14182c10cbe005c11d4afb8c0e40c22cbcd5f0e1e355a241c69f13f61c0c32f8207161a120c160823b003a472431e8688890716bc57d86070b66149431e84830e061bea241c70320ca16bc241918d1cb9120e1dd83b30cbe16cc2d7848309c6485c1a5834f06a203545fb8ae318022dc44cb820f07ca14ec72d44838906165c588834f16aa2d3c5948b0f16952c465fb8c0117da2dc4587c52d238d2c36381865f0c292bee1de8727089616dc57d930f03ae2a7a57dc5af0c0d2abe3038b5493f71a7c1dd87030766197c2d985af13f6314437786e91fd6149461f8aaf15f627141ac8c0516160d445ad4b0b88462f5a57dc5310a7630cc7fc8c4e955f2c1c5578afb04420bac5ad921705ce2c266b88d5104b6318a57dcec51aba115417389f6955f0b744fb84551e1e103c5eb49fb87761c0c1d985b70b5e1af436686c10d8e3ca479e8f6f26d639e41bf8b928f27181c235903087b305841ec4435886a1e4c13b49f387220bd44fd840b13e527ee34982dd086a1edc3dd8fc50f7a09dc18680991ae527de602834f16b527d617a8fee92ff0eec1de83b312fe1b046018bd508aa3b0c4f9c40f1e152766763840f1e2125fe79a8ec108aa2ee24b8c3bb077a114459d8c0305d61b047608bb891570dd41bc8171004e3e0a453c1cb060a4bfa3fdc50127591cc60ee8182887729745a941838e6210ec0c1843d243d10ee21d843d0dee2d6a21dc43b087a060c5ac443b8e6210f45aa8b5108761c8c5ad443b887a1cc45aa897112fe154459485f30b7a10f421d8b2f0c0620343b0827b22ea27ec0a4816322451cc68648731087a2d0a398c43d0e622ab45ad4731887a060c5ac897112fe1cc43fd8b4b1c6627ec039937525111fee21e87fb1c6627ea3fdc43b087a2cbc37f818316b2199c4b8897f0a9e1cc42df858702c601cc85b8b4f0aae1832398d09f087a2d420c1c18303d245040c181e90e62073c3d3c5b1154d1cc64b8843d20c6060c93c81e9213e44fa2d5c09b260a46121edc49b08f613b47bc90530a290e7e1cf89d900e62ac21cfc07100ea27da0c1c1dd087a2cdc2d5818301a205a49c893a9087610f48ba91951ee601140a9809b210239fc37d86210c4a18f401480e70d761bac1aa8b2f15762e1458441838b5610f45aa9175029210ec21e841f165e2d6c4fd85c707b6058c0c1875d0f4e0e7c59445ab92e210ec21e85ab0e622cbc4bf8abb0dee45d45948f7304f646541b389fb1f7e0114038808718e11cc621d843d165622ac4538aaf0dee45d45998149232a17cc6758ff313e916ae21e8b54827314ac24d85870bee11ec39887fb0b561f7c3e987eb027125c64b889f294bb1c8c5ac49719f0a25c24f9c43b087a2cba4f7cc87049638a24b8c43d01aa0e4455d8b3722ea2ca48ca8f73082a0d9c1078045043a393a45ac43f254d219e03988668fb3090c77846a188f63e722eec2fd06c112e60b4939083ef0bf417d81d281ab035425c81f7162617648078b1f0e4a2a9c58844b989721a840fb80d50bba077c45a8a5d00e60dac58745dd81aa1f6435044b9897227cc0fb870901aa1774719860716224f8c98f8b1e8d43035484f84b903ee49e430689f316362c5c2b185570ac225c458a8b1f00e6445494444b981aa49e435084b913e51a8606a85290a6e22d430644b981aa1a8445a909f0936)) (q (ReplayFast.packedGroup 6 0x221622b8ffe90fb18d401b91830425217631d9105042d1ffe02e93d08fb30c3c8ec47bf8c72343a054c0a922c23db2054c03309ea03ec05446ff8dfe1efc7c5826304c232823dfc6ff19323a2c1328e9c8dff1bfc3df824b049a33223dfc6ff1966094c77846ff849209441278cb887370e6c37f8d1504920944724439b8f7e0e6c12a825d1d211efe7138e2504c638ba37fc241048e1f622fdc52d1365174e4a1894714861524517459b8c7247522bbcebf1605121e2838583090e14222b8c30923c9021604288ee837f177c273418980e24aaa042c08510b9060e21781650ed104e60b08f88810b06240df8139010a005401186270c46060c3ff81f50ae20a0c35d857706aa035411287b68aef189c31188848ae307d41a792f704d711bc21c8402830724cc0df81830312248c069826b01aa0624011892304d60a049e1426b86aa174c90e846f123e21ac20f859a837f49bc0c48085273e39fa09cc13924f249ba09cc1830312248c0df813907ea417c435413984d6171c0f68475233617ec49688df10d61bfc0b2857118fe0d6448f8139122509ae7198932837f06247198933003a060c0de802301ea03b435e8475233606bc0c489230b8e436c0df80c903da009c1bc8d450812351a0dfc9230a7606f49c38809223206fc48b4183911a21f43df818903ba248c00a80230c4e188c99f919505061aec2bb925d11aa45cc7c2835903060354135822511ae24cc296891e91af3b3475d829b1c79235692e92c7218515de313818903ba4cfc35d8023050646548ba808508ea188c2bb88d50ab6430c1aa92f5057123560c4802303ba4cfc14191750f7e15f42e98b3511a71edc06a4577a32a189c3118577025e221634486ea8f7f06240ee801d0f7d21f60c4801d24de07d444687bf8c1618342d887be9023060449747e7a3361bea0c4c81103121f9c43e91bd126521f649987ff954211d400a8477003a17642b987fe90bb021449d41898312204649b80851276145639289028313240c43e8913200a25b440880851246062428a83ed10ba14ac469485d90ba1bc444248d390d6126c28c888c8a2b126c48e8865111214ac28c41898b9a021449181df13f64ab4306909f0b6214a40e780c50312247443289711251062624d81890a2a13b448f418987da1fa43b0886b0312237a452c17503ad21f6042885590aa240c393893290ab496c49847ff810e138a3fec5cf07de4fb23f3c08524b5174e23a80c10a1114660d78161217906ae707921b1c09021649185190356021443b89330a7623349c2897e877306bc1dc408590d6021492f8015004e188c1fb837711be227411188cd0b0e2e14452458783e24872042c085120514ce2fb8924878703540f1d2631a0906b678988c8835709ec0d585870bc6146404289230c56008c3138623003a216c0f1888302d24a649c881d9210603bc17c83111e2623f437585e3002a007438b8681011606b20f1c8f90a7611d40d78165085e1da48cd88f4835702140d5919711a106ae1fd802703560f0c46f41ab920a0fec2c38519124600540138023003a107c0d588d710aa14ec0f185b702d2316c43e85d311a5078e2c389050356215428c88d7083e0fec2f18923002a009c011801d0ffa022c848856911aa166c43e81e30a65166e2fa84ed0a7617ec0d780c90fce436c2cd87fe8ffb14ec1fd85e3002a009c011801d035a078c43e85d311a61a0493541ab87f6178c00a8627003a05b43818c690872022c11d87fd0355241628c862b0c4e188c48289f307f6009c1e1c16d0e060f0a482c62b0c4e188c48289f39e262e9a482c3fb004e189c00e816d0e0610e411d92908b0f146404289230b0e0fec82f45878c56189c311890511f21bdc47a862b0c4e188c789936711e649642c387f30f45161e37b88f50b0e1f9493a80c514ee220c0d78b9e920b23c463f85a39e2623f228cd2790a3114ce011801d234605a486f843d039e04840774519810a146455692bd1105146604289230a322ab44378533213a216a299c6f711ea17dc0d781610b4514660d78085124614cc064890513e62ab443788fd02c214f458c876f0fd61d647c685188a6724142ed8aad0a66216a482caad11e51466478849b00e614643678110810b27dc0428811a4f221da299c56f0c0d02164998811111a297421281af0e5202144bf876902ca465c46f4085924614a4299853b120a2434042886294bb27dc43b48118e5227dc225897f126e21dc482919702d2420c9c888df083e110446680d9079a10444358811066a22724fbc62b0c4e188c4fb92bd1e2629744bf8937120a424c0a888cc94bb27dc95e893293f705d4011801d250a03bc0e7490b9f3e3de20dfc9230046007407a853b0192174c0df80ed2232352c4858569124d27de446897f0b864e9446649f38bb63fe24ecc577212125fe37b892c924b1bdc492497180e60f6a4b6c56d24b91efe0fa87bf232a073c21e811b23091eee313801d069a08ea3dbcdef26c11a9e1fa846a8c031a3c31c869b1f6247522aac555142910de0648b4e886b270c55180c918790ef6749860286570cac38183bd0b6e180421a843703ae0bd42cb872716162d6a2cbcb5508462f4a21bc44b15f648f421b4435877a1c0c1dd832b0c021a9c83f84350d82165c17587b70e463b045eb47b79d822f4a2cbc5970f27) (ReplayFast.packedGroup 6 0x12f69598580834f153c2e6807301920f64363854f0936069c3f487ed0f861d6c25e86dd02213a263288720925b003c141492b925a24ac0144e49868e3922725c3f5224939261fb91309c83311c3918c489c6b0d542374e2f8a4e0212713cbfd0e4e31222cfc59f17f938960ef860c914714dc45149e582da0fe494a49e393ca278a689ce251c4e39a41568d129c4f0aa41558d329c4b350473e82a71eb10f5e1d983b107ad38360238e5c93d727ac5b743d187a20f7c1e689dc87a32b241e889e093d704f41ef83dd13d5235e46b8b069b4f2d543938b5a970b366c506c13d14192dbe09e8a05170a2dba46bc72716010a265608abd0a7e2afa143c8d705120a3c14342898512399a3f7cda90fdd348e69192711b4d36ae1f38e7702a216a480c4da79b4e3bb46d54e05805e380e02a864d22e138062d685af0cc5184630886130d490a2646b82891c8d0a1e76682871ded373e23b851f010936ae691835901aa36a68ad8da91b560a241518e409b57392c14b8e349b53456c8ae82a92535369e1ac8d2305170a2c06a4d238b0e07c46c681b6966717dc5994d1b84120e041414c638dde19443794c0b88ee373c04243818d5e021492342a587020a946d443819dca0a96152838b07023b9a152cdab06fa369a150d1c10c590a2e60582a505420a2c63142a1854a3b441508d22854b0a8c152828d1a3537ee38292a29b9f1594290483f8bc620fa6e6d0f103a536468a58aa49b1f45543444d8d813a0a026c3c6770c39347623d853f21b9248e2768922955707545554a5380e6294a5cac4cf249d28be3a08a2e963309c490b41d583aa17545634af7a13e49e40ae45d58e6617547eb89628bab1754399c7331632380c57b8389272e373258cc37f06fa0e046e893971b211cce7068e010e660e149cb8d8e95ef3804701838b1b1929e6817908492c7258c7068dd1071a36424b1c9631b9e0e3c6c7496387120e2c6c34813902625a42a28962902715442a38af08bab0de40088fb6835706ac8198b19081637a21e4cf2d1cc60f241c68fd71b750f267968e6306fe3c520eac1d51f3611840ea835506a60d1c93c909f08064324305860d102616b42d785b10791123e9cc8aba879344fc0da93390032050c58d857f079247fc29341d5868e2aec0ea848f07ee10b656a842d159d123e1aa8f1a83ab0d542ea83f71e3617541fb83f508c20d1c1a9835503aa427c864860d011e1a2c63b8e1d14f21a345af86b92736155c6a4848f1c3612d455880c712c107560ea90c90c1a1a2c9cd8a79811e388463b8e1d0d8e29de95889e88bab175453b903f155a100a53bc4610baa05bc53b93ab080529de1aa8a768bab296c1a3835306aa29e41fd8aad160a2c044f6896b15762b3c0b085c90baa4ddc57987c715ed29e620192791e3529de1fd8f1a93cf482c55d49e593ca11ec4f340a9855602a2213c42714ee29e4216843314f929e65ca8a7885230a4468e8e3b0532343268ec2ab05263472148cd3b1ce60a4476c4def829224a225dc5cd0f861d8486284ba9bc3027c07744e98dc61b942744d85934a304c0648a929ae7146c2bf4d5f88aa2e6a6aec63504be343a591c69305b209ca535c1192309073603081cc94bf1904342443194be10c45354b19a066380a218c42f08622c8a2f6c5ed1631345668a8c9a9aaf004404541c78862071a6a8c35701a9352e02b864d0596477268acd151d4d3516316823502e107960b481e503a1349e16b82df1d550ade15b906d01a9346615c915b01a9345612f8e28992f0c0464b4d05833e023a424c4d1109133be07c8ceb85a60d0265cc2cd19d51cb61268cb88c37015c0ff8fe70e5a186c721441985921062675c249072a193c1154ce9858e47da46cc04111b1248649086709993047496c4cb98c9a390a650c635048e19343384c998952023a647c2cd26ad03760cd80dc94bb12d452e47ef857203521b9c77d10060dca2a9c47d0fde154a588c0ff09e22c42645c64f23e232169ad86a498ff14443a8d1f10f0e1d440674c63851234d2605cc0b18c6346414b8d2498c70ab414c8eb89817349c75e82951df53026325802f04be12dc5d5d1831a1d2e7e5958bec970b0fa45624b5f8c421ad25a8c54d0aa2302a5a5c01d004603aa59ec5bd0ba92cce2df9014875b0eb41d785b8965f2cbc2a48545133d2cbe4cc855118112cb625993ae965710046194b21813e03aa58fc1cb08ca0be42224b1d838a043a58dc019003e03aa58bc64f269d2c5610b87bf1e9d2c4e34982d924063f341394b118c3e12cc7dc87f104d92c3e69b8e6d05563d72262c3b506e9129e24f84c5094e140a586cb0d1e0e1b4c7844b0d8d821b1c7824b0b80e6338a581c6310c9620e485a867095f71b948b745b78b6e4132557c2df228529de2138b2c94bb00c45af4a4381363cfa256c49b0959217601d885c945f00b49064a258b9e4a32453c09f114d12262fa848893fb1744512461f8c6e187a4fdc13111b1120631d84808a6717d429949f780da322a4f9c1d921a125fe08a930292e33ad4042496d80823eda4a1c2b5247d24c66778084920f241c04249298b9e4cf227ec33309f924961549254895b16fc25649238bee44ba48bd369010904f609e89fc890300ec240480f8e02195c1ce41c58ea61d64079880f038924163928b7091bf0a7446ac2bf01a9))) (q (q (ReplayFast.packedGroup 6 0x43e41628ef71df63bf4361868f21a10b1646f862f1af243e406a805521763bcc64787870e820b147aa8e6b021200bc03e84a90966434c7a742c591be346434782c5224143e646f828522063bdc7228efb21f23bf2881c0552176440c7ae8f571cda0424017859b0ef61f3c3a0861f00fa3d4425490d2a207323c16687811fce1ddc3cd83410212399c2cd8f549af3237c3178d191af2391477d9103220b0a146c651039dfa3bdc87cc6c30c0135e66bc90e79302237a6bcd0bb11be18bc37790e71af202e44b44d79821203f46bc50e79a32439c4b38eaaa1cf237c3178d19050a42ec8738e290c023aa2873cdcf0412436e32b914ca1a30b1413f4ef39eba0a7c736462f8c5e3bcc4c042c58c9e0b041629202990b193c64292029de701547c58d19050a43447228efd005e2c543ba8fe723e247b46b282e321963bca868c28521ce1b6414290e721a243e46bf8e6d0596436c0178fed162943e664787811fce1ddc3cd859b19d6353a873cf5d1cd6323c0178fd91629434614290d11cca39b431b868f0e5e323a86fc8070d3543461428d19005e2c543ba87771fce1e7464790bd21963d2285ec45705920cfa317c9810c5e434414290df217a391286fd0bb050a02e44b480fd218a353a868cd1912ce434474686d91d5143760d88d42a17b3bec77e86c10c0142ee36c86cf1eb918be31789819b1a3462317c6bd050a43443178e8d1c523aa47558d550b363fb4675462f850a1af47c58d190c5e0b0417f90bb1c8a39ac7328e6d1cc61a3c31b8457130142ee160802f21762c543bb879d217a436e07e8340a1af085c7a750bd9df6180477e50bb9aee35946bf8d75216f085c7f688848c5f18bc7228e6d1a9e03f416980b912ad18be14286bd005e42ec91b90bd0c5e4754862877d0eee1cdc3ce90b7204d42f691a83b30cae08ec0338069217a1c6c34450bd89b216e285dcf8b217618ec10b877d0e6e431485e9026a1a30a1468c89671d1a38a47548eab0b361ddc3ce88851d42432e1828914a04f3bec8138efca17b03f485e50c59afe18046be50bb805e3d3c7978ef51aee18e422e90baa17b085c3bb879d0c7600bc675834508ba3cda85dc0fd068942de67580fd1e92115c1a250b59a320c048db50af807a049c9df50a985fa4246372939aa11f135c285505389be414a555c36308ce2aaa82ec2f120b91f8e01680f70fc524864908428a0bf0bd402c8a6b062614d282ec2b12241415e32b82eb242d414e26e901525e6023c38b937ca0a3205c40c8fe70f9608b4000847c8fc747c43f180a6a09f19141c0412180b20482826c05d2029411e01792051ab940ee31a864d1942205c40c8fe70eee08b4819c0011a1d40be1d985b8a0331df4401900a826b1b9c26e8134a02f4efc04584c909b64f3a80ac03d025248b242ec4f110b9152e2a58b518a8e2d422fdc5fb13550b0e161864d0ce2200c8954ceb81fa33aa805c6bf23e520765d1881d0ce13ffe38b84c29ff3091c7efc8350eea085a090c1210115152e2a58545255d2666047819f033606ea09ac1350b09152e4d5854b1331275604a920e9397272c4ea4fcf8c7e434c7ef81b8981f12a42be4aeb807a06e2541cbe717f211ec5ef4a279fce3f3a50bc1dd267d278614280c2939f01c451349c7807a4b62048c5df0121262614283648a8347146078541184125764c4807712b925064a08a1700ea27824bac975139e01d44e34a6592ee01dc4ab4a53818e0e7a4bac07114a5253e4a78975018e03344c8494f929e2a0c0658a64944f01cc575499f80ee267a4a3c94700ea289a7fbc1510b8645627f9ca99153a11ec5494e919d2211c27e6cbed084a2f1a67fce1719fe3742694cd291cae0aac79a4fc79cd60dfc78c4327864e0c8457e4437818e10da4c6cfc712be01dc4c64fc780e601c456b4fc581963c2a086c0c5021937ae70c82d91bd53ed65d2844f17a5036e04280db181625c27d8ccb501ee35927cec2c5045928be517877a8fd71fac3b749ed80e601d44f64f9180e601d44ef4b038d7e2c0a253c49d094d1fee02487fa827717d409d49eb889627aa4f2c70313c92c460188b10815302540544afb82462bea7bcc6c91ef135760178d5c914f0474453461f8062187a2d0c0630b413e2e024904e914307744504c79895231e27c4c25327990e860ce83a09f07170c9d14203806e080a28cc5310a313dfe31a91e09ef30b7c7bf4f6f80da4e4a7b6c42527410f6629b83d893970f841f689ca9e7f14441728c8a8fd71fac7854f3d9e1641249d34f2987be05fa793c70526d93c2e2768f0a9c5f11dc7174771a0ba0f7c3b84f1180e231ca420c54d108120ce39a88328acb02142b28dce9e1714ac8544f098fca4c92783c07107d2061a782c52101090f6e2df852b07b5275653983df13a93bc622e8f2c9ddf158488443c79d7a0f1a67fc2ab19fd3b9e3408f7a9dcb3d4c73382471d493b6e3408ec58bbe3dea5aac72916a9078682a83f902da1c0c1e3823522ae078275fc5570a3d3af62dc827125ad3aee036931a9d73126c29587e5211d25be198833b12dd3ade13f800f044935b66618f351e5e3cc49c08d6c9d6b0ae46da82ba9d6346dc68c4e9d896e380a073d10301ce00a274bc0730a6e0442749d0410215389e7138c429d2311b41a384489d1f1d640894e8b8a8600123e1c3e3226d) (ReplayFast.packedGroup 6 0x1b147aa8ea91afa193c0808e4c8d8b439c34786390ef61b148da911507261efc000803710ba0d043cf879b1fc620048f686a50a223552362c68f0d8a3a8c79f8d768ef718e41c982170f7e3d2c01b877a864f0b2446f86ef217634641938f551afa21f60808968864f082404e8dcf007a0c9c31c83930f7e00dc4b4885d820243746a34493969225f42988543169a3e3c59f43278c7201741c987bf006e36fc41680868593237c01e86ef2176346404e8115064e3d747ab84931d5621747a891b51eb621f4254903b05923d244538e1890fb045401e8b5290bb13c442e89ab0952153486092791851124e7ab830113fa3fb2193c8df007a34646e781150dde42ec04e8327092646d4442887d1eb23aa481d84a916a7430497790f6910b0b341688ea1114e378a43ec6390d1e46d488a8059022a027410483930f7e000401b877b06f60c1443e80ed0a1a1a9441788011fc61e6c8f688851d4121f60748173152236946e084a920750dee97f837b16911dee8088dbe8927124c7a782170eee1e74442874d9e8e164e4538e168927124c3628ea31e960b343bd830525fe0dee7128980864f237c08a86ef1b9e42ec68c809d12ce3fb47128b5305a20c9c3a6863b042e1b143be8f551eb2200c25891f4864f237c68c809d022a3fb47128301007a082402c802906f6164c1938f4286f7237c68c809d022a3fb4104803d12ce01640148ef30c9621f41bd901120e121f601e908302e63cb40448dbb09520e3443e4ef39e8a229c70a4b5386022d623a6c301064e3d2a362c6390d1e1b12339c2cf21760b146688cd519ae19cc63082d3020214441a0879f0f363ebc3a687bf0002000c0674673858a237c339811718e919ce16290bb059e335466b867319361bbc46f8d19013a3fb41808cd113fb389419345938602018c104837b075641c411f929f0b2526064be854716a50c9e4098969064e2ae23c1c4b110b919ce31c868f059a4312167c59b11be1b0c1674493892620844128fe71f5e085c3df8ea300020dbe16691ec859f42ec1628d1911be1e0c7ae8e6d1de6335c31c803d025226046bf8fd10dd63d6c1678eab0e5a1e043bb89fc859f01749de8f51042e1df43bb88030f3a0dbc16082cf1e92380c25486710ce61924387823f07563cda1b7c36f1e920bfc55c4fd19f16413426e8f511d56085c16587770f3a0cfc22e8e19216e3cda4c0c8df058a1e0c66b81291a3200f477980d51cda42ec4c08eab22463f4425484dd09a23d6c7a890bd1941448e162878319ae016446f911ba02a1baa3c1c2c511be1e0c096812918e91e0e1628d1911be1e0c868c0d5259e00f440dcc87053e33523c1d0bb058a237c14280bd0f0639ac643868f2236353c16991231cd218c440d8e57226238a48f890d10f0144c602e912f810e067c6e8512385a6413426e8e29191614342be911fa4f2023a88dc7831cd61a3c14290bb1a322604714864f059a2454884c3051cc6221435190338f7a1e823c1c28521760b1446f8d190f0640cc375910921ce446c6be8ea91eb247c47bf87811c2e12a43bb81b1216200e458a511b8c720e4c4fe50e7859a0b4c6aa49fd842e1efc01b90f921ce134487b858513fa06c484f51158c96193c75351099a32237c1429033017a442466a8d7d1eb20174169863510363cd40438ff5833e385a40dc64b0e1e11747fa881b067d442605e82850c720e4c10b87bf006e439c87c805d277943e663290cb836231d2819cf8b2066432c87c8d7d1e9e440e8f88fd9042d43e67c586390726085c3df90e7807206c470850cb99363a8c6aa84dd042e0b4c3bb879d067e117474c8de3216f067c83450339f1641346678c61042e0b4c3bb879d110a0cfc666845d05fe48dc6614783850a42ec68c90b721963aa41668915060a3d1c442879f0f363ebc7f1880123da1e0c81950cb9302346285bcd1911be0b1405e828521761a3c31c8981122a0b04182877b08f242dc862c3930f7e000439791ec8ef718e43bd50bda302085a85bcea3193613449d690c09fa30164701d3b50111260618089148ef71dec1c982170f7e3d0400088851fa247b21c9c68f07251dee75190b71d411b161c982168d87030406a42c591be0b14317c0c11301166e14290e6892718e436242c5858a439a1a2c4a909250b161628285218a42ec361862f1eba3d5c7ad8e6d0c72166c08484b7005e1dec3be8777068a380c3a088030f3a115c22e8eab00fa19c41a08f491e6e014432482c1075608fa317c2850c5e39ac7348e67096e2c0a317d0bb050a18bc7aa8f59096e18d46ae918123e93fb618093408d870b1414290c521761bac46f8d190d8602e44b480fd1fda3d746bf8e6d0b36432c3bb8f490f3a42f27f6d0bb191e0b347f687811fce2ae43bb879b060a22147a28d5d1cc543167228efb1dfa2c3430046c3850a0b1437588df0d863fb47ad8d7f1cda357402980fd005e1dec70c8741025a01f425484b5017a06c42c28f5125d643da7f6d0bb218a39ac6be8f5919d63fb46ae50c5a17643147348d4f19d61e74868c8071071431685d859b0eee1e7467590c48d8734643618eab1af30c048f246c3a1760a1416288df0d8618bc7ac86351aba1df440191f5095212d48588f4e8d870b143758d191c520c0485d8d192196398c1688b588c5f0a1430042c59a32237c04e862f1af2)) (q (ReplayFast.packedGroup 6 0x346446f809d1a35002600483278ce6237a004c6bd18ca0b041cd8d19064e08246c68571060e0c0c2258381050a0f0471a863d0c8607b40d8840300720e44004861b8c3609041268e688c3738a412c8ea680130cfc3cf879b1f5e322c58a8007001238a430d8d4e87370814827432798ca1abc16086bd0d3e34641048d8d060e0c0c1c082850c7a1be4379839b201e49e40478407064e27ba1cdc57d09520e6c5a6840722d20c9a5a6cae308ae2d321cdc39b17c1322e7d78fe3162a08a47144c6590ba3ac25fdcda716752f862508ae296af02e406a4b539d4a13c47514b4d9cc63d1481d8ea0967f3c5c73383871b7d2c0e36c86dd1eb12b760fd93c295b708947d9862121de1aea027cfb7009e177c4b690e2956f0c2480d4ab5a136073a559d09b03ad298e0fa81b694c304240818d30949b353c6b483871a8527f604e8a60849309246a349ef89422b6456e8ad715c24c4456d497da13e06c498b48a78702245a442c041248521f625a8ef48fc702543f1485d9b6a19ca40fc8550c59206e3278f9c815f3afc2d691a0815702ac00180ae8f7f03b40308fe08f0707cc8b5477b8ce61b160608eec8d4f298c47e469d9f7e021a342c1f3036d086e5f48bfb17c234745ff4125824a086c339d397037118be62a8cd509ee333a2cdcc55020e1d1215dc59b18aa03e4630428b85760a2a2cdc0fd020633d2263c5c30bee01cc18a44a188ae3bc223ed27909f2023a21dc43b16ad0e4e30e8fdd0e4216b433143438116023c2f1937c859f02e4776406180c203b2164c4b516050b167e08fa8849303f463a421b9b6a04920a3ca4d12ae2adc559938915690496092862f11bd049610d812511be0b2409282491dee1bbc10d82cf050a237c01e8efb1dfa1b043478e450c720b140a38e8d235a090c77c8eeb236a137c9df8ef522aa00ec278869d104a3ee423e84a92039051e46f821b007a346404e82491b9e04941678e45058a082402e8343010e022c0148ef90bc220b40a3816704ba4c341d28eea8493086c09282c511be092474691ad1df2405402c86848493049410d82cf1c8a0b1446f834306da3be412e8eea847b1b0c46f421b824a346465a88df220a237c06a80b9024a346472282c5048a3a3412f8ef904b63bac77d8efd0d82259c10d8d650dde3bdc07f89c28437195c2db863d0e361a2426c84c722ae0ecc27541258b36237c06a80c101aa42ec16288df043608f473581251c5246b41248e691cae46d473283931a9e1a1437786a71ccd0e4e01e811500b244ba092c0d5043608f473688df007a42ec1628d1900ba0d0c3758e6904c6395c1b68e670ce6353c2888101072604946e8423da1760b1468c88df04b2090411e84a11aaa3a9c75491b51d461a143778ea50d4f040427880b913551a16094901509ba017c04792790c33149c2be44a19a32237c16290bb047a095412c803d00ba0d0c3758f5b1af63ccc1b68f530a22040405c839381163e3c4d9436d80ba00f409490168687017446f8d190412413491386571b9e1bbc90b82ff007a02e404392790d4e1874818423d8482095412c803d013a045402c8087047a3a640cf919e847b259c9a28fed1e660eac841421b858a086c736825719ad086e1628327047a195c68c89672176237c10d86ef068639ac7338c871a9e09845888e571cca16dc31f90d31ffe1a121a1c96704ae09546308cd119860b4c08085110466333422b84a120660d0a11ec23d190e0994734423d84b2095c669421b858a0c9c85d88df1a321b1410d8e6b190e353c347826504c203f41698e691cae3e2c1198e651cc618dc1b6421b84360b1419390bb11be346412c825704aa334c6618233199a115c8a286570b6e035405c8393047a1c5c30a43938766300c8ab846f03ea161210dc6c5058a0c9c85d88df1a321bac7c5821b1cd6321c7328d4f0d1e098431b80fd05a6395c1198e6306db115c1a190df0f39086e46f86eb1f161b1416283272176095c12a8cd5199e330c01d821a84670bfc91b421b98c20b4c31c836d00321864119839304360ddc65e838721f1186691a83a5197a43e41c38b2886db3184169868f24560e441d28cbd219631941c3813f103e1dd47f888010c320db2362c2c5216a0c9a339c09d06020a0a193c9ef04ae090464d42c58b360b12167c8df007a346496782c9824a37d2162c2c9058a32d446f80d5059e1bbc77b80c11df63bf43608e4511be0c9c77c91b51dea13c457843279df63bf431c87831dea0c9c40c900b0bfb12a485843279df63bf43608639100e409a167c8df058a0b2465a803d1df63bf4360868f1c8a04a419382cf1aca17f43758ef90ce6017474682e5191640ec28684a90afd19ce31c93bd1c063bd42549019042d17f67c5904d1dea440c74643278c7213bc280869d0bfa3bd2167c2c5059232d402c88df025200f477d8efd0d82391431c93bd1dea085c3be8737204d0b262cd88df0d860b1468c88df05920a14868881b024a374414f8e1685930b3c37790bb058a237c68c80d5059239ac64380b9007a39b43478e67013a0c9c6a781010a223cfc4d589b31c5213c47c7805d27763992193ce67064e38a4442864f22120dea193ce6706020dec1688e63114e3742164c2cf0dde42ec46f867305920c9c7ab8d7f10fa049470c4327859e19cc06a88df01720b2446f90bb064e) (q (ReplayFast.packedGroup 6 0x6e47eb9011077e101405687491f721bec2c484811e5e4a5c50644058c5e4dcc939432b888211140ba84b91b1e16542f241a38dce373c1a58357106e02f4059832b0dee361c34087130e36478c0d180210a3e16d4949844105c622e20d1c52313de068a195cbfb13de0b8c58f8441039a06d48088fd706560f143f393b88657373c2d990390a3e008203dc6bd01aa01ec0db81b907862c3c808828104fa408c411801700460b041a88e03168e46a402b832b1a26345446b881b0e12184c9d9432b878608243738d8711ae2e7c31784f5048a39aa03dcd8d00f604bc1a885650256046437481b50a4618f4808921913de2fec37b8d870d02068e45688b11166444c457407b9b1a0354861835b217e01ec31e86e72392361c31682a121a6419446b86550cae068c18c832b080a12e421f8e450d2920be72b89251e691a569048375170910160928add1c8a05ec0da8a611ada090c9b98c8686570cac25c905886572b7497786fa8347195c85f835b2496430c04d82f901da030c8418173002206d40e49209277237ec1bb8b8480f742fc1ad90c30d7a1ba475382f500f61bdc30e92d10cc2303c88e836d107d01ee06a8d8d06b60bcc0c982f5217e430c46b807b097205cc0eb911d0b6a05d429384050afa1a548be407b91ae03546c681931ad20b0485f924b21862b7403d8e45036a1a540d1803d011606440d084c9261a16e419583bb1caa482234ad0bf2186012432180c30c5a007c11a920906ee366c1e78d5e83474a2c875861880f72e7c56e836d034601ea0c9cec91cc60a4c7a3407b832601ea0d1c64321624b4431684c11552197c9a9407b95ba4f0c0bd88d7036200e4904820f1cd639b47348c871cca1a5418684b500a601ec39f882e83272b749e18193034620cc13890769067235c0d88193034600e498683a52412083c7358e6d1c7239a46438d9d1cca393c34a830d040202640378473027e20ca753d0bf2496430c6c680d51d4e235c37a8b4d969a1872753c12506b60b0468a91b9007a022c04383191ad212a426484db097237042218deb075a3a8e12882471cad235e46b8ae2968b2d1468b4e8d966a119c0dd4e4d85c62c7c65e4e4583624f0a630ce1904be335c63082e7199938667368d4f05ce398a68cc64d0c6a19bc8c091d09a2b346468a4e1387ee31a47f486189c0735f467a82ab1a9d34b61558d2c968f2d1c7544125824a3aa26f5ce6905263b3a6e0cf591cd63dfc7544d199a32091c1298c869b4f3d747ac8e6b1da2335475486351f111cc623393c283a741fc0ee823703a627bc3984d7f991634641288253198535a66be8d479a9e0a4c6ac4d438c6a097c9208d5c9a4f329c7ba8c609a3b329c66b82df18c134667348cd3048a3a9a65ecdeb1bc50b8e65e82e31d560b547694cbd9d923d2416c8ea0993714d42af910099173a9c714825d1d310b8e17182dd1d053196347869b107218e47344c0f8a4e06fc2be4b4d9fba198c24f84a30af92d1e68b82ab1c512d1669b82e519e90f0e15e83c296073d5473382ab1a6113d699384f509e234ba52bc465278527be4f78eab1d060b7c6aa49ef93de349c16c8d7e93df3b4c1728d5892f32d144bc853b168d24c673282931d9515b676682931ccd08b69258a6b013603ac28f85b51141049671482931d05002609280090c3615b41168f8d232203044f748a7966a06d2116c8a71df2217477d86d31a3239145a68eb106120c0c11682c11aca3a342548f7e914f295c328863d249a1acc23a89311f263bd47be86f724ad15b630d8009024a295c45386f30ada295c4538ef9200a403c35e885d045b08b475848a7a00a1b8431e924d1c4a229a116c2c124f23bec3188d1911be3914181830912fa43dc7468d651dea46b432680571efe00ec11684b50f0232d43bb90ad050a343a57ac5e30b712b0e936862c8c370494004861b10ba2b0a56fc05727652b0e3848efb14ae346472286391d620b0418183091d1a359402b8adf15863be432886f524da1872561c6d315852b7e7588a570d5a1abc042861c958746b49d9461b8012049430d885d1a323ac41818e8d1c8a3c6c1238be11df127f67d88d248f9704fc005461b824a3194004861b10ba1abc04282c10d7a295c68c88df1c8a0c1c181830913fa11bc7468d6503da015c5618ef90de6091c3268f7f045a12a43c0857d20d21f2c2778501196a10a477a4ac39c8a1b8477b8ac3196a03fc122896a95874724047461b8d7a002452b812518ca0b0435686af103e18f442e861b0ae23be437988df1c8a2d341818d651b1a3a347bf80c1181d24b67db892d1d6929860d081910b71295e10282091a31226670b8e1109e2384a30dcd190b473ad47d5459b84121872250ca610b3500260048124859f20f4141400990ba002468c88df1d622d346c683070606030416786f709422ab413d846b0e362c0c30d8af915fa27a456188132709128616786f511be34646c680bd1d620c0c183809d0ae208245a6800909422c0c30d896911322b7c3168ab308ae1ac452b8d7501922bd2250c65116ca493438d86b309423e4c2d142cf9d623464181830700120b3c23781f51e36186c5f0c6510c290b3e81882cf1606186c58242cf8ca21acc7c98f7c801300245a682cf0ce52d3668c89fd11bd002600492a1270627be6c68eed1a31002600486f510ba) (ReplayFast.packedGroup 6 0x3546c6831925aa110c16d905511ae083c0d283ac8b370024060861b0176166a2ebc0090182186c05d835b0ada1ba42ac808501aa02d405f85d7040e0bcc17582f515662b722ebc0090176023c060861b0b370d6c160856d0dd2140435e81cd81aa363496a81cd06ad162613f81d28adb002430d86e70ada159692e80b5017e18f428191e30bae1bdc2b2911702d6059c31480288adb002430d86e7018202fc28191e3128603549dc86f7105e482420288d68acb1bdc6c7451d9cda0a4c76944f58c36250c00480c101aa36340e942e798c23d6c6bd82e71e890e7e1cf8a651279120621f848109ea3d747ac8e6b1da235f425a825f05be2ac227ac63706b110fe41088251f823ebc21f84f51c723b3c12f821689eb13d46ae8e6d1eea353a27acf5b1eea35ea21fcd2719ad0dfe0318a6a85933454164837f1e9e3d443008cce86ff345410b863b0efa1cdc24083591eb212d46d3435998ca3e0476941cd85b604940e68da7096a33520e6d1df039a321a1abc9311e9d051e2328c0c807300e47a684b7199d01ee0a384f4807312c42598cd28013002401c807a85af049416d82e11ad20b5c56f432b85b61cc410740a99a2a0cac0548f531cce0d5c752432b99ea35546bd8d191a9d02a668a832b05c202a46858e29190e03ec0168e9c81530d5c75480a91a2d0d5e68c864d1a863152195cf591cd202a469942e18c6218d473542db9bd63d6216bc1251ad24e5419582d70c6a329c07f84b71c090a267a98e6704be3342048c091033e0e72048c087011e02440fd41e383360e72049c737100619bc3268b531b5900e60498038828f051c6aa82d51ab1051e17082db1d0500e601c835906aa0d3c06a919d03c6492c8ff835506b203548ce81e324961b94056834f0dc6051c37b827b051241ac68a428983c60d5c0618011008a0a221abc01f107a0a2689f917508ca123c0c9414781aa078c0a38d692496080c01e808b010e43340f68aa90d76188437d42039a2a25ac07f81d3990e33540e6c293194d00e63718039036e06e41e182f10506467400b83572352068c46b91ff1a29068e011800f04121bd437b859b1fba20f4940865b15e9063e1bf838d1b5d00e637281a30696074c0d180b3017a0d2c1ab86e30dca00e410186f50dee4b4421f8d1509ca2aec28e81cd031e06d4144871d0e2a4d4c2dc81c903f50a26144842d841622aa0c7cfd705121c7438a85b90282063c0ae4289877e10b47a183c90511073658f8441039a06d43818fd70b721c741e2443f8a6a3b14880420390aa235c68a897f00b24b640ec9277155220b431286fa8073068c05e834b06ae0a1482e86e30d7a080c37b92d1007210fc296cabb09ea10b4452848e89eb35d475082d71d9110fe82e86e31a2a10fc9ca832b048e469c741443f8dea22ec45c8fdd0c3a196c21f871d215e16e221fcc5b107e023a01cc7090882111482a8175039e06c401c843f1a2a2aec9ca832b162a18d43be8737100619bc30b864d0d363aa221fc703010e023c2ef8a8e8407235c5fd8d15272a083c19590af048e3a0c6aa82db1d4211042228391074612e40e7808703620144101432b9c7238a416b8d4e8407091c7418ea91d2a080c6d2420f9d46322a0d1d05d01aa068c09593c283a7197435d91d30475068e82e86e501aa02b41ad90c3217e1ab41c0861d0c86235c904820f1cd639942788b9e80f7002403d8093a5aa19ca03dc00900f60d641aa834f01aa09f40f1924b03461ba40a381d3012608dc11d8e130c42197c33085270afa295c0c9848f06560ec481086fa865711b41da822d83da4472049c35906aa0d3c13e81e30126051e925809b25e2030c022917481270d541ac81e301261ba4925834f1ad2074c0a38193091e345401e808703da06d40cd846c828f04941aa835903c6492c1a786bd083e1184232882f036a0114808822d0116021c254855f233637040a382511bd508b66bf8aba83470d641aa80d5069e09f40f190bf2496430c31e86e724220a84116809303a602b44bc8a5703261e4c296854712f502b62b68f54812727bc171809b163e3f54061407b801201ec1ab834b01261ba405681b703720f0c80882090506479400b800f003e008c8d481a30476198460788d70c320ed41d084068347345446b86f50dee0e4c0cc815c815b1ba403d834b06ae0a1435e8837017a02cc05687090dea1bdc96881a3040e0cac90386270c921c043308c0f211a4b4c38e83b515760b2421f817300722c543be87370902350c7ad8ecf05ba3d12240ccd519ae20e4669443f963e10fa164ce6b1cda39a464382c91cc910fe63a8d431eb618047ac43b5876a39a464382671cad0ed61da825b04ba334a0d1c07b06ae0d2c3748837017a02cc05681a3193634547268aba83471bd471789ef11722d32056c8d717f602b419581a31672018c7f7908d14d605d43108f270df648242eb8407080a0ed472b4405827a27ac1f18a20876b3ccc12f8cc283472fec0d18c611eb63b3c16f8d7a8657447490a921700ba022c0b684db2665068e1038bfb10aa110422283ab076a12e455a911d036234749048a4d1caa366c16f825b1c7102b668a8c9b13dd024e004807b06960d5c142863d0dce48646e781a3036e06e41e18209050647948e48d87001e024c8d88bfb168a0cac70c80ad03324ee2056c03311ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8410184eb025e16042c280e3106e136455d81351a2a083c26d8467215e06d40cd9347080612f479386b4826b002430d81350c7a2c9404944eb84762f8424542038c3620dc01080090406038c21d84d9825e16042c2849d06be162405980bd09b218f4983861526162c9432984eb0979038e09785810b0a12741a3924b01c63c6c68a820f007a021c23383a10369038e0978347218642fc2c08585093a04d49fe80e301863c6c022832308ce06d2101c61b106e080c09580b911a5080e30d883700420024101843b0a2616261af80b3017a156c78d807b1a2a15b602c808721064bfa2adc46108ca083c0ea45138c7a0d7c3458b2521f60b8c4f7846108ca440419181d48407186c41b802100120d1c06a90bf2186492c05685130ab635a410187b7007a07b4043455b868e46e468a8f1a8a2720dc1a380d527fa1a2c87d84f501360be4076817322e913d62b283188043002430d802103c10b5e16b80ac89d74b4c3d644a78a9e2cba0f0c35d01720d8a010c0090c36008409785850b02140c253909706ca02f437b86f525a2435427584bd05f61ac4561801b010e07842ad8513041e13d2275c2f925b203a40f083750ab6083c1ce84eb0e0213d4789455b832a1c5483045038012161430d8135094e19ec33f87130e36140c17d8ac302e2144c27a83238ab60c8c74c455b8ab609149b98e568ab7321c1218cc28a27082c5d388fb11d2108446345038b0212f417c80e902e20dd42758f13012613d644a8729112113ae2418ba71e5a3a841ca8f14894f0024818409381261b047358ea9048a3352049ceab1cda091466b40218c36002441b809300420b22245c3ad1eaa1b4c7a943ad8dae1b6c7ac42c9a062177c37b92d109ca1384093803d0b66017c7f48091010e066c0da40218c3620dc04980210172033211dc23b1eae1b047aa40cd8012186c818867b019a0bf485586b2819b0024818867b0e3643ec6e7914d019a3d5c7aa8f310d824dbc44b40cd819a08ee36686d71eb9033661e88610a622462010c61b001220dc0104093875a033405e80b9050a002481890b10dea08ec0498d15041e023c04581a50e2a4df2049c00920621c2416080930d62226c56140938d662a443248ea51eaa39d47a98ecd0da6024c348912a8477179c164808f0a6a415425c823a875b033405e80b301720024345863d0e361c4c38c868716ca1ea431386290caa426c0bb851f00c208ee2218318819b002430d802181aa0d9409587b68013008400480cd0ad2141a066c009232200860108207001203342b4925d0c360eb41a7823b0a261ba211dc009019a15a4010820724ba4722010c009018202fc10e80090182363430d8009017e02ec05a83ad069e03342b4802104761ba42b4925d0ab6129c26a842909ea1aec00d90cd01d6021c83f816904f613aa214c6290cb216e402d9301010d08ee00480c101aa049401082db0c9a0b8406684a90c360eb41a780b50d7a162468a8671102e3f9c8fd83910012030406a861b075a0d3c3db846503ba279c0c94021801203342b480c101aa186c1d6834f016a00842c484d70a05008600480cd0c361b8c18986790ad2030406a80ad24ba0eb41a780bb229a00846b489ef01fe213a066c009017e030410e80090c360eb424580c10ada363406080b501aa02fc05d92b5069e162416d84290dca197491187d9015a08ec83f8d69096e03fc8e98977133603344a8442985b60b841a784ef0d7a1ba42ac850106fe0d5c6b48429096a1f3c41385d704be166a2ebcab115ce032c4b0459b9cd638e434886988adb002430d848b040e1b9c32b925d2299122e30d83ad069e002405f80c109162b6c30d848b20ba1b9437183ad0012030406a834f0a06493c8ba81b508ca119c0c9820f091d122e30d800909160eb22b2c4650f6d122e1a780c101aa02d405d86bd1b1a4b5424586e90a021594047853503da06d40cd820f0b3515962778d150ada1622245d2d5018236341a780d5016a02ec37385650a06023c9278589036a0e7c207c46505c50eb6004861b075a1b9492e840f040e197417b84f4890b06c43db440f8012030405f821d0012122c30d83ad0dca140c242905d0182035405d812506b61b8c16d86e5015a12a435e82c105fa457c17d83811ad2064c1058f7f1c9e38e4207885711c614ec47245138cba13d628986ba8917002405f80c1043a0eb400480c10c3602ec1ad82f70d5a0bf482e80d51ad2186c82e86e50012030406a80ad24ba1b8c05d80bf0a0643d4245862d0406006c04543ad80120eb42b486e90cfa19e434085d709ea081c40f45d78412207a27ac0090182186c1d685690dd2250c06a81250c3600241d685690dd2250c06080d5015a02ec1ad86810cf219f492e83130c5a235c105850309ae13d41228e6d1c72393c2eb8d4f05f2064c20788ec8baf03fc288885e8b37030406a8d8d0b3635a402b81248b37030406a86bd1b1a20bc16d812513de1c3c17093b28adb0b6c092835705c2193425a8920875b00242b686e90a02030406a80bb017e13bc35e861b06b60b042eb817b075a0bac17a92b5043a00c66b482db06ae074c0188053096a10a43e487d110021d0c03f825f1cda39ac347864b0d450eb62eb8009017615b405f859b011614d402f83ac841f322c1078f33048639a21d6c4b90012030430d80bb06b6) (ReplayFast.packedGroup 6 0x8b430d80092062018401083c305d606a478d4061804219cc30d8009206202441a9834d00c1024600490310062008430d8673036e06e4232846709d63c6c1078091026900c60108673043600c401080090c360f0c1758289036e06e437b828303d620f2144c2eb206208b61a9827c843700843398021078600c430d82eb00120d8c10d822783721bdc13d82ce8437002430d803100420f0c17583630aee06a60db91e503da119c4b88283059236f41da41a3994e335414c8c54806300c4066c0210ce500c6010861b078600c417880cd01c706dc0dc81a30505033630d8021078600c417880092062038c0664091864611b40cb8090819b186c01083c3233a00c2048c20f0646023c26e908e806300841e18031012202a610481b703721bdc37a91e5050638bc0d44091806200841e182090c360bbc71786f50c3a3f7404891910cf64b02048c61b00420f0c1778e2f006208241138009068e1bd47ee81b703720d241428709097a033438d80a9007e0242066c61b00420f0c1778031044e0d2400482ed068e4acc25e86f50dee06e40a48e2f04120e4c0668a911f4a086a113c61b00420f0c0f0c2ef1c5e073610481b703721bdc37a8281035320f43168fdd0bc6062c0cc87a881c70d4c004903100420f0c30d81b70aee07b423382831b7a0c8a030c02104fa0f0a018c009206200846288c4d036e034c8ca8aa2804300c436280208063186c0048021018202ec03080e30c36018401881251fd638bc1644031804203046c680610042030405d80090c3600c4071c2f706bd00c60308207004202d405d80c10012186c018911d20be01747178365105a089a018c0610042002430d80310182035405a80bb017e0d7c10382f305ea35a47178ab30c3a198429384348063008406080bb0012186c1af8009004202ec4e180c101aa074c071806109de186c16082f50aee35a4717807103c20b2401885010511049605c8f590d823d6a030c021018202ec004861b06be008406080d51b1a049407180b5017602fc277861b05820184384827b0dea06a411681d305ae0b6c0e68a5d091614041ab42d78c36008406080bf017602d46c680e300c209ec37a81a9045a03540c9812508961c6c389820308da05c4191839703ba256c5288155159508b68dc906b011e0c6400d801d00be177c214862c839b0b6c17081251a2a074c02a93b28353038c30d8021018236342b280d480c3008406080d51b1a049400481a900c20b6c3698e6b048e3c6a030c61b0012038c01081a909d603046c680d5016a02ec05f93070c7a1854345930b164a194c9bd91572136018427a41a981c6186c01080c101aa363400485770656002401080e30c3615dc0608d8d01aa18f459284f523721362071c0210182186c00480bb06c9008630d92d5004102e636386d31eb9008600481a900424e2c0d4861b017204bc00480e300420d7c05982e3097906a630d80b9025e00240e680208173038c01080090c3608b49c5802101c6186c004822d0b3606a408c87bb024e0b5c05c80d5016e1bdc37a8d8d0592125c05681d305b6148c2728c11096e30620d4c61b00120084071822d271606a430d80090042038c116835f016602f415882e305ce09ec88e42e78c3600241af82851b9e1bdc37a82c9092e148c2728a9109023d2a0d4cdcf0c36002401080e3045a081c004861b06be02cc05e82e305ae447402e9215011617840f6882d07ea05dc0d442e3967241fc84642d78012186c21d82c90aee0b9c23083b48593081c86d422d868e0bdc17582f5069a035411d80ad1ad207844dd85fb1f1e152a0f0c0ff03a608b43db40e38042002430d80e3025e07840e6c2f705ea12f2071c0090c36078400490310042081c30d82f705d60bd46e7823b0dee1bd4968862d0a46195c164807b1eaa02b473a8f4b06b210fc049c127007a4ad203dcc1118990086004861b0042038c0e682d7017202f4049807b05c6425c2c284dd0ab60dec390846d0e0207b4664897120d6006c30e437b86f6186a171c0090b3501ee04980210c360b5c15880bd01720734071800900f60b8c2c284dd041e0dee23383ac80f7075455c81ed08ca332403d42e38126008430d82d7056202f405980b9039a0024171849306f615b403d437b96920dec772840f236a119c44c44938b12156a1bdc98116910b8e04980210c360b5c15880b301720734071800909260b8c1bd8ee50e36103a249c46108ca103c65e837b86f6124a207d36f1e610eb613d86f7036a3efc83540938042186c16b82b1039a038c28983ad081e0754232809315f614b2049c0931575103e26d8020875b186c00483ad15f6103c0ea8ab908ca01ea289c1cd0012144c2cdc23b0916162632886b48a27008430d82d70172002426d81d515fa07b40d88467102627a46df8cd102fa3cc226dc4d90c350eb630d8009075a103e191871b1a290eb60ea840f15710b5e30d82d7025603546c687b685af186c0e6800906bd080e7618f350526395a0e6c61b00420d341a3924b218642fc06a80e3001209ec37b8d8d0c3a4b448358203015a07341d686510475080e2c2867b21a9073630e8d8d01aa0b0438480ad039a4ff417e8d1505ad07366c680d506ae07340e9871b0cf612cc1918aec81270b8c049820289b30c8c2338de318ea09146e8420388ca0752071c61b0012)) (q (ReplayFast.packedGroup 6 0x56475a8209063e29144df83710df22f4c62781af160224cc3fe86a30c5a031406492cb18760e04484437182c2123457f8c4118562e2c03881510bee0dc2246c161185a310c73b8b8c863f044c09c83551d6a060c9c181590796034c4e284bf0cbd060e79192db1c69058e2fa85f3184d04e60ac84028227056408983f7155a0c7c09c8a9f14f6275c30d8a5a8273044c18f8aad07ee05641e586f7091a058c9728bd3148a2c0409c8c4282c7058c0c181610aaa2b3c3148b9c8aab172486c876d01e61d84404870b21d22bca0c1c1af0ba629040c18a0e82c72b540b18b96891b26e4922898b035e25347c18984889f364454f420d841a0a24627848d07eb292c61986c5175108367da8723174e113c5ea411382b20c7c089820d03ea427c305860d0bb2451423e90fd0d1a25544ba8ff319c508360898a9f1b22044e18f815907ea044c0fa909f0c1618342dd85d9228a11f4106855503aa19a457c869915e119a61bd90e48aab43f41e58555072619a46178c4518f2306a334c601269631f487280c70d1d18065198a3f145619ac67045558aaa166c0388c1d186231e4623459b946228f451480750cda33822aac66925c609a65b092fd1459083656a869b0c02155463e41139e3605641fa859b189e05641fa831f0e26166c0d783cb0cfe058403886a3208a313461692cb0ec60ce43348549068e1e2c3ac811304d2028410682be8b370c7c1e58f1b05770aec25fca4b0c5e30ca15dc723057618bc618431fa67207d418f43f582b20a240fa909f0c16183499c89b90bb24514294847d21fa0fd44b5448793720fd61fa89c107261a721fac3f5097e25221fac5cb129a26144d789a502a201dc3d8431f81824ce423387c7090e19f20b2ca79228d05661fd83f503da05641aa8e351d6a11245548307280105660f68f2307ea1a5471983fb02b211841a381d50e2645240b28ba50f260d9c1448a9f2442031c18f908d1ad505960b28a671076166a0b2c7170b35056671983fb22920fec1fa81ed1c661c4c34a8159174a0d9c0b28c4b137a2bfc19c8df082cb2e942278a9e82b30fec1fa81ed1c661c4c34a81b5033605642cd83670512364472081af02ca10bc6f88c7102121da238bc44f1b211c4e2468bd28daf02f40ab91ca82c728544c58bc702c618a2362d10f21091a8e0b090451f0e070234dcbcd07261a6a34ec9b9135a268c2e58ce08d372efc63c8bc48d3329dc63c8aec897f26ac4d0866d00ee12fa34acf7303691a3e1a3866b1681184e3098c7c8cff0aec522467d9f6e0afa33cc5d9251d19ce52192fe8cdf409411b465f94b6034c583465393ae034c525462f82c218a62fa854724c9186e54c848912a9186673183871e29185e5a589708c272ddc5628b8f0cd62de2300c66d177904ee09d8c328bcb00646ab43658aa20d922ebc53b17e505be21e816e8b974aa49bf45b38e0241d22cdcba70e462ea2246c48d17a9157e2af84e48a5f1aac30e413382661382296c5470a5912fe2fb84be89fb14bc27e431980b20c620d9c28503650cae1958f1a819b0934066458980864ef22bbc5f71b550fa6974884885cf104c1f4407b85ce01ea253c0f5094d063e1c4818e8adf00b44ea437f85ea0dfa031c30b00c5045608a89c68adb1c043d44421882210822b2c24d1a95156e1228b16891b1c8c5eb40e981d20214878441b891a2a321f4c42506520fa420d45418b7a2f72296c5f501460ef2292c54d0a8e2f6227ec33301460324276810f09fa1d4c2f58ba08a27109420d45038efe2cca27aceb90fb90c562df831489d717342fb815108f63f2c3eb44db8b4e401a26cc0732639132e8528524897b1c0c0b683f9078912863788fa307b110a63d2842889270ee47d3844c89170be41b041b392de0cbc4e0401b803600740d9401b83660b6c006801b00b22ad2240c56f0a15113629e8764887f172c815443b97ea0f9c5b64429a4022e6a0b7c16f1b99103e2a78073000a0d8465b43b5930a4f944dc43158bee0c52138c27113e90eb60ef90990c1d0e4e1c9807100ea28aa1c9c9a300ee252a1bdc9ed15dd0d962a2898e86b325848168964863305d40b692a5010d00e601c831886af0ec481743538bf626ea195cd2311ad05160a28376849309245ac43199ea6334425a8f4a85cf301c2a042238082088a02fc05f09c10b8e23b8f0485c34e344df42db802e44ca16bc997138a1c9c4df42cf894232d469281051ded0a2614489be8597004c012815c81db0c4c07642c9807e1a7215dd16514950a264e18723138909265aa8b3a84772b8c5828729160108b626e906880c7045c0314021804248d2031c06303964bc2034c4dd00824ad2010c657242201a40104227857627f210dcd7d051a3562107c07318e907861248df4839b3b348d78d30828f051c8d541a985aa2c7c7a341359e8e038e58f8e1680b7016c42540cd85963f4c39640918e261c6404840a98e2e1c7c9df809189960d0a033c57d0dd10086033844c8013008400480618ce60f0a018d2c90b05002601080090062186c1758060806300843398021078600c4004822700420f0c01880090c360d1c17881e0806303340048021078600c4030c0e3015100c601083c304120024018861b05e20bbc092823b1c5e07348a683490a0619ec8c84009804219cc030861b00420f0c17580092062) (ReplayFast.packedGroup 6 0x644c288cb1c92185c38186f704f6013c8dd814b06361bd43168179030616140a7816302de083490c872125ba11940da420d809e0efc1e2846507f606ea0b7c08f04de06e41cf894512ea028406391510779052e8dd80e7155a04ec00c89851196392430b827b009e1bd431681790273060c2c286f50c2e18b40bc808f122a1d147db8db5073e25d495280c719ed0066073813b1c92185c38186f704f62ab4027813910ba1bd400c8fbf107a0b2c1648fd701d618b40bc82830b0616141448fdb073e052c90c872125ba1194399414b81ce1c0c02783bf078a11942d8811302de2c2472a82e505be3a1200cc0e7009e04e437a885d0276392430b86f7155a002413d91bb031e082c1bc862d0032004458d81b502f202242328585085a19842908a9104de25140a58dc521261e4a0a5c38f0716396a09cc0e70276392430b86f704f62ab40278471027220f40d88283272e0ada09cc00923761bd409c82a5031e081431681790b0a0834230854b0dbe26ea09cc379003e04e209dc0e704f6052c1a3885d042a1bdc09d421581ce2ab48dd804f04f60dd410a814b04d20aec0bc858503061bdc87e82850896002420e87b50e6e21741a381b91cea11241588b69057210c4760922323de3d920a7ca0316ce29c40a78b88857311245b18b6908623c7c79c83951d5909a642888bd118621b44608489111d08560a5885d068e039c1ba8aad001209ec02786f7031e04ee41e8283027505666738f6f06e2094464f413b857a06c409d414b81ce2ab413d804f04d205644658985042a052437b82bb1f7e05e485985830306161400282b9128a424c0a5421581ce2ab4134815911960a142258009083a1ecc7f18faf009e11ac1ba82bb10ba085215cc9db158225644208abc842b46ec0bc858503061bdc87e8285057239d417f83070ebe085472d8e471c5a394c65c8e7a85771bd40d6c1ad0c590566134804f08e211ac073837504f62ab415d814903624b9c37b86f515d23efc31681790b0643f48598585272e0adc17f8159128a26e4230800482b31614144875f2126056420189be85770dd4004885d031d0a26230854b137d09a6027844908d50836106838b070a3c3a106cdb306fa36e20c7cd9b031e0e2c1be8d98830711842a5898282df1c0474441659b7636c41be8db682971bd446188c500ea2dd40bc862c8277013c74840e7809e039c97c814b189e052c02780e725be07740f6813b24ce27145528153030504ee0b7814b01ce013c96f81dd08962a942e4813a829705bc073804f25be077495f841f25f2054c0a5926702ca2a7c073804f25f24b7c0ee816f0296499c0a992bf083e05947da8b8c82cb034c53f8a9914f629d40b2895482df039c02792df03ba07b497c814b24ce292c3298a131406282c4e9414b81ce0d540ea40e782a6013c07381f51c6618349cf90c9022614a497d814b011e1a2c0b78393041a3c441f18612841b1a2c34e89c082df023c34583ef1e22121a0a5c08f0d1625340a5859b250609a2073c153009e4524073834724ce0fd4238844f03da08320a9c0c123761424321882881cf4524073836702a607740b782892442113c063867f009e112c78d85b300e20f8c23283f706f24b741df82bb0f2633146b7831916310aee0aa82ba87ef00640088b1b010e317a0b7c2892442113c063867f009e11245338f1b00e205ba1b3c1ed02a70fdc8a440e7a292039c0ee83f681cf4524073867f24420a2422780c707ee034c5e987fd1e35039e8a4804f03da1b5c08993391e460f942e9816920fe06dc8ba84b927521a540a98b39229e39fc37d8625105a039c1b38f970b022a441b845d3809e07b4791933908da4884144844f0892031c80f8617036a1bec3128b5f105a3e5c2c28461094a35c22d9c289089e488406391491e360c841f180711ac619cc65945a99f32421a2c1c0c10f8e160c28345558dea18b46c381790dd61aac2be44bf85c6318c30e413b96b6271409d8bd6894f46348c382be891b013c22492be88c32d442304469a6924cc2231c17b00e2211a09dc155027511862538c190a8630a2201c17b139e211a1fdc0bd2629071e8938d44829f06bc5ba81c7164d052e52383930c01002e0a7814b00150fde02785d487eb013c1a3846886e33a6c79d8253198d0d9e02c882d10fd0c7e23b847509c10c5e3c687aa83ab24b448a419b8bbe16ca0bcc7010bbe359a0b7c3e31ade33149528cc882270754238804f8b0e013c0ee81b71e4602f408983fb22ea077437b871d0e2a1bd489f8ae9004a05bc55a92d3231e418a0acc9df13c6276c4ee83671e49044e02781dd1e46044c1aa933f02730a0c75a4113809e41fc201804f22ea41fc84193a91c6612e40cd8461087a420459c914f10623c6a027c15902260d549c1813907ee2ab438d871d0e2a1bd475a86f30dd605e410483810a5e187448a804f0af9060e1fa8bd68273044c0ac8371063e2a7c0ac811306e20c7c9c18355079604e475a82090306118c4eb848d0df212fc52c8953152e222453980710a8e4214316880d102a1d843ad87c3029206e405080b30216346c14180c5062d12fe4eb85c90cbe25544468a990c5a42143148705101a057c2d488050e22199433686eb1526196c810448d8df618f4379852914ea4e1454e437186aa07d420181831d690c7e089938306aa))) (q (q (ReplayFast.packedGroup 6 0x222a0f4c8c302d223dc47281c5882200220d6c20504121fba0c6c09103be2bda0b4c8cb00320354476841502d200220c0c2971cbd05a63128aad273e1bea06dc1dd0f6d030e79180d4818307a484f801503d2182c2d8860d0032008c4f881cf227e41cc21e88a10aae418a054c161266211a43b6845d20b502460ef81b4810b45dc06a404f802a08248964027843a011c145401d882a002200ac0271276005400e80a90a2a24da00ac62b0c4e188c7898811002a013a00ec01d265e0212011c1df036d007600e8085004645042b0900503be373c35789168047008c027c02710a9008e00e8015920e005401186230032348c0618281232a013c1a780c0809f021423b8090803b0214027801d12361f1c47580d501b6002420a88c881b723ac23a80851f92218c01389350aae3e3493c80a91c4a243443888fd0daa221a00ec6270c56188c78980851f26009c00a801d24a649e404480a901b61f1c2ab80d5031a14544878865081e21ca06dc027123a1c9447940a9810a494c00a8023003207d4306855702d1013e0138085002a18ac01186270c4613bc0278f131f261a0c929927901b602a400c81f502d3030c0db40db804e1c9449d40a9802a0074044802708ea23fc47a88f110de216c333847b1615013e0c08085125e249c7c9890d08f6188c31380270d0624d42e0808508ea005400e925324f2218c04488710a8601cc671870f266a1fdc3fc8f9f0e72136c3504027809e24dc313862b004e188c7894027804e02142b190a6809f0214970804f004e348c481404f804e2764489844b08ee02140138ffb1176036c4ec8475009e21dc4469197226a07ac8cd842b088e495c70d404f88ee02140138ffb1176302c06280db1266223489a842b2662247c07985330a7e13ea013c86b009e05a448381ad015200540138023003a1bdc4958913123e240c43388cc835b021423a8eda809f013c43b4169809e21dc93785db255a02a4481926f02d221ac23a80852642223448981ad07be23320d6c161200e1d7407987b911dd06562588cdc82d3013c00a801d010d03ae0a88f288123245c5a585270dca006406a80150c460242054c01900460a0405480eb0227006406a8eed1b5103ae23a8085003202a486190ef004e1bdc556804f0c56189c3118eed00122ba41bc913f035a119c0c740a98dee013c57481b8809f09ec0759197009e05a4054889e81d707640f6804e81d3116c004404f81d2013c04284770046189c00e80eb122e0a0c29386b50dca0a2a074c015004e008c00e8e610226465c02782bf01d1044e0278027002a008c00e81131cc20f0a074c0150046188c06a8225050210a4221829081830354048c22520d9013e311804f018200541128d8d0122035411f80a9232e09ec21484431c1e374c1478dec812302142f1804f012208fc05484752336465c0f680e8831b1a9c199833110b503a604280c101aa4974294855901d222fc4628729119103a62148009082e0632048c1ef2675013e93c80e9047e02a40488e2f018a373c2948023002a030c0508027003a013c0ca88c50012214c228845b1639065600c88be81d308fc05480911b9e14a401180150186006423a919b0142465c63d8429031a03a4004418d91f2220c46888f5116e2382074ce2f018a373c294845b056e104408788e7038a2202054c015004e18ac07484b8812308fc04286af01220b8c054847524d21c6c93c819521a902a60118015018600648cb84430852009c1bb88cd0046009c00e80151cc20f240c781b10ba9024611f8023002a030c23a8019010a146c1b488cd06220c3c17e86af0bc6465c00a80270046189c311801d0852024473080a90d0e022c1448f63106200147af84b5112502a623a801508ee0c7c05484e28123465c01383770bc611d400a847704fe0a2418f84e301220634804818f079109fe7a18f1f06fa3ce211fc23f002a008c31182a5018209fc06a82251b510a9611f8907018209ec1b0423f8046005406185e3010a11d423b801d054a3b9c045823f0572245a15bc8530822216211fc0850bc611d4011801501860a947738627003a465c11f802708ee398404582b7057305a40ec85b90e2a438215bc01d002a022c0428477004603ac29386e50dc220c444e42a58032465c30b8441210509be59b8a7f08562ee2134c425084629a210ac0c10579083636086c71ecd060e759824519d905be36786d91ee105667b78ce71f4232320a7c4151771052e14b8d4c827704ec67982ad1aa504ee15482a719f104e609c82a9054e340209cccfb055a376a099c13309cd044e17882ef1c5d039e1bd896a8033161c00c404f90f221ec0144019809e006496f81dd01ce00641aa81131c920752089c0e70032013c95f8355155a12349c18eb504120c1418384bf1c5e155200cc0e700324c640278139068e077413d907f222206dc8ba885d022602f437b86f502ba3efc1658ae905920504316823702f215b42c282890e32056209cc019009e0774238401981ce2ab4004827b009e04ec72486f70c2e0064465898502963efc41e80eb0272217416486f51fae18b40bc82830b06060c2c28b69029e11940898b0902de32b42068cc082df294c4ba414f8e064b740b892190e4104e60738aad027600644c288cb1c92185c13d804f0dea18b40bc85830271052e0738aad0276) (ReplayFast.packedGroup 6 0x118a27ad1b70fdd131e2958922894f00ec9a142e383f20062040c1eb01020b8c0da41298252414a161c24d058511ae27d8018862b14c423d8315020603f427a8f9488031fdc48587f70fc21fcc3f2847b0bee4cac07b8f0a87b71fac998431587b603e418a429da4f64c5c9758fc3053a129a107c46b098e024401180a10292077c84f860b0c1a404c2d88529039e03141078401137214e4520853b80e60fb4749453983be427c20088cf182d1006467853908d6131c10789a50b5210040ef9013119e28b446781df2282304c2fb860b0b62073c06285bb012205241f691590f1e1fcc2d38f088a73077c30585b10122073c06288cf2026006c8a0846b098e052429c853d0f321fcc3f28f0b0a7628ea29ec1df1f3616a45954539841e16a423584c70802077c30585b1039e031404881490f321fcc3f28f0b03be45044db420f8b52024401181df0c1616c40e780c5119e404c00d860d0a5216ec8a0909f08d6131c05081491f3614e429f820f135a14cc4da420f8a7a28cc039820f02161164820453f919e077c7cd8c1e8a7b1e643f987e51e1628e429dc07318f114e64dc8a3f182a309c79e8c3488d716a400c87a708d5131e26381df213e2ff2263c997119e2f8c01180a103be16a481f914114462fdc2638bec8a6711ec87f452f9662032c5d744cb848e3272167c04700820b3a207c9d113f22722101c98d1281060610181811c6e0aa47634181851e0602202c0751d150a8e2b086af080a132a14fd0b315d6022209ec13d16dd0a6e14d829f081e320a14fc29f0546321a14dccbb19220a6c66a450595ae150c56c440f855232d2202c2ef1ddd0f1e08f836285b7015419e8c8e850f05b41fc87030bc60f1a09ec405027906ce31e8d8e815f0ccc05740f380e6058407a81b301e630fc057c54f095203d40bd8557015e468420785ad05b61adc0fc84692182010414340f3889a1d4c07987e50a09148625880350c6613cc2a9442f84fe09ba1b2c3a50cdd08fe1d583fc803b00741b2823e803b10bc4c98549003910be2a3854513290d96290842f06260d945f4442f885e175c4ca4521803a2f9c189842e8a2b4d4c0fd442f885e2fc429e8992885f154429c8990863310bc5b1415b8d5217e2032c15b06320e4c0328394850b16f42e48a0084f700bc10941c5a4f2035606a8b91180607145ea40e581ca0c3a06ac00904f6006415c8b90804f0a140134015802a0352253c4a701a907560ea80d482a7054c06a401980320352289c285219d122e142848a881f0a14207450f850a492a27dc2851d19138e1428eb689b73ad406a44bfa6720352246c2852241121e1428c9688ef0a142d54475850a4f2a235c285114111a614285dc88c34e0c06a445d850a443213ec28504f90d1e1a380d4889f1f1c06a4447a4e20352216d21d01a910ae14292ce88470a14918441da3760352201c28522c50fee14290ac87ef0a148114361850a208a159c2b301a90ad615a80d4817b02f406a42af855e0352158c2b101a909e613c80d4816702cc06a4225850a08921adc28506b50d76142835c86bf0a141af434b850a0d821a4c34b01a90a061a480d483f30a1414041c18796419a08dc17526650306060801d0382270c0f9811b154507064e19279213a07cc8b58d07149231445cf8c4702c239dc5c840c1803a13e460e801d273e311c00e8aad18a20fdc06081f907f607042018161154e2e420e0c7e501e607d430685291c6617ac2f485f7038228c42ab90a1146d07060fa860d0a5213e4719801901aa058403981c1083e11b423783cb114e0c6c803808f18d61d8c63a82a71d1d0fee1fb80c103ea1834294860b0b761f4c3ae83fb0806058403987ab200e162c81a44039c6629221fdc7f303ea182c2dd8f770b210fde0fc89c2818338cc00980c1154500765c883f70032035400e8bd087ef2e445ff81c517a1085610a80d487eb0a1459a43e595822b140698a4e87a3194c33f834f0f250f3e49f89df00ea28421cfc2df073d0f2600c8faa86570cac4b542c59fce0b1200ac01507f5071e00a81c6877f00542974395802a4b4a1c9c01515690df600a8ab286f700546c342a1802a0a821b8c015107d0d9e00a8fdc86ab005484d4353802a21fa1a3c015186d0cc600a91c882e700540b9431f802a41f218cc015253d05de00a817686230054926430f802a20b217fc0150c39087600a862c8053005401441f983f206dc00c81f90c1a035405b812f1b1a08746d4411b8046182c30685b10236073a171c0151ffa20b2165c7331ee6258a15fc2ad1cbe38c41278c90857b0aa415e8ccb0486328a15ec25b048a3a7a15dc2bb0552317412d8d2a8577314c681824f1a110ae620a871284172c0c10582a9055a344215bc3cf07ca2e62152c2a9055a3422148c3d1079e0f741f18a0884ff4d34546413d827a27ac570423fa216143c4c941d1802a426c0e8420b9cf20a9c69f4139827233fa104c20b041208fc298853b185108fe1a9820b9362082c29c853d1351082e4d889a70aa23082104cc390bf6151c61141e9802a066c30e4013802605a60b48900831b3e1406a4013802617fc46581c511d900961ef84110a25004e0b488cb041207a40d68013111623b4480831b082206bc3b8927910e9004e0128013031908260f481690416107c465890111da108421288dd254e)) (q (ReplayFast.packedGroup 6 0x52c0e980771b09074e0e982bd05520a3c658407781ce27b403b894c832f154409c4147828e49e41a790a70c0e16bc2d88197080e4a520cbc3490c0e16b4853900f015a065c357851e832f04e41a483510b5249e4107850f069e479c0a58197165636142a1852b136d065e0cb8996827304e493c83c305460bac17782ed06a2083c2d48349069e0b9c8538f9b201e1b9c83482a702760f4c2028203056e028c6298c5505523172202d279041e16a422884051a2a028c57943d3932e25ac2288d1485cf04e41a8820f06920d3c1e9894d132e25ac4aa82e713150f4e09c83c305460bbc1768351041e16a41a483d31656028c202c13b201e361404789ed18aa114462b43d382720f0c15182eb05de0d4410785a906920d3c1e9900f011e080c09d82b70146160c2ac43d382720f0c15183510b520d3c8078196856f2f940648a80832f14a404782b7032e101429b8be4832f2f642988bda82730f0c2b6835106920d3c2aa83d30272065c0dc43d386920d3c1a8856d0aaa0f4c2c3820b0dce051c82a841b0271161e1a4800905de04ec1e98351069e265c07f80fb0b0731741548c528adb141483c814687a70f4c1a4456388a200222accd0b1a2e34c43738d13048e2b8a2abc5db0e41017e020808f010e15cc2ec805e8aab07ec09c43e19d523b446be93d31eb1051e1f0834f028e188431282ff07fd154e1298e228aa344141a443e1869e0f841ff81468a5b14c42a38c3a8a3b14747438245195d147612f82471929132e2658eaf048a3372265c25f099510e621c8e708a0b0bbc1e143e18692087c1a7814707fa31ec004852d07c110e6715825319110f86214844308724414153426b8a3a09aa1eec5a900110a9e15383dd055a0aa468643dd9a5a398a15bc50512bd051e0098349056e33f40a3910503010f4e00483cd882e031a15bc34f018e0f4c15b83dd07c20f3456643d386e20a4215bc2b715c20f4c564454d811e080c002454b8a4a49222a4c54d231515160a887c28a5b420c17c84b88837106c60044fb9eb229747a7440f881e2532236c1f508d905be58686dd02dd0f3e27d83ce88b737e422d8e1089f725747c88ad282b7056c0114489836e05cc0da402980b200a2237c1f5003206dc0da910507ea1eda224c2f706c510de36185088573002415c914882ab05544c24433882a031a1f2c1f500110b8e01e801903da07c46de89e0831f031c1bc818e854f39cc69d82a71e8d082629482091f1e0a2215fc2bf0449094679a82511d510afe025917a832710e40c9414b9ac2351c154814a815b02b415f8297055238f215fcedd051e39e215ecc81052e32420a5c14b1ac1099e7ac8cd504ce3cd214acd3f052a3b72049c093256a01041e142a5854a34841568ede854b0a5c14a8d40850b04bc3064147828e34a2135cee31eba0a3c740415b82e60242065c4371536032c53440d383ea427c2d480190792401471980d30786056c0da40d381a611c20a3c2a51a560a9c72f40d3869e0aea068c2850645031e2a2801901a2031c9e293c7001e0b8c60640c78a8a031c0688019028e09ac24680d2828f151400c80d1027104ee09d8e0281a315140fa80c6803f007c00889e0818f0af406880c70a8a00640a383e508660afc9e38009087310e414b828f1ce510e671d82a91db110ce15e854500320d3c218c0270fdd0f960a382bd0a8a0f941a787ef008e15149e2801887cb03440638448828f0af406880c70a8a0064145834f028e0afe594843114da10cc5ae42bd8a8a0064882854507920af41a788de857b151415dc27d00310a1615d82bd057d056e022883d13c103462a280d1142e00648ba919504fa01149e287b681a307742a240c78a8a41fc06380d103ea1512068c0c701a2151400c815b213e09f484080d382261512068c54504d6031e0ad8a750a8a122406880c716520d3c21c91251c9611bc1e583e5171a05540698a050c5e2dfa063c54502b629d400c82c1018e407c840827d0a8a031c0f681138f6e0062063c489018e151400c831d02262e3427d852d1701044e24480c70a8a006416080f501a2004c089415b94ea151400c848901ea0344009938f1652031c556815b02271714950827d01e2044c9e393c31ac205542328009052e1e4c6ad415b94ea12242a28aad271e2ca40638019063a31a400986f70a7e056c5c6854500321224142852c82b7151400c848916e62df44ff8161063a031c0ad90a30be115160688b708a7344143f7448981a22dc4691898488e3006488288de87ab0e04375426b869e38cc0fa8aad04d611c2068c539130a03441ea85ff0896004c904800908b2114437b8b870a7e281c2448a75271205845c185c5170218a4563448987aa17fc004935d01a205d41ea8013089617fc90486f7170e11840f48b810fea2dea068c44b07aa17fc90480130dee14e41ea854506f62ca4230848901a2261453a8b63170e2cf45c0448987aa14e42a28461130a2d8c5c08a0709122b1a2a2c3d50bfe4d74004453f87f20dc2250c01306f71bd41bd834687ab2e3429c820f130a29d41ea8b9324f2403c5038b7b00e60dac5b443d58a72083c53a898518f6176c97090a7140e2e0c2b98b7b0de212841ea870316c514f65ab81b88a732da4802800908262d5c6a8885d11a913ee2e485c71409116622c80088227044c145446381ea) (q (ReplayFast.packedGroup 6 0x34d446f83c30042033c0be8cd5034a298c00441a58dce132c1b1805301ee00cc04a84cb05d63aa4122852d23e214343c3874100fa12a42bf84ef0fc505f646f80cf0dce0f0c73584cb09ba415c04785e525e611f4754817b0e120d8c02b82e50c9e0bb44f28f4706ee3c641cc82310f0a1ebc0be8f351f8e090c1f9417d89962662067c3c311be39ac2658f59019e097412f82471e6a3354754847d05d6485c90a83630cc200241ab85730349033e0678f4f1eb2192c73586351a6a0f0c46f84cb02fa335407b8053096a2e8c795873b0e863f9c401835923e219c475486bd05d60d2a0becf590c9639ac69a80330786237c265817d05d6485423e836306e6002479a85730ac20f5c0d2c1a5011d11f6265847d00110dce31a84cb01460d8c84586bd06e505f67358f591a6a00cc46f84cb1d5247c43c087770766422a067cf590996033c0be8cd509a212b66828e168767028c1acc46f001105f62658d3501ee39ac04a88df1c2e119c0519046819f39ac7ac86351a6a00cc79a825d019e335407b805302fa370c1ac821900f90d667358f3504ba34d4019873d0eee44e47eb8fc682fb0974019838d02fa28bc89c42198952493a067cf351cd6132c02184d1256a3aa410c838d014f493c6e140219afa34d434f84cb1eaa03ec288802119aa029c7ac85e70a423d3c0678f3504ba096e2918964819f010c26593bf0a4625944d9824702723aa458c84d52569029e0108cd51afa34d47aa80fb0a2200cc04a90571d52015c17280cf0e9e1d1c12d8f4f09e6029a12dc493237d00866be8f550a2234d407d80950d3e15447ac825b0c7e008425484ad07ba400475482450a55096e6be8d351eaa03ec2658f4f0a162cb42798f8f134d00867aa863f0042096c1228f351d520bac32b9235242216dc1d9800d0926130c8f140219afa144434f84cb0a563aa417583590041154631a864b0d92097c25b881c8a63183c004452d80ae0b943a8452b80ae0b9463f44ff8362370a265ce17098f07cc00444ad9f5a124e81b8008891715e4004445b9d520b345138c8e889f092c132829f9d52259c7ac4077811e01dc66a411d80b2047414f44498ac610ba0d3c1a7167d086e10d8d64887f1b9422441bf8c9a414433840d191be119c8d480d0805300f404d802882bb049c05140dd82ba037402681be8097012c72e4405887e22d493c909d140e29d44c286f716d210145c3443f8896006c1544439a6522dfa215c44b05521ca400d8b8d213a1bdc95e8985170e29d45b49279140e10167b68ac687ab1404024842a87a711bc7cd90a707a607e4007809d278a237c09b80a287a7429c7cd846f07a604b49e380a30fdd0f4e7cd90a7051604dc23780a2879b0f0c156c3f5037105c62228170852b05c41ba41cd839a0a5415682971a3d0ee66a886f2873b1044154419983320e720cac19519b63d7c25a8f62832b065466c84b71ec10656259819486b73bec7ac86cb1eb907c60f8907a86a3251c038899e869f32ac14c8c588693165c60043398dc60f1a19bc1390c290aa60638b90850b194435941a7834e36cc1c78e52834f0e141c18da082e70c6c079c53911bd02d636086c71cf902be09c83d481470d6c09c898880371af481880a3003649e4525401b81463014057817b0d7a40c40518b2b12723e343c18c1f138a01cc19d80f3154a024401181df02e6006c15486c3016a31bc245839281e7028c35e90310f0627147c68c1f01e6069c2278c3e815f1af481880a3015e0a144e2833b0672307c05186bd2062176495683368673028c35e9031050a271419d83391892427c0ef8337866e2a940128bd68673028c35e9031050a27144338336850b13bc0f98aa124a6341c97d8c1f187e3124256847b0292116c14281ba815f3014051c6bd0e121c9481880a30dba1b1c36d870f0cce1c345f185d91f263e345508bf7173e265c2769279255a288c54685ef1f761d9a051c0a30d7a1c2481880af030f1b0c7c6935f083902be3848b9f0e4a02bc5fe86bd206249e45118577066d02be39286bd0e1240c493c8a230b9e028c84f8d07206e077c19b8153132e14a454683e7173e05840578be31f262fdc5dc8519077216948c4876c815f173c03990070ec61ce47cf8843087e169438840a38d7a1c248188725067202bc5cf869724f2008c5118a8d0b9e05841a489970666028c27e8bf71f262f8c03984d90eae1d8419b83e7030d0d2635e870920621c940f98aa124a6341c0dd8be317ee2ff40a484c6815f0ce438487250d7a40c47c68be324f2008c3c18a23151a265c05781a717ed0ce635e870920621c9419c8f8d17c649e43c180b51446265c0fc80af00e62ee41998bf709262a3404881df00360fd40e943398e122e7c34b80a10d7a40c43928339132e07cc5508d070c1a2f8c5fe852909fd0ce63848b9f0d2e028435e90310e4a0ce40ef8a8d09fa2fdc7c98be312fa49845fe43398d7a1c248188725213e43245fe926117c50a160f98284866f24145c942e79daa32a425a8ed685af0cdc19c8996857b132c21c42b79a7a34e435f8d3a855302fc0db40e781ce01dc4d28071145904e609c8349051f0fd496a81b8808f011c2894197a452265a09cc139069200241a783cd001210cc5dc4147973e14b416b413982720d441a485a924f2143c835820f201e051c2b091e7032e) (ReplayFast.packedGroup 6 0x15c66a805900f2237c1e1847d013e0bbc02180ee80f340547ac824704ba0824754405784be095c122809c801b132c0058021001a1fbc46f8e1700ae3354882805900fe0c147a380791d52193c77d8e6b0d8616247a7863b042e1dd43be8fe71006106479a819f023a12a426e91f51eb1015e03c8ea9001a03cc02b407f801600348f287ee80f3002c0068d790fdd015e00688df1df600847358c8f1fb2015a006c00b01720f0c01b83f7001900de327864b00f1003605c8d35014e00840058e6b099600347ac86e71fd62aac7548f35006e1e043bb91d7042e0e347a78b951b8500de79a800b00fe39aa006c03719aa39ac6ae877d100618d400580b90786027c05380210996002409486bd0ac216a42b9867101de12d400690951e9d04a600c80a709960d8a05cc0a7006e3354010800b1cd602e400c805705621dd476882c51d520dfc021c4cb00860d8a05cc4cb06b20d2c00485a90ac211da053ce6b058200dc66a800b05ea3aa490187810eee008417783c300ae0d643c487bd1da21a4c18684751eb100ee28080490a2500de00580371e6a018c01d82a880871584004403b88fa002c02c80210d7a00ec7ac90150a0a0f1a01dc69f017100de23e8021001639ac26593470146370c01b803b0d7a0d8c17a82ef1d523b441e182c502521dd48458f58807739ac00593471b8600dc265847d0146008401d84a909ba3d6431a864b175500ee26584ac8043002c735869f09963d540108cd500b200ec09a814308fa4d1c05380a31b863d642f380370c6a192c845877d100619c425484b10116010c7a741438016008466a803b11be3fd408a41359cd604d477d87ef04b2090414f41359cd64d1c0538f59048e3aa410382f516720e941a991e50785029e265805909be029c1e1803d13f614c2053c0590996027c1778de125fe00247c99363011d00ee0058e6b1e6a00ec12a825d0486027677d80799eb23fac754403b8016008466a8f351cd601e46e18037013a027c053813503f200ea09ac02119aa002c4b38ea91cd61dd47f38fbd0e99029e005802119aa3cd4031869f014d027673580791b8600dc005802119aa3cd4031869f013a029e2f382a8813b1fbc23e84cb013a1dd4051803a80f33cd4005802119aa016473584cb007e01e47ac80a70eea04d43f7847d0116028c26b90d6826b008466a800b00c63d5409a8efb0da20aa209ac47d05de031c1e340a780f23d640108cd500163cd40318f551cd63f9c04e89671d523ef47a383050552031c3688efb08fa0f1a04ecfc11fce002c2658ed10fde11f47f58ea901463ea203cc00b0042335479a80631eaa1b24154406380b239ac7e3838d0026370c01f8143009e00a41e1403b9e6a39ac10b908b04263d3c7ac838d09ae029a010c00b1cd601b401780211df600ec03c8feb00c63aa479a8323013a07f4109409d9cd6002c3ba8fe700ff3ef409a40799eaa1a7c7ac85e70c6a3022031c03b00423bec7aa800b1cd61a7c7f58ea900c601e47684063848a0064017806302f64ee203cc4cb0562027c17784a500460022031c2d924061e1c3a0869300aa01fc03c85370a9e321201dc021034a3bea010cf551cd61a7c265831b02121b4412b80210dda25a2010c02100160c6c3f7803b090e3aa201dc31b11be39ac12b8f55021200bc16d84a909663d3c31f804909261252010c31b11be1fbc73582571eaa1b44084800b08b63d54084830100420b447a380631c2d00862658956801739ac6be802100163bec3f782d30076335412b809d1eaa1444368910519d61e7c3cd8faf100218448ea409d9afa002c01d8cd51cd600843f7809d03f23bec12b80570eee1e743678cea80af357410b8f591f163d3a01dc00b1df60084735803b02e60b94028805d1d5209041b787810eee015c01e87ef013a132c1ee89e085cb05cc01d802100161a7c88d420986da3cd20b9c00b0d3e1bbc01dc00b1df635f434f84cb00763d5408085110da2148c4d94057842e3d3c28084d1216100ee010800b1df635f473584cb00763aa402b824106de1e043bb8173042e3d3c26887fb011d05ce0058539004100ee010803d00163bec73584cb209a4ad47ac84a909a218d412c91f51e9e206401d877702e6343a005c0211afa39ac265800b19aa00f417282b11da23dd43c88faf1fc608247aa833706e63aa482692b506da3d642688f350c6a3d3c12e803b1a1d0dce8f883578486091c79a81291eb10cde26580090ae6447a104c2e51afa00841588ed11eea1e5c3de82df0d26002c66a85111ef23d6410486bd02721a94909864f1d5108260058cd500420b943668d7d0a220ac47688f750f2e1ef416f86930d3e132c352864f1d521b0c88e927904110b960058cd508fa057401041fd871a3f1c7eb8dc2801701b4005414d8e360cda005cd7d0042033c7358cd5005e014c0fe800b01fe3d5470b81b11b8606941588ed101323dd43c887951f5e3ee46ae8f591f163d3c239863b042e129c39a8075029a11fa0d2c0cf02fb132c051400b804235f473584cb001217fc93c894d02fa04e4005899701821c941e989c480170024265886900a607f415886c31da202645578f750a1a14443c88f551f5e15fc6ae85d921923d640d88f8b1b86166400589b882fb002493c84cb01460d8c158900f073e3b42067c00903ea385a010cd7d1cd6))))) (q (q (q (ReplayFast.packedGroup 6 0xc7548f5904a600a4016801f003a06c435e8dc306960b0441587810eee44e41c383791e3100b60058cd500063aa40008f5d099613bc1ee834b08d20b046be84fb01fe14047aa402984a635743ba8fe7106a20ac0d48d7c803b000c754800b19aa094c70b80011eba417476884cb003a3d5437280291aba1dd43be8835100635f465084a91ae500a60008f5d1c2e002c66a801d1eaa1b940018ea909960d2c23482c11afa3dfc25480730b0a009e93c8a488043028c15a401d80023d7482e8ed100063aa426580ff096e35f458f8f4705aa20ac3c48803194239ac02382b48017385c00180011eba132c00586bd0dc600242d4801d201e341200ec0211eb23cd43878f5904a23cd4754864d007a00047ae905d1da2132c735863507c22c7c28980271e8d002e70b80031d52132c051800900023d7482e8ed109960ad4005801d201a341200ece6b00023d7479a80291e8e115400e83971afa004403183f11eb100a60008f5d09960bec1b140279e6a39ac16a801d072e35f4115806323f100767358f35048607f481e401185fa0ce2006c0011eba132c12383630dc63d62005c2b51cd600047ae905d1da2132c372800b1afa003404787fb1e9e0d5c7ef400d89ba13447ac8ff91e9d002e02c82fd0a364612001c0cf000600047ae84cb087d000e0008f5d0ffe335432e8f5501fe27d46be400189960004013809d1df600040068f5500161a7c26581070202042419782cf1a6a35f466a8e170136011c02c842300221bb400e836903be03b48604001801a3d54000800b0996000c69a8029004e041c0828efb19aa385c15780370082016446c8b1f1da24b640458f351e8e1a4c04b85e103220b7413982710f223aa47f191fc8053000c69a800d1eaa000434f84cb1afa144407d825a800700347aa800100160ad41598efb1da21b440018d7d020247aa001c00300f23352001c00b056a3bec1598ed1058e00347aa86d10002042489d83410006001c3cf873f00fa12dc03f400d8016003466a802d1df6009c0818db51a69009e00084cb12d50036067800c8023006402082050052026c02385350626476c831843d03ba0742006c0271d52004402c802d1df6003476882c70d260a2c005804100021a7c2658121202a12a42688f5906b63d3c31981bf058613bc023402780160814016800d05160044014805900823bec00084cb110a4ad41b685e102ce132479a930d163216e418583bb1e8e3b042298ad0802300b40068ed10016010477d8001099635f404c80111d524ad403484a909a23d647a7863323ea205c7e0927f19d100466be8ed10d260004005864f004e2672006c02d1df600040058031056634d40068ea90c9e00d40218d7d1c8603e404a87810e8e0042021c4cb00b201ba006c00b056634d4020802d1df6000434f84cb00ba221495a80690bc212a42688f5906b63d3c31991f510061e846778d7d009e059c0064035801600c41598d35005a3bec01a87810e8e010c6be80f9012a0042021c02d001600c401a8fe70f363bec1668f350082000434f84cb00b2164c7a38453067e48b41ad40359df6193c79a8001083247c47a385931af900c693f800a805b385c005802d055e132c1f280a2805b00b476840118022002a016ce170002132c004860500623354016896a8063002c70b83e50996028c15a8d35012e1a4c00080311d52193c16c899d164635f43c88059163e3f8c46c8f4704560e5c79a40318016002426581ef110900b60058e1707ca132c05182b51a6a00b407b8ea91afa0bd41388043039203c2016c00100160ad458980971a6900060008e1680230294055803509de473c7a74001802235f4265802d014e11f4051800b004234d41578ed100023d540498139006100067ba87950e96025428880fb014a00045574031899600b4053847d014600446be800b055e3b447ba87911fc60b7c010869f0172014402e8ea90c9e08c41c88031045a3d641fe8250806349e40418030817346a40dc409388fa132c1b186e700123d642b980931a0a0942053c02d0016029c05c80e3055e3b42071c00b005a00446be80a70172335469a8f750f2a1d2c2b740b98996028c1f2846b057e190413340a789960ad404ec0cf014500b60058db51df6002c0168cd5013a3cd413190091eb10276005802d19aa088c00580111afa3bec69a80f9005a335493f869f099619047ac835b239a3aa402e806f91b2385a016c0111afa3bec69a80f90516002c130826504963cd47ac8ea90c82195c119821f1e8e16dc00884cb0032075c0cb4011801601e466a809d00223bec227828a8023002c03c8cd5013a01bc7f58ea9049e3cd4265800b08d6028c66a8feb1d52015401b8d3500220b0417782f91da23d1c349809704e61e447f1823107220e6478c91791cb90046005864119aa3fac75480551a6a00b40538ed10d26025c16c80e30021029e27182ae8023190497a8dc31fd63aa40ff80a71cba00441bc40a79da23c64760813f04ee22a4801406f80f23354005809d1a6a00b42658f5904ce094c75482f5044227d42d083651da218847a38f191d820804349809725ea0b744b982771152370c03787cb0f210276265809d1df60ecc15a409d84ca01fe7068f5880f3002c265804125b2015e93c8008804311f40ae82b4801b0c0458c400b899639ac0058021001a) (ReplayFast.packedGroup 6 0x2f9c818804100a2076450f80430dea057c0274051802e0104002903111ee00c40da81b7008a030c37a8355009f066c10e4041802e2a1c0208a1f02c200148188be70087005c47b86f50dee2fe4010821d0bee07040bc4041802e001481885df11ee008437a821d008219ec0bc849f03d600640cf85812739010600b86f5043a19ec0bc849f20aa0e84221842906ea00446da81ba807b005c5f14005802e004c01b9031047600f400285850af6063442e853d00821bd437b821d0e02128c33180430d62111422482bc808300142c2857b0c7a1a1c5b286550082048c293404190ba00dc002858516ae237a002c85d002e40c401b8021047600f4020804f0c7a1a1c32a801306ce01447eb871b0e321d7c0029155002e470c7ed805505223a6c1228e5a80ab062c0ab80c3063d001600b823b206212f41e2817502e20a0400282e080a3069c1ba81a70e361c641db8294809f004c42e81590dea1bdc1b38043037202f45ab83428087078c8374041802e00f411d8037051201ec5ab8041064e005c0c6801310ba0a042228449057a0204098808501ae0232020c63d0d0e2d9432a851e807b005c0108013006e40c4004803d008206345ab804300a2005c37a821d0e02203c39085b1009e0a4422184291e1a0e0c1c28e59272e0592028c017006e01045ab805107fa07ac0db4051802e40c401b80410e060ec4028871d1d7901465ab8281064d013e00b823523d1010e7eb81b88083005c01e823b004240c400482e105121614020885d06c60bcc002908320aa10a41ba8f1f070639ba020c017002640c417f8017007a08ec01090310cba010402180d505ae3c0c3638f008087005c170823b0012023c002823f04920d941908ee91dfe32dc20483ce8083203c04780e71fb500f631e9000800b005c04784630a9a0014524872906a100de00b8009006e105c0104037802e00c60188020806b005c5f64033802e300200cc017004200c437b80188063005c0a780088033005c38a80130e3612740f483a7003202f405992d1002a0e542738443085200be4b690290021006624e801927f24d4c0dd4019893a06e40a080dc802f00bc00c8017220a298a017c02f079200643f784670f6d00be00b81f50792044c15d92f705da11b2014c09f0949007e6c186c71b01005e00c802f003e07e488281b7037207b441e86f7002d007e00c83c901b600641e483c3090a0f2400e801900120f0c0178013036a45fc23384650062007c0c0818f03260bfc37a80290e0229d45b4835f038e0c62017c019005e10c2018c1ed08ce119400b801903260f4400c819303020b8c0e9803100e23c6c1e0848e80630cac1f789c4802f006413e81f9220a0d8409c834d002e06dc0dc83c901a23c6a017c019220a0ab4238401d803a02ec1e1402d95c60fac52d401d842a1fbc00e80a280430aa45c6872916e10076237844b002608540f883c30fde002400e846508ce07740d881930302008415c82ff0e021bd40148a7502aa4b2c0e392e480530e2c1c48da3052e365a010c2150fde0074233818108ca064c0ee81ed03e2004c09c80c70b8a123c07883e3081e052a00ec7b70429004600886191b7500460088d9f070a3942008c38f22d900361ff82ca8017034c001d00f24f2253410785a9132e065c4d289af12aa262c91981af0ed619d459989b90dee25f44e28def0371000600184cb12d600242ff800300023d74265800b0032003406082d71df60d8c17d8f47032e077c0fb400d8012000c2659279201e01dc4d2400b8012132c006800b1df6034c051400b801a002400180011eba132c194899700ae07d4306800b0dc23d62006c0090bfe000c06080090006132c1968efb014613e4556868b0b963d62005c4cb04b209941268cd51d52221473540038012002c0018efb00023d742659279001a35f407e80f919aa385c69a803d0c0a06c400886bd0dc216a48078f59053a0fec87b80891e9e017402d86331d52159406687090e1e115c3838f35075e3d1a008c011001a35f470b800b0c0a49e40018efb01f234d407e8cd5007a002c0008f5d09961acc14286490cba19647ac8ea900b61cb412686dd01121e2425484d110063d3c31986708023000c77d800d1afa385c00580fd19aa49e47c99068801b00340ef8e16801b002c0008f5d0a36000c265901b156e1fbc145809b1c2e18143df865907361aca005c0031df63d540838101021234d46be8cd5001249e408a4003819e00047ae801d1afa002c66a801100063d62005c0011eba00746be82fd001634d408290911ea9000e00e8d7d00023d74854801d1afa01640018ea90c9a00340008f5d05fa05f40058d350996385c58f80211cd60f0c019863521162c843be880309960d8c35e8671001212a40f2808e8043132c02080870342181c004400d80023d7400e8d7d05fa002c69a80031d52132c00683631cd61b9437183dd1eaa3d640048493020a09443238cd51c2e067c02f401d801634d407d80f71eaa33544b680011eba1b9426583c305e20d8a005c4cb1c2e002c66a801d0146000c7548f35049e01540008f5d20ba3b4415a8e6b00523d640108d7d163e3d1c16a839704521e043bb827b071a13fa010cfdf01fe3d3c7c58f54803b00047ae84cb003a1b8c328814d06c500760058cd509960084735802f1c2e00047ae905d1da2)) (q (ReplayFast.packedGroup 6 0xc40db400780120014063841708220034003802b0ac600dc03782b5037500de0028009018e105c6a88411000e003401583f90ac600dc01f80e718ee0e8c6388383272e31aa01fc0050012031c20b8d51006e001c00986810bbe4e5c01e86f70dea0ac4022801d26a2438c10e4037800e00340048005018e105c208802b07f21bdc164402b8e06116407480051be6316c6a8800315aa002c03a8c73011e0d0c01f8778800f06dc0068009000a031c20884170d7a158c22c80e900620ad415885d5000e387c6ed83a307063822003c1390722031c35e80a702da00dc348806f02620674003804b0dce1b8c01583ab075e0e8c06c8c6b1bae06cc05b84c31ba903661c1863918e2377c2ad8e0a805731dc6e98e21005618e42ad8de480df459c1d18dd3071e364a025cdd91c3a0e0c1d18e06806f37b46e483a3070637a2003c63107223e0441088251fce3f047d78275000e00dc0258d5d1ba60eac6e3404b98da0eac63b4037845e42241238c6a80630e446f98df707460eac6f88ddd070a0e0c6c58dcb00960acc4b68dfd1bce37fc63786910c621cbc117400d800a158c22c80e9001a37cc6fb812300a20272006c00d001200140638417056a4e5c0dd400d8012001406384110ac603a40378139001a00c456a82cb0e3600dc04e8dd280df372c1c783831b163dcc6f84031818e0b2c0068211006201442f18237047205ac38085b880c3002420880050d7a2f1c37b93510bea151c5e793850b7a1fd450a83bd000601bc1fc80611db6032a05bc63709e21f3430f403989ca00e400140b1816202dc5ab80130726036408c827d1089033e09b81ba8043006c060400b8016262c010817c8017033c4c59279129a17fc00580c102fa006c37b83b4819f17fc00580c112aa4af400d409b8bb2000a03dd00d000501860ec9083097249dc0db809b01ca0272023c0f100e6033a014c0610016011c014807b0546045a03dc7ef024e0f0a030c06100ef403c001406181ea12a488f802980ee0a8c08b820f00f6000c99785610b5200a487e8060822f07cc98981b6805300a403b82a3008e1b8c27a407b80524cbc02385610b5212742ec9321251e13a402488de8053158401481f3250d00a603b82a30ac2083c01440778ac240dc02383c30ac216a403b90f70092127433c4079a4f2039a03bc5610c0e16b471293210006011c3f7813900c21b8c28f4047808e083c93c807b00f215842d4903700ee3e4c32392a5000643040304047808e01e42b083b8808f01ec023811f022e450208fc04700f601e42b0818b023e4f043ea800307ee063a023c07b00f215842d480470146062a0c7c039039a0a9425884b7069e33920c5c6ed08060a2a00bc0170a95003600b800c8303005c1a44147802e051a0bec017132d05e600b841a82eb005c7134173802e14ba0b8c017040504f600b813c82cf005c28a4165802e09fa0afc01704dd057600b8540805b005c0164159802e10ea0abc0170905055600b894e829f005c5fd414d802e3f320a1c0171505050600b88d6827f005c2134135802e2e7a099c01708e904c600b93b08057005c0154129802e0ba2091c01707fd048600b88f68147005c051411d802e0d7208ac01706c5044e00b81fa8213005c5cd4107802e2daa081c0171501040600b8bea81f7005c5f440f9802e2f9a078c017131d03be00b8bee81db005c5f940e3802e2fda070c0171435037600b8bae81b7005c5f840d7802e2ff206ac0171761034e00b8a1c81a3005c5fc40cf802e2862066c017144502ee00b8bb68173005c5d640ab802e2eca053c017080d029600b8444813b005c2204099802e2cc204bc0171515025600b8a888127005c542408d802e29f2045c0171519022600b89cc810f005c2214085802e3012041c01716e1020600b8c0280ff005c5dc407d802e2ed203dc01700fa158403d860d03e6028a03dd00f00fa0abc09c80790b523f0c03d407d80f21584379407b8006158493c8447075a023c0304079a01e19042b090a723821a2203bc139225101a63558e0080c3005c01c8445032a114421740298052148a02dc2150562141a02bc1ad0de60c44377403d80a21bdc01e81b9107a0a0c030403d80260dc438d8715036e06640dc400396f6005c01e806900ae49e4516805b183a16a45e08911200a000c1078a9326b206bc01293e506360c941978c1716860dec2e8829d1bde307a031c1e7041d016e02d8bc08037005c00d405b807a016c01e806306762694392909d183d018e0319279145a00f40128b7a80c7005c031801a80df0dc40e24069807a17fc02d4063a57a2a4a02fc0170a921714292405d897227cc93b80e1061d016e02b872900120e745e040579776005c5ef800908222dd202acccf09ee3152028c4a119fa04e446f84a1027214e2027c01703f61752021c01305fd010618187ee806f00dc1c1838f048e46cc7b98d94806f371c1c1838f1bbe3dcc6c44031802e0ff2010c009000a104406340198b461fba002c0172062001401b8013097e107437b8437249e013494081e8800b00140108017001200645e94021802e0014394800917aa00662088020800b005c0188017008240c437b859f002e001481885df008200d400986f5043a19ec0bc849f0032236c88c90931016052433a87a308f213842c081330109010600b800511ee) (ReplayFast.packedGroup 6 0x149c26281cb0e6500ce141801300160df406283bd0636136a00ac02f0056001406386f50026087438080150b721c742f1804e805f00ac00280c700a2002401e86f50026087437b86c325a219dc00884a30cb6019a00ac02b0012001437a8013043a1c0401e80bd0dee16c42da87c502ce06d49fc922e802302f405980130bbe066c871801506aa0514814896d013a04fc00840178056001400486f50026087433b803d0dee1b0c9688051018e060400b80a50066177c0cd90e3002a05140174033800a00ac0288009002e029438486bd000e1cac426880700261bdc0688181007a1b0c07c80b30dea0a0c10e867725a202840058003028649847b08ed50c623e0200bc007000a00ac00986f701a2002401e86c301f21bd410e8677017a02cc050800b06aa07a40018143002e16fc59990ff0fee036c3ac83bf09460174375852702e20c6c0864009800a031c004841500561bdc0038051001609f405580d5079a031c20a8099063a16f40508033017200fc3fa80c502e643340014033803a02fc9e2402b80660024002802b086601fa015c0330012104c0154033800e00cc2948005008e188431e86430c8a0ee437986e9001604e402d86bb002e43342af8f7b0ae201642f0906b0785011e294800508c2015c09a80390016051c2a38121054100ce0038032808b3c1c6528188806700cc005842d031a05e2019c08502d2011c019800508c204d42fa85c70c0605e440581d90cea033402286f9018e12ac0ba40458b8e001423081350bea180c40a875b101a1d8440587df10121f9407a8169043a1bec063804507ce0d1c0a7805302921654512817f021201cc08d800280a706e405080b3017a0d54029800309b23f1418d919301c5014e2fa849f0752408423c865926564fac071404781ea011400281b51fae030c03f8047043a0d1c1418053014a06aa029c1b50912027438286fb0b2a0192023c6f902ea06d44c38032808b001423083310c7a3f3c10e86fb2336195c0a0885d01ce023c053813d198e1b9c257403f8a8e17d41de4039803204e46a880a504fa003c1478192801f003c0b2815e8033076c05881b6801f09a40af400180021914000845d001d000600c800f0002417401bd3c30256028a000c001220a003a000c039001e00fc00c800103a609ac1498009006e037c03d403780021b04004812f001600dc00185730ace011400086c10012000c0a593c31f26077c21a4037825e002c03980370dce009a01cce6d007e399401c8019001e321c02381330159011e0008b111a9e04640514039807e003c00c8039025e028a007c07d001e00fc02a89f7003200041e18095013e082c2598047019e01d409d8053016e0472023c0010786011c09d80cf85de0472023c1050c3e3ee43f884b309e209b402382f1023902de68583c300020b0417582f11a2e011c122833d2405027e00c80b70146006204acd2f0556399203ec00f0062002202ac009007e01f401c801900aa000c2ba80a280ab025403e80550032003c01f809f1a5e033c005835f01ee0bbc6bb40cf807e00e400c81370095027e03e809500aa003c25a803f00720064699809f016f04dc0db409f80160d7c07b82ef1af5025601f807d007200640048579014501f6004801900fa4014051407d8032028c01f8009213a1a2c52f85750bb2410a02ac01900aa028c320807d026e0afa03ec019014600fc007800100fa073425980d880ab00fc00c8055007101f669782991d95015605183f5019d003e0d18c5500020aac64380550c82089400781f880ab002401f800100aa006401c8cd30da6028c2408575026e15e45728f9b185d00fe00c803f014501d607f810519e9011e69b82ab1cd900fe01f8049009a131c0dd403f807e027c04a8490807f0064263803f025e06da01fc4c70c12002201dc6f7003500862738002803301f401080b701d24f2401d8047007e000c00c80e5256d011e9e080e8807701f407493c9016e00840058047007614041ea821b01fa01d2074c53900f903962b38008816f03cc03e93c9016d0086010925100110086245800900fa04b47cd85ff01ea008206fcecb09663b3203ec0090d0a01f206cc09f000502de9e08038813f2a8400440958f06002203ec00b044e0a2c03cc09f03f1011e0238001051a4414653407580020a6c14692b7194d01862b48002808f0ccc023800900c201147c6800300e6009a022c0f50a1e144c93c80451492024403991e700df3e4c0014061808e002407e8333065e00e40f08d771af6181425a80031f1a1f5427380fb01da126493c81df1492025428c807c808f03f419780f500720f742878009005215cc93c820f000625f48f38073008e35dc23d80d2809731d470a84b51c2100fe65a887d1df100de76784b51d9500c6802900f00f1001e0048005018e105c0188d51001604e4208801300562b5401e82b505620074003809d0012105c0028411005600f405086f708b203a405e853f002a018450981e917862f2c0388036800f001c0028009018e105c0188d51082200ac01e80130dee0ac415a801d0362028400581390ac611640748011017a02cc1ba806102ee0a1c0f48bc31796284c1e7803781be000a018c009000a031c20b8411005601440ea402ba4762f5a006cff70f1a03aa003c009000a031c20b86bd0ac61164074800d000e))) (q (q (ReplayFast.packedGroup 6 0x140119279003a012404485cd005a01cc081800f0a6e00a400f809700621744019904b0cca1c3c00887e90eae43cc00b869f00a900ce00280490046003c00e9279011200b40398537000e00a43ed875b002e0c9a018c00b020600b404985f708f602642c6401f800e00f200ec00b000a008c007849b005a007400f85cd02c21bc41ec88a30796199400481af0a3217b408086fd0aad007e00e800524f2033200ec00b005a0014011800f003a032493c8a3526461fb43b98038803b032429b80730b9a015a007c007000a008c93c8029001e00f400481b9035e04a40a4801d147624a461f401d829203842e681590b39003e002804900522a6a003c005009200a400e800f000e2a6a007c00b003a00140148c24800f0014011802d0a86007400381b1003e49ec93c8029001204a400780e101de140c919400f801206bc00781ad003a0284002802324f200a401690ed14762d3c039836b009e30fa00ec00703620014011801f24f6028493c802d0a6e00c40648033003a4c8c03987ed0ee61d6c087808501a600e60e180088067002c0168031019200140118537014249e40a693370ea64e9c51a4031801602840028023009200c454c85bf005a14dc2994031800e06c40028023003e49ec0248a9c803f002c2fe401da6464124883400f800a008c93c802d000e00dc05682b5009a06c402480a5001e007400f8c6719120e3c154401f800a49e44f6401d80623332003c005004649e4016860d213e00dc02f8007003a0104056804a803b00147cd909f210213d437d863d0039001e0028f9b213e453c0038037006600760408039035a00140119279005a02b401b8f9b213e183410e9081014e136c00f86ff003900ce061828309b5001e0028023213e00dc02f860d24f2012401680410562013405680a5001e00240da82e7081a3f5c003402d800a011402d8078803b011c184830704f2013401d8327035a028c05e82b306fa00b4002803324f202b400e806503621bd409e82a91cb20e3c6db4047809a000c023863f00fd011e02681ad008d008e03b802280b7027c0114017802e008a018c031004500f601e802280a302bc011404f811e008a024c0630045011e1c0802280831b9c011403b8dc2008a01cc6ad0045007600e8f44803f0bdc020400380d200fc0298005009e008c028802f0006019c7f2801f0072011c02482f305d6049402d803b0da633c412f8e8080773da401d8ee080b71b1c360820d19da114403880cc8093324c36386c1030602d2023c03905ee0bec1788d15057a018401dc40b001100e6011816f0fde134c418401f80a600140278023008e3f9400f803b11bd007e034800500a6016c956804f0046014400180671fca00e402483c305de0bb4016801e8093014c002804f0046011c01dc04900764d4201cc06905e2014c002802f1fca0f0c02780230d66188401d803880d30014029805b255a013c011800300d60294007820d00d101ae0298005009e00bc35c40699ed21b4c7b540659bee31dc07e8d4880c3147464085531c7d014e321821903720124029405f80921b0c034401f856e007c10680f719bd013609c80228067013c011401d999a12d47a0400b80fa00cc3bd80370d86142403a80370d8606e401b86c3003a004c10c804d008e002c030805f00ce02ac13c82ef05da0bac1be806500d60c3a032c065036d00763bd801c805300a4011408182de015203fc6f3004501e6306800480ab1bac0114045813a0012004c0050012011403c4027813a009a022cad5000a01fc0408009257a429c2948b6914fe058437b8055179e2f1c2e184eb008a00bc95d4009800a002405d808d0036008a046c08100c600a403b808d01ba228c05440098102001400d802300c616a40148a7f026a2f2403b80090153027c04e860c8123028c0dd40278136009a040c03f142901e604e8f9a80a71b0c1a2402b8b761734013c0510c1d008e0028027010200ac02981df0122008c9568e25257a427c0a480a10b62026c29481cf00e60314085853b0eaa1d5c62286750ec21e649bc8c2f174e12fc45a807901522112056c0f5193102ae07a8114815303d41af406581ea044a005c0650015028e5ab800a813f15e4005409d83e6002a00cc019001502662df8400812b10e4083408f806e0dea042c5f7062901f601b81528073012401c4075806e08f2034c4a90921000e267800280cf134400140658ad6000a02fc4c10005017633d800280b713340014059893e000a02bc6f108aa02a2015c02b0181015601b818680a702045ea8aa3000a49e452485ff01820aa401283351609014600185750015013e2b98002808f159c001403fa4f2001201bc03f19fa00dc29c403f806e33f446f4037807e00dc14783c2807f0a3c13e82ed027200dc1538005006e008c1e9801b02ad00de88280368073140424b4033a14e0012000c413000100be2ae8002805717fc002401781ea0c6c09c8155022100562e683170b1d00463b084bb218e05fa004c0c926461bc41ed87ed08a61d6c74b40079e3a32fc25a8f20800b00ac0048007000a00e40288b57091a4f1c3f74009800a00f40154007805600140058013018e014400386f7001200f405086f50d8602cc05e821d25a21c0433b801702c6004402f815d005e00541ca871d0066178c047817103aa3f6c2be86e500d2) (ReplayFast.packedGroup 4 0x1bdc06b85f708f600540a880828003002c00b800524f2033495e808b02c200240d781691f36027485385290bb613b400085171742000c01c87530082007e0368073000d0076599800a803700147cd80168017002c0194019800a4af400b400b8016006c00c400b8076002c0148011003e00b2005c00b0039007e7cd801b0139002e0048005084a006c0bd809d005600dc7cd801f029206141ef800a803f02740484007800e008402c80428037006c00ec03f0039006e0028017007a002400986f70062007c00d83df0822008c2a287610f82117c20f815b0069008e95e8022803f00f40128f6d003d006e95e801a8017002c04a400189fa0002020c44d000100f619d800080771ca400040398d9e000201ac00b153100ce00580348063002c613402d80162a5a014c00b1529008e0058a54803f002c55f401d801628d200dc00b14dd005e00d800080231c94000400f800a00042a7852900f5001e31e805d04390006003803d003a001493c804913ae002c00b801d000a008c016800f0a6e49e4024802900e6173400f90370ba200040a48013139600440bf87e90ec63e7c82586650df22a6402880cb1e15000600585d10012166437c805307d2000200fc017003a001c00280230092002c016807303722a9454c8a9d02920fb485c40178016)) (q (ReplayFast.packedGroup 3 0x8c003400b806e49e40058017214e000c00481bd014a1bdc0168a4100563d040108a06801700dc005802301460052005c00b0012001e0d78037004e003c04d801124f2292c43a90a7005e000c51d8007005203245d08eba8017002401b9279001600e401080171f36429c37b809d000602b452089ed0056333a005d279141e06f40438375006600d2000c00b001a000201cc405000100d62158000804b0094000403388420002018c7b9000100b69aa8000805711ec005402989da002a011c03d000100862088000802300440004015813a06da000c00b000a005c7cd809d24f20334853800101c600bc95e808b02c2) (q (ReplayFast.packedGroup 2 0x27485385db0dee000c54e801f000229d2004c009000a00dc003800b0136181c0018027004600c43b78759002e00340208013003d003600280070016009c011802500de2e0a005c00700160024018876b0cea0072005c005000e005c37b801b013a008c5c380250011001e00c803f13ae0014004800b004e) (ReplayFast.packedGroup 0 0x640038037000a002400d80171116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31286 : (runProg 6 (evenMask 217) (s31286,get4 s31286 0) p31286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h63 h64 h78 h84 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u125 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u118 118) 126) u128 128)
  have u122 := (R (R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126) u128 128)
  have u111 := (R u125 (R u109 Z2320 109) 125)
  have u105 := (R u125 (R u109 Z2323 109) 125)
  have u101 := (R u125 (R u109 Z2325 109) 125)
  have u77 := (R u125 (R u109 Z2327 109) 125)
  have u121 := (R u125 (R u122 (R u113 Z2924 113) 122) 125)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u117 := (R u126 (R u125 (R u109 Z3139 109) 125) 126)
  have u93 := (R u126 (R u125 (R u109 Z3141 109) 125) 126)
  have good : Claims4 f s31286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4985 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1462 u90 90),(R (R Z5782 u63 63) u127 127),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u64 Z2449 64),(R Z7343 u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z172,(R Z4212 u93 93),Z172,Z172⟩,⟨(R (R Z1093 u93 93) u117 117),Z5269,(R (R Z1093 u93 93) u117 117),(R (R Z1093 u93 93) u117 117)⟩,⟨Z1756,Z6780,Z1756,Z1756⟩,⟨Z2671,(R Z7483 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z363,(R (R Z4586 u63 63) u127 127),Z363,Z363⟩,⟨Z1186,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1186,Z1186⟩,⟨Z1982,(R (R Z6928 u16 16) u118 118),Z1982,Z1982⟩,⟨(R u107 Z3033 107),Z7673,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4830 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1310,(R (R (R Z5631 u63 63) u90 90) u127 127),Z1310,Z1310⟩,⟨Z2099,Z7147,Z2099,Z2099⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z932 u84 84),Z5018,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1573,Z5818,Z1573,Z1573⟩,⟨(R u113 Z2506 113),(R Z7374 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z4336,Z247,Z247⟩,⟨Z1109,Z5307,Z1109,Z1109⟩,⟨(R u107 Z1819 107),Z6801,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2797,(R Z7531 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z386,(R (R Z4670 u63 63) u127 127),Z386,Z386⟩,⟨Z1207,(R (R Z5507 u63 63) u127 127),Z1207,Z1207⟩,⟨(R (R Z2044 u101 101) u111 111),Z6966,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R Z3103 u128 128),Z7707,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z609,Z4872,Z609,Z609⟩,⟨Z1385,(R (R Z5697 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u43 Z2214 43),Z7196,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R (R Z5046 u63 63) u127 127),Z990,Z990⟩,⟨(R (R Z1620 u93 93) u127 127),Z5854,(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨(R u113 Z2552 113),(R Z7419 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4438 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1148,(R (R Z5347 u84 84) u90 90),Z1148,Z1148⟩,⟨Z1864,Z6833,Z1864,Z1864⟩,⟨(R u64 Z2842 64),(R Z7584 u118 118),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1224,Z5556,Z1224,Z1224⟩,⟨Z2061,(R Z7027 u118 118),Z2061,Z2061⟩,⟨Z3357,(R Z7769 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z747 u16 16),Z4898,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1408,(R (R (R Z5724 u63 63) u93 93) u127 127),Z1408,Z1408⟩,⟨(R u43 Z2245 43),(R Z7260 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1006,Z5223,Z1006,Z1006⟩,⟨Z1656,(R Z6739 u94 94),Z1656,Z1656⟩,⟨(R u113 Z2617 113),Z7450,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z341,(R Z4516 u93 93),Z341,Z341⟩,⟨Z1165,(R Z5379 u84 84),Z1165,Z1165⟩,⟨Z1884,Z6863,Z1884,Z1884⟩,⟨Z2872,Z7624,Z2872,Z2872⟩⟩,⟨⟨(R u43 Z519 43),(R Z4790 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1251,(R Z5595 u90 90),Z1251,Z1251⟩,⟨Z2083,(R Z7103 u118 118),Z2083,Z2083⟩,⟨Z3434,Z7798,Z3434,Z3434⟩⟩,⟨⟨Z808,(R Z4942 u84 84),Z808,Z808⟩,⟨Z1426,Z5757,Z1426,Z1426⟩,⟨(R u107 Z2277 107),(R Z7310 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4992,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1467,Z5791,Z1467,Z1467⟩,⟨(R (R Z2483 u110 110) u111 111),(R (R Z7349 u16 16) u118 118),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩⟩,⟨⟨Z189,Z4244,Z189,Z189⟩,⟨Z1097,Z5273,Z1097,Z1097⟩,⟨Z1772,Z6785,Z1772,Z1772⟩,⟨(R Z2678 u84 84),Z7501,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z372,Z4598,Z372,Z372⟩,⟨Z1190,(R (R Z5430 u63 63) u127 127),Z1190,Z1190⟩,⟨(R (R (R Z1994 u101 101) u110 110) u118 118),Z6936,(R (R (R Z1994 u101 101) u110 110) u118 118),(R (R (R Z1994 u101 101) u110 110) u118 118)⟩,⟨Z3052,(R Z7682 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R Z591 u16 16),(R Z4850 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1318,(R Z5643 u90 90),Z1318,Z1318⟩,⟨Z2155,(R Z7174 u16 16),Z2155,Z2155⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,Z5025,Z957,Z957⟩,⟨Z1578,Z5828,Z1578,Z1578⟩,⟨(R u113 Z2514 113),(R Z7402 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,(R Z4379 u93 93),Z270,Z270⟩,⟨Z1113,(R (R Z5316 u84 84) u93 93),Z1113,Z1113⟩,⟨Z1837,Z6810,Z1837,Z1837⟩,⟨(R Z2812 u63 63),(R (R Z7535 u94 94) u118 118),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z392,Z4684,Z392,Z392⟩,⟨Z1212,(R (R (R Z5520 u63 63) u90 90) u127 127),Z1212,Z1212⟩,⟨Z2049,(R Z6992 u94 94),Z2049,Z2049⟩,⟨(R u64 Z3284 64),(R Z7719 u118 118),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z614,Z4878,Z614,Z614⟩,⟨Z1390,(R (R Z5706 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u43 Z2224 43),Z7228,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z994,(R (R Z5053 u63 63) u127 127),Z994,Z994⟩,⟨(R (R Z1624 u93 93) u127 127),(R (R Z5861 u63 63) u127 127),(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨Z2575,Z7429,Z2575,Z2575⟩⟩,⟨⟨Z309,(R Z4456 u90 90),Z309,Z309⟩,⟨Z1153,(R Z5353 u84 84),Z1153,Z1153⟩,⟨Z1870,Z6843,Z1870,Z1870⟩,⟨Z2846,(R Z7597 u94 94),Z2846,Z2846⟩⟩,⟨⟨Z459,Z4747,Z459,Z459⟩,⟨Z1230,Z5562,Z1230,Z1230⟩,⟨Z2065,(R Z7060 u16 16),Z2065,Z2065⟩,⟨Z3375,(R Z7773 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z755,Z4923,Z755,Z755⟩,⟨Z1412,(R (R (R Z5737 u63 63) u93 93) u127 127),Z1412,Z1412⟩,⟨(R u43 Z2249 43),(R Z7294 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4047 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1015,(R (R Z5234 u63 63) u127 127),Z1015,Z1015⟩,⟨(R Z1672 u94 94),Z6758,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2646,(R Z7456 u94 94),Z2646,Z2646⟩⟩,⟨⟨Z346,(R Z4538 u93 93),Z346,Z346⟩,⟨Z1172,(R Z5384 u84 84),Z1172,Z1172⟩,⟨Z1888,(R Z6870 u118 118),Z1888,Z1888⟩,⟨(R (R Z2887 u118 118) u128 128),Z7637,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4795 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1275,(R (R (R (R Z5607 u63 63) u90 90) u93 93) u127 127),Z1275,Z1275⟩,⟨Z2087,(R Z7119 u94 94),Z2087,Z2087⟩,⟨Z3460,Z7809,Z3460,Z3460⟩⟩,⟨⟨Z813,(R Z4948 u84 84),Z813,Z813⟩,⟨Z1430,Z5764,Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z7321 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,(R Z5003 u93 93),Z898,Z898⟩,⟨Z1520,Z5798,Z1520,Z1520⟩,⟨(R u49 Z2490 49),(R (R Z7363 u16 16) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4274 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1101,Z5282,Z1101,Z1101⟩,⟨Z1779,(R Z6789 u118 118),Z1779,Z1779⟩,⟨(R u49 Z2688 49),Z7507,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4618 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1194,(R (R Z5472 u63 63) u127 127),Z1194,Z1194⟩,⟨Z2006,Z6940,Z2006,Z2006⟩,⟨(R Z3076 u58 58),(R Z7693 u118 118),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z596,Z4861,Z596,Z596⟩,⟨Z1360,(R (R (R Z5649 u63 63) u90 90) u127 127),Z1360,Z1360⟩,⟨(R Z2178 u58 58),(R (R Z7179 u16 16) u94 94),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,Z5032,Z962,Z962⟩,⟨Z1586,(R (R Z5834 u63 63) u127 127),Z1586,Z1586⟩,⟨(R u49 Z2523 49),(R Z7407 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z275 78),Z4394,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1124,(R Z5331 u84 84),Z1124,Z1124⟩,⟨Z1849,(R Z6814 u118 118),Z1849,Z1849⟩,⟨Z2832,Z7552,Z2832,Z2832⟩⟩,⟨⟨Z396,Z4700,Z396,Z396⟩,⟨Z1216,(R Z5532 u93 93),Z1216,Z1216⟩,⟨Z2053,(R Z7003 u94 94),Z2053,Z2053⟩,⟨Z3321,(R Z7735 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z708 78),Z4884,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1394,(R Z5711 u93 93),Z1394,Z1394⟩,⟨(R u107 Z2230 107),Z7240,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3598⟩⟩,⟨⟨⟨Z88,(R Z3998 u90 90),Z88,Z88⟩,⟨Z998,(R Z5196 u84 84),Z998,Z998⟩,⟨(R u64 Z1629 64),(R (R Z5870 u63 63) u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2602 113),Z7436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z4476,Z328,Z328⟩,⟨Z1157,(R (R Z5363 u84 84) u93 93),Z1157,Z1157⟩,⟨Z1876,(R Z6850 u94 94),Z1876,Z1876⟩,⟨Z2850,(R (R Z7601 u94 94) u118 118),Z2850,Z2850⟩⟩,⟨⟨Z475,Z4775,Z475,Z475⟩,⟨Z1237,(R (R Z5576 u63 63) u127 127),Z1237,Z1237⟩,⟨Z2069,Z7076,Z2069,Z2069⟩,⟨Z3388,(R Z7779 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z4930,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1416,(R Z5743 u93 93),Z1416,Z1416⟩,⟨(R u107 Z2269 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3641⟩⟩,⟨⟨⟨Z158,Z4108,Z158,Z158⟩,⟨Z1064,(R Z5242 u90 90),Z1064,Z1064⟩,⟨(R (R Z1677 u94 94) u128 128),(R Z6768 u16 16),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2651,Z7463,Z2651,Z2651⟩⟩,⟨⟨Z350,Z4556,Z350,Z350⟩,⟨Z1178,(R Z5393 u84 84),Z1178,Z1178⟩,⟨Z1955,(R Z6878 u118 118),Z1955,Z1955⟩,⟨(R Z2891 u128 128),Z7647,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4812 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1280,(R (R (R Z5616 u63 63) u90 90) u127 127),Z1280,Z1280⟩,⟨Z2091,Z7131,Z2091,Z2091⟩,⟨Z3465,(R Z7843 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z817 78),Z4961,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1435,Z5769,Z1435,Z1435⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7332 u16 16),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z5013,Z907,Z907⟩,⟨(R Z1540 u14 14),Z5807,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u49 Z2496 49),(R (R Z7367 u16 16) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4300 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,(R (R Z5291 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1784,Z6796,Z1784,Z1784⟩,⟨(R Z2755 u62 62),(R Z7522 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z382,Z4634,Z382,Z382⟩,⟨Z1200,Z5494,Z1200,Z1200⟩,⟨Z2021,Z6959,Z2021,Z2021⟩,⟨(R u122 Z3092 122),(R (R Z7701 u94 94) u118 118),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z603,Z4868,Z603,Z603⟩,⟨Z1371,Z5669,Z1371,Z1371⟩,⟨(R (R Z2203 u105 105) u110 110),Z7191,(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z984 u84 84),Z5039,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1603,Z5843,Z1603,Z1603⟩,⟨(R u49 Z2529 49),(R Z7414 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4418 u63 63) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z5336 u84 84),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1858,Z6824,Z1858,Z1858⟩,⟨(R (R Z2837 u117 117) u127 127),(R Z7569 u94 94),(R (R Z2837 u117 117) u127 127),(R (R Z2837 u117 117) u127 127)⟩⟩,⟨⟨Z400,(R (R Z4726 u63 63) u127 127),Z400,Z400⟩,⟨Z1220,Z5544,Z1220,Z1220⟩,⟨Z2057,Z7011,Z2057,Z2057⟩,⟨Z3339,Z7742,Z3339,Z3339⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R Z4893 u63 63) u127 127),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1399,(R (R (R Z5716 u63 63) u93 93) u127 127),Z1399,Z1399⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7251,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4008 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,(R Z5205 u84 84),Z1002,Z1002⟩,⟨(R u64 Z1638 64),Z6724,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2612 113),Z7445,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z334,Z4498,Z334,Z334⟩,⟨Z1161,(R Z5374 u84 84),Z1161,Z1161⟩,⟨Z1880,Z6856,Z1880,Z1880⟩,⟨(R u64 Z2855 64),(R Z7608 u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4786 u84 84) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1247,(R (R Z5583 u63 63) u127 127),Z1247,Z1247⟩,⟨Z2078,(R Z7098 u94 94),Z2078,Z2078⟩,⟨Z3395,(R (R Z7787 u94 94) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z804 78),(R Z4938 u84 84),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1422,Z5753,Z1422,Z1422⟩,⟨(R u107 Z2273 107),(R Z7302 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3656⟩⟩,⟨⟨⟨Z162,(R Z4202 u90 90),Z162,Z162⟩,⟨Z1071,Z5248,Z1071,Z1071⟩,⟨Z1731,(R Z6772 u16 16),Z1731,Z1731⟩,⟨Z2660,(R Z7475 u118 118),Z2660,Z2660⟩⟩,⟨⟨Z356,Z4572,Z356,Z356⟩,⟨Z1182,(R Z5404 u84 84),Z1182,Z1182⟩,⟨Z1964,(R Z6897 u118 118),Z1964,Z1964⟩,⟨(R u126 (R u122 Z2989 122) 126),(R Z7655 u94 94),(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨Z559,Z4818,Z559,Z559⟩,⟨(R (R (R Z1305 u90 90) u93 93) u121 121),(R Z5622 u90 90),(R (R (R Z1305 u90 90) u93 93) u121 121),(R (R (R Z1305 u90 90) u93 93) u121 121)⟩,⟨Z2095,(R Z7139 u94 94),Z2095,Z2095⟩,Z3491⟩,⟨⟨Z823,Z4972,Z823,Z823⟩,⟨Z1449,Z5774,Z1449,Z1449⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7336 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4986 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1463 u84 84) u90 90),(R (R Z5785 u63 63) u127 127),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R Z2457 u16 16),(R (R Z7344 u16 16) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z4216,Z176,Z176⟩,⟨(R (R Z1094 u93 93) u117 117),Z5270,(R (R Z1094 u93 93) u117 117),(R (R Z1094 u93 93) u117 117)⟩,⟨Z1768,Z6781,Z1768,Z1768⟩,⟨Z2675,(R Z7492 u94 94),Z2675,Z2675⟩⟩,⟨⟨Z365,(R (R Z4588 u63 63) u127 127),Z365,Z365⟩,⟨Z1187,(R Z5412 u84 84),Z1187,Z1187⟩,⟨(R (R (R Z1990 u101 101) u110 110) u118 118),Z6932,(R (R (R Z1990 u101 101) u110 110) u118 118),(R (R (R Z1990 u101 101) u110 110) u118 118)⟩,⟨(R u107 Z3035 107),Z7675,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4833 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1312,(R (R (R Z5637 u63 63) u90 90) u127 127),Z1312,Z1312⟩,⟨Z2100,Z7149,Z2100,Z2100⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z933 u84 84) u90 90),(R (R Z5020 u63 63) u127 127),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1574,Z5819,Z1574,Z1574⟩,⟨(R u113 Z2509 113),Z7398,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,(R (R Z4366 u63 63) u127 127),Z263,Z263⟩,⟨Z1110,(R (R Z5309 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u107 Z1827 107),(R Z6802 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2809 u63 63),(R Z7532 u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z389,(R (R Z4672 u63 63) u127 127),Z389,Z389⟩,⟨Z1208,(R Z5509 u90 90),Z1208,Z1208⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z6967 u118 118),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u64 Z3281 64),(R Z7708 u118 118),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z610,Z4873,Z610,Z610⟩,⟨Z1387,Z5698,Z1387,Z1387⟩,⟨(R u43 Z2216 43),(R Z7198 u118 118),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,Z5047,Z991,Z991⟩,⟨(R (R Z1621 u93 93) u127 127),(R (R Z5856 u63 63) u127 127),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7424,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z296,(R Z4450 u90 90),Z296,Z296⟩,⟨Z1149,(R (R Z5348 u84 84) u90 90),Z1149,Z1149⟩,⟨Z1866,(R Z6839 u94 94),Z1866,Z1866⟩,⟨Z2843,(R Z7588 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z4743,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1225,(R (R Z5558 u63 63) u127 127),Z1225,Z1225⟩,⟨Z2062,(R Z7044 u94 94),Z2062,Z2062⟩,⟨Z3359,(R Z7770 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4900 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1409,(R Z5727 u93 93),Z1409,Z1409⟩,⟨(R u43 Z2246 43),(R (R Z7261 u94 94) u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,(R Z5224 u93 93),Z1007,Z1007⟩,⟨Z1657,Z6742,Z1657,Z1657⟩,⟨Z2626,(R Z7453 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z342,(R Z4526 u93 93),Z342,Z342⟩,⟨Z1166,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1166,Z1166⟩,⟨Z1885,Z6864,Z1885,Z1885⟩,⟨Z2873,(R Z7627 u118 118),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z522 43),(R Z4791 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1252 u84 84),(R (R (R Z5597 u63 63) u90 90) u127 127),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2084,Z7108,Z2084,Z2084⟩,⟨Z3436,Z7803,Z3436,Z3436⟩⟩,⟨⟨Z809,(R Z4943 u84 84),Z809,Z809⟩,⟨Z1427,(R (R Z5760 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u107 Z2278 107),(R (R Z7311 u16 16) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4997,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1468,Z5792,Z1468,Z1468⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z7350 u16 16),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4250 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,Z5274,Z1098,Z1098⟩,⟨Z1774,Z6786,Z1774,Z1774⟩,⟨(R Z2679 u84 84),Z7502,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z375 u16 16),Z4600,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1191,(R (R (R Z5442 u63 63) u90 90) u127 127),Z1191,Z1191⟩,⟨(R (R Z1995 u110 110) u118 118),(R Z6937 u94 94),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨(R u64 Z3057 64),(R Z7688 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z592,(R (R (R Z4858 u63 63) u93 93) u127 127),Z592,Z592⟩,⟨Z1319,(R Z5644 u90 90),Z1319,Z1319⟩,⟨Z2173,(R Z7176 u16 16),Z2173,Z2173⟩,Z3512⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z958,Z5026,Z958,Z958⟩,⟨Z1580,Z5829,Z1580,Z1580⟩,⟨(R u113 Z2520 113),Z7403,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4380 u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1114,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1114,Z1114⟩,⟨Z1840,Z6811,Z1840,Z1840⟩,⟨Z2819,(R Z7536 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z393,(R (R Z4690 u63 63) u127 127),Z393,Z393⟩,⟨Z1213,(R Z5521 u93 93),Z1213,Z1213⟩,⟨Z2050,(R Z6997 u118 118),Z2050,Z2050⟩,⟨(R u64 (R Z3290 u62 62) 64),(R Z7723 u118 118),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z615,Z4879,Z615,Z615⟩,⟨Z1391,(R Z5708 u93 93),Z1391,Z1391⟩,⟨(R u43 Z2225 43),(R Z7229 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,(R (R Z5055 u63 63) u127 127),Z995,Z995⟩,⟨Z1625,Z5863,Z1625,Z1625⟩,⟨(R u49 Z2576 49),(R Z7430 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z310,(R (R (R Z4466 u63 63) u90 90) u127 127),Z310,Z310⟩,⟨Z1154,(R Z5358 u84 84),Z1154,Z1154⟩,⟨Z1873,(R Z6844 u118 118),Z1873,Z1873⟩,⟨Z2847,(R Z7598 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z463,Z4748,Z463,Z463⟩,⟨Z1231,(R (R Z5565 u63 63) u127 127),Z1231,Z1231⟩,⟨Z2066,(R Z7062 u16 16),Z2066,Z2066⟩,⟨Z3378,(R Z7776 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4924 u90 90),Z758,Z758⟩,⟨Z1413,(R Z5738 u93 93),Z1413,Z1413⟩,⟨(R u43 Z2250 43),(R Z7295 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3633⟩⟩,⟨⟨⟨Z139,(R (R Z4048 u63 63) u127 127),Z139,Z139⟩,⟨Z1044,(R Z5235 u90 90),Z1044,Z1044⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z6764 u16 16),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2647,(R (R Z7457 u94 94) u118 118),Z2647,Z2647⟩⟩,⟨⟨Z347,(R Z4540 u93 93),Z347,Z347⟩,⟨Z1175,(R Z5385 u84 84),Z1175,Z1175⟩,⟨Z1889,Z6871,Z1889,Z1889⟩,⟨(R (R Z2888 u118 118) u128 128),(R Z7643 u94 94),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1276,(R Z5609 u90 90),Z1276,Z1276⟩,⟨Z2088,Z7120,Z2088,Z2088⟩,⟨Z3462,(R Z7812 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z814 78),(R Z4949 u84 84),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1431,Z5765,Z1431,Z1431⟩,⟨(R u45 Z2301 45),(R (R Z7323 u16 16) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R Z5007 u93 93),Z904,Z904⟩,⟨Z1521,(R (R Z5801 u63 63) u127 127),Z1521,Z1521⟩,⟨(R u49 Z2491 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,(R Z4280 u84 84),Z194,Z194⟩,⟨Z1102,(R (R Z5284 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1780,Z6790,Z1780,Z1780⟩,⟨(R u49 Z2694 49),Z7512,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4620 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1195,(R (R Z5480 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2017,Z6941,Z2017,Z2017⟩,⟨(R u122 Z3080 122),Z7694,(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z597,Z4863,Z597,Z597⟩,⟨Z1361,(R (R (R Z5651 u63 63) u90 90) u127 127),Z1361,Z1361⟩,⟨(R Z2179 u58 58),(R Z7180 u16 16),(R Z2179 u58 58),(R Z2179 u58 58)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,Z5033,Z979,Z979⟩,⟨Z1589,(R (R Z5836 u63 63) u127 127),Z1589,Z1589⟩,⟨(R u49 Z2525 49),Z7408,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z281 78),Z4398,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1127,(R Z5333 u84 84),Z1127,Z1127⟩,⟨Z1850,Z6819,Z1850,Z1850⟩,⟨(R (R Z2834 u117 117) u127 127),(R Z7557 u118 118),(R (R Z2834 u117 117) u127 127),(R (R Z2834 u117 117) u127 127)⟩⟩,⟨⟨Z397,(R (R Z4708 u63 63) u127 127),Z397,Z397⟩,⟨Z1217,(R Z5536 u93 93),Z1217,Z1217⟩,⟨Z2054,(R Z7004 u94 94),Z2054,Z2054⟩,⟨Z3322,(R Z7736 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4885,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1395,(R Z5712 u93 93),Z1395,Z1395⟩,⟨(R u107 Z2238 107),Z7242,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4000 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z999,(R Z5199 u84 84),Z999,Z999⟩,⟨Z1630,Z6716,Z1630,Z1630⟩,⟨(R u113 Z2603 113),Z7438,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z330,Z4480,Z330,Z330⟩,⟨Z1158,(R (R Z5364 u84 84) u93 93),Z1158,Z1158⟩,⟨Z1877,(R Z6851 u94 94),Z1877,Z1877⟩,⟨(R u64 Z2851 64),(R Z7602 u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4781,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1241,Z5577,Z1241,Z1241⟩,⟨Z2072,(R Z7078 u118 118),Z2072,Z2072⟩,⟨Z3392,(R Z7782 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z4932,(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨Z1417,(R (R (R Z5746 u63 63) u93 93) u127 127),Z1417,Z1417⟩,⟨(R u107 Z2270 107),(R Z7299 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3652⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,⟨Z1065,(R Z5244 u90 90),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6769 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2653,(R Z7464 u118 118),Z2653,Z2653⟩⟩,⟨⟨Z351,Z4560,Z351,Z351⟩,⟨Z1179,(R (R (R Z5396 u63 63) u84 84) u127 127),Z1179,Z1179⟩,⟨Z1956,Z6886,Z1956,Z1956⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z7652 u94 94),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4815 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5617 u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2092,Z7132,Z2092,Z2092⟩,Z3467⟩,⟨⟨(R u78 Z818 78),(R (R Z4965 u63 63) u127 127),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1437,Z5770,Z1437,Z1437⟩,⟨(R u45 Z2330 45),(R Z7333 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5014,Z908,Z908⟩,⟨(R Z1541 u62 62),Z5811,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u49 Z2497 49),(R Z7370 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1106,(R (R Z5297 u63 63) u127 127),Z1106,Z1106⟩,⟨(R u43 Z1789 43),(R Z6797 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2756 u62 62),Z7525,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z383,Z4636,Z383,Z383⟩,⟨Z1201,(R (R Z5498 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2032,(R Z6962 u94 94),Z2032,Z2032⟩,⟨(R u122 Z3093 122),(R Z7702 u94 94),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z605,Z4869,Z605,Z605⟩,⟨Z1381,(R (R Z5671 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u43 Z2210 43),Z7192,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z985 u84 84),(R (R Z5041 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1604,(R (R Z5846 u63 63) u127 127),Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z7415,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4420 u63 63) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R (R Z5339 u63 63) u84 84) u127 127),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1859,(R Z6825 u118 118),Z1859,Z1859⟩,⟨(R (R Z2839 u117 117) u127 127),Z7572,(R (R Z2839 u117 117) u127 127),(R (R Z2839 u117 117) u127 127)⟩⟩,⟨⟨Z402,(R (R Z4728 u63 63) u127 127),Z402,Z402⟩,⟨Z1221,(R (R Z5550 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2058,(R Z7012 u118 118),Z2058,Z2058⟩,⟨Z3351,Z7754,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4894,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1401,(R Z5720 u93 93),Z1401,Z1401⟩,⟨Z2242,(R Z7257 u94 94),Z2242,Z2242⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1003,Z1003⟩,⟨(R u64 Z1640 64),Z6725,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2613 113),Z7447,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,Z4500,Z335,Z335⟩,⟨Z1162,(R Z5375 u84 84),Z1162,Z1162⟩,⟨Z1881,Z6857,Z1881,Z1881⟩,⟨(R u64 Z2857 64),Z7618,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4787 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1248 u84 84),(R (R Z5585 u63 63) u127 127),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2079,Z7099,Z2079,Z2079⟩,⟨Z3399,(R Z7788 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z4939 u84 84) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1423,Z5754,Z1423,Z1423⟩,⟨(R u107 Z2274 107),(R (R Z7303 u16 16) u118 118),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3660⟩⟩,⟨⟨⟨Z163,(R Z4204 u90 90),Z163,Z163⟩,⟨(R Z1089 u93 93),(R (R Z5257 u63 63) u127 127),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1742,(R Z6773 u16 16),Z1742,Z1742⟩,⟨Z2662,Z7476,Z2662,Z2662⟩⟩,⟨⟨Z357,Z4574,Z357,Z357⟩,⟨Z1183,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1183,Z1183⟩,⟨Z1965,(R Z6917 u16 16),Z1965,Z1965⟩,⟨(R u122 (R (R Z2996 u90 90) u121 121) 122),(R (R Z7656 u94 94) u118 118),(R u122 (R (R Z2996 u90 90) u121 121) 122),(R u122 (R (R Z2996 u90 90) u121 121) 122)⟩⟩,⟨⟨Z565,Z4819,Z565,Z565⟩,⟨(R (R Z1306 u93 93) u121 121),(R (R (R Z5624 u63 63) u90 90) u127 127),(R (R Z1306 u93 93) u121 121),(R (R Z1306 u93 93) u121 121)⟩,⟨Z2096,(R Z7140 u94 94),Z2096,Z2096⟩,Z3495⟩,⟨⟨Z828,(R (R Z4978 u63 63) u127 127),Z828,Z828⟩,⟨Z1458,Z5775,Z1458,Z1458⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7337 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4988 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1464 u84 84),(R (R Z5787 u63 63) u127 127),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨Z2479,(R Z7345 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z185,Z4224,Z185,Z185⟩,⟨Z1095,Z5271,Z1095,Z1095⟩,⟨Z1769,Z6783,Z1769,Z1769⟩,⟨(R Z2676 u84 84),Z7495,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z366,Z4592,Z366,Z366⟩,⟨Z1188,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1188,Z1188⟩,⟨(R (R Z1991 u101 101) u110 110),Z6933,(R (R Z1991 u101 101) u110 110),(R (R Z1991 u101 101) u110 110)⟩,⟨(R u107 Z3045 107),(R Z7678 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z589,(R (R (R Z4837 u63 63) u90 90) u127 127),Z589,Z589⟩,⟨Z1313,(R Z5639 u90 90),Z1313,Z1313⟩,⟨Z2101,Z7158,Z2101,Z2101⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z934 u90 90),Z5023,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1575,(R (R Z5822 u63 63) u127 127),Z1575,Z1575⟩,⟨(R u113 Z2510 113),Z7399,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4368 u63 63) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1111,(R (R Z5311 u63 63) u127 127),Z1111,Z1111⟩,⟨(R u107 Z1828 107),Z6803,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2810,(R Z7533 u94 94),Z2810,Z2810⟩⟩,⟨⟨Z390,Z4676,Z390,Z390⟩,⟨Z1209,(R Z5513 u90 90),Z1209,Z1209⟩,⟨(R Z2047 u111 111),(R Z6973 u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z3282 64),Z7712,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z611,(R (R Z4875 u63 63) u127 127),Z611,Z611⟩,⟨Z1388,(R (R Z5701 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u43 Z2222 43),(R Z7206 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R (R Z5050 u63 63) u127 127),Z992,Z992⟩,⟨(R (R Z1622 u93 93) u127 127),Z5857,(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7425 u94 94),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z300,(R Z4452 u90 90),Z300,Z300⟩,⟨Z1150,(R (R Z5349 u84 84) u90 90),Z1150,Z1150⟩,⟨Z1867,Z6840,Z1867,Z1867⟩,⟨Z2844,Z7591,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),Z4745,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1227,Z5559,Z1227,Z1227⟩,⟨Z2063,(R Z7057 u16 16),Z2063,Z2063⟩,⟨Z3372,(R Z7771 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4902 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1410,(R Z5729 u93 93),Z1410,Z1410⟩,⟨(R u43 Z2247 43),Z7266,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,Z5225,Z1008,Z1008⟩,⟨Z1659,(R Z6755 u94 94),Z1659,Z1659⟩,⟨Z2628,(R Z7454 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z343,(R Z4534 u93 93),Z343,Z343⟩,⟨Z1167,(R Z5382 u84 84),Z1167,Z1167⟩,⟨Z1886,(R Z6865 u118 118),Z1886,Z1886⟩,⟨Z2876,Z7633,Z2876,Z2876⟩⟩,⟨⟨(R u43 Z531 43),(R Z4792 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1253 u84 84),(R (R Z5600 u90 90) u93 93),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2085,(R Z7109 u94 94),Z2085,Z2085⟩,⟨Z3437,Z7805,Z3437,Z3437⟩⟩,⟨⟨Z810,(R Z4944 u84 84),Z810,Z810⟩,⟨Z1428,Z5761,Z1428,Z1428⟩,⟨Z2294,(R Z7312 u16 16),Z2294,Z2294⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4999,Z883,Z883⟩,⟨Z1471,(R (R Z5795 u63 63) u127 127),Z1471,Z1471⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R Z7353 u16 16) u94 94),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4252 u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1099,(R (R Z5276 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1775,Z6787,Z1775,Z1775⟩,⟨(R Z2680 u84 84),(R Z7503 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z376,Z4608,Z376,Z376⟩,⟨Z1192,(R (R Z5453 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1996,Z6938,Z1996,Z1996⟩,⟨(R u64 Z3069 64),Z7689,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z593,Z4859,Z593,Z593⟩,⟨Z1321,(R (R (R Z5646 u63 63) u90 90) u127 127),Z1321,Z1321⟩,⟨(R Z2176 u58 58),(R Z7177 u16 16),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,(R (R Z5028 u63 63) u127 127),Z959,Z959⟩,⟨Z1583,(R (R Z5831 u63 63) u127 127),Z1583,Z1583⟩,⟨(R (R (R u113 Z2521 113) u117 117) u121 121),Z7405,(R (R (R u113 Z2521 113) u117 117) u121 121),(R (R (R u113 Z2521 113) u117 117) u121 121)⟩⟩,⟨⟨(R Z272 u14 14),Z4386,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1115,(R (R Z5327 u84 84) u90 90),Z1115,Z1115⟩,⟨Z1841,Z6812,Z1841,Z1841⟩,⟨Z2820,Z7540,Z2820,Z2820⟩⟩,⟨⟨Z394,(R (R Z4692 u63 63) u127 127),Z394,Z394⟩,⟨Z1214,Z5522,Z1214,Z1214⟩,⟨Z2051,(R Z7001 u94 94),Z2051,Z2051⟩,⟨Z3317,(R Z7733 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z616,Z4880,Z616,Z616⟩,⟨Z1392,(R Z5709 u93 93),Z1392,Z1392⟩,⟨(R u107 Z2228 107),Z7238,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3888,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z996,(R Z5194 u84 84),Z996,Z996⟩,⟨Z1626,(R (R Z5865 u63 63) u127 127),Z1626,Z1626⟩,⟨(R u49 Z2579 49),Z7434,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,(R (R (R Z4468 u63 63) u90 90) u127 127),Z320,Z320⟩,⟨Z1155,(R Z5360 u84 84),Z1155,Z1155⟩,⟨Z1874,(R Z6848 u94 94),Z1874,Z1874⟩,⟨(R u64 Z2848 64),(R Z7599 u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z469,(R (R Z4750 u63 63) u127 127),Z469,Z469⟩,⟨Z1235,Z5568,Z1235,Z1235⟩,⟨Z2067,Z7069,Z2067,Z2067⟩,⟨Z3382,(R Z7777 u94 94),Z3382,Z3382⟩⟩,⟨⟨Z767,Z4927,Z767,Z767⟩,⟨Z1414,(R Z5740 u93 93),Z1414,Z1414⟩,⟨(R u43 Z2251 43),(R Z7296 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R Z4070 u90 90),Z141,Z141⟩,⟨Z1056,(R (R Z5236 u90 90) u93 93),Z1056,Z1056⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z6765 u16 16),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2648,(R Z7458 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z348,(R (R (R Z4550 u63 63) u93 93) u127 127),Z348,Z348⟩,⟨Z1176,(R Z5386 u84 84),Z1176,Z1176⟩,⟨(R u45 Z1892 45),(R Z6874 u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2889 u118 118),Z7644,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u107 Z548 107),Z4809,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1278,(R Z5610 u90 90),Z1278,Z1278⟩,⟨Z2089,(R Z7128 u94 94),Z2089,Z2089⟩,⟨Z3463,(R Z7819 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u78 Z815 78),(R (R (R Z4951 u63 63) u84 84) u127 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1432,(R (R Z5767 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u45 Z2306 45),(R Z7324 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R (R (R Z5011 u63 63) u93 93) u127 127),Z905,Z905⟩,⟨Z1524,Z5804,Z1524,Z1524⟩,⟨(R u49 Z2492 49),(R (R Z7365 u16 16) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4294 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨Z1781,Z6793,Z1781,Z1781⟩,⟨Z2744,(R Z7513 u94 94),Z2744,Z2744⟩⟩,⟨⟨Z380,Z4624,Z380,Z380⟩,⟨Z1198,(R (R Z5487 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2018,(R Z6942 u118 118),Z2018,Z2018⟩,⟨(R u122 Z3082 122),(R Z7697 u94 94),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z599,Z4864,Z599,Z599⟩,⟨Z1362,(R Z5653 u93 93),Z1362,Z1362⟩,⟨(R u122 Z2197 122),(R Z7183 u16 16),(R u122 Z2197 122),(R u122 Z2197 122)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R Z5035 u63 63) u127 127),Z980,Z980⟩,⟨(R Z1594 u63 63),Z5840,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u49 Z2526 49),Z7411,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4406,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1133,(R Z5334 u84 84),Z1133,Z1133⟩,⟨Z1853,(R Z6820 u94 94),Z1853,Z1853⟩,⟨(R (R Z2835 u117 117) u127 127),Z7558,(R (R Z2835 u117 117) u127 127),(R (R Z2835 u117 117) u127 127)⟩⟩,⟨⟨Z398,Z4712,Z398,Z398⟩,⟨Z1218,(R Z5539 u93 93),Z1218,Z1218⟩,⟨Z2055,(R (R Z7005 u94 94) u118 118),Z2055,Z2055⟩,⟨Z3325,(R (R Z7737 u94 94) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4886,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1397,(R Z5713 u93 93),Z1397,Z1397⟩,⟨(R u107 Z2239 107),(R Z7248 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1000,(R Z5200 u84 84),Z1000,Z1000⟩,⟨(R u64 Z1632 64),(R Z6722 u94 94),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2604 113),Z7441,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z4484,Z331,Z331⟩,⟨Z1159,(R (R (R (R Z5372 u63 63) u84 84) u93 93) u127 127),Z1159,Z1159⟩,⟨Z1878,(R (R Z6852 u94 94) u118 118),Z1878,Z1878⟩,⟨Z2852,Z7605,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4783 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1242,(R (R Z5580 u63 63) u127 127),Z1242,Z1242⟩,⟨Z2076,(R Z7086 u94 94),Z2076,Z2076⟩,⟨Z3393,(R (R Z7783 u94 94) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z775 u111 111),Z4934,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1419,(R (R (R Z5749 u63 63) u93 93) u127 127),Z1419,Z1419⟩,⟨(R u107 Z2271 107),(R Z7300 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3653⟩⟩,⟨⟨⟨Z160,(R (R Z4118 u63 63) u127 127),Z160,Z160⟩,⟨Z1067,(R (R (R Z5246 u63 63) u90 90) u127 127),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6770 u16 16) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2654,Z7468,Z2654,Z2654⟩⟩,⟨⟨Z353,Z4568,Z353,Z353⟩,⟨Z1180,(R Z5399 u84 84),Z1180,Z1180⟩,⟨Z1959,(R Z6892 u94 94),Z1959,Z1959⟩,⟨(R u126 (R u122 Z2983 122) 126),(R Z7653 u94 94),(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4816,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1302 u90 90) u93 93) u121 121),(R Z5620 u90 90),(R (R (R Z1302 u90 90) u93 93) u121 121),(R (R (R Z1302 u90 90) u93 93) u121 121)⟩,⟨Z2093,(R Z7137 u94 94),Z2093,Z2093⟩,Z3488⟩,⟨⟨(R u78 Z819 78),(R Z4968 u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1445,Z5771,Z1445,Z1445⟩,⟨(R u45 Z2331 45),(R (R Z7334 u16 16) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z930 u84 84) u90 90),Z5015,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R (R Z1545 u14 14) u62 62),(R (R Z5813 u63 63) u127 127),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u49 Z2499 49),(R Z7372 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,(R (R Z5302 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u107 Z1815 107),Z6798,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2757,Z7526,Z2757,Z2757⟩⟩,⟨⟨Z384,Z4640,Z384,Z384⟩,⟨Z1204,(R (R Z5502 u63 63) u127 127),Z1204,Z1204⟩,⟨Z2041,Z6963,Z2041,Z2041⟩,⟨(R u122 Z3094 122),Z7705,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z607,Z4870,Z607,Z607⟩,⟨Z1382,(R (R Z5686 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u43 Z2211 43),(R Z7193 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),Z5043,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1606,(R (R Z5849 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7417,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4422 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z5343 u84 84) u90 90),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1862,(R Z6830 u94 94),Z1862,Z1862⟩,⟨Z2840,(R Z7574 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z405,Z4737,Z405,Z405⟩,⟨Z1222,Z5553,Z1222,Z1222⟩,⟨Z2059,Z7013,Z2059,Z2059⟩,⟨Z3352,(R Z7755 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z724,Z4895,Z724,Z724⟩,⟨Z1404,(R Z5721 u93 93),Z1404,Z1404⟩,⟨(R u43 Z2243 43),(R Z7258 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R (R Z5221 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u64 Z1643 64),(R Z6727 u118 118),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2614 113),Z7448,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z336,(R (R Z4510 u63 63) u127 127),Z336,Z336⟩,⟨Z1163,(R Z5376 u84 84),Z1163,Z1163⟩,⟨Z1882,Z6858,Z1882,Z1882⟩,⟨(R u64 Z2858 64),(R Z7619 u118 118),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4788 u84 84) u93 93),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1249 u84 84),(R (R Z5587 u90 90) u93 93),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2080,Z7101,Z2080,Z2080⟩,⟨Z3432,(R (R Z7791 u94 94) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u78 Z806 78),(R Z4940 u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1424,Z5755,Z1424,Z1424⟩,⟨(R u107 Z2275 107),(R Z7308 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3671⟩⟩,⟨⟨⟨Z164,Z4206,Z164,Z164⟩,⟨(R (R Z1090 u93 93) u117 117),(R Z5258 u93 93),(R (R Z1090 u93 93) u117 117),(R (R Z1090 u93 93) u117 117)⟩,⟨Z1754,(R Z6774 u16 16),Z1754,Z1754⟩,⟨Z2666,(R Z7479 u118 118),Z2666,Z2666⟩⟩,⟨⟨Z359,Z4576,Z359,Z359⟩,⟨Z1184,(R Z5408 u84 84),Z1184,Z1184⟩,⟨Z1967,(R Z6919 u16 16),Z1967,Z1967⟩,⟨Z2999,(R Z7657 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z579,Z4822,Z579,Z579⟩,⟨Z1308,(R Z5627 u90 90),Z1308,Z1308⟩,⟨Z2097,(R (R Z7141 u94 94) u118 118),Z2097,Z2097⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4981 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1460 u84 84) u90 90),(R (R Z5778 u63 63) u127 127),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7338 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4990 u63 63) u90 90) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1465 u84 84) u90 90),Z5789,(R (R Z1465 u84 84) u90 90),(R (R Z1465 u84 84) u90 90)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z7348 u16 16),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R Z188 u84 84),Z4240,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1096,Z5272,Z1096,Z1096⟩,⟨Z1770,(R Z6784 u94 94),Z1770,Z1770⟩,⟨(R Z2677 u84 84),Z7496,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z369,Z4596,Z369,Z369⟩,⟨Z1189,(R (R (R Z5416 u63 63) u84 84) u127 127),Z1189,Z1189⟩,⟨(R (R (R Z1993 u101 101) u110 110) u118 118),Z6934,(R (R (R Z1993 u101 101) u110 110) u118 118),(R (R (R Z1993 u101 101) u110 110) u118 118)⟩,⟨(R (R Z3047 u121 121) u127 127),Z7679,(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4848 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1315,(R (R (R Z5642 u63 63) u90 90) u127 127),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5024,Z941,Z941⟩,⟨Z1577,(R (R Z5827 u63 63) u127 127),Z1577,Z1577⟩,⟨(R u113 Z2513 113),Z7401,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4378 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1112,(R (R Z5314 u84 84) u90 90),Z1112,Z1112⟩,⟨Z1833,(R Z6809 u94 94),Z1833,Z1833⟩,⟨(R Z2811 u63 63),(R Z7534 u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z391,Z4680,Z391,Z391⟩,⟨Z1211,(R Z5516 u90 90),Z1211,Z1211⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z6978 u118 118),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R u64 Z3283 64),Z7718,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z613,Z4876,Z613,Z613⟩,⟨Z1389,(R (R Z5704 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u43 Z2223 43),Z7227,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z5051,Z993,Z993⟩,⟨(R Z1623 u127 127),(R (R Z5859 u63 63) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2558 113),Z7428,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,(R Z4454 u90 90),Z308,Z308⟩,⟨Z1152,(R (R (R (R Z5351 u63 63) u84 84) u90 90) u127 127),Z1152,Z1152⟩,⟨Z1869,Z6842,Z1869,Z1869⟩,⟨(R u64 Z2845 64),(R Z7593 u118 118),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z4746,(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨Z1229,Z5561,Z1229,Z1229⟩,⟨Z2064,(R (R Z7059 u16 16) u94 94),Z2064,Z2064⟩,⟨Z3373,(R (R Z7772 u94 94) u118 118),Z3373,Z3373⟩⟩,⟨⟨Z750,(R Z4921 u84 84),Z750,Z750⟩,⟨Z1411,(R (R (R Z5731 u63 63) u93 93) u127 127),Z1411,Z1411⟩,⟨(R u43 Z2248 43),(R Z7293 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4046 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,Z5232,Z1009,Z1009⟩,⟨Z1668,Z6756,Z1668,Z1668⟩,⟨Z2645,(R Z7455 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z344,(R Z4536 u93 93),Z344,Z344⟩,⟨Z1168,(R Z5383 u84 84),Z1168,Z1168⟩,⟨Z1887,Z6869,Z1887,Z1887⟩,⟨Z2885,(R Z7634 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z542 107),(R Z4793 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1255,(R (R Z5603 u90 90) u93 93),Z1255,Z1255⟩,⟨Z2086,Z7112,Z2086,Z2086⟩,⟨Z3439,(R Z7808 u118 118),Z3439,Z3439⟩⟩,⟨⟨Z812,(R Z4946 u84 84),Z812,Z812⟩,⟨Z1429,Z5763,Z1429,Z1429⟩,⟨(R u45 Z2297 45),(R Z7320 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,(R (R Z5001 u63 63) u127 127),Z894,Z894⟩,⟨Z1477,Z5797,Z1477,Z1477⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R Z7362 u16 16) u94 94),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4262 u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1100,Z5281,Z1100,Z1100⟩,⟨Z1778,Z6788,Z1778,Z1778⟩,⟨(R u49 Z2682 49),Z7506,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4612,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1193,(R (R (R Z5463 u63 63) u93 93) u127 127),Z1193,Z1193⟩,⟨Z2000,Z6939,Z2000,Z2000⟩,⟨(R u64 Z3070 64),Z7691,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z594,Z4860,Z594,Z594⟩,⟨Z1324,(R Z5647 u90 90),Z1324,Z1324⟩,⟨Z2177,(R Z7178 u16 16),Z2177,Z2177⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,Z5031,Z960,Z960⟩,⟨Z1584,Z5832,Z1584,Z1584⟩,⟨Z2522,Z7406,Z2522,Z2522⟩⟩,⟨⟨(R Z273 u14 14),Z4390,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1122,(R (R Z5329 u84 84) u93 93),Z1122,Z1122⟩,⟨Z1847,Z6813,Z1847,Z1847⟩,⟨Z2823,Z7541,Z2823,Z2823⟩⟩,⟨⟨Z395,Z4696,Z395,Z395⟩,⟨Z1215,(R (R Z5531 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2052,(R Z7002 u94 94),Z2052,Z2052⟩,⟨Z3318,(R Z7734 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4882 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1393,(R Z5710 u93 93),Z1393,Z1393⟩,⟨(R u107 Z2229 107),(R Z7239 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R (R Z5195 u84 84) u90 90),Z997,Z997⟩,⟨Z1627,(R (R Z5867 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u49 Z2588 49),(R Z7435 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z323,Z4474,Z323,Z323⟩,⟨Z1156,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1156,Z1156⟩,⟨Z1875,(R Z6849 u94 94),Z1875,Z1875⟩,⟨(R u64 Z2849 64),(R Z7600 u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z474,Z4774,Z474,Z474⟩,⟨Z1236,(R (R Z5571 u63 63) u127 127),Z1236,Z1236⟩,⟨Z2068,(R Z7073 u94 94),Z2068,Z2068⟩,⟨Z3384,(R (R Z7778 u94 94) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z4928,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z1415,(R (R (R Z5742 u63 63) u93 93) u127 127),Z1415,Z1415⟩,⟨(R u43 Z2252 43),(R Z7297 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3639⟩⟩,⟨⟨⟨Z147,Z4084,Z147,Z147⟩,⟨Z1063,(R Z5239 u90 90),Z1063,Z1063⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z6767 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2650,Z7462,Z2650,Z2650⟩⟩,⟨⟨Z349,(R (R (R Z4552 u63 63) u93 93) u127 127),Z349,Z349⟩,⟨Z1177,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1177,Z1177⟩,⟨Z1943,Z6875,Z1943,Z1943⟩,⟨(R (R Z2890 u118 118) u128 128),Z7646,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4810,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1279,(R Z5614 u90 90),Z1279,Z1279⟩,⟨Z2090,Z7129,Z2090,Z2090⟩,⟨Z3464,(R Z7833 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u78 Z816 78),Z4960,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1433,Z5768,Z1433,Z1433⟩,⟨(R u45 Z2310 45),(R (R Z7328 u16 16) u118 118),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,Z5012,Z906,Z906⟩,⟨Z1530,(R (R Z5806 u63 63) u127 127),Z1530,Z1530⟩,⟨(R u49 Z2495 49),(R (R (R Z7366 u16 16) u94 94) u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4298 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1104,Z5289,Z1104,Z1104⟩,⟨Z1782,Z6794,Z1782,Z1782⟩,⟨Z2750,Z7514,Z2750,Z2750⟩⟩,⟨⟨Z381,Z4628,Z381,Z381⟩,⟨Z1199,(R (R Z5493 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2020,(R Z6950 u94 94),Z2020,Z2020⟩,⟨Z3087,(R Z7699 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z602,(R (R Z4867 u63 63) u127 127),Z602,Z602⟩,⟨Z1365,(R (R (R Z5662 u63 63) u93 93) u127 127),Z1365,Z1365⟩,⟨(R u122 Z2201 122),Z7189,(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z983 u84 84),Z5038,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1597 u63 63),(R (R Z5842 u63 63) u127 127),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u49 Z2528 49),Z7413,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z284 78),Z4408,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1142 u94 94),(R Z5335 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1856,Z6823,Z1856,Z1856⟩,⟨(R Z2836 u117 117),Z7568,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z399,(R (R Z4720 u63 63) u127 127),Z399,Z399⟩,⟨Z1219,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1219,Z1219⟩,⟨Z2056,(R Z7006 u94 94),Z2056,Z2056⟩,⟨Z3328,(R Z7738 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R Z4888 u63 63) u127 127),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1398,(R Z5714 u93 93),Z1398,Z1398⟩,⟨(R u107 Z2240 107),Z7249,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4006 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,(R Z5204 u84 84),Z1001,Z1001⟩,⟨(R u64 Z1634 64),Z6723,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2605 113),(R Z7444 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z333,Z4496,Z333,Z333⟩,⟨Z1160,(R Z5373 u84 84),Z1160,Z1160⟩,⟨Z1879,(R Z6853 u94 94),Z1879,Z1879⟩,⟨(R u64 Z2854 64),Z7607,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4785 u84 84),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1243,Z5581,Z1243,Z1243⟩,⟨Z2077,Z7097,Z2077,Z2077⟩,⟨Z3394,(R Z7784 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R Z4936 u63 63) u127 127),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1421,(R (R (R Z5751 u63 63) u93 93) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2272 107),(R Z7301 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3654⟩⟩,⟨⟨⟨Z161,(R (R Z4120 u63 63) u127 127),Z161,Z161⟩,⟨Z1068,(R Z5247 u93 93),Z1068,Z1068⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6771 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2659,Z7474,Z2659,Z2659⟩⟩,⟨⟨Z354,Z4570,Z354,Z354⟩,⟨Z1181,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1181,Z1181⟩,⟨Z1962,Z6895,Z1962,Z1962⟩,⟨(R u126 (R u122 Z2984 122) 126),(R Z7654 u94 94),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4817,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1304 u90 90) u121 121),(R Z5621 u90 90),(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,⟨Z2094,(R Z7138 u94 94),Z2094,Z2094⟩,Z3489⟩,⟨⟨Z820,Z4970,Z820,Z820⟩,⟨Z1446,(R (R Z5773 u63 63) u127 127),Z1446,Z1446⟩,⟨(R u45 Z2334 45),(R Z7335 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z931 u84 84) u90 90),Z5016,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1572,(R (R Z5815 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u49 Z2502 49),(R (R Z7373 u16 16) u118 118),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,(R (R Z5306 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u107 Z1818 107),Z6800,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2787,(R Z7527 u118 118),Z2787,Z2787⟩⟩,⟨⟨Z385,(R (R Z4648 u63 63) u127 127),Z385,Z385⟩,⟨Z1206,(R (R Z5505 u63 63) u127 127),Z1206,Z1206⟩,⟨(R (R Z2043 u101 101) u111 111),Z6965,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z3098,Z7706,Z3098,Z3098⟩⟩,⟨⟨Z608,Z4871,Z608,Z608⟩,⟨Z1383,(R (R Z5692 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z7194,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,Z5044,Z988,Z988⟩,⟨Z1615,(R (R Z5851 u63 63) u127 127),Z1615,Z1615⟩,⟨(R u113 Z2551 113),Z7418,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4432 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R Z5344 u84 84) u90 90),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1863,Z6831,Z1863,Z1863⟩,⟨Z2841,(R Z7579 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),(R Z4740 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1223,Z5555,Z1223,Z1223⟩,⟨Z2060,(R Z7023 u118 118),Z2060,Z2060⟩,⟨Z3353,(R Z7759 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4897 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1407,(R Z5722 u93 93),Z1407,Z1407⟩,⟨(R u43 Z2244 43),(R Z7259 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4022,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R Z5222 u90 90),Z1005,Z1005⟩,⟨(R Z1646 u16 16),Z6738,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2616 113),(R Z7449 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,(R (R Z4512 u63 63) u127 127),Z340,Z340⟩,⟨Z1164,(R Z5378 u84 84),Z1164,Z1164⟩,⟨Z1883,Z6860,Z1883,Z1883⟩,⟨(R u64 Z2860 64),(R Z7623 u118 118),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z512,(R Z4789 u84 84),Z512,Z512⟩,⟨(R Z1250 u84 84),(R Z5594 u90 90),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2081,Z7102,Z2081,Z2081⟩,⟨Z3433,Z7797,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4941 u84 84) u93 93),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1425,Z5756,Z1425,Z1425⟩,⟨(R u107 Z2276 107),(R Z7309 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3672⟩⟩,⟨⟨⟨Z165,Z4208,Z165,Z165⟩,⟨(R Z1091 u117 117),(R (R (R Z5267 u63 63) u93 93) u127 127),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z1755,Z6779,Z1755,Z1755⟩,⟨Z2668,Z7480,Z2668,Z2668⟩⟩,⟨⟨Z360,Z4580,Z360,Z360⟩,⟨Z1185,(R Z5409 u84 84),Z1185,Z1185⟩,⟨Z1969,(R (R Z6923 u16 16) u94 94),Z1969,Z1969⟩,⟨(R u43 Z3009 43),Z7661,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4825 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1309,(R Z5629 u90 90),Z1309,Z1309⟩,⟨Z2098,(R Z7142 u94 94),Z2098,Z2098⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4983 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1461 u84 84) u90 90),Z5779,(R (R Z1461 u84 84) u90 90),(R (R Z1461 u84 84) u90 90)⟩,⟨Z2435,(R (R Z7339 u16 16) u118 118),Z2435,Z2435⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31286 ok31286)
