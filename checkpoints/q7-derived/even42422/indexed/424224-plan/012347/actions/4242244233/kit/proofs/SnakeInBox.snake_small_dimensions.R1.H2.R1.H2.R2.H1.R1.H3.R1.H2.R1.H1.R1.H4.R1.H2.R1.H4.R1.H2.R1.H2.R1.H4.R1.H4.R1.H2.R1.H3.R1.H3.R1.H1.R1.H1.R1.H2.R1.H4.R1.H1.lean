import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32075 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202021) (lf 6626363069977612) (lf 3589)) (node (lf 18979) (lf 19342571536) (lf 18979) (lf 18979)) (node (lf 8471209515) (lf 14044563013660) (lf 8471209515) (lf 8471209515)) (node (lf 114335) (lf 17068231524410) (lf 114335) (lf 114335))) (node (node (lf 22722974343) (lf 221519) (lf 16787446984724) (lf 22722974343)) (node (lf 31317118629) (lf 17336668025872) (lf 31317118629) (lf 31317118629)) (node (lf 25819962526) (lf 21239460894) (lf 25819962526) (lf 25819962526)) (node (lf 32407670441) (lf 15972884860936) (lf 32407670441) (lf 32407670441))) (node (node (lf 23529857679) (lf 13424497027096) (lf 8386822127777830) (lf 23529857679)) (node (lf 5444222897720151054) (lf 7470927055968280) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 31327621829) (lf 8742239532539944) (lf 31327621829) (lf 31327621829)) (node (lf 16455422287022) (lf 15349988228134) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 77335) (lf 17068649934900) (lf 14319201844284) (lf 77335)) (node (lf 8202250789) (lf 13215362726940) (lf 8202250789) (lf 8202250789)) (node (lf 16520779501712) (lf 8738254608165934) (lf 16520779501712) (lf 16520779501712)) (node (lf 128635) (lf 14312477300744) (lf 128635) (lf 128635)))) (node (node (node (lf 99979) (lf 216367) (lf 6697968765270028) (lf 99979)) (node (lf 24338844293) (lf 8736601314180112) (lf 24338844293) (lf 24338844293)) (node (lf 16793237037) (lf 16521157978140) (lf 16793237037) (lf 16793237037)) (node (lf 124647) (lf 8739768852584512) (lf 124647) (lf 124647))) (node (node (lf 3938827) (lf 220075) (lf 6626366291203108) (lf 3938827)) (node (lf 23533541003) (lf 8458837187143696) (lf 23533541003) (lf 23533541003)) (node (lf 17068593) (lf 14589768542238) (lf 17068593) (lf 17068593)) (node (lf 29152811) (lf 15349981412364) (lf 29152811) (lf 29152811))) (node (node (lf 2285640201) (lf 26894700572) (lf 8597241703982122) (lf 2285640201)) (node (lf 6589012521) (lf 12389922138136) (lf 6589012521) (lf 6589012521)) (node (lf 54368971) (lf 6767792049121324) (lf 54368971) (lf 54368971)) (node (lf 125557) (lf 15350794586154) (lf 125557) (lf 125557))) (node (node (lf 14955017) (lf 33874049082) (lf 14955017) (lf 14955017)) (node (lf 32930883237) (lf 22581628956) (lf 32930883237) (lf 32930883237)) (node (lf 8599858840176788) (lf 8458841213675566) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66435773) (lf 14315966974984) (lf 66435773) (lf 66435773)))) (node (node (node (lf 51712645) (lf 202041) (lf 8386131711779854) (lf 51712645)) (node (lf 31050257063) (lf 6415394811697168) (lf 31050257063) (lf 31050257063)) (node (lf 25819441324) (lf 11566111543326) (lf 25819441324) (lf 25819441324)) (node (lf 61196965) (lf 17344184776776) (lf 61196965) (lf 61196965))) (node (node (lf 6047408653) (lf 209269) (lf 27960307748) (lf 6047408653)) (node (lf 8200149517) (lf 20416313368) (lf 8200149517) (lf 8200149517)) (node (lf 11428729413) (lf 11842331629608) (lf 11428729413) (lf 11428729413)) (node (lf 63294125) (lf 16385203297294) (lf 63294125) (lf 63294125))) (node (node (lf 14313150027912) (lf 13426109218846) (lf 25248690224) (lf 14313150027912)) (node (lf 5478632320136138768) (lf 17337741767704) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 58041037) (lf 23118509100) (lf 58041037) (lf 58041037)) (node (lf 34022484661) (lf 58564656) (lf 34022484661) (lf 34022484661))) (node (node (lf 41760403) (lf 17070130262094) (lf 41760403) (lf 41760403)) (node (lf 7664848407) (lf 16516057685020) (lf 7664848407) (lf 7664848407)) (node (lf 102039) (lf 7050092735397940) (lf 102039) (lf 102039)) (node (lf 199939) (lf 27952967688) (lf 199939) (lf 199939)))) (node (node (node (lf 52236935) (lf 200005) (lf 6626089265810452) (lf 52236935)) (node (lf 6587436553) (lf 6767788291024912) (lf 6587436553) (lf 6587436553)) (node (lf 8471211551) (lf 12390727444510) (lf 8471211551) (lf 8471211551)) (node (lf 61198023) (lf 17074675576944) (lf 61198023) (lf 61198023))) (node (node (lf 7189451020506244) (lf 13422884311056) (lf 22294847526) (lf 7189451020506244)) (node (lf 6589011471) (lf 10878111464472) (lf 6589011471) (lf 6589011471)) (node (lf 20746823) (lf 8738253802859560) (lf 20746823) (lf 20746823)) (node (lf 17075330607) (lf 28362960932) (lf 17075330607) (lf 17075330607))) (node (node (lf 11422415381) (lf 12392608852012) (lf 12943168139314) (lf 11422415381)) (node (lf 32662972051) (lf 8880638412233752) (lf 32662972051) (lf 32662972051)) (node (lf 8389164252630158) (lf 8742240069410860) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64874167) (lf 32804497464) (lf 64874167) (lf 64874167))) (node (node (lf 7824008685366414) (lf 6343651677450256) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 7664855577) (lf 13218583964700) (lf 7664855577) (lf 7664855577)) (node (lf 113307) (lf 17066889344054) (lf 113307) (lf 113307)) (node (lf 204045) (lf 6273007517968396) (lf 204045) (lf 204045))))) (node (node (node (node (lf 9735) (lf 197927) (lf 12250870472716) (lf 9735)) (node (lf 84517) (lf 17061789054992) (lf 84517) (lf 84517)) (node (lf 5660817894048293914) (lf 17068231524380) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 51779) (lf 16521157978170) (lf 51779) (lf 51779))) (node (node (lf 22722974341) (lf 217429) (lf 8175713477752852) (lf 22722974341)) (node (lf 31182900388) (lf 7472300371771408) (lf 31182900388) (lf 31182900388)) (node (lf 8740698681) (lf 7472302250819614) (lf 8740698681) (lf 8740698681)) (node (lf 33481411241) (lf 10189294807052) (lf 33481411241) (lf 33481411241))) (node (node (lf 27824823947) (lf 14182424550424) (lf 12254897004586) (lf 27824823947)) (node (lf 25681548943) (lf 11840184145944) (lf 25681548943) (lf 25681548943)) (node (lf 31327621769) (lf 17065011900456) (lf 31327621769) (lf 31327621769)) (node (lf 29679153) (lf 16385209588774) (lf 29679153) (lf 29679153))) (node (node (lf 41759383) (lf 14044993460278) (lf 8387374836385852) (lf 41759383)) (node (lf 15718443557) (lf 17338547059740) (lf 15718443557) (lf 15718443557)) (node (lf 108227) (lf 14591905002542) (lf 108227) (lf 108227)) (node (lf 66451187) (lf 6624850704607240) (lf 66451187) (lf 66451187)))) (node (node (node (lf 3412485) (lf 207153) (lf 8386818638116876) (lf 3412485)) (node (lf 15691170269828) (lf 6133644954980368) (lf 15691170269828) (lf 15691170269828)) (node (lf 16794286645) (lf 17074673999900) (lf 16794286645) (lf 16794286645)) (node (lf 124611) (lf 14182015081536) (lf 124611) (lf 124611))) (node (node (lf 19682827) (lf 199017) (lf 8596691142857764) (lf 19682827)) (node (lf 16103756617354) (lf 8742236311314448) (lf 16103756617354) (lf 16103756617354)) (node (lf 50691260) (lf 8883525435584542) (lf 50691260) (lf 50691260)) (node (lf 120491) (lf 16385202773004) (lf 120491) (lf 120491))) (node (node (lf 6581132809) (lf 32241632796) (lf 16378081341482) (lf 6581132809)) (node (lf 8737021481) (lf 7471476811786264) (lf 8737021481) (lf 8737021481)) (node (lf 8247326714725514) (lf 12392624318508) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 15729994293) (lf 15972893773866) (lf 15729994293) (lf 15729994293))) (node (node (lf 20574709896) (lf 14182435036224) (lf 20574709896) (lf 20574709896)) (node (lf 32932981397) (lf 23100676124) (lf 32932981397) (lf 32932981397)) (node (lf 111315) (lf 8882977827250222) (lf 111315) (lf 111315)) (node (lf 13449173917031486) (lf 6626362533106696) (lf 13449173917031486) (lf 13449173917031486)))) (node (node (node (lf 43330181) (lf 212283) (lf 14318921349134) (lf 43330181)) (node (lf 31052357287) (lf 8456088408053776) (lf 31052357287) (lf 31052357287)) (node (lf 97855) (lf 6767240414255134) (lf 97855) (lf 97855)) (node (lf 64342725) (lf 17069843738700) (lf 64342725) (lf 64342725))) (node (node (lf 10346576397) (lf 201607) (lf 6909078220601380) (lf 10346576397)) (node (lf 45438629) (lf 16513104885784) (lf 45438629) (lf 45438629)) (node (lf 5840188786643076100) (lf 6767379195386920) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 66439885) (lf 28358762516) (lf 66439885) (lf 66439885))) (node (node (lf 75283) (lf 16518888349726) (lf 31972683824) (lf 75283)) (node (lf 5480322201191731216) (lf 7261195211407384) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 58038925) (lf 8457466555695148) (lf 58038925) (lf 58038925)) (node (lf 34021427893) (lf 28366630962) (lf 34021427893) (lf 34021427893))) (node (node (lf 16005653) (lf 17070935568468) (lf 16005653) (lf 16005653)) (node (lf 5586648824694721558) (lf 12531118139420) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 65385173) (lf 13218331787316) (lf 65385173) (lf 65385173)) (node (lf 205711) (lf 8386818101245960) (lf 205711) (lf 205711)))) (node (node (node (lf 6977933276680327) (lf 213321) (lf 6626364143719444) (lf 6977933276680327)) (node (lf 14103629321) (lf 8878850632083472) (lf 14103629321) (lf 14103629321)) (node (lf 17062196767) (lf 8878852511131678) (lf 17062196767) (lf 17062196767)) (node (lf 64868007) (lf 15343537888264) (lf 64868007) (lf 64868007))) (node (node (lf 73231) (lf 13424763366416) (lf 16377544466470) (lf 73231)) (node (lf 14911036967) (lf 6766964731039768) (lf 14911036967) (lf 14911036967)) (node (lf 60661447) (lf 7190828614189096) (lf 60661447) (lf 60661447)) (node (lf 17074789935) (lf 15349987703844) (lf 17074789935) (lf 17074789935))) (node (node (lf 4974933053049678340) (lf 14594746656812) (lf 8597929972496434) (lf 4974933053049678340)) (node (lf 32527967890) (lf 8881050729097240) (lf 32527967890) (lf 32527967890)) (node (lf 28105874065) (lf 17065548771372) (lf 28105874065) (lf 28105874065)) (node (lf 31779433) (lf 29985175612) (lf 31779433) (lf 31779433))) (node (node (lf 8139281) (lf 7188076613873680) (lf 8139281) (lf 8139281)) (node (lf 7664325145) (lf 14592978742300) (lf 7664325145) (lf 7664325145)) (node (lf 108235) (lf 8738942876680246) (lf 108235) (lf 108235)) (node (lf 202005) (lf 5992632050796556) (lf 202005) (lf 202005))))) (node (node (node (node (lf 69253) (lf 208167) (lf 13487825772556) (lf 69253)) (node (lf 5263726381306497570) (lf 6062589015505936) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8740173365) (lf 17344184225820) (lf 8740173365) (lf 8740173365)) (node (lf 52803) (lf 17350626701370) (lf 52803) (lf 52803))) (node (node (lf 27022144137) (lf 217431) (lf 11429457447972) (lf 27022144137)) (node (lf 87595) (lf 13213499949072) (lf 87595) (lf 87595)) (node (lf 17071673) (lf 13215378997278) (lf 17071673) (lf 17071673)) (node (lf 33481396905) (lf 15346760174604) (lf 33481396905) (lf 33481396905))) (node (node (lf 27829026447) (lf 26213891100) (lf 13491852304426) (lf 27829026447)) (node (lf 32128196263) (lf 6767377047903256) (lf 32128196263) (lf 32128196263)) (node (lf 8177095005538440) (lf 11980289629228) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32409244369) (lf 14523744937002) (lf 32409244369) (lf 32409244369))) (node (node (lf 48049811) (lf 17343528368182) (lf 16795518953532) (lf 48049811)) (node (lf 15719492117) (lf 12392068042780) (lf 15719492117) (lf 15719492117)) (node (lf 15725791765) (lf 8457466824130606) (lf 15725791765) (lf 15725791765)) (node (lf 32827965) (lf 6625950216243208) (lf 32827965) (lf 32827965)))) (node (node (node (lf 5511685) (lf 205107) (lf 6624851509913614) (lf 5511685)) (node (lf 7394316839) (lf 7189176125509648) (lf 7394316839) (lf 7394316839)) (node (lf 16793229853) (lf 33319088156) (lf 16793229853) (lf 16793229853)) (node (lf 27576901) (lf 14594331945024) (lf 27576901) (lf 27576901))) (node (node (lf 53287563) (lf 209257) (lf 13078728564772) (lf 53287563)) (node (lf 6588487205) (lf 17061790674960) (lf 6588487205) (lf 6588487205)) (node (lf 99006) (lf 6345029288220712) (lf 99006) (lf 99006)) (node (lf 61707947) (lf 14522663851022) (lf 61707947) (lf 61707947))) (node (node (lf 12853773) (lf 33048092) (lf 14318928689194) (lf 12853773)) (node (lf 8737020457) (lf 12389939963928) (lf 8737020457) (lf 8737020457)) (node (lf 22825220474892) (lf 8738254339730476) (lf 22825220474892) (lf 22825220474892)) (node (lf 6705727369733253172) (lf 16797527500842) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 29031214216) (lf 17343530989632) (lf 29031214216) (lf 29031214216)) (node (lf 16792832795796) (lf 17065547159580) (lf 16792832795796) (lf 16792832795796)) (node (lf 111255) (lf 17340695115822) (lf 111255) (lf 111255)) (node (lf 65089) (lf 18268315656) (lf 65089) (lf 65089)))) (node (node (node (lf 69127) (lf 220475) (lf 5992633124538388) (lf 69127)) (node (lf 15829951401606) (lf 6345163505949712) (lf 15829951401606) (lf 15829951401606)) (node (lf 17062723131) (lf 11840989452318) (lf 17062723131) (lf 17062723131)) (node (lf 29151847) (lf 17070112174158) (lf 29151847) (lf 29151847))) (node (node (lf 4830535840238408708) (lf 210303) (lf 8597928093448228) (lf 4830535840238408708)) (node (lf 25412586125) (lf 5921852599843864) (lf 25412586125) (lf 25412586125)) (node (lf 30791799493) (lf 8737704047041576) (lf 30791799493) (lf 30791799493)) (node (lf 17349581850796) (lf 15350788818964) (lf 17349581850796) (lf 17349581850796))) (node (node (lf 40708755) (lf 13423427475496) (lf 27966601264) (lf 40708755)) (node (lf 7932765715) (lf 8879676339552280) (lf 7932765715) (lf 7932765715)) (node (lf 22967089927182) (lf 8739491290320940) (lf 22967089927182) (lf 22967089927182)) (node (lf 126583) (lf 16385212734514) (lf 126583) (lf 126583))) (node (node (lf 81439) (lf 17349571573872) (lf 81439) (lf 81439)) (node (lf 25683644055) (lf 14042952394780) (lf 25683644055) (lf 25683644055)) (node (lf 65385113) (lf 14592721332276) (lf 65385113) (lf 65385113)) (node (lf 220075) (lf 15970871595016) (lf 220075) (lf 220075)))) (node (node (node (lf 9808650761) (lf 211277) (lf 19878928404) (lf 9808650761)) (node (lf 7661177353) (lf 8456775602826256) (lf 7661177353) (lf 7661177353)) (node (lf 17062190623) (lf 8456777481874462) (lf 17062190623) (lf 17062190623)) (node (lf 16270021193) (lf 14522662278152) (lf 16270021193) (lf 16270021193))) (node (node (lf 10615537167) (lf 16518884679696) (lf 12941557526566) (lf 10615537167)) (node (lf 8468059687) (lf 8737289582694424) (lf 8468059687) (lf 8468059687)) (node (lf 9816541705) (lf 8738940997632040) (lf 9816541705) (lf 9816541705)) (node (lf 32409243311) (lf 16385209064484) (lf 32409243311) (lf 32409243311))) (node (node (lf 28628560517) (lf 26218099758) (lf 15968178829368) (lf 28628560517)) (node (lf 7664330277) (lf 16513108598808) (lf 7664330277) (lf 7664330277)) (node (lf 32401365705) (lf 6767792317556782) (lf 32401365705) (lf 32401365705)) (node (lf 33485089513) (lf 29985176638) (lf 33485089513) (lf 33485089513))) (node (node (lf 7614993) (lf 8876926486720528) (lf 7614993) (lf 7614993)) (node (lf 16255308313) (lf 24460684316) (lf 16255308313) (lf 16255308313)) (node (lf 104091) (lf 14592989767734) (lf 104091) (lf 104091)) (node (lf 211229) (lf 6625950753114124) (lf 211229) (lf 211229))))) (node (node (node (node (lf 71303) (lf 204075) (lf 8597237677450252) (lf 71303)) (node (lf 24338846373) (lf 6766276462525456) (lf 24338846373) (lf 24338846373)) (node (lf 8202775085) (lf 17344721098780) (lf 8202775085) (lf 8202775085)) (node (lf 120549) (lf 8739493974675520) (lf 120549) (lf 120549))) (node (node (lf 7048439726935172) (lf 212315) (lf 8174203796737060) (lf 7048439726935172)) (node (lf 14376785419) (lf 7473125005498384) (lf 14376785419) (lf 14376785419)) (node (lf 17070649) (lf 14040012724254) (lf 17070649) (lf 17070649)) (node (lf 8741766846058664) (lf 29967282188) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 7259959083474570) (lf 26219669532) (lf 16790399770666) (lf 7259959083474570)) (node (lf 16380782793894) (lf 8737701899557912) (lf 16380782793894) (lf 16380782793894)) (node (lf 104011) (lf 8878442073316396) (lf 104011) (lf 104011)) (node (lf 30729779) (lf 15349720840234) (lf 30729779) (lf 30729779))) (node (node (lf 78361) (lf 27431573562) (lf 78361) (lf 78361)) (node (lf 25414690469) (lf 14591099686940) (lf 25414690469) (lf 25414690469)) (node (lf 32939281045) (lf 8739491558756398) (lf 32939281045) (lf 32939281045)) (node (lf 66451133) (lf 11425699351560) (lf 66451133) (lf 66451133)))) (node (node (node (lf 18106885) (lf 214327) (lf 6626088460504078) (lf 18106885)) (node (lf 5299825134215644166) (lf 8878025998356496) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25953659565) (lf 11566093717534) (lf 25953659565) (lf 25953659565)) (node (lf 26511909) (lf 8883529998987328) (lf 26511909) (lf 26511909))) (node (node (lf 44906123) (lf 200053) (lf 12254093272100) (lf 44906123)) (node (lf 6051088909) (lf 11840162641944) (lf 6051088909) (lf 6051088909)) (node (lf 101059) (lf 7470929203451944) (lf 101059) (lf 101059)) (node (lf 66442925) (lf 15349713500174) (lf 66442925) (lf 66442925))) (node (node (lf 28089589385) (lf 13423693290526) (lf 14320002435114) (lf 28089589385)) (node (lf 15183667757) (lf 12527378918424) (lf 15183667757) (lf 15183667757)) (node (lf 53843653) (lf 14591636567084) (lf 53843653) (lf 53843653)) (node (lf 34021435093) (lf 29979867184) (lf 34021435093) (lf 34021435093))) (node (node (lf 15481371) (lf 17344202864712) (lf 15481371) (lf 15481371)) (node (lf 7664854567) (lf 12530312829980) (lf 7664854567) (lf 7664854567)) (node (lf 114375) (lf 16516862997556) (lf 114375) (lf 114375)) (node (lf 62065) (lf 15961199501320) (lf 62065) (lf 62065)))) (node (node (node (lf 4722237929827078151) (lf 197951) (lf 6625951826855956) (lf 4722237929827078151)) (node (lf 7661178405) (lf 8737700825816080) (lf 7661178405) (lf 7661178405)) (node (lf 8740691487) (lf 6767377853209630) (lf 8740691487) (lf 8740691487)) (node (lf 31247911) (lf 8883532683341908) (lf 31247911) (lf 31247911))) (node (node (lf 27552717445) (lf 217471) (lf 11704603792422) (lf 27552717445)) (node (lf 12942525941900) (lf 6766277536267288) (lf 12942525941900) (lf 12942525941900)) (node (lf 7473132551373956) (lf 8456641385097256) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 17349580265644) (lf 15347303339044) (lf 17349580265644) (lf 17349580265644))) (node (node (lf 76309) (lf 13770111881256) (lf 27968702512) (lf 76309)) (node (lf 5516420680164066322) (lf 8458288505067544) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32132404879) (lf 8880641096588332) (lf 32132404879) (lf 32132404879)) (node (lf 31247927) (lf 29980392504) (lf 31247927) (lf 31247927))) (node (node (lf 15277104901262) (lf 33874050172) (lf 15277104901262) (lf 15277104901262)) (node (lf 16930540709014) (lf 17066620905500) (lf 16930540709014) (lf 16930540709014)) (node (lf 23793335047194) (lf 8883528388374580) (lf 23793335047194) (lf 23793335047194)) (node (lf 206089) (lf 5780426305054732) (lf 206089) (lf 206089)))) (node (node (node (lf 4758337233298133510) (lf 218445) (lf 12251945788436) (lf 4758337233298133510)) (node (lf 14107828777) (lf 13213483693072) (lf 14107828777) (lf 14107828777)) (node (lf 25954180767) (lf 13215362741278) (lf 25954180767) (lf 25954180767)) (node (lf 6489412817325690920) (lf 15349711927304) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 27821153931) (lf 13421544225816) (lf 6697972254930982) (lf 27821153931)) (node (lf 14910510607) (lf 6415395885439000) (lf 14910510607) (lf 14910510607)) (node (lf 22553966185480) (lf 13766476992552) (lf 22553966185480) (lf 22553966185480)) (node (lf 16524813913262) (lf 15347303863334) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 14592728181394) (lf 17343526271022) (lf 31193092152) (lf 14592728181394)) (node (lf 15719492147) (lf 11566088993820) (lf 15719492147) (lf 15719492147)) (node (lf 16520780028104) (lf 12392892753966) (lf 16520780028104) (lf 16520780028104)) (node (lf 33484826840) (lf 32002383982) (lf 33484826840) (lf 33484826840))) (node (node (lf 17052177) (lf 11839088900112) (lf 17052177) (lf 17052177)) (node (lf 8471737907) (lf 33317483548) (lf 8471737907) (lf 8471737907)) (node (lf 66435797) (lf 17066890948662) (lf 66435797) (lf 66435797)) (node (lf 217375) (lf 6626088192068620) (lf 217375) (lf 217375)))))) (node (node (node (node (node (lf 5637) (lf 204069) (lf 6696731814679564) (lf 5637)) (node (lf 20003) (lf 13213483677712) (lf 20003) (lf 20003)) (node (lf 16525325867) (lf 14182002491420) (lf 16525325867) (lf 16525325867)) (node (lf 52837) (lf 17343110479930) (lf 52837) (lf 52837))) (node (node (lf 27017941639) (lf 211285) (lf 6697969839011860) (lf 27017941639)) (node (lf 31317118601) (lf 19360412688) (lf 31317118601) (lf 31317118601)) (node (lf 13219822918814) (lf 7050089782607902) (lf 13219822918814) (lf 13219822918814)) (node (lf 33481412297) (lf 16385201724424) (lf 33481412297) (lf 33481412297))) (node (node (lf 27824824975) (lf 13424765463576) (lf 14319196077094) (lf 27824824975)) (node (lf 25681548967) (lf 8456089481795608) (lf 25681548967) (lf 25681548967)) (node (lf 28104297097) (lf 8882977021943848) (lf 28104297097) (lf 28104297097)) (node (lf 123505) (lf 15350793537574) (lf 123505) (lf 123505))) (node (node (lf 14430743) (lf 26219707444) (lf 8386962519522364) (lf 14430743)) (node (lf 8202250773) (lf 14589757504540) (lf 8202250773) (lf 8202250773)) (node (lf 108115) (lf 8878992097569838) (lf 108115) (lf 108115)) (node (lf 33356411) (lf 6624438387743752) (lf 33356411) (lf 33356411)))) (node (node (node (lf 99987) (lf 198961) (lf 6909074999375884) (lf 99987)) (node (lf 30783396517) (lf 8877338803584016) (lf 30783396517) (lf 30783396517)) (node (lf 16793237021) (lf 17070915889180) (lf 16793237021) (lf 16793237021)) (node (lf 118467) (lf 8880506341988416) (lf 118467) (lf 118467))) (node (node (lf 11278859) (lf 197987) (lf 6696735035905060) (lf 11278859)) (node (lf 31587128971) (lf 8740312165951504) (lf 31587128971) (lf 31587128971)) (node (lf 17068593) (lf 8742238190362654) (lf 17068593) (lf 17068593)) (node (lf 122603) (lf 15350786721804) (lf 122603) (lf 122603))) (node (node (lf 4464141) (lf 27431573532) (lf 12942094397482) (lf 4464141)) (node (lf 8737021485) (lf 6767789364766744) (lf 8737021485) (lf 8737021485)) (node (lf 53843595) (lf 8456641921968172) (lf 53843595) (lf 53843595)) (node (lf 15733664309) (lf 28374553642) (lf 15733664309) (lf 15733664309))) (node (node (lf 9855475836790792) (lf 51182650) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 32930883221) (lf 11980286482460) (lf 32930883221) (lf 32930883221)) (node (lf 8600133718083732) (lf 8740316192483374) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17419646122172) (lf 8174200038640648) (lf 17419646122172) (lf 17419646122172)))) (node (node (node (lf 39131781) (lf 205113) (lf 16374323245070) (lf 39131781)) (node (lf 24606232199) (lf 11839092578320) (lf 24606232199) (lf 24606232199)) (node (lf 33873296052) (lf 6133921711937566) (lf 33873296052) (lf 33873296052)) (node (lf 125669) (lf 8742244364378188) (lf 125669) (lf 125669))) (node (node (lf 10342375949) (lf 203659) (lf 15964957601828) (lf 10342375949)) (node (lf 8199096845) (lf 13214557419544) (lf 8199096845) (lf 8199096845)) (node (lf 13576213061) (lf 6345166727175208) (lf 13576213061) (lf 13576213061)) (node (lf 66446029) (lf 15346493835284) (lf 66446029) (lf 66446029))) (node (node (lf 27955371148) (lf 13770109259806) (lf 25517649968) (lf 27955371148)) (node (lf 5480322201191733288) (lf 20434154520) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 54893197) (lf 7050091661656108) (lf 54893197) (lf 54893197)) (node (lf 33484557013) (lf 31197024304) (lf 33484557013) (lf 33484557013))) (node (node (lf 41760395) (lf 17345008171086) (lf 41760395) (lf 41760395)) (node (lf 15986880039) (lf 17065815596060) (lf 15986880039) (lf 15986880039)) (node (lf 126615) (lf 8457467629436980) (lf 126615) (lf 126615)) (node (lf 201607) (lf 15961199505416) (lf 201607) (lf 201607)))) (node (node (node (lf 43851399) (lf 204101) (lf 11702187873300) (lf 43851399)) (node (lf 14105727527) (lf 7471475738044432) (lf 14105727527) (lf 14105727527)) (node (lf 17062196791) (lf 6767790170073118) (lf 17062196791) (lf 17062196791)) (node (lf 61197991) (lf 17349553485936) (lf 61197991) (lf 61197991))) (node (node (lf 14041896524426) (lf 13423421184016) (lf 12941557522470) (lf 14041896524426)) (node (lf 14911036971) (lf 6063277284020248) (lf 14911036971) (lf 14911036971)) (node (lf 54366919) (lf 12529526402088) (lf 54366919) (lf 54366919)) (node (lf 15195741743) (lf 29973573668) (lf 15195741743) (lf 15195741743))) (node (node (lf 4973805503337735172) (lf 13424502269996) (lf 27963977778) (lf 4973805503337735172)) (node (lf 24474904210) (lf 14176646372376) (lf 24474904210) (lf 24474904210)) (node (lf 8389164117101710) (lf 8882977558814764) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64868023) (lf 32807643192) (lf 64868023) (lf 64868023))) (node (node (lf 8141337) (lf 6414020422152208) (lf 8141337) (lf 8141337)) (node (lf 16255315509) (lf 13768341875740) (lf 16255315509) (lf 16255315509)) (node (lf 114379) (lf 24460686390) (lf 114379) (lf 114379)) (node (lf 206093) (lf 10189287729164) (lf 206093) (lf 206093))))) (node (node (node (node (lf 9739) (lf 200999) (lf 18805186572) (lf 9739)) (node (lf 7125357093) (lf 17336668010512) (lf 7125357093) (lf 7125357093)) (node (lf 5660817894048289818) (lf 17343110479900) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 51747) (lf 28487231546) (lf 51747) (lf 51747))) (node (node (lf 22722978441) (lf 218453) (lf 8597925945964564) (lf 22722978441)) (node (lf 15965644998792) (lf 8457462797598736) (lf 15965644998792) (lf 15965644998792)) (node (lf 8740698673) (lf 8457464676646942) (lf 8740698673) (lf 8740698673)) (node (lf 33483510473) (lf 14519710525452) (lf 33483510473) (lf 33483510473))) (node (node (lf 27829018251) (lf 16518886776856) (lf 22831718442) (lf 27829018251)) (node (lf 32128196267) (lf 6345164579691544) (lf 32128196267) (lf 32128196267)) (node (lf 31329718921) (lf 17339889809448) (lf 31329718921) (lf 31329718921)) (node (lf 29676081) (lf 16797526452262) (lf 29676081) (lf 29676081))) (node (node (lf 40185479) (lf 14594749278262) (lf 8598481070491708) (lf 40185479)) (node (lf 15718443541) (lf 21239446556) (lf 15718443541) (lf 15718443541)) (node (lf 124627) (lf 17065815602222) (lf 124627) (lf 124627)) (node (lf 66451179) (lf 14313551046664) (lf 66451179) (lf 66451179)))) (node (node (node (lf 5509637) (lf 197939) (lf 8597924872222732) (lf 5509637)) (node (lf 15692244011652) (lf 6415119933788176) (lf 15692244011652) (lf 15692244011652)) (node (lf 16794286621) (lf 17349552955420) (lf 16794286621) (lf 16794286621)) (node (lf 16661580728514) (lf 8458843629594688) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 37558923) (lf 201065) (lf 12254091698212) (lf 37558923)) (node (lf 31452124810) (lf 8882973800718352) (lf 31452124810) (lf 31452124810)) (node (lf 50691260) (lf 17063669723166) (lf 50691260) (lf 50691260)) (node (lf 65920747) (lf 16797519636492) (lf 65920747) (lf 65920747))) (node (node (lf 12853775) (lf 32263430172) (lf 16790399774762) (lf 12853775)) (node (lf 6589010449) (lf 8456639237613592) (lf 6589010449) (lf 6589010449)) (node (lf 105037) (lf 6767929488075820) (lf 105037) (lf 105037)) (node (lf 6705727369736931380) (lf 16383600024618) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 14863981684872) (lf 14594751899712) (lf 14863981684872) (lf 14863981684872)) (node (lf 32930876053) (lf 13217241782300) (lf 32930876053) (lf 32930876053)) (node (lf 114393) (lf 16516061388846) (lf 114393) (lf 114393)) (node (lf 65149) (lf 6696731277808648) (lf 65149) (lf 65149)))) (node (node (node (lf 51718789) (lf 215355) (lf 8175712672446478) (lf 51718789)) (node (lf 12530342776454) (lf 8737563386861584) (lf 12530342776454) (lf 12530342776454)) (node (lf 8740697655) (lf 8456090287101982) (lf 8740697655) (lf 8740697655)) (node (lf 64342693) (lf 17344721647692) (lf 64342693) (lf 64342693))) (node (node (lf 4829408839209325572) (lf 211325) (lf 14318927116324) (lf 4829408839209325572)) (node (lf 25412589197) (lf 17062862796824) (lf 25412589197) (lf 25412589197)) (node (lf 5840189336398889988) (lf 7048854174194728) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 66439853) (lf 29969375252) (lf 66439853) (lf 66439853))) (node (node (lf 13380115) (lf 17068644167710) (lf 32779563056) (lf 13380115)) (node (lf 5480322201191206928) (lf 7472301445513240) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 7754883078391948) (lf 8738941534502956) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34021419701) (lf 29977243698) (lf 34021419701) (lf 34021419701))) (node (node (lf 16005645) (lf 17345813477460) (lf 16005645) (lf 16005645)) (node (lf 5588619561984091174) (lf 24174422044) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 56994457) (lf 8739904680926260) (lf 56994457) (lf 56994457)) (node (lf 206083) (lf 14319188212744) (lf 206083) (lf 206083)))) (node (node (node (lf 70153) (lf 214345) (lf 14316506993684) (lf 70153)) (node (lf 7663276581) (lf 12388866222096) (lf 7663276581) (lf 7663276581)) (node (lf 8470158879) (lf 12390745270302) (lf 8470158879) (lf 8470158879)) (node (lf 60657319) (lf 15344343197704) (lf 60657319) (lf 60657319))) (node (node (lf 10611335695) (lf 26210235408) (lf 12254361707558) (lf 10611335695)) (node (lf 8468585999) (lf 7048439709847576) (lf 8468585999) (lf 8468585999)) (node (lf 54365831) (lf 7261197358891048) (lf 54365831) (lf 54365831)) (node (lf 32409245391) (lf 15350793013284) (lf 32409245391) (lf 32409245391))) (node (node (lf 24333593235) (lf 17068647837740) (lf 13081949796408) (lf 24333593235)) (node (lf 32528492178) (lf 14588963235864) (lf 32528492178) (lf 32528492178)) (node (lf 32401366729) (lf 17340426680364) (lf 32401366729) (lf 32401366729)) (node (lf 31779385) (lf 15972898492476) (lf 31779385) (lf 31779385))) (node (node (lf 15897) (lf 7469551592681488) (lf 15897) (lf 15897)) (node (lf 16255314473) (lf 16517131430940) (lf 16255314473) (lf 16255314473)) (node (lf 128723) (lf 8879680366084150) (lf 128723) (lf 128723)) (node (lf 205077) (lf 11288797267980) (lf 205077) (lf 205077))))) (node (node (node (node (lf 71301) (lf 197931) (lf 15961736372236) (lf 71301)) (node (lf 5263725831013024772) (lf 6344063994313744) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740173357) (lf 26876612636) (lf 8740173357) (lf 8740173357)) (node (lf 58987) (lf 33319088186) (lf 58987) (lf 58987))) (node (node (lf 5921439234722948) (lf 218455) (lf 11429459545124) (lf 5921439234722948)) (node (lf 7931189803) (lf 7472850127589392) (lf 7931189803) (lf 7931189803)) (node (lf 17071665) (lf 8458289310373918) (lf 17071665) (lf 17071665)) (node (lf 8742248285587656) (lf 14522663326732) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 6132957785691270) (lf 26216517660) (lf 27961876522) (lf 6132957785691270)) (node (lf 32123997839) (lf 7189589516114968) (lf 32123997839) (lf 32123997839)) (node (lf 8177644761352328) (lf 6767379732257836) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 63296209) (lf 28364533802) (lf 63296209) (lf 63296209))) (node (node (lf 41758343) (lf 26220231734) (lf 8389848737566780) (lf 41758343)) (node (lf 15717386773) (lf 12529507520540) (lf 15717386773) (lf 15717386773)) (node (lf 23380213670980) (lf 8738941802938414) (lf 23380213670980) (lf 23380213670980)) (node (lf 26130210416700) (lf 14315698538504) (lf 26130210416700) (lf 26130210416700)))) (node (node (node (lf 9705989) (lf 212277) (lf 11289065703438) (lf 9705989)) (node (lf 13838863879) (lf 7470651104317456) (lf 13838863879) (lf 13838863879)) (node (lf 5694805928496355356) (lf 33855961116) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 27576869) (lf 8742242753765440) (lf 27576869) (lf 27576869))) (node (node (lf 40705675) (lf 205711) (lf 27960303652) (lf 40705675)) (node (lf 8200149547) (lf 17336668583952) (lf 8200149547) (lf 8200149547)) (node (lf 99004) (lf 6415398032922664) (lf 99004) (lf 99004)) (node (lf 66446059) (lf 15347297571854) (lf 66446059) (lf 66446059))) (node (node (lf 12853769) (lf 33064476) (lf 8175716430542890) (lf 12853769)) (node (lf 6588486161) (lf 6767926803721240) (lf 6588486161) (lf 6588486161)) (node (lf 44580508684) (lf 8878991829134380) (lf 44580508684) (lf 44580508684)) (node (lf 34022484723) (lf 29977240624) (lf 34022484723) (lf 34022484723))) (node (node (lf 29031213192) (lf 26222853184) (lf 29031213192) (lf 29031213192)) (node (lf 16792832788628) (lf 17340426115100) (lf 16792832788628) (lf 16792832788628)) (node (lf 108231) (lf 8738255413472308) (lf 108231) (lf 108231)) (node (lf 64121) (lf 12937530990600) (lf 64121) (lf 64121)))) (node (node (node (lf 3936775) (lf 198973) (lf 11289871009812) (lf 3936775)) (node (lf 15829952974470) (lf 6767375974161424) (lf 15829952974470) (lf 15829952974470)) (node (lf 8740695599) (lf 6345165384997918) (lf 8740695599) (lf 8740695599)) (node (lf 27577895) (lf 8742245438120020) (lf 27577895) (lf 27577895))) (node (node (lf 23257750155) (lf 211867) (lf 8598477849266212) (lf 23257750155)) (node (lf 49633957) (lf 6062590089247768) (lf 49633957) (lf 49633957)) (node (lf 28641168005) (lf 8878441536445480) (lf 28641168005) (lf 28641168005)) (node (lf 16524141238444) (lf 15972888006676) (lf 16524141238444) (lf 16524141238444))) (node (node (lf 47000211) (lf 13423695911976) (lf 15968178829360) (lf 47000211)) (node (lf 7933290003) (lf 13214573690904) (lf 7933290003) (lf 7933290003)) (node (lf 22967089925134) (lf 8880228779724844) (lf 22967089925134) (lf 22967089925134)) (node (lf 31780407) (lf 16795918985266) (lf 31780407) (lf 31780407))) (node (node (lf 10066995192540174) (lf 32263437424) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 33201942183) (lf 14180391872540) (lf 33201942183) (lf 33201942183)) (node (lf 17071611154584) (lf 8742241143152692) (lf 17071611154584) (lf 17071611154584)) (node (lf 220423) (lf 16383188458504) (lf 220423) (lf 220423)))) (node (node (node (lf 9808654857) (lf 212301) (lf 12939141603348) (lf 9808654857)) (node (lf 14107824677) (lf 8738250581634064) (lf 14107824677) (lf 14107824677)) (node (lf 5730834862954798110) (lf 8738252460682270) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 16267907625) (lf 15347295998984) (lf 16267907625) (lf 16267907625))) (node (node (lf 4865508142411944966) (lf 17343518406672) (lf 27960832038) (lf 4865508142411944966)) (node (lf 6319525391) (lf 8878027072098328) (lf 6319525391) (lf 6319525391)) (node (lf 14112033289) (lf 8879678487035944) (lf 14112033289) (lf 14112033289)) (node (lf 32409231023) (lf 16795915315236) (lf 32409231023) (lf 32409231023))) (node (node (lf 28635902613) (lf 13426113413166) (lf 16380497262648) (lf 28635902613)) (node (lf 7664330261) (lf 8883524630278168) (lf 7664330261) (lf 7664330261)) (node (lf 28105347729) (lf 7471479764576302) (lf 28105347729) (lf 28105347729)) (node (lf 33484559065) (lf 15972899016766) (lf 33484559065) (lf 33484559065))) (node (node (lf 14873) (lf 10464720859152) (lf 14873) (lf 14873)) (node (lf 5622748059043647512) (lf 25786610716) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 128667) (lf 8742241411588150) (lf 128667) (lf 128667)) (node (lf 217373) (lf 6696319497816076) (lf 217373) (lf 217373))))) (node (node (node (node (lf 75399) (lf 207147) (lf 12938067865612) (lf 75399)) (node (lf 23264053893) (lf 7188488930737168) (lf 23264053893) (lf 23264053893)) (node (lf 8202775069) (lf 27413485596) (lf 8202775069) (lf 8202775069)) (node (lf 124645) (lf 8880231464079424) (lf 124645) (lf 124645))) (node (node (lf 7048439728771718) (lf 218459) (lf 11704335356964) (lf 7048439728771718)) (node (lf 5370334616419582986) (lf 8739762410133520) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17070641) (lf 8739901728136222) (lf 17070641) (lf 17070641)) (node (lf 8742248285573288) (lf 14525079255052) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 7259959083474566) (lf 26220194844) (lf 12254898578474) (lf 7259959083474566)) (node (lf 16378768215182) (lf 8878439388961816) (lf 16378768215182) (lf 16378768215182)) (node (lf 20748875) (lf 11980307455020) (lf 20748875) (lf 20748875)) (node (lf 64349875) (lf 14525355555882) (lf 64349875) (lf 64349875))) (node (node (lf 6564361) (lf 28505319482) (lf 6564361) (lf 6564361)) (node (lf 25414690453) (lf 16515252375580) (lf 25414690453) (lf 25414690453)) (node (lf 8600134121530564) (lf 8739766436665390) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66448093) (lf 11425701448712) (lf 66448093) (lf 66448093)))) (node (node (node (lf 37032581) (lf 219447) (lf 8385307078052878) (lf 37032581)) (node (lf 5299825683971458054) (lf 11564232495120) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34007775925) (lf 6766965536346142) (lf 34007775925) (lf 34007775925)) (node (lf 119525) (lf 17068233125952) (lf 119525) (lf 119525))) (node (node (lf 53302923) (lf 202101) (lf 6626916047021092) (lf 53302923)) (node (lf 8199099917) (lf 11977602119704) (lf 8199099917) (lf 8199099917)) (node (lf 102083) (lf 8456091629279272) (lf 102083) (lf 102083)) (node (lf 61708973) (lf 15350787246094) (lf 61708973) (lf 61708973))) (node (node (lf 28089588361) (lf 13424498599966) (lf 23905461296) (lf 28089588361)) (node (lf 15179471377) (lf 13214557434904) (lf 15179471377) (lf 15179471377)) (node (lf 53843597) (lf 16515789255724) (lf 53843597) (lf 53843597)) (node (lf 34021435061) (lf 29980392496) (lf 34021435061) (lf 34021435061))) (node (node (lf 15482395) (lf 26894728264) (lf 15482395) (lf 15482395)) (node (lf 7664854551) (lf 23369112604) (lf 7664854551) (lf 7664854551)) (node (lf 126687) (lf 17066620908596) (lf 126687) (lf 126687)) (node (lf 62017) (lf 16373517934600) (lf 62017) (lf 62017)))) (node (node (node (lf 37556871) (lf 209815) (lf 14315701684244) (lf 37556871)) (node (lf 5513169417) (lf 8878438315219984) (lf 5513169417) (lf 5513169417)) (node (lf 17062723119) (lf 8456227726056478) (lf 17062723119) (lf 17062723119)) (node (lf 27037223) (lf 17070917480532) (lf 27037223) (lf 27037223))) (node (node (lf 27560059533) (lf 219519) (lf 6626366559638566) (lf 27560059533)) (node (lf 89647) (lf 8455127409114136) (lf 89647) (lf 89647)) (node (lf 8036082504795268) (lf 8738116363905064) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 122479) (lf 29973569572) (lf 122479) (lf 122479))) (node (node (lf 7121154581) (lf 17068646789160) (lf 31193092144) (lf 7121154581)) (node (lf 5516420955041973266) (lf 8880500973279256) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8389164252632262) (lf 8458840945240108) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65400563) (lf 29981968440) (lf 65400563) (lf 65400563))) (node (node (lf 15281266963606) (lf 10464695169040) (lf 15281266963606) (lf 15281266963606)) (node (lf 16929599868054) (lf 17341499861020) (lf 16929599868054) (lf 16929599868054)) (node (lf 114397) (lf 17066622513204) (lf 114397) (lf 114397)) (node (lf 198925) (lf 5850795049756684) (lf 198925) (lf 198925)))) (node (node (node (lf 4758337233298133508) (lf 210255) (lf 8597238751192084) (lf 4758337233298133508)) (node (lf 14105727497) (lf 14587878470672) (lf 14105727497) (lf 14105727497)) (node (lf 25683648159) (lf 16513910207518) (lf 25683648159) (lf 25683648159)) (node (lf 6489413298765205544) (lf 15349980363784) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 21378702983) (lf 13422886408216) (lf 6909078489036838) (lf 21378702983)) (node (lf 14914706983) (lf 11840166320152) (lf 14914706983) (lf 14914706983)) (node (lf 22553966184456) (lf 8739903070313512) (lf 22553966184456) (lf 22553966184456)) (node (lf 8460704723606702) (lf 29974093862) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 7471476828873860) (lf 26218134574) (lf 31998401592) (lf 7471476828873860)) (node (lf 7126927893) (lf 11840967949340) (lf 7126927893) (lf 7126927893)) (node (lf 14390073069712) (lf 12530313882670) (lf 14390073069712) (lf 14390073069712)) (node (lf 17144231350488) (lf 16386432490600) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 12817) (lf 11976528377872) (lf 12817) (lf 12817)) (node (lf 8471737899) (lf 33855403036) (lf 8471737899) (lf 8471737899)) (node (lf 66435789) (lf 17341768857654) (lf 66435789) (lf 66435789)) (node (lf 218399) (lf 11701114131468) (lf 218399) (lf 218399)))))) (node (node (node (node (node (lf 9733) (lf 207141) (lf 6907838048785420) (lf 9733)) (node (lf 22051) (lf 14587878455312) (lf 22051) (lf 22051)) (node (lf 5658706694147429402) (lf 14594320924700) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 54885) (lf 25802866746) (lf 54885) (lf 54885))) (node (node (lf 20573393541) (lf 212309) (lf 6909076073117716) (lf 20573393541)) (node (lf 31317117577) (lf 7050087903559696) (lf 31317117577) (lf 31317117577)) (node (lf 25683385502) (lf 7190827272011806) (lf 25683385502) (lf 25683385502)) (node (lf 33481412265) (lf 16797518587912) (lf 33481412265) (lf 33481412265))) (node (node (lf 27829019279) (lf 26212332568) (lf 15970879459366) (lf 27829019279)) (node (lf 23533014671) (lf 8737564460603416) (lf 23533014671) (lf 23533014671)) (node (lf 31329718981) (lf 16515256082472) (lf 31329718981) (lf 31329718981)) (node (lf 29679209) (lf 29985164326) (lf 29679209) (lf 29679209))) (node (node (lf 14433815) (lf 13426115510326) (lf 14320007153724) (lf 14433815)) (node (lf 15719494197) (lf 16513910193180) (lf 15719494197) (lf 15719494197)) (node (lf 43603) (lf 12530331708462) (lf 43603) (lf 43603)) (node (lf 32831035) (lf 14312745737224) (lf 32831035) (lf 32831035)))) (node (node (node (lf 13351210519684) (lf 201009) (lf 14318920824844) (lf 13351210519684)) (node (lf 12392635386500) (lf 10877037722640) (lf 12392635386500) (lf 12392635386500)) (node (lf 8740170285) (lf 17345794844700) (lf 8740170285) (lf 8740170285)) (node (lf 124651) (lf 14044576127040) (lf 124651) (lf 124651))) (node (node (lf 11279883) (lf 200035) (lf 14316511188004) (lf 11279883)) (node (lf 23399061130) (lf 8881049655355408) (lf 23399061130) (lf 23399061130)) (node (lf 33337) (lf 8882975679766558) (lf 33337) (lf 33337)) (node (lf 128747) (lf 29985150988) (lf 128747) (lf 128747))) (node (node (lf 6581132813) (lf 27700010012) (lf 13079533875242) (lf 6581132813)) (node (lf 6589012497) (lf 7049264343574552) (lf 6589012497) (lf 6589012497)) (node (lf 61710027) (lf 8738116900775980) (lf 61710027) (lf 61710027)) (node (lf 16271059509) (lf 29985166378) (lf 16271059509) (lf 16271059509))) (node (node (lf 20574972553) (lf 13770118172736) (lf 20574972553) (lf 20574972553)) (node (lf 25414683285) (lf 12392604915740) (lf 25414683285) (lf 25414683285)) (node (lf 60951) (lf 14591916025902) (lf 60951) (lf 60951)) (node (lf 33353327) (lf 11700577260552) (lf 33353327) (lf 33353327)))) (node (node (node (lf 43326085) (lf 208185) (lf 6697969033705486) (lf 43326085)) (node (lf 31052354215) (lf 6767238535206928) (lf 31052354215) (lf 31052354215)) (node (lf 33873296044) (lf 6415396690745374) (lf 33873296044) (lf 33873296044)) (node (lf 117445) (lf 16520087920716) (lf 117445) (lf 117445))) (node (node (lf 10346570253) (lf 215971) (lf 16789594468388) (lf 10346570253)) (node (lf 10559441249522700) (lf 14039194286104) (lf 10559441249522700) (lf 10559441249522700)) (node (lf 13578310213) (lf 6415535471877160) (lf 13578310213) (lf 13578310213)) (node (lf 66445997) (lf 14522665423892) (lf 66445997) (lf 66445997))) (node (node (lf 27955371144) (lf 14182426123294) (lf 54554672) (lf 27955371144)) (node (lf 5480321169996402704) (lf 7050088977301528) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 58038981) (lf 7190829151060012) (lf 58038981) (lf 58038981)) (node (lf 33484556981) (lf 32002333744) (lf 33484556981) (lf 33484556981))) (node (node (lf 21247108234) (lf 27700034638) (lf 21247108234) (lf 21247108234)) (node (lf 8470160935) (lf 17340694551580) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 8738942608244788) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 201987) (lf 14318919776264) (lf 201987) (lf 201987)))) (node (node (node (lf 43855495) (lf 206149) (lf 6274520420209684) (lf 43855495)) (node (lf 7661178377) (lf 8456638163871760) (lf 7661178377) (lf 7661178377)) (node (lf 8471207455) (lf 8456640042919966) (lf 8471207455) (lf 8471207455)) (node (lf 64872167) (lf 17350627227768) (lf 64872167) (lf 64872167))) (node (node (lf 14041895736452) (lf 13423689620496) (lf 27960827942) (lf 14041895736452)) (node (lf 8468586023) (lf 6133646028722200) (lf 8468586023) (lf 8468586023)) (node (lf 60658375) (lf 17065010295848) (lf 60658375) (lf 60658375)) (node (lf 14926257711) (lf 14525085546532) (lf 14926257711) (lf 14926257711))) (node (node (lf 4974933052512019460) (lf 26217575468) (lf 16791473516594) (lf 4974933052512019460)) (node (lf 32528492723) (lf 8458838260885528) (lf 32528492723) (lf 32528492723)) (node (lf 28105874121) (lf 16515792953388) (lf 28105874121) (lf 28105874121)) (node (lf 17075645566134) (lf 15349993995324) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 8141329) (lf 10464703033360) (lf 8141329) (lf 8141329)) (node (lf 16255315497) (lf 14043220831260) (lf 16255315497) (lf 16255315497)) (node (lf 128735) (lf 7050093003833398) (lf 128735) (lf 128735)) (node (lf 197903) (lf 6624851241478156) (lf 197903) (lf 197903))))) (node (node (node (node (lf 34315) (lf 202023) (lf 12938067861516) (lf 34315)) (node (lf 7125355013) (lf 19360397328) (lf 7125355013) (lf 7125355013)) (node (lf 5660817893911712794) (lf 25802866716) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 54887) (lf 17074673999930) (lf 54887) (lf 54887))) (node (node (lf 27017945737) (lf 210263) (lf 8386957150813204) (lf 27017945737)) (node (lf 31182900360) (lf 8738937776406544) (lf 31182900360) (lf 31182900360)) (node (lf 17071677) (lf 8738939655454750) (lf 17071677) (lf 17071677)) (node (lf 33483510441) (lf 15344344246284) (lf 33483510441) (lf 33483510441))) (node (node (lf 23529856647) (lf 17068642594840) (lf 12942094393386) (lf 23529856647)) (node (lf 32123999887) (lf 6415533324393496) (lf 32123999887) (lf 32123999887)) (node (lf 8177645701663940) (lf 6345167264046124) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 63299305) (lf 28364529706) (lf 63299305) (lf 63299305))) (node (node (lf 48050839) (lf 16518894641206) (lf 15970885226556) (lf 48050839)) (node (lf 8201194005) (lf 11842310131740) (lf 8201194005) (lf 8201194005)) (node (lf 108179) (lf 17340694557742) (lf 108179) (lf 108179)) (node (lf 33888789738) (lf 5851894024521736) (lf 33888789738) (lf 33888789738)))) (node (node (node (lf 9703941) (lf 199987) (lf 6909212438330380) (lf 9703941)) (node (lf 15692245060228) (lf 11564214669328) (lf 15692245060228) (lf 15692245060228)) (node (lf 8201198109) (lf 32245342236) (lf 8201198109) (lf 8201198109)) (node (lf 117349) (lf 8740318608402496) (lf 117349) (lf 117349))) (node (node (lf 40704651) (lf 202089) (lf 22026412068) (lf 40704651)) (node (lf 31452649098) (lf 16512034856976) (lf 31452649098) (lf 31452649098)) (node (lf 50691260) (lf 17338547632158) (lf 50691260) (lf 50691260)) (node (lf 62772939) (lf 15346492262414) (lf 62772939) (lf 62772939))) (node (node (lf 4463113) (lf 33337176092) (lf 6697972791801898) (lf 4463113)) (node (lf 15179472425) (lf 8738114216421400) (lf 15179472425) (lf 15179472425)) (node (lf 10354461197) (lf 7471616935095340) (lf 10354461197) (lf 10354461197)) (node (lf 6705586425683814452) (lf 16385210637354) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 29031214228) (lf 16518897262656) (lf 29031214228) (lf 29031214228)) (node (lf 12943601780884) (lf 14591636559900) (lf 12943601780884) (lf 12943601780884)) (node (lf 111303) (lf 8883527583068206) (lf 111303) (lf 111303)) (node (lf 65145) (lf 14316503847944) (lf 65145) (lf 65145)))) (node (node (node (lf 51726981) (lf 217403) (lf 8386818906552334) (lf 51726981)) (node (lf 15829952975015) (lf 8878300876265488) (lf 15829952975015) (lf 15829952975015)) (node (lf 8740697647) (lf 8737565265909790) (lf 8740697647) (lf 8740697647)) (node (lf 60132005) (lf 8742244632813646) (lf 60132005) (lf 60132005))) (node (node (lf 4830534739116168196) (lf 213919) (lf 8175715625236516) (lf 4830534739116168196)) (node (lf 49633963) (lf 17337741752344) (lf 49633963) (lf 49633963)) (node (lf 5840189336935760900) (lf 7259960408300584) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 66427565) (lf 29969379348) (lf 66427565) (lf 66427565))) (node (node (lf 13381139) (lf 17343522076702) (lf 13081949796400) (lf 13381139)) (node (lf 91699) (lf 8457463871340568) (lf 91699) (lf 91699)) (node (lf 22967089927238) (lf 8879679023906860) (lf 22967089927238) (lf 22967089927238)) (node (lf 8742593090398388) (lf 13080613125170) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 8194894349) (lf 28505341012) (lf 8194894349) (lf 8194894349)) (node (lf 5588619561984091158) (lf 13218315528220) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385161) (lf 8458842018981940) (lf 65385161) (lf 65385161)) (node (lf 207763) (lf 8386955540200456) (lf 207763) (lf 207763)))) (node (node (node (lf 5509489161) (lf 216393) (lf 8596688995374100) (lf 5509489161)) (node (lf 6587435529) (lf 12526287350800) (lf 6587435529) (lf 6587435529)) (node (lf 17062194735) (lf 12528166399006) (lf 17062194735) (lf 17062194735)) (node (lf 8671741968485542) (lf 15346490689544) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10615529999) (lf 13426105548816) (lf 14317585458214) (lf 10615529999)) (node (lf 14914708015) (lf 7470652178059288) (lf 14914708015) (lf 14914708015)) (node (lf 8106588688450694) (lf 7472303592996904) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32409245359) (lf 29985163300) (lf 32409245359) (lf 32409245359))) (node (node (lf 28628560531) (lf 17343525746732) (lf 13494268229688) (lf 28628560531)) (node (lf 92725) (lf 8742237385056280) (lf 92725) (lf 92725)) (node (lf 28105872017) (lf 6415948594047022) (lf 28105872017) (lf 28105872017)) (node (lf 16271069753) (lf 16385215355964) (lf 16271069753) (lf 16271069753))) (node (node (lf 15889) (lf 8454714018508816) (lf 15889) (lf 15889)) (node (lf 16255314457) (lf 17066889341980) (lf 16255314457) (lf 16255314457)) (node (lf 108187) (lf 13218600222774) (lf 108187) (lf 108187)) (node (lf 206101) (lf 6274107029604364) (lf 206101) (lf 206101))))) (node (node (node (node (lf 75397) (lf 199979) (lf 16786373238796) (lf 75397)) (node (lf 5263726380768838660) (lf 6414432739015696) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740173341) (lf 16520084232220) (lf 8740173341) (lf 8740173341)) (node (lf 6381115388755739682) (lf 33855961146) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7047339141565572) (lf 221527) (lf 6626091413294116) (lf 7047339141565572)) (node (lf 14376786475) (lf 8739487532224528) (lf 14376786475) (lf 14376786475)) (node (lf 17071665) (lf 8739764289181726) (lf 17071665) (lf 17071665)) (node (lf 8742248285587624) (lf 15347297047564) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 7258857692533894) (lf 26217568284) (lf 15965762904106) (lf 7258857692533894)) (node (lf 32128196239) (lf 7471064494922776) (lf 32128196239) (lf 32128196239)) (node (lf 8177645701663880) (lf 8456229605104684) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32408981712) (lf 29975146538) (lf 32408981712) (lf 32408981712))) (node (node (lf 48053911) (lf 26222821434) (lf 48053911) (lf 48053911)) (node (lf 5550549658663143444) (lf 22563803164) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 23376052127764) (lf 8879679292342318) (lf 23376052127764) (lf 23376052127764)) (node (lf 66451189) (lf 8174062599686152) (lf 66451189) (lf 66451189)))) (node (node (node (lf 9710085) (lf 219445) (lf 6625951021549582) (lf 9710085)) (node (lf 5298136284355380230) (lf 8455813530144784) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5696917197384345644) (lf 6063278089326622) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 30722629) (lf 8882980243169344) (lf 30722629) (lf 30722629))) (node (node (lf 44899979) (lf 218023) (lf 15964957597732) (lf 44899979)) (node (lf 6588487181) (lf 10878086297624) (lf 6588487181) (lf 6588487181)) (node (lf 99907) (lf 11842313803816) (lf 99907) (lf 99907)) (node (lf 63297197) (lf 29967802382) (lf 63297197) (lf 63297197))) (node (node (lf 19499129481) (lf 51182620) (lf 8386822664648746) (lf 19499129481)) (node (lf 15179471401) (lf 8456776676568088) (lf 15179471401) (lf 15179471401)) (node (lf 44580505612) (lf 12530063273004) (lf 44580505612) (lf 44580505612)) (node (lf 33484564181) (lf 58486832) (lf 33484564181) (lf 33484564181))) (node (node (lf 79387) (lf 14595423774792) (lf 79387) (lf 79387)) (node (lf 93751) (lf 23118501916) (lf 93751) (lf 93751)) (node (lf 126675) (lf 12531137014836) (lf 126675) (lf 126675)) (node (lf 64113) (lf 13074970468360) (lf 64113) (lf 64113)))) (node (node (node (lf 10228231) (lf 203069) (lf 6274108103346196) (lf 10228231)) (node (lf 86569) (lf 7471063421180944) (lf 86569) (lf 86569)) (node (lf 8740695583) (lf 6415534129699870) (lf 8740695583) (lf 8740695583)) (node (lf 29150791) (lf 8882982927523924) (lf 29150791) (lf 29150791))) (node (node (lf 27552717451) (lf 213375) (lf 16795512662052) (lf 27552717451)) (node (lf 45435533) (lf 6344065068055576) (lf 45435533) (lf 45435533)) (node (lf 30791801541) (lf 11979770584104) (lf 30791801541) (lf 30791801541)) (node (lf 17349581838508) (lf 15346766466084) (lf 17349581838508) (lf 17349581838508))) (node (node (lf 47003283) (lf 13424769657896) (lf 16380497262640) (lf 47003283)) (node (lf 15450533427) (lf 7472851201331224) (lf 15450533427) (lf 15450533427)) (node (lf 28105873039) (lf 8739766168229932) (lf 28105873039) (lf 28105873039)) (node (lf 31254071) (lf 16797529598002) (lf 31254071) (lf 31254071))) (node (node (lf 25677346447) (lf 17350645315704) (lf 25677346447) (lf 25677346447)) (node (lf 13081309170838) (lf 14592710305820) (lf 13081309170838) (lf 13081309170838)) (node (lf 63051) (lf 8882978632556596) (lf 63051) (lf 63051)) (node (lf 198921) (lf 16795505321992) (lf 198921) (lf 198921)))) (node (node (node (lf 4757210232804084740) (lf 215373) (lf 16375128547348) (lf 4757210232804084740)) (node (lf 14103628297) (lf 8878988071037968) (lf 14103628297) (lf 14103628297)) (node (lf 25954184879) (lf 8878989950086174) (lf 25954184879) (lf 25954184879)) (node (lf 6489413298765219880) (lf 29966229512) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 21378702987) (lf 26210270224) (lf 15965226037286) (lf 21378702987)) (node (lf 14910510631) (lf 11565306236952) (lf 14910510631) (lf 14910510631)) (node (lf 22553966185540) (lf 13216721174568) (lf 22553966185540) (lf 22553966185540)) (node (lf 32138698415) (lf 16797525927972) (lf 32138698415) (lf 32138698415))) (node (node (lf 12389946041476) (lf 14594747181102) (lf 16792815695928) (lf 12389946041476)) (node (lf 15718443571) (lf 17062864416792) (lf 15718443571) (lf 15718443571)) (node (lf 32401365649) (lf 8738117169211438) (lf 32401365649) (lf 32401365649)) (node (lf 17144231350488) (lf 16385215880254) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14865) (lf 10877012555792) (lf 14865) (lf 14865)) (node (lf 5624718865320142888) (lf 28476208156) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 8811378329097370) (lf 16517135130678) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 218397) (lf 8174063136557068) (lf 218397) (lf 218397))))) (node (node (node (node (lf 99975) (lf 211245) (lf 15961736376332) (lf 99975)) (node (lf 24337795717) (lf 7469963909544976) (lf 24337795717) (lf 24337795717)) (node (lf 16793237045) (lf 17344989535260) (lf 16793237045) (lf 16793237045)) (node (lf 117443) (lf 13769698218048) (lf 117443) (lf 117443))) (node (node (lf 7048439728771716) (lf 221531) (lf 6274522567693348) (lf 7048439728771716)) (node (lf 5372024291182269986) (lf 14038133676048) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17070641) (lf 8458839066191902) (lf 17070641) (lf 17070641)) (node (lf 8742248285049000) (lf 15349712975884) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 7259959083209862) (lf 51147804) (lf 14317586506794) (lf 7259959083209862)) (node (lf 16380782793870) (lf 11977623100440) (lf 16380782793870) (lf 16380782793870)) (node (lf 28089931) (lf 6415948325611564) (lf 28089931) (lf 28089931)) (node (lf 64874163) (lf 15349989276714) (lf 64874163) (lf 64874163))) (node (node (lf 14955029) (lf 32263430202) (lf 14955029) (lf 14955029)) (node (lf 32932981427) (lf 17065010286620) (lf 32932981427) (lf 32932981427)) (node (lf 7755433910044820) (lf 8458428896812078) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66448061) (lf 6626087655197704) (lf 66448061) (lf 66448061)))) (node (node (node (lf 39129733) (lf 198969) (lf 6626363338413070) (lf 39129733)) (node (lf 24607806119) (lf 6133919832889360) (lf 24607806119) (lf 24607806119)) (node (lf 34007775917) (lf 8737290388000798) (lf 34007775917) (lf 34007775917)) (node (lf 64344805) (lf 17343111034944) (lf 64344805) (lf 64344805))) (node (node (lf 7118946179815563) (lf 205173) (lf 8597240898675748) (lf 7118946179815563)) (node (lf 8200149541) (lf 12389920552984) (lf 8200149541) (lf 8200149541)) (node (lf 104131) (lf 8737566608087080) (lf 104131) (lf 104131)) (node (lf 66446053) (lf 29985152014) (lf 66446053) (lf 66446053))) (node (node (lf 19498866824) (lf 13424767036446) (lf 16379155080240) (lf 19498866824)) (node (lf 8737018385) (lf 14588952212504) (lf 8737018385) (lf 8737018385)) (node (lf 54893253) (lf 17065547166764) (lf 54893253) (lf 54893253)) (node (lf 34022484709) (lf 28371355696) (lf 34022484709) (lf 34022484709))) (node (node (lf 15480339) (lf 17069861826636) (lf 15480339) (lf 15480339)) (node (lf 15986880051) (lf 13217510218780) (lf 15986880051) (lf 15986880051)) (node (lf 114327) (lf 17341499864116) (lf 114327) (lf 114327)) (node (lf 57921) (lf 14317577593864) (lf 57921) (lf 57921)))) (node (node (node (lf 39654023) (lf 222127) (lf 8596276678510612) (lf 39654023)) (node (lf 14103629349) (lf 11976549358608) (lf 14103629349) (lf 14103629349)) (node (lf 17062723103) (lf 8737702704864286) (lf 17062723103) (lf 17062723103)) (node (lf 62771943) (lf 17345795389524) (lf 62771943) (lf 62771943))) (node (node (lf 11839114384516) (lf 26210220048) (lf 6696735304340518) (lf 11839114384516)) (node (lf 6589011495) (lf 8736602387921944) (lf 6589011495) (lf 6589011495)) (node (lf 8036632260609156) (lf 12392087447592) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 15195754031) (lf 14523743364132) (lf 15195754031) (lf 15195754031))) (node (node (lf 11416121877) (lf 17343524698152) (lf 31998401584) (lf 11416121877)) (node (lf 24609384083) (lf 14039207417880) (lf 24609384083) (lf 24609384083)) (node (lf 7825252091006094) (lf 8740315924047916) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65400551) (lf 31197024312) (lf 65400551) (lf 65400551))) (node (node (lf 15281266963598) (lf 5569595485728784) (lf 15281266963598) (lf 15281266963598)) (node (lf 16930540702870) (lf 24192247836) (lf 16930540702870) (lf 16930540702870)) (node (lf 113363) (lf 17341500422196) (lf 113363) (lf 113363)) (node (lf 199949) (lf 5991532539160588) (lf 199949) (lf 199949)))) (node (node (node (lf 20573393543) (lf 216399) (lf 12939141607444) (lf 20573393543)) (node (lf 14107824649) (lf 16512031159312) (lf 14107824649) (lf 14107824649)) (node (lf 25819966638) (lf 17063668118558) (lf 25819966638) (lf 25819966638)) (node (lf 6489413298764681256) (lf 28374536200) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 23526186631) (lf 13423423281176) (lf 14318927640614) (lf 23526186631)) (node (lf 14910508559) (lf 6767239608948760) (lf 14910508559) (lf 14910508559)) (node (lf 31325523653) (lf 14178793856040) (lf 31325523653) (lf 31325523653)) (node (lf 16524813900974) (lf 29974097958) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 14592727393412) (lf 26219672628) (lf 32803711032) (lf 14592727393412)) (node (lf 15717393957) (lf 12390725860380) (lf 15717393957) (lf 15717393957)) (node (lf 16520780028048) (lf 7471617203530798) (lf 16520780028048) (lf 16520780028048)) (node (lf 33484820696) (lf 16798749354088) (lf 33484820696) (lf 33484820696))) (node (node (lf 33305) (lf 12388846811152) (lf 33305) (lf 33305)) (node (lf 8202774059) (lf 33059868) (lf 8202774059) (lf 8202774059)) (node (lf 33880910028) (lf 14182002491450) (lf 33880910028) (lf 33880910028)) (node (lf 198949) (lf 6274519346467852) (lf 198949) (lf 198949)))))) (node (node (node (node (node (lf 5639) (lf 208165) (lf 8596687921632268) (lf 5639)) (node (lf 26147) (lf 16512031143952) (lf 26147) (lf 26147)) (node (lf 5660817894048293930) (lf 16518473613340) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 58981) (lf 27681922106) (lf 58981) (lf 58981))) (node (node (lf 22720877189) (lf 214357) (lf 14318922922004) (lf 22720877189)) (node (lf 22726396040) (lf 7190825392963600) (lf 22726396040) (lf 22726396040)) (node (lf 98881) (lf 7261196016713758) (lf 98881) (lf 98881)) (node (lf 33483510501) (lf 15343538936844) (lf 33483510501) (lf 33483510501))) (node (node (lf 23529856651) (lf 13426107645976) (lf 16383196322854) (lf 23529856651)) (node (lf 32123999911) (lf 8878301950007320) (lf 32123999911) (lf 32123999911)) (node (lf 31325522569) (lf 8883526777761832) (lf 31325522569) (lf 31325522569)) (node (lf 15195755057) (lf 15972892725286) (lf 15195755057) (lf 15195755057))) (node (node (lf 40185491) (lf 13770115551286) (lf 8176268602279996) (lf 40185491)) (node (lf 7664323093) (lf 17063668104220) (lf 7664323093) (lf 7664323093)) (node (lf 109267) (lf 13217510224942) (lf 109267) (lf 109267)) (node (lf 33355323) (lf 5991532002289672) (lf 33355323) (lf 33355323)))) (node (node (node (lf 68101) (lf 203057) (lf 8175712404011020) (lf 68101)) (node (lf 15692245061797) (lf 6063276210278416) (lf 15692245061797) (lf 15692245061797)) (node (lf 8740170269) (lf 28487231516) (lf 8740170269) (lf 8740170269)) (node (lf 120515) (lf 8739906291539008) (lf 120515) (lf 120515))) (node (node (lf 11286027) (lf 207203) (lf 8174478674646052) (lf 11286027)) (node (lf 31452649643) (lf 14587889494032) (lf 31452649643) (lf 31452649643)) (node (lf 33329) (lf 16513913905182) (lf 33329) (lf 33329)) (node (lf 120523) (lf 15972885909516) (lf 120523) (lf 120523))) (node (node (lf 4464137) (lf 28505319452) (lf 27961880618) (lf 4464137)) (node (lf 15179472429) (lf 7260370577680408) (lf 15179472429) (lf 15179472429)) (node (lf 54367883) (lf 8878854390179884) (lf 54367883) (lf 54367883)) (node (lf 16807930421) (lf 15971283161130) (lf 16807930421) (lf 16807930421))) (node (node (lf 29165431433) (lf 14044996081728) (lf 29165431433) (lf 29165431433)) (node (lf 32932981413) (lf 12530044393500) (lf 32932981413) (lf 32932981413)) (node (lf 23517920267286) (lf 8742240337846318) (lf 23517920267286) (lf 23517920267286)) (node (lf 33349183) (lf 11700579357704) (lf 33349183) (lf 33349183)))) (node (node (node (lf 51714693) (lf 210235) (lf 6909075267811342) (lf 51714693)) (node (lf 24607805063) (lf 7470925982226448) (lf 24607805063) (lf 24607805063)) (node (lf 33872505004) (lf 11840971626526) (lf 33872505004) (lf 33872505004)) (node (lf 117413) (lf 8883531609600076) (lf 117413) (lf 117413))) (node (node (lf 10346568197) (lf 199555) (lf 6697971986495524) (lf 10346568197)) (node (lf 23264578189) (lf 14588952197144) (lf 23264578189) (lf 23264578189)) (node (lf 11427678725) (lf 11979752758312) (lf 11427678725) (lf 11427678725)) (node (lf 63281837) (lf 15347299144724) (lf 63281837) (lf 63281837))) (node (node (lf 27955370120) (lf 14594742986782) (lf 31165804592) (lf 27955370120)) (node (lf 5480322201191733264) (lf 7190826466705432) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 53840525) (lf 7261197895761964) (lf 53840525) (lf 53840525)) (node (lf 33484548789) (lf 32807643184) (lf 33484548789) (lf 33484548789))) (node (node (lf 7612941) (lf 16521179750484) (lf 7612941) (lf 7612941)) (node (lf 15986353703) (lf 23386938396) (lf 15986353703) (lf 15986353703)) (node (lf 56994505) (lf 8879680097648692) (lf 56994505) (lf 56994505)) (node (lf 203659) (lf 8175711867140104) (lf 203659) (lf 203659)))) (node (node (node (lf 52252295) (lf 211273) (lf 11702189970452) (lf 52252295)) (node (lf 14107824679) (lf 8738113142679568) (lf 14107824679) (lf 14107824679)) (node (lf 17062196783) (lf 8738115021727774) (lf 17062196783) (lf 17062196783)) (node (lf 62770855) (lf 15343269451784) (lf 62770855) (lf 62770855))) (node (node (lf 14041896524420) (lf 13424494929936) (lf 15965226033190) (lf 14041896524420)) (node (lf 6589009423) (lf 6344752262828056) (lf 6589009423) (lf 6589009423)) (node (lf 52792967) (lf 7050091124785192) (lf 52792967) (lf 52792967)) (node (lf 14925209135) (lf 15349719267364) (lf 14925209135) (lf 14925209135))) (node (node (lf 4974933053048890372) (lf 13426112888876) (lf 6697973865543730) (lf 4974933053048890372)) (node (lf 16654588274322) (lf 8740313239693336) (lf 16654588274322) (lf 16654588274322)) (node (lf 32401366733) (lf 8883527314632748) (lf 32401366733) (lf 32401366733)) (node (lf 127609) (lf 15350799304764) (lf 127609) (lf 127609))) (node (node (lf 15901) (lf 6765864145661968) (lf 15901) (lf 15901)) (node (lf 16255315481) (lf 14180660309020) (lf 16255315481) (lf 16255315481)) (node (lf 114331) (lf 8457467897872438) (lf 114331) (lf 114331)) (node (lf 198933) (lf 8595176093132812) (lf 198933) (lf 198933))))) (node (node (node (node (lf 4650039322884967428) (lf 204071) (lf 13075507339276) (lf 4650039322884967428)) (node (lf 5262036981152760836) (lf 5921851526102032) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 96829) (lf 16519547359260) (lf 96829) (lf 96829)) (node (lf 58983) (lf 32245342266) (lf 58983) (lf 58983))) (node (node (lf 27022140041) (lf 213335) (lf 16795508467732) (lf 27022140041)) (node (lf 31182899336) (lf 8879675265810448) (lf 31182899336) (lf 31182899336)) (node (lf 8740696625) (lf 8879677144858654) (lf 8740696625) (lf 8740696625)) (node (lf 32407655081) (lf 15346491738124) (lf 32407655081) (lf 32407655081))) (node (node (lf 27829018247) (lf 26212367384) (lf 13079533871146) (lf 27829018247)) (node (lf 25681546895) (lf 11977605274648) (lf 25681546895) (lf 25681546895)) (node (lf 7614145052117128) (lf 6415536008748076) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 63299281) (lf 29975142442) (lf 63299281) (lf 63299281))) (node (node (lf 41758355) (lf 17068650459190) (lf 16383202090044) (lf 41758355)) (node (lf 15719492133) (lf 11979749609500) (lf 15719492133) (lf 15719492133)) (node (lf 109141) (lf 23386944558) (lf 109141) (lf 109141)) (node (lf 129661) (lf 11288260397064) (lf 129661) (lf 129661)))) (node (node (node (lf 18092549) (lf 202035) (lf 8600948529221644) (lf 18092549)) (node (lf 85543) (lf 6766963657297936) (lf 85543) (lf 85543)) (node (lf 16793233949) (lf 17350626701340) (lf 16793233949) (lf 16793233949)) (node (lf 30724709) (lf 8881056097806400) (lf 30724709) (lf 30724709))) (node (node (lf 44898955) (lf 207209) (lf 12941289087012) (lf 44898955)) (node (lf 88621) (lf 8883523556536336) (lf 88621) (lf 88621)) (node (lf 50691260) (lf 6133923054114856) (lf 50691260) (lf 50691260)) (node (lf 62772907) (lf 15346760698894) (lf 62772907) (lf 62772907))) (node (node (lf 6581131785) (lf 33874049052) (lf 6909079025907754) (lf 6581131785)) (node (lf 8737021457) (lf 8878851705825304) (lf 8737021457) (lf 8737021457)) (node (lf 44580508740) (lf 8456779360922668) (lf 44580508740) (lf 44580508740)) (node (lf 6705727163172169780) (lf 16795916888106) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 14863981684872) (lf 17068653080640) (lf 14863981684872) (lf 14863981684872)) (node (lf 16792832795812) (lf 16515789248540) (lf 16792832795812) (lf 16792832795812)) (node (lf 126681) (lf 17065817206830) (lf 126681) (lf 126681)) (node (lf 65137) (lf 8385581150655496) (lf 65137) (lf 65137)))) (node (node (node (lf 6907426824589445) (lf 219451) (lf 16383190031374) (lf 6907426824589445)) (node (lf 15828877659782) (lf 11839110404112) (lf 15828877659782) (lf 15828877659782)) (node (lf 8740697631) (lf 8878302755313694) (lf 8740697631) (lf 8740697631)) (node (lf 118375) (lf 8883531878035534) (lf 118375) (lf 118375))) (node (node (lf 4830535838627795972) (lf 219517) (lf 8386821859342372) (lf 4830535838627795972)) (node (lf 45438605) (lf 20434139160) (lf 45438605) (lf 45438605)) (node (lf 28642218693) (lf 7471066642406440) (lf 28642218693) (lf 28642218693)) (node (lf 17349581850828) (lf 15349983509524) (lf 17349581850828) (lf 17349581850828))) (node (node (lf 13383187) (lf 26213940254) (lf 13494268229680) (lf 13383187)) (node (lf 7933291059) (lf 8738938850148376) (lf 7933291059) (lf 7933291059)) (node (lf 22962927864846) (lf 13217258045484) (lf 22962927864846) (lf 22962927864846)) (node (lf 8883330578753716) (lf 15350796683314) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 9996488740972556) (lf 17074693664880) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25683650215) (lf 13768073439260) (lf 25683650215) (lf 25683650215)) (node (lf 56988313) (lf 8740316997789748) (lf 56988313) (lf 56988313)) (node (lf 209815) (lf 14319993522184) (lf 209815) (lf 209815)))) (node (node (node (lf 9804456457) (lf 221513) (lf 12251944214548) (lf 9804456457)) (node (lf 14105727525) (lf 7471613176998928) (lf 14105727525) (lf 14105727525)) (node (lf 17062194719) (lf 6767927609027614) (lf 17062194719) (lf 17062194719)) (node (lf 119401) (lf 15346759126024) (lf 119401) (lf 119401))) (node (node (lf 10615528967) (lf 14594739316752) (lf 8386134933005350) (lf 10615528967)) (node (lf 14911036943) (lf 8455814603886616) (lf 14911036943) (lf 14911036943)) (node (lf 102985) (lf 8457466018824232) (lf 102985) (lf 102985)) (node (lf 32409243343) (lf 15972892200996) (lf 32409243343) (lf 32409243343))) (node (node (lf 24333593221) (lf 26217610284) (lf 27966601272) (lf 24333593221)) (node (lf 8202250803) (lf 8882974874460184) (lf 8202250803) (lf 8202250803)) (node (lf 32401366673) (lf 12392874928174) (lf 32401366673) (lf 32401366673)) (node (lf 31773241) (lf 15350799829054) (lf 31773241) (lf 31773241))) (node (node (lf 33311) (lf 8736188997316624) (lf 33311) (lf 33311)) (node (lf 16257413657) (lf 17341768297500) (lf 16257413657) (lf 16257413657)) (node (lf 128715) (lf 8458429970553910) (lf 128715) (lf 128715)) (node (lf 218393) (lf 11288799365132) (lf 218393) (lf 218393))))) (node (node (node (node (lf 99973) (lf 203051) (lf 12250872046604) (lf 99973)) (node (lf 5263726381305709572) (lf 10877019896848) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 16794286651) (lf 17069842143260) (lf 16794286651) (lf 16794286651)) (node (lf 118501) (lf 8458018995867712) (lf 118501) (lf 118501))) (node (node (lf 7048438653193348) (lf 210267) (lf 14315974315044) (lf 7048438653193348)) (node (lf 14376787499) (lf 8880225021628432) (lf 14376787499) (lf 14376787499)) (node (lf 8740172337) (lf 8880501778585630) (lf 8740172337) (lf 8740172337)) (node (lf 8460291869348008) (lf 29967278092) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 7259957204161670) (lf 26218093596) (lf 16378081337386) (lf 7259957204161670)) (node (lf 13080233331854) (lf 8456226920750104) (lf 13080233331854) (lf 13080233331854)) (node (lf 8177645701662856) (lf 8737704583912492) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 124531) (lf 14525087119402) (lf 124531) (lf 124531))) (node (node (lf 48049799) (lf 26894700602) (lf 48049799) (lf 48049799)) (node (lf 5552520258781471764) (lf 13216704909340) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 23380213670932) (lf 13217526480942) (lf 23380213670932) (lf 23380213670932)) (node (lf 34023008957) (lf 5992768952880136) (lf 34023008957) (lf 34023008957)))) (node (node (node (lf 18098693) (lf 213303) (lf 11426504657934) (lf 18098693)) (node (lf 5299825684777029154) (lf 8737288508952592) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5696917197382768668) (lf 6133646834028574) (lf 5696917197382768668) (lf 5696917197382768668)) (node (lf 30722597) (lf 16518477307968) (lf 30722597) (lf 30722597))) (node (node (lf 53288587) (lf 199029) (lf 16789594464292) (lf 53288587)) (node (lf 8199099941) (lf 11565283686424) (lf 8199099941) (lf 8199099941)) (node (lf 35395) (lf 6767241756432424) (lf 35395) (lf 35395)) (node (lf 66442957) (lf 29967806478) (lf 66442957) (lf 66442957))) (node (node (lf 28089589389) (lf 13422887981086) (lf 8597928898754602) (lf 28089589389)) (node (lf 8737020433) (lf 8878989144779800) (lf 8737020433) (lf 8737020433)) (node (lf 54893259) (lf 13217241789484) (lf 54893259) (lf 54893259)) (node (lf 33484564149) (lf 28369254448) (lf 33484564149) (lf 33484564149))) (node (node (lf 8141339) (lf 17069324955720) (lf 8141339) (lf 8141339)) (node (lf 8470687283) (lf 12392873352220) (lf 8470687283) (lf 8470687283)) (node (lf 108183) (lf 13218315531316) (lf 108183) (lf 108183)) (node (lf 64065) (lf 27952963592) (lf 64065) (lf 64065)))) (node (node (node (lf 10231303) (lf 205117) (lf 11289873106964) (lf 10231303)) (node (lf 6587436581) (lf 8456225847008272) (lf 6587436581) (lf 6587436581)) (node (lf 17062723127) (lf 11978410581022) (lf 17062723127) (lf 17062723127)) (node (lf 29150759) (lf 16521161662548) (lf 29150759) (lf 29150759))) (node (node (lf 23257750149) (lf 215423) (lf 8600951750447140) (lf 23257750149)) (node (lf 49633933) (lf 6414433812757528) (lf 49633933) (lf 49633933)) (node (lf 8036632798268098) (lf 12392069621800) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 17348774959276) (lf 14522669618212) (lf 17348774959276) (lf 17348774959276))) (node (node (lf 7400970914441363) (lf 26216526888) (lf 16792815695920) (lf 7400970914441363)) (node (lf 5516420955310679586) (lf 8458013627158552) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32132931215) (lf 14041891772460) (lf 32132931215) (lf 32132931215)) (node (lf 33353271) (lf 29979867192) (lf 33353271) (lf 33353271))) (node (node (lf 25677344399) (lf 33337179256) (lf 25677344399) (lf 25677344399)) (node (lf 16930540709030) (lf 16516862994460) (lf 16930540709030) (lf 16930540709030)) (node (lf 63003) (lf 16516866695220) (lf 63003) (lf 63003)) (node (lf 201993) (lf 6624438924614668) (lf 201993) (lf 201993)))) (node (node (node (lf 4758337232222555140) (lf 216397) (lf 16787446980628) (lf 4758337232222555140)) (node (lf 7663276553) (lf 12526305176592) (lf 7663276553) (lf 7663276553)) (node (lf 25954184863) (lf 12528184224798) (lf 25954184863) (lf 25954184863)) (node (lf 6489131342348980264) (lf 29966233608) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 23526186635) (lf 26212317208) (lf 16789862903846) (lf 23526186635)) (node (lf 14914706987) (lf 6345027140737048) (lf 14914706987) (lf 14914706987)) (node (lf 22549804648456) (lf 7472853348814888) (lf 22549804648456) (lf 22549804648456)) (node (lf 16524813913294) (lf 14522670142502) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 14588969297028) (lf 17068648362030) (lf 16380765699128) (lf 14588969297028)) (node (lf 8201201189) (lf 17337742325784) (lf 8201201189) (lf 8201201189)) (node (lf 32401363601) (lf 8878854658615342) (lf 32401363601) (lf 32401363601)) (node (lf 33484826856) (lf 16797534316612) (lf 33484826856) (lf 33484826856))) (node (node (lf 33309) (lf 11564209944592) (lf 33309) (lf 33309)) (node (lf 5624718865319612440) (lf 32241644572) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 58043085) (lf 8883528656810038) (lf 58043085) (lf 58043085)) (node (lf 213279) (lf 8596275604768780) (lf 213279) (lf 213279))))) (node (node (node (node (lf 75403) (lf 219437) (lf 16786373242892) (lf 75403)) (node (lf 30783394469) (lf 8455126335372304) (lf 30783394469) (lf 30783394469)) (node (lf 8202770973) (lf 27681922076) (lf 8202770973) (lf 8202770973)) (node (lf 120551) (lf 8458293873776704) (lf 120551) (lf 120551))) (node (node (lf 71179) (lf 207763) (lf 11704337454116) (lf 71179)) (node (lf 5372023466279846922) (lf 8739899849088016) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 33341) (lf 8881051534403614) (lf 33341) (lf 33341)) (node (lf 120427) (lf 14525347691532) (lf 120427) (lf 120427))) (node (node (lf 74257) (lf 26222821404) (lf 8386135469876266) (lf 74257)) (node (lf 16380782791822) (lf 6415945641256984) (lf 16380782791822) (lf 16380782791822)) (node (lf 20747787) (lf 12392606492716) (lf 20747787) (lf 20747787)) (node (lf 8813030826419378) (lf 14526160865322) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7656974857) (lf 33337176122) (lf 7656974857) (lf 7656974857)) (node (lf 24340417173) (lf 17339889242140) (lf 24340417173) (lf 24340417173)) (node (lf 8600134121530516) (lf 14179599162414) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34021423805) (lf 6696456399899656) (lf 34021423805) (lf 34021423805)))) (node (node (node (lf 43324037) (lf 201017) (lf 12938336296974) (lf 43324037)) (node (lf 23532490375) (lf 6345026066995216) (lf 23532490375) (lf 23532490375)) (node (lf 34006723245) (lf 8878027877404702) (lf 34006723245) (lf 34006723245)) (node (lf 61196997) (lf 17069306867784) (lf 61196997) (lf 61196997))) (node (node (lf 72205) (lf 207221) (lf 12941289091108) (lf 72205)) (node (lf 6588484109) (lf 12527360030744) (lf 6588484109) (lf 6588484109)) (node (lf 100933) (lf 8878304097490984) (lf 100933) (lf 100933)) (node (lf 63294157) (lf 15972886433806) (lf 63294157) (lf 63294157))) (node (node (lf 14313150027912) (lf 26213905438) (lf 16791473513520) (lf 14313150027912)) (node (lf 15183667753) (lf 16513104901144) (lf 15183667753) (lf 15183667753)) (node (lf 28105345677) (lf 17340426122284) (lf 28105345677) (lf 28105345677)) (node (lf 34022484693) (lf 29981968432) (lf 34022484693) (lf 34022484693))) (node (node (lf 15480331) (lf 17344739735628) (lf 15480331) (lf 15480331)) (node (lf 8470687271) (lf 14591904996380) (lf 8470687271) (lf 8470687271)) (node (lf 126663) (lf 24192250932) (lf 126663) (lf 126663)) (node (lf 199555) (lf 12937530994696) (lf 199555) (lf 199555)))) (node (node (node (lf 43848327) (lf 198981) (lf 11427309964308) (lf 43848327)) (node (lf 7663276583) (lf 12388848396304) (lf 7663276583) (lf 7663276583)) (node (lf 8471211567) (lf 11978428406814) (lf 8471211567) (lf 8471211567)) (node (lf 64869095) (lf 8883536441438320) (lf 64869095) (lf 64869095))) (node (node (lf 14038137640068) (lf 13421542128656) (lf 8385585177187366) (lf 14038137640068)) (node (lf 8468586027) (lf 8877339877325848) (lf 8468586027) (lf 8468586027)) (node (lf 8036632797480068) (lf 8456778824051752) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 17075330639) (lf 15348377084964) (lf 17075330639) (lf 17075330639))) (node (node (lf 11422413333) (lf 26216561704) (lf 16798721298480) (lf 11422413333)) (node (lf 32662973107) (lf 8458425944022040) (lf 32662973107) (lf 32662973107)) (node (lf 8389164252632206) (lf 14591647590444) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65400503) (lf 32002333752) (lf 65400503) (lf 65400503))) (node (node (lf 15281266961550) (lf 6132545443344400) (lf 15281266961550) (lf 15281266961550)) (node (lf 7664855593) (lf 24442858524) (lf 7664855593) (lf 7664855593)) (node (lf 113355) (lf 13218583966774) (lf 113355) (lf 113355)) (node (lf 203021) (lf 10189285632012) (lf 203021) (lf 203021)))) (node (node (node (lf 22720877191) (lf 218447) (lf 27956113428) (lf 22720877191)) (node (lf 22726658697) (lf 17061789070352) (lf 22726658697) (lf 22726658697)) (node (lf 25819966622) (lf 17338547074078) (lf 25819966622) (lf 25819966622)) (node (lf 33483510503) (lf 29985148936) (lf 33483510503) (lf 33483510503))) (node (node (lf 27821153927) (lf 13423691717656) (lf 8175715893671974) (lf 27821153927)) (node (lf 14914706959) (lf 7189452077160472) (lf 14914706959) (lf 14914706959)) (node (lf 31325523593) (lf 8740315387177000) (lf 31325523593) (lf 31325523593)) (node (lf 16524812852398) (lf 15349719791654) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 14592728181380) (lf 14594748753972) (lf 6909218880781372) (lf 14592728181380)) (node (lf 15717393941) (lf 12528165338140) (lf 15717393941) (lf 15717393941)) (node (lf 16520780026000) (lf 8456779629358126) (lf 16520780026000) (lf 16520780026000)) (node (lf 33484296408) (lf 6624300948789256) (lf 33484296408) (lf 33484296408))) (node (node (lf 33297) (lf 12526286288912) (lf 33297) (lf 33297)) (node (lf 16524801579) (lf 13769684058140) (lf 16524801579) (lf 16524801579)) (node (lf 114383) (lf 16518473613370) (lf 114383) (lf 114383)) (node (lf 199973) (lf 11701116228620) (lf 199973) (lf 199973)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c9f9e3e18a8e455a3dd1d8d0be0b39f9e2a381cd0b3c96e31a8b22266419b15782ca7c59f6e15a9f5a354819a7ea874e90785550b2c0921d28459066ce421579f6e15a9f5a354a35e06184aa8f59cfa73f82b20b2845a1cc9f7a7e082961d89f9e2a28a5629c85563cc813e05a8da27c28e06092838e06682ce3eea3b23e189de34791567e88eda33d42cf0b3819a3f491863ef4a8b25c89be36ba3b62fc8b8e2cf4a732a28a722fa4c173df90561ac47630a58e32157896e31a8b22918899a295819236b8f1e1d842cb7db856a7d6855e0b241877db81861578c8e11480260229f0215aa3aa7d6486746390551f8c9161fd8865061c1867e0476339782ce3e6917d061c1867e2a3c67eaa3c27c087e23028c1631a9f9e8e4a4261649f5a90e814614f90263df8fb63e49f161cf8f221d84f937c081467e29f6e0e680623e447e30619f8a8f19faa3c887e13e4c26206547e3323a3c27c09f6e0619f8a24ba3c67eaa3d61d88fda1f88456164873e7d6a43a7c5840a051839a018886e42990aa42b8f7e3e38f9240991763f0853e0688c262958e5e2c78b227e7a46725c89bd3f6e3c27c09f6e0619f8a24ba3c67eaa3d602680927e79f160e68b2221b90aa3e391763b58e611d8cc8e061a3c67de8fda1f8844e02487613f6c40e7db81867e2892e8f585927d6a43a3f664470338b89431d0c68f6d16645e63c302285aa1f84fdb1fea3ee8f088691f8cc8e11441878f19faa7db9cfa911874a7c59f82061808a16884528e48c827e79fa22c884f23b699723f69979061c5a60618c8e91047df11482cb0098555061df02169a3927e7a3c67ea8c6a911874a7c5806225b8b228f587327de9f82918899a0a58e327db9f5a90e8c8e11480228f68f7e3f3904645b82ca0b38e5a06187e21f786818f6c146911874a7c587327de82968f19faa38c840e7e0a3d67db9026415a3da14f86b28f38d421dc9f967e99f42333862212764630a58e3210390be4318f7e3e490563f5917a1ac8e5a1f382c9911cc8e169844d8f1e3c6164a445917c0c6127645b3eea4574649049914c5b67db85d2173a44f7e99f0a912c16a37f64478f18c96910c45290fc0268ea63c7325a3d67db9f5a102a43a90f844e11487561d0874e0229f167e09f7a7e29f0224b87fa8f1643f7d68c961699f8a90f87fa7de87428df802a115643f16a9f021699f8a90e9f5a102a3d67dba4421d5a43e7c5643b7d69f6e34e85c290e80c67c2644316a9f021699f8a7d6840a325a3d67db845600880927c5a43a90fe3c624b9f8190edf5a7db85b634e85c61278cce7e964371fea3e190cd18e404642f157a42b323844d909c09a3268455406cf8e40664230228459907c55e906c026905cc8e11663d78f59f7a1b69f821b786e61ba9f8a7c59faa0248c96904c5a6116640f024a40b3258459901c9361a14d4b3528d4e2fa64032659f9d8fbe3ee7db63ff41286863818e0e7e9a3fb3518df18fddf5a8fd9f6d8f5e3d67c586da8e663f734e85be1e79f958e6c2a61b180928e663f3404918e41163e73258e36116802a1b363d78f5a3e67e063ef8f6a3eb16a9f018f9c7068f8c5a67e263df8ed89de33d63d77e087168f59fa98f6c14615a85358f5c6da8de63d346490298f3c7f62009f7a1cc9f89418cf9241863cb1548d5e7e963c70e6814615d886614da3c38e990a58efd18e41e63bb1cc9f758edc9720268c9a26d63b32c78b227e7a3af25c809a32689b98eacd521554fdb2e48b413e6cf9a3f663a746390258e8d01646490598e7c40e00480a21ac876a128639b0be82ea0c68b960d8639700486b13f1d13e3f163930268c9a114638f02281b98e2c7727e0638746190018e0cd6205d85558dfce361b4637b3258e361b4802a1165f9b7c29fa605a8d5e1545f771b186ca00a8c361165f6b140874e7e89faa3838c5e3288ce936acdaa30c8db108dc40a02b85e611c423308c803208d5f5f38d87423a65f5702a8ca611c5f3f7cf9f567da85ee7dd5f5717185be7e65f3f7d29f5e1769f557cbdf3e7cb9f4a1729f557cfe37a7cf85be7cc637b17885ba7da6377146850e3208d25377cc563778da58dccb562d4816605b8be98dac16a79fcd521565e7b3338d463805a2315987fa68850db45a90d934edf427db85ba7d64d3734e8c2e34d4a0b2ffa36927eca0a27e8b89750de7e79e8b8974fdd3e7508b898dbc90677451b78d683c228bc3860124a2328b8b5a2884d5b25c8b3232489bd355cd5a3558be943fcb9e0d84cfb466910933dccfa3018cf5298ca362984fa346d8a9a3e890fd2b2cbfe2718a422b28ab98dac9c62b063677cc9f621339f7137fcd5e1564dfb37f8c3e37e63632e883610d9c37220d88110d4c3662d883518d7c172155635b0c783820f0635718984a58d4cd6e3648c558d3cd723658c558d2c69e1e643470c182be0d163474c08c558d0df160ce9f818cfc15a0588be98cecc328cdc092116633310285ee1fd85398cbc2a61b3632b1008425) (ReplayFast.packedGroup 6 0x34e819a12a9046429868221b823e0e681ba7c0421790e8c1e8e29f7a085947a0098db234e9f42066818612a9f6e7e0851a320845a1cf87321d09f167e29faa24ba4624098f7e41190a645b868290e8c0632b9fa61f89f0a0929f028f58a8a3c88e5d21bdf6e24b819a8f58f2221b47e336c9f5a066a3d67db815618a9f027e5839a1f8643b8e29f7a0098216061851a320845a1cc8db206684aa91890263df8fb61cf9f1690e9f427d682367c281563e4646390e947a04f8db234e9f427d6840a066818612a853614fa3ce3068d427e58236914dfa618a9f0990ee38a7de821604f802636c8d3a7d6840a066a3d640490163df8f863ed916e40a853e3028c26323845a1cf87321d09f167e29faa3c88f922a28e5d8e2c21604f8db234e9f427d6840a066a3d68e290163e1902a416853614f87fa3099f8a32382ca7c59f820a587721ac638b04fa39636c8d3a8e2639736c8d3a7d09f5a102819a06184aa8f58c1a307853e40a902e3e18f8e7e09016417a395085cdb234e9f427d6840a06184aa8f582167dea3ca40a902e3e18f8e405905e90e8c1e7e0a3971dca39611a643b36c8d3a0859f7a8f2902a3e190168e2df427d6840a06184aa8e2846d8f2cdb27d6840a90da3ed085c2161699f8a061843251e813e00f8db234e9f427d6840a12a85aa7c0a4520618db27d6840a06684aa7db90124058f7e3e1904640aa3ee14f87f63509f967e9862a7e09f0a24ba439085c5a67e2947a04f8db234e9f427d6840a066818612a9f6e3068c9e32b853e7e990263df9f82411892e1a1868238185aa3519f020929f0a0858ded8e6c18610c86c551edf82061947a10c8db234e9f5a8f5a39a7dea3e21fe9add8e6c18651e843204f803e36c8d3a7d09f5a102819a12aa39a1699f8a1b186d21da8c4211b90124058f7e3e1904640aa3ca14f8d427e9645311b876a1b1639b061947a10c813e00f8db234e9f5a102819a306853e4098f7e41e9f6e1b1a39a1da894206184aa8f5a44b8d087e58f2c03e066818612a9f6e24ba3c71a18e061b4a3a33128df17e6c73e8e29f7951ecdb234e9479688c6b28e8846951eda227c2819a7db82560a29479688cdb27d6819a8f59a1a7db81567c09f9a7e29a227de873e7c5839a5d15f9b061819a8f59a1a10f82ca7c5838e5d14db306184aa8f59f6e7e085928f1843e36c892e2479f8a7e582ca1d387327c59faa7de829638c840e7e69f4291487721ac905a3e1901611b846a32b80ae7e99f0a185a4497e6df827db8db22479f961648606697cd521534db3164819a7db8db27e59f9a7d08606697815e05a9f020a09f0a092947a1779fa6357854d697cdb27e59f9a7d086066975f9b164a3aa7e09f9a1dc9f7a914876a1018592066818612a9f6e00f815e05a86d67c09f0a312824a15386828fc8fc17e6cdb27e585920669f6e906815e05a9f020a09f0a09285ce51e948a23a9481697c5921524db31649f8206184aa7dba46a3df901236c9f4210185ca1df876211b846a32b80ae7e64db391b8db2697815e05aa471697c59206681867dba476697a46211ea3c991dc1861409fa21649f6e3839fa6354860e154646368a847a6974db391b85927e0876a1db9f7a918a47636ca47191dc60a031855230f84a591cdf0206185027e885920669f6e7c28282175824a51e94921838e0e7e964638f187327e2873e7c5819a7db813e057816a9189f027c2904a09280620e68f863ee819591be46a3df90121649f82066818612a9f6e906815e05a9f020a09f0a09285d651e87627d085021838e298f2c5da8f2646b411a41a918c19a06184aa7db815e05a9f027c285d690ec24a1a0641f1768685906c5928ea63c7164a3c6320a43e11663df7c0819a8f59f6e7c28282092947d8f1e3c6164819a061a3d67db9fa2146860e7e98e0e38a9a458f1c59273e9f6b354855173ec59290654a310187721ab4fc316d876202b9f963f0847145fd01246390461a051773238da145cdf028f59f6e7c2828209285ce52850ab10185b611b84721e280ae7e586127c2419b323855e7db819a7e285821598fdb7c08db27d64fc332b86167e94db3057a3a91d8c5b6101877e11b846a32b80ae7e9861a7c242cf3838ce9066c55e0b29f16066804e018806e7c09f9e2a381ce08f8db1066c55e0b29f168f5819a7c0808a116874e1cc9faa7de9f822a2876236c8a562a39f9e31aa4620b34db30b29f16022845a1d39faa2a29cfa73f81ca05781567d69f0a3f48db23818fc13f4cf423cca33d3f0c74e7ea87327de8e327e0818612aa3d67db8dae3519fa63f09fa21468c5e3b68e5a7da917246491553f0df6e170818612a85027d08cae25182363e6e3f21a44763157819a7c0808a1169f821cc9f7a1d39faa0b29f167db823e19d876229581c2055899b0959f091d8c08a2a2829638c840e061a3d61d8899a3df9fa241585021ac87727d04a8b2c78b227e78a7325c89bf2a389bd266ceda3178e3206184aa8f5a46239682ce)) (q (ReplayFast.packedGroup 6 0x8ee50a706182161409fa27e0819a12a9f6e24b85323e487427ea8c5e3b6843e7e5879e1198fb67e98e0e1a18cea416d04e3eed1864564fb7085879e11981867e085027e89faa3b6819a1888cce68b84a600d86d638e8eed119c21636c9f5a1199f6d10fc53236c9f5a7db85be8f3843d3e4c5327db8db27d69f7a1fe843e308c5be3089f9510fc18614c843e7db82167e0892e1409fa236c9f5a102819a12aa3d614e90263df9046429868621a8e063838f1e7e98d463684c230858db27d69f6e16d85c61709fa67c28cce03184a61e9819a4b28216333818610f85027e89f823518c563b79a7a39b8eed1f8c2167db81861408e167e8453336c9f5a066a3d614c9f7a1fe9a3d14cdf6e06182167e0892e36c9f5a102819a8f587e27e585be1fd9a1a14e847a409a3e63df9faa42985311f8c21636c9f5a066a3d67db87e21e7846717185c27e99f0a0a4ccce031a355085cdb234e9f427d6840a066818612aa3d67e0851a32082920859f7a1dc846e4058f8640a905a1199f8a1fe94a23098539119e3ca36c9f5a102819a8f582ca7c582961ac8c2638c853e7ea81461d3a4227c042170a49f8236c8d3a7d09f5a102818612a82167e5877e11b90163e1902a119a3ee1fda3e1119c18612a8db27d6840a7d08d3a0a49f820859f961df846e4048f7e4299f6e247819a8f584661cc87428f39f8a7ea85333c88869119c18612a9f827d082167e5877e8f59f6e2478db27d6840a34e829211b90123df907a1fa8ece06690461a18e064058f8640a90be1468c824b09a1a1168632013808a026809232e9f027e79f168dd8146277853e302a37a2658b227ea4217061851a3209f8236c8d3a066a3d67db8466085853224b9f8a1cc9a1a116862a022a3dd14cc46636c8d3a066a3d61f8874214c47e33089a4114cdcfe061851a320821632e8d46386846636885323698bf68f5819a36c8d3a1f88f4514ccbde3c48c5637c8dee25d862a2ae421711982920619f820858db234e9f427d6819a12aa3d67db9fa635085321f88f8a3df8fb6411868208f8fba3e49a413eedfa67db8db234e9f82061846614c819a12a9f5a7d082923508f8a3df90461a0823e3eda3d61f882163088f9310e873e7c581ba3e44f8b10290124098472397c00e14f4c2368688ea7dd47e31cca3ba68688ea69045332519f6d119c2927e08db234e9f427d6840a066818612a9f6e1199fa6350853211c800e14f90263df90462508db20618d3a06684aa7db868216a82627c0453336c9f5a7e98d42102819a4058f8640a9479119c18610c82921469f8236c8d3a7d09f5a10284aa8f59f6e32e84661da846e4048f7e41185327c285a616a9f8a7c091720a0892e09288ea53045331da818610c8db234e819a12a9f6e18a8e5e25080368f1446736c8d3a7d6840a119a3ee1f8853268847e3061843236c8d3a1b182a67c5851a32e9f8206684aa7db85a616a8e1a7e29f02018892e0e687e21a0a45a0654a8b4648fb91f8df6e09298867c24467061851a32e84320a49f8236c8d3a7d09f5a06684aa7db902640a8f7e3e1904640582367c285a67e2892e1a18e0662142937e08db234e9f427d6840a7db8c1a30887e22a2876a1dc84667de9a22409902e3df8f8e4118f8a687892e7e285a28e69f020a482a6051801e0189f15688cdb27d6840a066947b51e853d687df827d08a8a1df9f961dc9f7a1da81861f8843232b9fa63278db234e819a12a9f6e1a18682381899a621c62a37c8c4a1b24a8b1f88db27d68a8a51ec1468fa4a8b06187e210c84367d08cae7e98c9e3088c1a3019f820858db234e9f5a102819a12aa3d67dba39614f9f7a409902a3df8f86411907a42f901611a800202880ae7c28e5e7e5891e2a286861fa87e67c58e063b383320a982f68dd804a2c789de25ca401397c21636c8d3a066818612aa3d67db862a6b689421a09ae208f88ee0894a8b0ac8db234e9f5a102818612a819a306853e4098f7e41e9f828f59f6e247a4491f8df4232b9fa63278c223068c06061851a3209f8236c8d3a7d6840a06684aa8f59f6e1f8804e022809a024843a7c0a3de7e79f16686814618aa39614f9f967de9026247877e3df904641e90be1a187ea3818ece8dd89de2658b1e2c89f5e7ea47e330781861468c8236c8d3a7d09f5a10284aa8f5845a1f88a8a7e287320b29f7a7c5a3960a5800e6884a8b1f881861468c821169f4232b9fa63069f8236c8d3a7d6840a06684aa8f59f6e24b8a8a14e853e8f3800e0529f9611a9f0a18a90126899a1e3df88ee411907a62186820f4c3d21f94a8b7db9f8224b87e2061851a320845a7d08db234e9f5a10284aa8f5902640a8f7e3e1907a40587e611a800e8e59f7a1cfa3411f8cdb234e9f82061851a3208c1a7d08cae7e9845a1dc9f7a1cc9f8a7db892e1df9f967d6840a06687e23df902614f814a7c2862a2599a2521bcbf63d147e37db9f82061851a320845a7d087727de87327e2892e1d09faa7e69f160858db2) (ReplayFast.packedGroup 6 0x7e0801a7c99f6e13580ce1438fda3098d3a6579a4226f894279f85b20559f8a4a990064598fd602880124b082a60218049309c99a8da9f09266c0ce7d09a423f689be3fe918e4049f820069f267db84d610085ce40a80ae7d6847232b9fa637f815e7c089468e540cf6908fda26f9006459917a3ff91924558ffa46390267db9f820069f261009cfe2669f961e78efe68e90be4159ae21569f0a7d6814a68b853e7e98c0a3068c2633384a6126a35600d80ce1478df61b58c762ae8e362909faa3678f1e68f5a3b2669f966908fda26f8ffa46390260069f261008606188861e68e9f596b8c0c66b6851e1254fdb3f69f6d266df827db891e6b885b62669f5a1829f0a8e5a3b38e69f018e5da427e0801a7c99f6e135a3958e6cd52057859e155499b6b885b67e09f6e2479a420069f26135856226f8ffe464904a1a186828e68626266639b8ec9f6d6b8df827db891e690801a7c984d66b89f5a15885be26f8ffe464904a1a1a39a8ecce127e9639b3339f6e6b89f5a16f9f82247801a7c985621359a4226f8ffe464904a1a18e068fe5e7f657998621c99916b8df827db891e690801a7c984d66b8a36a7c29e7e0579f028e5c57e09289be1a0a38b9158ffd6b8df6e17685d69135adb3319ad93e7cf3a3218dad26fc9be7e29f820069f267db84d66b88f9d26fdf820069f267db84d61c089bd8d5df820069f267db84d63818e1a7e88ede33a63433338df18ccc1722fa41cf3218f45071c1c600981cd7e6c2ee0cc87ed7d7cba20d74f9f0069f2610084221078c6e3e79fa96b8c01a7c984021ce87367ea9f1631b806a10a5adb03184a5690df820069f261c387127c598867ea5a3f3b58e553e2cd423e25a3b7e99f0a68bcd4217c814a14f49bf0069f2610089bd40ac0ae179840240a84723018c1a108947a530502b1009012405918e4648ffa40a842230294c126fcf9210789be7ea50af45990ad688c3ea5615a1f0fa956d686ccba37c58870a987468df54c305285e614f4f8b17a8cae3e252c30069f267c5806a7e087028d092c151ee3a63fe50cb44f90c94b2e4323fe4a930728a7729d8a922fa52c30e482c5460d6fa0f5957945cc2a602182e9273c9ce012515b25b8b2226551531008562052853640b9186400842d3dfc5c20528f7d42fcc3e31284a600d86d5429cd428cc4eff16d8efe415c03200f84a631086d53bfc5b641584a600d80c61b59f0a31285c23bf505716d8c3e333855a7e985c67d64fdb0069f263edc55e15f85623f64f9f0069f26013807201a9f9e7c58b320a982f926fcc860069f26013807201a80667e79f167c089722cc89bd3e4c40231b871e1084f8f050824a0654f870069f2615785621559f593dfc40215885353bfc55a7d64db37db87e31359f81119ce1a34b443f0069f26085c6e27e0419b03384a1061c096356401b7db818612a819a36c9f5a10282161409f827e8801a10f84667e2892e1f89f961fda3ee409902a3df8f8641186861a08e0e7e98cce16a9f020929f0a189a3fd1f8c01a1f8a3e9308ce361b247e37db81860859f821199f8a24b843e1409fa236c9f5a06684aa0518c224098f7e41187e1308c43e061801a10c821636c9f5a102819a8f2853e7de8d421e786c61b29fa600d8c42305c6221294467169801910fc01a36c9f5a119a3f67dea43610f8db27d69f6e16f9f96061846600684328f59b6e23b98c214bc3ce5e5443f7db89427e0401b0858db27d6819a8f5801a3509fa6323843e116808a8f78626686852e68f443f0068db27d69f6e10f852e308443f0858db27d6801a3509fa630681861409fa27e0819a10f9f8a1cc874e7de9faa3058eda1db8efd1f8ce161a145333e7918110fdf6e7e0892e085801a3068c0a06185027e89f8206684aa7db8e161a1904e3e38ede4568ce9006c18608585027e8801a3289fa61f89f8a14c8f9210f87423ed9f951f8c18608585027e8801a3289fa6066a3d61f8905668686264b250571f88db27d69f6e16f84665309f951f8c01a3078c0606182161409fa27e08db27d6840a12aa3d61cc874a1d39f7a7c59faa0a58eda42984661da87e21ac90563df915245b917233d50a706182167e085027e8874e7ea8eda1cc9f7a0068ca27e9819a4298eff7e5862268b8eef3bb8b5e3bf50a70619f8236c9f5a102819a12aa3d67db891e8f3876e14e87ea8ef9025006cdb27d69f6e4299f8a42f9f9616f92c21cc801a7de52c306182167e09f6e42f9f9636c9f5a16f819a8f59a1a11e9a3a1db9f767de50bf4299f8a08590be7de947a119876a5308c1736c9f5a102a3d61d2874e7c59faa0a58e3230592c1530c2161e881861409fa27e0819a8f58ede3239a4a0b2a3628d095ed51ec2164299f8a42f9f7a066a3d60069a1a18792cb8f7808a905401b06182161409fa236c9f5a102819a1d2874e7c59faa38c8c5e4b08f7e409914614f801a30a52c306182167e085027e88eda31784aa8f5915245b8cf245cce5a277a3b142fc79e))) (q (q (ReplayFast.packedGroup 6 0x3afa3623be8c263bc80fa0428cfe3a08e7e27682fa2c68b892cdda6e6a78b363c392ce6958eae8818aea6a28a368ef9a263748fa33e88f518efc31230082020ec83820e19ae20d5a3b30f48279881da5669b9a9e2cd831230092ce356a39668988fa11883be88181f612563970c48c02080828a0ec80fa042838228b63670c48c0208183b20e083866b8a3618d5c3ce624606f81b9a9d3a5cb963a5634b2a790f643362cf06c80492cacb0a2ca606f3d69a952cdc3122cd5fab28d8a652cdcc0222488ce0ef820268949a32cd907e2688da5659c9c227c52c32e492c13e5cefa3308b89007c01e44f8f953a5ce966595fa731d8c552cfcb0e2fc8b3d7e8cb9e046828e0a28156072808e0218a1e2e08355445d14244550f746990f519ec67e19e94914b0cb0e4b05f9f2c282c23928b2d41fcb0e41f47632c387617e5cb622e18ef17e0cbea3598d862945f7b3ae8cfe3ba5f5b86ca06e17ca1d17d0c3ea5225f177c58ef14b0ce7e4b059672c38bf26595f0b0c48c020ec83620d681ea7c25f2787384fa8d95f1735e8d664685f0b0b59ae1410d16a41055fb0f995f91ebca422fa47ab1ea8b861eb5f032e5835979fc11a43f5ae304280fa0125a430dd9a3b1e69983204997f41b997b466909165dc076070511b469911a2d34b3f2e58b3d43ed16a43e59733a58bf23d14ea73a987c68d2596f21d8965356d9823568f5a65e596b1a78365659c2e62cf59638cf80495c6cade2b055c73af8ef1356cd5a57183e65c6595f320844d4a8cc0223b92a202d83bd4a8cc0223b8db21f883820124d5b4a88d5a65f52a33d59981356cd5a2e88ef23ad8eee32f8d5a3bb99824a88f5e65d986b343944f3598c554b0cbf22cf52a70828ac92f9cbe63d150734629071468ceba3ad8c5545ec0860ba910f00f81c9442c5f28aa50b32c38bee2cf50ab2c38b3d41fc99e2cd50272c38b3504ec2a61b1413704d802204e446732e8c761194e8b39b8e8a3154d5b3569981404c69e8b350032e88359397c7c21e64db330088ee0ca83b5309cba23094d5b5c68d5a5c68db20fb996d36cd71a397997236c8ba24a88c020c4835a0d882e20b683ea51380fa0128fdb0e181ea0ec4e5f65a971a40499623c38e5e39082c240091424278fda61a895a22488ee0d9869e65950133a08f5665f50032c291162cb4ff72e68d163be4fdf46991a13f6c3ce5c64e5f397997239f8e8e2234fc32718a293efc69e1cb4fb727d8f8b4428f8746690d1397d71a2c28e423978b2e3e28db1397cf8639799825c68b1e44191a642383ce61a83e65718ba20c4971a207835a0d8875201e99620be82a20ed889223b996a65983723c3869e2044f8b0ac82ba5718d3b2e88d393e1d71a3008db13e0d18a4434eff46691a9397d96e0fb971936cc3ce61a4d5b0f995c534ec3120d64c270c68359304ce6639e8c5526fd1423fd499b3a388e72e48ef11f8c3860ed442701c84251d8cbee2678b391a8ccd63348b89066ccd6066459730f843f02f849d033c01a7c99f6e3ed80cd0f4c08607242174508fdd033c43e1a885967db82167e585b60339f7a0069f267e0876e135891e1d88ffa3ff918e46490b241f83d2239443f033843e7de46a37db82167e589261a89f811e2cc7634a46a37db85b60339f7a0069f261b884d61a0a38a1d845977db801a7c987e27db80ce7de86a27c0801a7c9857e2669f6e0859f960339f7a2009f5a165860a7c286a27c0824a050801a7c9806615f860e7e987f27e285b63ff900246491864128fbe1a2819e3818e0e2958d521669fa231d8da51a8c2167e580ce7de88028e69f59165c2167e580ce7de88027d69f6e16d801a7c984027d0878a12b85967c2861a7e98cae11b90124638ffa8ec801a7c9857e26f45977db801a7c99f4212b80ce7de82167e5878a1fc9f8a2009f5a16d840207480ae18f846a3579012405918e4648ffa3e08c261d886a21659f0201981421098c12007459705785961554c270069f2615f8f860579f0126fdf820339f7a0069f261b884b21d84217085801a36c9f25085c0ce7de801a7c984020859f4218186221879f6e7d69fa67c2856268b902e461900226642170339f7a0069f26309821626f9f5a0069f261d8902a3fe9f0a463862a3e29fa5309c9be7d6801a7c985627db49bf0339f7a0069f261859f6e7e98cae42a90124638ffa26f857e8ec49bf0339f7a0069f26266c2161d8c01a7c984021078422013807201a806631b9f9e7c59f027ea8a8e35640cf0069f261009f827db84d66908fda26f8ffa46390120339f4226687627e58c267d686123f09f09309c7627e5899a0339f426908fda26f8ffa4639f820069f267db84d63e2902a914476326685b60339f426908fda26f8ffa46390264049f820069f267db84d6100877e1d8846e11a9f5a3068e5d266c0ce7d08fda69089be3fe918e7e0801a7c99f6e1358c267d68f8a7e98d3a3ff9192412901210089421a18e06351899a11c8c9e37c499b2669f0a) (ReplayFast.packedGroup 6 0x957d66e1a79681457cfb2457655b2ab8af92a8ca362a86557192a019954c2020ee654f1a788c26608ea5952c8f208083bd951c8f20ef50db27090d93a9c30a3a951274289125950cc4a369653f2948be92c9c9822c94ea72308ea51cbd06a1cb623380a857288c653b186854993ed06a93e65373478aee28865333d98f5a70a61433d69b1d7f4dfd294ca14288685867fd6533158857e15ea001850c56e15ca0197f4dfd28579fd615da1357f4e5327f48582850653315a85667f8652f158857e803652b8aba02a15da23162ae52a62a88e223398d962ad8aa2349af594ae52a23188de62b652b23588be2369901949c09691965230828289947ccc232f8b89946e51a2ae4fbf20c8fbd946c62a2ad65173dc994d944cd8636281c1943cc8e16a8459942c2060ec65073dc8f5a6eb6503300890993fc9822ca51171679f6941ad11641a64fb20e8fbd65fc3061a788c63ab9a5665f87998f4e3d241264f73af8ff593cccfe3bb42ff3fa909d0bcc2fe00a82f193bcb9a3458a1993accc612964e72ba8281938c02604a64df23a89556abc2222b1517735491756aadaae3d69aa9936c08291964d725e8be9934cf566b464cf260a309932cc868f1cd46315513744d90ca2644df71898df58cecd223be606f42a90260b89f4332289b5084c38608483b16a7c9da2e24b272c991134448a696a6ca624448b256a5cd8635e89b5624c15606e57572718ab557ec31a0d8548b2ea8a654b3d8927d09a9e6a697568f1a06e57e92ce346a4ae92e8eee3ae8c120faa33a6a59489931ca3644a5f4357e97568f183520459f41930c08e26c64bf2e8a3ee92b64bb3469a2592dcc9226e64b32e89f152a6c9c22a664af2e8a4ab3468ef96a5c1161475a933468eed086cc8a26e420f083821a01258936a498923dc9a95929c1160d45893624948a0fa9755624d5fa2e8a4a662483125d5a4a28f164a70f39755928c1160d84d133448c55326cc9a919649f2e18361926c3120d864972718af9924cd46369648f02f85113edc9823ed8b29922c08e26d64870af8e4e2cb6483020812991fca6643b8fe591ec0b604a647700d82e93fcd0fa3fc64732a181c191bca2691acb7e3be646302181b9916cec21af8e3d915e33e07050db2d390da27c5f573158a4a3758ab53e2c03e0ba49f727d8f8a2c943230c89f55355c076070803204a4ab33558ab229464532718ab9827c1da827644f7dea3eb4628f458f9ca462a551572708a9d44cccea44c91558efc08226c516305581c90cbc32e458636f3cc8be9444d0ee444632b260a3be2ca5f571ae82ad61ace423c9571b8caa38a1a555fb57e9755530c31e0ab401f00791354a8cc7e26d51b705781c9469cd5e155519b0268c9a1164a9b28d8a99464ca422ae518f3af84a5461cc7e26b516b3af8ef5459c07a0208b39030c0c22e249ab26a9025458c322012515333f9869453cb968f949a32c389a1377cd46377514b0ca92a1451c5c2454514330091b51c8cc028db467b1c8a3e9198c66219e513f2ff9719109cc72109513b10194c142ec4d27d5446b10184691acc40e1ac46af10386ad1adc40e1ad4473101847111bc40611b453f102853d14dc40a14d453b1028539264c96e264499725b8995108c402108442f100842d2cbcb0a2cb4b272c28b2510ac40210a441f100841d02cd0ba02c50a342e90a144bd14244b511f450911d3fad1423fa4faf4618fad420d18642051334649131430d1924304fff4648ffd43bd16a43b51234669121439d19a4395067466906544ad1a644a508f469908d42dd0b64584fb344f8fb1421d1664214fd74598fd530ad18e30a4fcb4638fc930ad14630a51374538c2944cd14a30a4bb344e8bb144bd1362ec512b44b8bb1448d1322ec4b4f4488b4d449d12a2d3511f4498b4d3e9d11e2d340b33e980b1912cca611dc40611d507f2e38bee41f643b0c483b569bcba269b47e330087e168bc40a68b637b1d0a37926bc97226b49bb25c89b938fcb1638f42af2c682ad2d1cb0e2d14b3b2c38b392d0cb0e2d04a5325e8a5126cc97226c49b725c89b52aecbfe2ae49db25d89d92afcbfe2af4ab72ff8ab52b0cbfe2b04ac72ff8ac590dc31a8d843bf30083bd0eccc020ec43b730083b58d6cc028d664030c383550f0cc020f063ff2e68d163ba43bb30083b98fec07604963f732f8d318fbcb860d663eb1c5872685f63e70d683620b69ae13f6cc023f663e327f8b898f7c11a8f5c31243f50f345090f13e1c9c229889ee3e190e58f3cc8234b63c72cda3c58f2c31a0d763c76a69a9f3d59a9d8efcf8a27a636707a81f60126357252a281462cf163c48c55435d18a43562073868eed6a3cc563048eb63ba544f35e944d6a2ce827c54b370fb8b35417d1864174b372cd95f96a1cebe424ce823bc4b376a78b363d79a913bfcefe4244b3781b83ea5228b368d55a6f3af8ef9695cf0e2319969689ce823bb4b370c48b36046a3612cdd2ce8d99a8e0c48c022e89a862708b36)) (q (ReplayFast.packedGroup 6 0x75650832ff8e1a37e47232ff8c0208c9d5a17090810f2d26e9a79d1e1c883ca62aa6927779db21578bfe08f9db6144851e79e826a7789d5a383814a98d66af2409dd19aad9226cfc3ce60658ab76c8bfe300823275690821709db5420cbfe30098be6cf81d652e472349ba69e74783ca420872262a9db23008bfe08c9d5a052890e157a6aa1449db679e82561709de2350a3d19aacc022ff82327569db609585c251458ab2de8b569ac83611c8d0821c88b762de8c022d5835a62a873624087b162acb7a2d583627719dce24ca6aa99b47231c8987330098a9420d08276c8c02771890276d9dd225085be6c388d262c50837779db21578bfe300890e99c85121479db679e80be7788d421718e0e1a190468e99a2e14f9d5a04f82390f2d26e9a79db2747a6ae16b9dde15783ca1449db6254861e1889d5a778814a0958e0e98d43cb76d9dce16d9dde157a6724209dc67739dde2dd8b7a3008b5661c835a1fe9dbe1d19dea3bd8eda61e946e0f29739420c332771890e1b68b7a2d5823e1a0835a413987242087fa1fb9dbe3b6874677a66af49ba6ae74766b723f9dd19abddb616b9dce771892e99b8512147847e9aaa6ae9acc27677666af3008bfe9ab8256756815608a66af4f383c750c83c650166ab04581229aa8a8677666ab2ff8af677658770f398759a9c94277166a32479dc59a7d26e1679d1d9a6cf5a52c4d5f2ff8d5e3338e019a5cbfe3578cba38066932ff8c0262099fa66a81e275682329a3c26e776668b2dd8b569a1cefa3bc8cfe3a2667f42d902199ac0b608a526f10ca67299a8b7a2d5835a49b859274a587f5cf83ce61f666b10c8b7a2d5a66a99fa6830d6a6739a083ce99c6683300a6825bc667f1d29d3a49be67e10c926e0f3a683300a67b0f995a149bc4322de8c022d583620b583ce49b83ea99e941d99fc4322de8c022d596f248983d60f6956e4fb83620b5a67b0699ae161bc3ce55b55cb61b971e0f195c999cc3d655b666b10c8b7a2d5a66a99c87fa799873e0d69d9679a839299dc33a55b667310c987330098720f397298f4e3d21a0666f300a66d99ac93610c8c0299aa66f61d83ce5cb666b2078965999ccce9176663384855e098a641997c06610766532ff8c02994665b16d8bfe30085be1759e5a760a65305a80c608e5ebb9949eba79a84de77166572e88ef91c1c7061c3a1a1994e6527a184e676d665313584f2777664f0f398952d2d6f61e5c3d655c47931e58b4a1e4664b2e68ba204c664705a860a1546643051a63537dcd463338e1e2ab8df598fe3b626d8082147663b281a3b598dcd42171868a8f4e3d214f63f38fc847165fc7c265f655323ca5510ebc3ae258659b01d826a96666335d983e6583662f1c386e685565ff3518d9d02ec0ba0d2a5fd98acb922fc8e7e40966272838c7e02089b9988cb8227f8355059c2a20598049987c32a23b83bd986ce3252866170208c7e28389b5984cd523238592369660f163a60b02281c9338d2563389241570d7160f995c156ec3e656d5597565970e0f995b9972c3ea4715f2b972a18684c84ca7ca65cb97284b21389f45972df8612da1e988ad1c20fd91f57cccbf22fda4657c6df3213784c613d9f197cce22a13a84ba7cc622b9729f1d853e16e161a029809e026899a19a158a2a5809e026159857a853602785a856e88a5feb7faa19a813857e8a95feb982a02615e9fe9982c586160a169981d4ae0fa9781980d74e0f995f197fc07a04c65fb0a986d597dc02600f82ed97cc4ba131a15d97bce1a1e265eb2a18af9979c3ea0f696f5978cede80d54cb53283ea5eb65df47483ea48d444f325844d976c08a11258a723088be62965d7158856a85c9a9a80b6137149a135974e35e2fa65cf0fa94e1040c1120408049972c4d28486137190a135971c416190a121565c3ce0f59595970e5c25fc869e0f397b1958d8ce95898e5970c3ce5f657f30f397f196fc3ce5f565bb00f82f95d2c3e65d260f75dc83e658660f3105a0ab1efa171804e01283ca17a1c5a0a983cc7121c3a0f5804e2ca83c872685c5fdb96e9fda158a01196ec57215aa15596ddffa884857e84e65b302182f996bc1920e765ab0f99235969c3ea55e5bb36ec8f566ed65a3043828d967e0563b4a04d966c15606f65970248b45964c0920268b39963c3e648c6587409a58642a658b42a90260a9a58702582e90c9cb820c98aba960ca4e01247632e387613e8c8da3e8657f021808e2ce4fa337489c228d8fa18d9e56a8d9650f31d85158d9e36628be56a0ef83ba0c98a2d07ec1ee07e804903fc10e03f80496a6c08a94350eb055822d435ccee42d900d27ac9822709a9a29890ea4358ed227a657b270a32a27a90d2439a5770e38a6195cc9d607f8ab995bc3da4ed6537047a53595ac3820c783b5959cf565ba65631a798f9953caee0a354c30e094c141ac37620e8f0a9534ea7230830a3a9837641d89be0e94fbf2cb906a3ef5f9f31997191cbdf9e0b088361a7872d) (ReplayFast.packedGroup 6 0x2ff8c0216d8c5a055823a08c80a2031823e03a833240a85ba2659e5940ade12265d082145a6711c8c00614d83ca49b86da2ff8c0226585b21c885b63168156054823a73980c616e9cdd316c5b62ff8c0a79e8c5a75985ba7574c5b17085ce77c4c0b79685c276047231578c5a7969eda7418152760814a40a823e24d86828f4904e302872140ac55e0549d8240a9e1201d8bfe30090a67bd8c661088ffa3ffa3a64128f7e1fe87f67a89eea1e788fe2438686432ce0697a9ef1429c0be141812e2849ef1054cbfe3008151316cbfe30090824299e527408c5a0549d7d316d0827b58bfe40a9e0e79e86223169ee641187f68e98f7d429cbfe31984223fe8ffe8e9904a4299ce673c90ca734902a3df9cde1fd9e7a1889cf5432cbfe4328e0637e80ce2a1826e95650cb2ff8c021a1868a245823e73d862a08c50a731984223ff904a2ff8c0231690ca42981530558151432cbfe2a18e1e09d8af9429de4a75e902a7824c5b3518bfe3338dee3818e1e1ff8685265c00614d83ca15786da1679d5273390827538c661088ffa90c8996283ca0e748860e3574a0f2ff8c02329847202880ae743816a1868239265cbfe30085b679e9d221739d0e05a899526dc92e7af499702d8239247de0e9a39d7d001dd461678005201ddfe1819ec91ffc9367b44747245891e7ab414f24d9dfd001c6da0f285367519d8e1579d0a0018ffa402a4328e990ca3ec89b6283807205387fe1d18a8620147472ff8c027929ed23509a2e429853e75e9ee204f800e62a874678248072ff8af22658e0608f86891ffc0d62ff8b722d589de2878a262a18e262be823e09b868203b80a624d9d71053c55e283807231c9d8e1ff89de383814d1ffdd0a1578c5a1ff8a8606d8805316c55e742868a08f8806265cbfe2a18af5201cbfe3009e4a73f8d4268b853e75e813e99a47ff7428bfe3008e062bc9e4a73f8d4268b853e75e813e054c26a99a414f28389de26589922c29d0a2ff8c5a3509a2e14e853e04f800e054814e62a8a66438912a20187fe7b29d7277f9cf2187826a02d822d316dce67948a127924a0f2838d4279049b700186da0238a8e32289b62778c5a38390d5001c6da107800610850d77428c8a0238a8e26d9cd63508ffa8e9853e04f81be08f868243589367b550d79858a0273f4c5b1b689de3839cd6350805a316947a1074e0f3198e0e32890d61084c5b2779d0a1b6805a107900a4038fb242d8c5a3199d573838ca233b5d0b2ff8c0216d85c617485de77c9d66031815608e4c5b3169cd77948a027924c5b277808e14f813e00380ee08f81bd283cbfe3009e427b385c668b853e4299d7604f800e7b798aa7818747031861e08e400731b8c6631c8c0e3028c5a1b6804e001800a016806a75585c614f902e4178a0e7b39da27bb87467a787fa1ad4a0f2a389b628381867bea6167424a0f7358a0e7695d8f100855e41390468e1a3a6109841e108800601a8c5a3028c6e1679d56171853d755de427639e622a38b329495d4714d83ca49b855e1b69d3a16c9e827518e06901904e8e19d1b1079d1a1085d477a09d3a1b69d56108900a3ff90ca4129d4624b9d31751cbfe1a0823e7528afe2be8a7a2778a5675180722645e8316d85d21779d229949d0d755dd1a1078ffe4128e1224e868616d9e81746cc6e7558c667538c72751805a01a9cce9a49d197a0cbfe30086861a585de08f823274345fb02b85fa62a4f93300890114dc5360f2855e1b68bfe3009d2e79c9e768509e1e3e48ffa90ca3a69af9e827a29a2e75a815608e80c60289df617a98a97a0cbfe37e8e1e7a066bf9af9e8a188862a77d902a75a66bf16d8d4268b853e75a800e18798aa77d66bb24c9e699a7c8c26c7453714da1431679d2d7a1c5b611b846a32b80ae7a2861a75a45370f2855e1b68bfe74b9e7278787f63e48ffa403a4328e990b64299e8a4208d467a18c6614d8dfa79e8e023819df63278cea178a14114dc5b614e8536306800e052847275a862677d4f931008b722dd8b7a2d584261078f92750806a7a38a8e0619d959a4cb32989668f02b84711c8e38610843cb49b9d1e9a783ca1c8908277863f371b9ddf3d59c69420ccba2ff8d463868ded1c8c72216d9db21578bfe3509dde24388727739db69a39dd24209d5a052a3d208fa691420c90e35085b62ff8c02055861e76a8cae420a3d21a0800e8fc668f36d85b62ff8c0222490a618e86328e98156031904608a823e1a05ddf1c89dde36d8bfe300863a18c8156031a68e08a66b30d080e9777c72276c9db6777861e756814a1578e12095a635777c55e1c89db636d85b62ff8c0276a863632b815623f8e121da846e90c90461a2908308f822a02d8266736472376c9dde76d90827788c022409dd21718d423d3892a1c85ddf2439db22ff9db64209de2777a6937768a863898af9777c5c6350855e2ff8c0208f81a68f48682003814a4139d5a406823a0319daa62accae11c4723157872208fa3d2052a68e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dd8b7a1ed873a4359e8d14dc5361699dd114dc00614d9eb1240de0273d88e333180be12845371359e75053c006300814e21c890214d88e23164537300814e21c8902001902a14d8c5b2dd8b7a1ad8c5a1cc87b140acc025de83ce62c48e3300853640a88e223398f140acc0264888ca70245db64783ce605414f40a814e61c800612a98b631685da17285be4b29dfa7849df213ca69678352cb17692ca99658b7053a50162ac3d6564502b053a502001814e40a8c59053c9660534f930f59711053cf9262a844661c8006300890212a8b762de87b205386be7ac84f213b9ee673d859632758af60583e65a84f932dd8b7a3e487b961cc9663e4987162ac6b60015873259814e79d41e70798f76429cf6273241e771e8f5a71c414f3008536429814e07952cb333849942bdb5e40ccf726d5486b3749c9d1fdda2e40c90ae21a87f61fe9e761e79e6549bc0c612550d77b184be78550a7435853714d90a5435cc0207998f22389c09432cf566d541d72ff8c0252b98b60759b39429cc024299b1e22e98ad429cc0222788a262f502b300987262fa69e6c24c5b12a9e767ac84be13b84f23169e013f2cf566cb4f7f7739e7212b9dfd357c07a04b4c9f33189151addeba1ad8d5e3279e691addeba12a9db677184be13b9daa1ad9cd9357c4aa12b84d61369dfa1ad9ced327c4b213884aa7ae9df61ad9ce9316c49a1258cc602f9d01302c0be1254a0f7428c09201deae79c880612f9dfd201c4aa79c9eae13b84f273c9ed61adc0be1abccc6127414379c8f227a34007001814225945fb3d58f5a683453b3d59a11051c7725c940070508a0e1d18c5a2838146050800605f855e1b685b214e860618586121ad8c9e1ab892e7739d7217e88051abddb61ab92ca9974c9f7719d6e77e85fb99792ca17e453b14e8a0d316c1423e48a0e14e87471d19e722449e692a2c47a11fa5fa3148049283cb7a2d5a66e26d83ce0f583da561a4a250149b72de8c022d597020f983ea56ca4a250c49970ff93e9247cc02247893b22e88ae22898d9247cc022479bc622798ed247cc0222588aa640453b050853a79d4917127803a31546b77b689b67a2414710ca66e30084320f783ee5bc4143169814205188720018c0276d86b6774890218a8612778a66276c46b70519db62498872051814276d86b6001a66e1669db29989de24208626144480323788c663c46b79a881e616f85da1729db27788d5e76a41e73009b0e62c88d26cb414300181462479d5a050887215786da3009db6245826220080020028062761a6a61d487361a09dea76f904e4118e324178fca1ac86b6079876a230a6b5247cb7a2d584321d2a681245c14621c80061579d5a76d814209888029a986824128a8a0658b763008b560e39d861d49dc677a8ef23b588b30f39919200cc0216d85d69ab472302a98a91abcc0224088fe181876a7a19df514fc8c2702452306783ea068414f23288ce6484147001814e0f2814614886da157a65e4028fc63fe88668e9a43201988721c8853e06586ae0e39d951abc6da1d4873679a9e8e79988021db8e321ab453f051a3a690c8bfe300823e0919d6a08c85b614f8c1a3509e8a1899df679a877e11b43cb1669e1d053c6da15780069978ffe4128872053855e300859a09883ca7968e121a285b6176890278e43cb4209e520f28e161a243cb2ff8c0216d890279e9e3a1729df1053c6da15780069978ffe412900a3f18ffa8e9806621f814622c814e16f83c9053c146157a65e3ff904a4028fc601982620538e1298d414f0518bfe7ba8d4605385b616e9e7a78048b300181461b6855e9978ffe412900a3f18ffa8e9806621f8872300890216d83cb998853e34f8262053cbfe1a2819e3818a563678c2e31d8dee3859ef5001c6da0f2800621c85ae0534723787872279d414f1579d1a3ff904a053859a74a414f74b855e2dc8b762de8c022d5814e22c9d3e24085b61a183fe1a248b316f89261a14723300a6be240453730088b622c889a640414f3849d524208e1675340070f2926e15786da2ff85360018722016841e3fe900a3ffa4328e98fb2412814e2459d524209d4e28385b637e8e1e752491749b83ca14d80061c886da157805a1078ffa90ca3a64028fb23ff904a167814d1ffc0aa11d453b24e9ec9053c05a100855e16c89963168f7e14e90821ff814e0949d7e42e9d5d053cd464208bfe1a0868a3818dee327891e42e814d1ffc55e24586821a28e0640a826e1ff49172ff8c0208f823218a902a3818e1e1a19ee22459ed140acc022ff815608a80a23518dee32784727828a86956453b2ff8c027b69e1202a846a11c876a306853a1fd9eea23f890e1a0868608f90c93dfcbfe3008f7e05580c608a823a08f862618786827b689167ba4f7f300902a7b69d820948f7e1a087fa1fd890e7a89eea1e788fd40acbfe3518cce37b8e06387868a0949d79316cbfe78c9e5a4209e5242e9df279e86221899e3a75989160948681265c0d6) (ReplayFast.packedGroup 6 0x34a922648b92564968ce2196a28e7dc84ca8735d0b25c89762e78a25740c3a273f9d022595d070f383da46e5d032e8897298a802e01180420e29d0221d82fa0d65d0325e8b122de8b863bc8f2e3cf8be973fc3d60f391ed73dcd1a1465cf321e896573bc02e0109ceb36181c94bfc9724c0a62a4bf5ce725c89760468b9e2875cdf7378f763d893ad737d35e3d69365736c97225da4ed733cc563da8f7a3d79cce4ec996e4d95cd70f3929d733cc563dc9ccd2cecb922ce5cd32e88b1225d8ebe0c68b89733cf5e3da93b23d7897200b80464eb926a98a82fa0f383e64a78d3a4875b3b48383e648f55a72e6a33951ec69e82a4baf4d389824d54a4f07c8a4e2ae4b337c69f29203cb3226e480b2038bae2024d133428d11435c16a94e4b4b56983e65bd414f001814e4358d5a3008b4a51e9cce6ce93f1733cc029795b3b0f394212d2c0064358b49283ca0e7879e8a17c9d69435cbce8e6902b40a90d678c857a76c50d715990d540ade7276d856e787414f0539029136c03206e414f136814d2d2cc022d283ce0f995a52d2cc022d244db13686b67aea4de2385b0f8e6863929cc02200c81c126dc60640a494b0238c8a29c44db001894a4b384da2f389b679c9db615ba39a78749b7001894a4b384da2f389b677385668e69db126dc00625292ce1368bce15e85628e69e31200c3da4f347473788dda31544db200894a1d1894a51e84da0f689b5200c0062528b7a2d58c8e114809220058f32ff8c02637c022009823942bd0ae62fcf5a3d79b4d62ddb2e3d69b2562cd3ba0fa956961cc3ce0f5a56d51ecb7a2d5a4a117ec5fa68552cb72f92bb3d59cc1445c15e44550bb1888519101c40642e514702f8125435c562773505f057854940dcc823e3c08a114494b252894e79a4c5b33184992f3cbce74b9d3a15e9d1d2f3cbce76d85827734c0f137857e3564bcf15f858679c4bcb3d89ad52f1c7523bc4bb74ae9ae127ac19227a491f320850a240c07e11448e314188e11fdc56a99044db30094320f3940510bcf6273143cb0f592210c8c3e656f418733384a1053c14e0619db61389ce9061c4ee1359cd9053de6a77184da73b4143284812d018c3ce5ef400b1818955001c00a259800a0538006018842e0619e760c881420f2875624743cb0508c0223f9e7212a9eba40a8c7a12486061e78d2a7879e6636287fa94c9c010c8cc02018818679d88fe0029e7210b814e001855e1b6832240a860618786221e79e1e75a9e8a79987fa1fd8f567024187018800624081860c88f8d061cbb60018062240800a05384aa1b68bc67ae902a1248606187879e1d6875e1e28e2636381860f28c5a7764bc72ed80060188902002842e0538bce2f18c021108bca1238606187891e16a817a1d182d614f80492edc0060188902002842e2dd8b7a2d587b2303873e200490330088fe2408bb50c8c00a10b80622dd8b7a2d58bca0c89eca7ac87b21cf835a767839240bc33a5614bcb002842e0018b7a2d58bca20043230538b762d5848e181861e0c88ef114fd02e4a043231108bce2f18b7a2d587560d6832214f902e01285aa05e502f0f3923d3e3c00a10b806205380061b69eba40a8902303860618786221e785b21d78c863a38f8e1d6808629c8c5a0f24f8f002875e3a09dce76f9de276c8e121fea3f24ca8d6a9a24c5b1358c7201c9eae78a9d6e7a587fa4514c0f7ac84d677446bf6048f5a60641431af81412f2cb762de902a1cf87b5240c4aa30088fe79d9eb212f84ee2404bb77ac84f27b9491f2de8b56200c35a1d1c53e0f385230f59585079ccc6128414305081e510bc42e24da6b910bde722509ead052c0be02d8635018c00a1d18062224842e14881491afcbca2ed8f45148c14e2dd8b7a1ee87b212486be8d3414b018889200280062dd8b7a3008b56052991e5c098f22119e721ec9eae1359dce1cf835a14f414b1488c029aa400b2dd8b7a2d588720028892018814a1ec87360d6853e1489b3d14fcc025c085370f995b1148c8d20f397e510bcc024ca936623492810f2cb722dd8b7a2d59dd675084d67ad414b248892679a4063300891e018880214f9921018c91e30098de6f688d26ef400b14d800a01885ae74b406314d800a001806213585ae74c406314d800a16985ae747400b1698c0221c88fe1da814e001855e0028c5a1878606188879e0f2814a77a9d5a76c9de21d49a2e76190360188fc60e38f8d052c00615786da01984d67a59ec675b9ebe78a875268b814a76643cb15786da76d9e667a383ca75a9e8a019875268b9d96052d02e0a5a386417842e30386b1002c5a6300887223f814e00186da1da855e2ff9eba40a861e18186221e790d64b29d5a7789dbe7719db20528e3213b9a2e736902e40d905e3f186b200285227768a563898a122bc52cb0198c6e135842e78a9d6e7af8ffa8e99a2d435ddb67879d6a7a2806631b9a2e51e842d40ad02a79a9db612c9df540ad02a76a84d677e502b12f84ae7714c5b)) (q (ReplayFast.packedGroup 6 0x8b5da31539da215546ef1bba17a8b487028b246ef1bba1a21b8a2e91bbc6de1bba189923c69e1efa1d591ac7be118869e875547b1059479256c8ee2565ef73ae8eb63158c127bd64532e88ef1903c0ae1738471901c0be13f8131900e15a86184c684960af82b86fe8625a9f1a89a9d8fcc2a20ba63ef2c38b163a763d32e083b17b9cde67b963870c483bd8d7d79a0f398c5840c5929055f2b1b186ca00d8c421295f0b83ea1021c7a0ad77edf0a0e09d1d358cd621545c0f7188f5e7155bcf6f68f5e6f35bfb6fe88d22279c516fedbfa22e9c0d717cf7a72b59ef67b8f623db9cb967bdc5e3d59c613a1d9ee3d58f6e70e49ab7ca8f6e429493b3a18b9226a489724e8895756c26a75650bf3589df9415c79e181905642f85597e0deee7e0606f2fca06d2edc1162ed4a8b0a98a893e8ceae3e843270c783258adcb928ad62f31d08e363a762b739f95c5720cb5a91a5c735468f7a5545c3770d8f623de955970dd5223d7951567bdc363d89c81429d0a671c546751980de67b6287320a335882cb1a2c586cd869dc723da9c65850db923d79b8582adc763d79c65777ddde71e8f6a71b5ddf3d79ddd80acf565a85f2b71d8f5671c5baf5548f6a5575bab6ea9bba3da9bad6eacf5e3d59ba95bad6ea5b88f6a5bb56eb3d78f565b756db5ba8f5e5b652bb7ca8f6a4ae5f2b72f8f5e7325f1b344851d42ccb9242c5efb00e804225d82262ae5ef73438eed163c08a1635eef2c4a4d57bacc3a3148e997b9c20a7b8cad27b7ca422af5edb2c68b161b547af2ff87ad7b5c1fa09e59632db83166585ecf216a5ad7b2c31679f5ebf20f92cd0d5c30e0b583552a7c17e2a75eb78cf81c97acd0aa2d18b8e8ed5eaf184826a16c480f025880d7a8cb5e9275e9f2ba81c9448c2de4485e8f09e828e2b68239027cb9e0b8809d2a7c27a0748a9d24ec8ba24e47231308721773cae67735e8b0828de644f5e5310c9e5127bc9c227b5e870c69e7d7a0c0c612851932b4919179dc3e659d5e730f397fd79acd528d75e6702d8049798c10a0d45e5b2ba828d086c21a2a55e530458362147850e0c5a4e9459c11219fc2de0d4467329fa4c1198c66219f867251a49a755c843255b409f269916695fa5920275dcf06d828d213c84e5fd458f1639dcd448dae20d44e933a48e7631549cf25d89cd3fcd1223fb4a0b2b68a09078c1e20e98ff22a85e430a38aae09e471b8ba871a8625e3b1a884a13b2cc463148eca7605e331439ada1474dbf3118976313897a36f47ab1ee87aa3b086d178ac11a9535e1757680e24f54a032818a021478c9b0268c9926bc9b226ba3b60208c7e1475e1332289ad783c092115481b102840e2065e0b024a415781c1560895e030a986d177fc49612680ca1a85dfb05d855930dcc3695052a328092a177dcc8e1155df32d78b621ec44872d88b5e12187b5778c0b60495ddb16a8da9324cc92023a465775cb562fa5dd33218c8a2d15dcf05781c176dcc961155db302f828976acade2af5da7379820a2af44871218049768c16a18f5d9b766851d767cd6a3155d9b9238129288ca269258a21765d9160f59699271cabe2b189c62c05d8f20c9bc71498815268cb8e268493b22a889e6f1489724e88966404aa33718aa119fc66219b8d5919cc67e19c8d59760c9762c48b8975fc1a606b804975dcb960b6a401265c3de2655d7380a8b227ef5d6f2d48b6e0d65d6b2d7a3ed759da9a1475d5f2b7a52124dcb6a2c586d21ed49278a7a2ae2c8a0e5246c91a24c8922250a299246c91a8a189368b5491b249891a8a05d0f0469d0e74248972278895756c0b601d812d754d24e0125d4f48d804903dc2e692940f303c800203d5d4b0c6a4a11d6c7661d68e361b5527b49e8049751d29a0125d432b6a45174fc32a23d83bd74ecbe20ec489722588a263b5d330f783fe4ee4e0f1378e0d74bc6ea98647071c5870574acb5a98843471f08345203cc922035d2332ea5ed109c15e983440310084252b0c7569034ab32b08abe275a58105bcbea05b8ab1747c3120d88fda6b8515728d91554d7dd1e3db8f664d75d1f4d88f764ea5d1b2b18af1743cc4630e8d327398d29740c11634b524721c8965490e2f28ad84be882434b0d28b893cbe01284086e282e4dbf37c8ac5338cdc636f92f5196c96619683ce314891730e8c4e3119cce495465b7408c5230e9cfe65b865a7418116311811a34c9d0e00b845601080460e8838a2458e9a21e897236183ce496924248c924e48a92463928416260a1a5245c97225e8b122fc8b964098f2e7ae8be9196dd0673f897200b897a2c4804601083a2196a4a665b89660be8bf22e590260e283623cb8b7a2fa465b7419cfe740802e3138c523118c3a00e9d0e196996e1159ce634c8b321288ce22455ce72bb9ce5196c03a3119cfe740865a33884a230e8d2a743802e2cc996e1155d0f0f39225338c02e011831a23a83520d889522e588760be465b3119cfe30e8d2a74283ce311803a1278c3a) (ReplayFast.packedGroup 6 0x71acc7636759f73d59561658cf5654856ab3d59419553c12243f554b0c382d640055477f485b24b355438698f663dc9c693eddd6a7a882b20358fb554ce382354a5d132fc0be35746770c483b1198c6624b38cbe67786765174cbf199866a54540c30c580c127ec30e65849bb32fa51e27e89ba2e48d35544cb922fc952553dc20698742ff06082fd537c4e2132a1291c6ca86071467b7c2867a1c6471f1c7a1711bcc6f21bb54ab52a86ea1c4a17552ae17e1bea2c1375cdd65d5548f3af87b1502c31a1ec51df309a43601e82f93fccc2e3318e9e3bd4dc35538dc253d99f654491de3d58f5e3d6954a550954621d8e823629a8a3619f163bb948e50295320718b9a346883e0648ff204d9efd50ec8f22544dc337095423d7954d4f5e4c20ef4dc367d951237094c637094aa67d95125aa943a23b940a4f58ebe0c6a452995a4ae1ee87b233f849e00da37d531c8ea25853d70f993d5370cdc252ad5463d6954d370d4c653d940a72196aa50e831267d95125378ba24008362553807a3c388c63ab9a560be909e65ea56a3fa91aa23c8f5252a8dc25509c8e7268f565525c9b0ac94f60dc99f6544887a5239ece3619531723d9f62599511721d3d60f994096f1c37220f9bc56f0cf0a2109bc56c9cf0a21183722045a8b2e89a89684cd121445a0f948a38567dc3ee50256ab0f39409549cf463bb8ef232f9189041c31604190fd519cc763bb515b0ca83b544dc96e44d50ab20a9ebd2e3ddd22d190aa2a38b8e92250c7331a45d3fccff251980e603695253fcde165aa4e5b2c8915a4318e593a9cff23dc8ea5672c19a12880ca2e259c36ed8f766e459b766d8f6e3d99b2566ddb5a3dd9b2950cc1ba05683b123fc3b223f499726583de0f383da501499726583ee0fa9431265c9965c059a300c802604b5937164891d63ed93663e838e0e49ff212ba01964dd9367ec839682c593764d839683984ae83059377ef84ae7ed592b4fe83da5be58fb0e383927f8587b3d98f5a5bb55e33d68f6655952b700c8026049512338c86b136ccc6e1c9806a10a4ae73198429273c77294941e312c8429018c0627e8416705995e20f99739059c16614e9a0d059cae6078987a05989ce67841670c48fda4ada54a63e99c236ca61e23b81660e091228d958fb0c4a54a66899ca68488ce3c3973a0dc896663e887a21d91aa35699b665e9d8d63ec31295299a267288be4ad8f0e3ab8f523d78dd268099f6639c2062b790c10bfc2fe0e758bb02d90e9629c3120d89d1e5fcc2722d7c3820ec4ae751b83ea5ce416723b832a90e838205987aa2d7a45e1ec8c421b449cf0fb9739267c31607d83b11d8c11a2e78bee26787622b9809e28782da27381aa8f9503716890355f3c3ea0fb93cd56cc2960b14a235ef8a222c0480374c880256c57cb2728a255efcb9a2c052372928ac5440c03600f822d3fce0aa3de8f627304ea73dd8f5a71b44370a88389018c06204690fe0d4830e10d81ae49182f910dcea604680620d490fe0c5830e8f58b9e752827a3fc8436143861e2584ff30468b9e7949e8e00982f910dc43210d82f93a9c0620469dce7439e7e0c3831675f9e2a09e828e2b69cf20c4831a07491023a992363da9ca67069be67269c862c283763c283a628d8ff148dc3ce61751033dc8f6641ad94a0f398553fbc3ce6534ea76518f6a6544aa30f39951235cf663d69865232d9563d5995103dd27a0f39d4d018c11a2e7806274380f6752a3d673c88ca0f3923a48d925a48c906a49748cb4a68f664a5436f0f39291018c11a75d80627b29d7d078c3ce5ce406373c811a0a38ada09e81d278a9d7677390fe0d4a3d60c0831a0b982e207e89662078aa20db80620f381e23d997f5078c3763a998a65eb976e5e881e25e9406301883ce5dc40635ef88ca018436f0db9b026f088ca5ef436f0db9b166d688c23fb436f2359102727985e7239cbe0db81e1440d7f23fbcf0a0dd83a63fb997a97088112a8d7ca639992a64d99525c3994663ea56262e8aa23c2837222f881242891015f2cf663dc99495efc3ce5f397725f297d65ef8376078654f2428961950c51e144a53b02f84a5949e43221987fe30786b1948c1660ed64ef5ec9aea952a4d70fa94cd930cba2059c3620d680b601e8165927c07e925cc82115411304489618b4e2d25ee636f3d69a51044c112783a36d8dcc16a152636f94188f22598f5a2aa9b6a6bc887a694a36e66e87ca1188642870636f5ee8d7a2a0a2d30fa94d52a0e4a604582ca143411378383123008292031896223c83aa12984966b6a50630f8c4238a89662a0835a0d886a20449bbb2c68b0e0be4aab3d68f666ee4a830c48c022d48b9e2e58aaa2a08fda2ba8a528b44aab2b38aaa8b4e2d28bacf428db62d33c68bfa2fa4a8308b8af63618a823c6a3718b2e4a604582ca1475e0f23b8961430c3123f683b20a283826b843a70dd830a23083a5264c7567834243029805209080ed101cc621018992430901585ec026))) (q (q (ReplayFast.packedGroup 6 0x39e87961e68ba22c69d1e581522b300960539ece7a1e5879a2e880ce48a9f1639e80ce1e687962e89ac648a8d663044e7b5da8f5e5d74b4b2e8a6562df8eee2868a2a39f8e7a936479b8bd879a86992ce1e5974a2d2989a6a09ad2258a2f65bd9a4a8f583123f688ee453a33a1cb9abd626e1a64b39ac21e5974a2d289628bd96f6692a3d63d69a7a6279aaa0189aa20f3989a0c48fda23b914e8ce9aba69582c24258f8293f589f0338d866b0479b0f387995bdd6f662759832848b01627c0ce4b3a1a63d88f7a6899aca3468b365da57530fa949d5d2c3ea8bd56f765b80cd3bfceae3c39a563bf8f51583e1ee84986fa87556030c29a3957dc54618d549b25992cd4b6c0c204b4fdf0c68bcb62187b5113c31a0d894c610f40cf2f292ce1e59ace2e895f65809ad658396f66b180ce113a65669b8b8612880be0d8444f0338ba26b1844e53184a223883160d8444f2e89ac6126843e57e40cf3569aa6033844e52680e22e89ac64b6974a9148eee2df8ea23ad9d6a7a88cde3438e223158d5e02d92366ac83da659989e43395723f79a7e7269a315d2c9622598d5a949831255c88ee69f900268c9a661d49886118a48e693444f4b68ba26299981033cba26b18d5a033949a25989625d2975211397596b1ceba33f8ef95d4d75290d976723a843d113c74e113575312684a218780fa0a2574b2598ba29148eee5719d6a7a88d0e0b288e25d640cf6a98d5a2e880e25d98eee5719f7a5d28d5a5d4975a23880cd5d9d2da5d9a65668aceba3ad96095d9cd5a6a980e233f974a5d480ce5d694c6238575b5d6a28a87984ae860575b5d6a16612fa12d5d6c4b2135a1c95d4cd5a68c86567dba28a859843e12ca1c95d2c91e00656f758092da57d9ace3fd8d163ae8eb63bb960a57d96022bb949a0fa9765583d6021e59ace2f292ce57d8ba292b8b86928949a3af900257f9572949560b9328e29581c3ce62856033d5960262883ce5da56033d592de57d8bca4b387966b38ba20c49a8240095720d89a3601e914a69a95fe3568c0a11896069148eb697e9601581da824b79886580e48e69498e252783ea5da55ff92b9a923468eba2b0a54157dd5f63d58f6a6b255f76b58f5e6b147971e595f68b08f561e5a63157dd6123d5960d55cc8f225847971e592ce3d8a20d1e6e38662640972fc8b0e98a8e7e4b08eee239897231f80962dd8eba3ada3f23528c551e5c966207996e1e5879a58491fa582960657b957257da5460dc9a563c39602425909e4288b0a0b08f823fa8bb22ca839e2968d8657f479b8b0896665b87965d4879a1f097491e6c79a25888f25bd479b207876a3d7a2ba25888921e657533d6a2f669e997e692479b5d2879a0ac92c25d6479b5d48eae0c1869e65f8f0e1e6974648a906e41ca54665e91ae0bc880a3d485c6838486f3c4886e30d549768d8f5e68a4b4b5278f5a525479798087967838b498dbcc423b186d21ec5a4b8db9a49958c87625656075848f5e5815a776a08f5e69d43674238365951cb9239f9f151cbce4a1f1872d949c3da62764fb1e58b49921ce4e0afa4861f0a4f9948cb923be64d387a84de87064c35379f3991bc69e1efa2c5916e1c681f85e68864f872608f85913c09626c56f70f983d65bd62bb59aa2ba69157530f997518f9e62a39f8bf2322a44d68ec69e0dd883a68e47970f38795018caee018598362783ce5d9479366087918f5d2de3d692d57bbc042011838a7bb57572b597558e1cf5a628637f0c0a549690c69e690560b5828f5a584633b6988f5a69a62f75d88f5a5da5acf6b38f663d69ad56b3e4d26b362c30f997696b0e2c26b48f5e6b062c33dc8f5a6b24bcb3db8bc95d6c2be0ad97598aeda7665f975d883c3fa58461a73d88f766b461772779e12933515f02989e603b915e33d51231ba912182adb223d89b557efd9a63db99914a8ca7e4a85fb72e59025273c2962735f4390c916d026cbee0265ecb0209f414f4deca06081924f4582f7ed8182062982d7edd53606494117c2c74e9025ecb4ed818a5625ebf045a3617a3c3ee60d5e534598049785cb9a91b5dd32e68ebe8ce5d3374ca4fd026c09a9655d3f0809d3d2a7c9c228d8a9e2985dcf0458279763c15694448ab22a88c26ff5d773c4a4595f5c8ce6f1566b4c6966a0f997d574cd10643d8a9942cce8e42c5d0f01d812a00c81bd6facd227235aff3748f5166fcbf22fa58e32e89df9538ceee9148fb73378fb54c6dbea5f5931a66f83ce0fa98e253883120ec83826f99afd730c3129515be72e89d1d66fd7d666fa5cd6f7c07e0d459bf6fa99be6bfcf5a6f959bf6fa931a2e8a5be6388312080820662983626bf9bde37e81163028dd288399be8ae84be8bd4c7b2e8811a0459ae23be8ef22c68c7a9478d2d5fcc3123f697f26b85c9b2338dd23c38f51723cb9a28a49933258991721d46a3d7947544ecb8a27f8361005c01600387721ac8c1e11d4c1b096a6b108de4328e98236306913911cc47299f8ce9) (ReplayFast.packedGroup 6 0x5da577325ca62a4e1d3863d593895dacc020ca9d81484d2120f992495d7d75e15f8572887575f80785628015753354a6455d2c3ce65657470f399555c7c3ea55856f70fa9521585d61626a489f2279c1d58ccf7268256173dd961558acbf2409553b064818254e56275898ed23b5a28e861857e80e5627589962a3b7a18a15fa03d58ae1ae15fa05d589e2be3b7a295587cd8276756173d99c79583c0921d2844955dcc968bc511b8d4a6151e0ca9e1e088f2981878223c8f5e446549b0fd8dc1443ca3644a910d521df66514c2567c153bf0be802285e52f78059fde1589ffd27bc9c22608a368d289ed439c74e76d4a9f2a7878223c90e5490c2e67c050e7439911b52e83ea5e350e74398f5a5e150e70faa6993e9d08e6c94a9f2a789652d3d60e25ca6292a7c8f22d38a9e3e9976e1e093f65e2887a43983f655d50e723c97461e093f623b97720c48ba20d88d3a57f807a112971e1ef8416199a1593e9c8765e24b4f23c8a9e3d5978d2a7c78223c8a9e34e83e60fa93bd2a7c78223b88f22a78b4e3e9887658d83e252d4fa70bc80966c1948658d4b4f0fa88f223b87822a783122e8836201e91ca52d9a8a951887a0be95fe00d83825148c0a112975a04b83b22b591012a7c3ea3d594b91e1c9c22c289823e9911a2d390e643390fa2a7478323c87821e192425e38f561e152430f992f51e1d2421e1878223c949a587963a58d96165bd837269588364278f5e3d68fea58b9632259887a02580ce58a82c296b8d8658956f71e088f25269575583cb928f950333d69031526c9661e192421e088f2224881e0f9922e5db87c2526887a5e397760338eae3d78f5a1a78e5e5e0978641ba546419997a0bc977e20282be83885621ca549b23c9789521daee6c6997e6d852431e088f225988764bc92f63d592414bdcf5658e52f358d83e65e252eb4ba8f5a3d99b614badb5e3d59b59490c3e65e351273d692411e1c78223b88f283d47831e1878223c912623c87821e19b5e490cf6665b9b61449cf5a3d5996e6d647871e088f263892f63d5996e4bc47834ba8b1e0c488ee23c949a4b78ba24009e7e0d8813a0428c0a4909606629948608187821e199891e0c78266187875d6a49676d8eed1e0cb0a1a7a46e876a2c6665999a5c799aa1e187822709126695560701182f9490c3120d88c0a0429af64b89ade66398a61ef975a8a2a1e692584c6490549b23c949a6c78f5a6c5549b23b88f25269b0a3d69b01526d2ea0c488f25269aea6d79e7e6cc98be3d59b5a5e182c269590963e0a4fe3619b35526d49a23c8f5a6bc549b4ba88f21cb8f5a5e354970c482fa40052eb23c94966d292ea2e88f5a6d152eb23c94964ba9b1223b9afa0c4a4a20d69dfa629999e04ea46e6b954970c48fda23b88f23008b96525914d4b1c7be4b1549725c92f63b2a62a3d592f1524c11652051a7469a0fa0d09f11469c33a0cd9f7d18fcc02080a552952863e2f683862d88b866728c3e333855618e463f080a55218b863e0e191a5521d8a64305483143a4ea147547f129a3754b7c3127af522b12ca28d39dce7675d51c73afa4a9397c3061a78e5d2d0c2e62d050b30b990b1443d0e22994f17021910e0bb4a9f27b80d62a74e7b913a3be0d44c7b964a4092cdcb7e3ad9f551e6e4466a74797260a059033c7965bd879a2e88e7a31ea4523bb9f963af8eb63c591c66949a6a033a4a24008362356a32e23887be247960e1189a369529605033d1c631e8e7a1e680ce4b38b363de9a926b251c73c5879a1e58c7a9148eb63ae8ebe7e58eee39e8ba25bd80ce3d88f5e4b3a4a2400836279f8d5a8cb810a24788e2471922a4c68d2e1ef8c7e583a62a11882fa52582a2954a64d48ad1c61e6879631ea4523af8eee2e89f963c58362238891e3ad96f6400a32e9288d5a033922a4b7942398a897295152df6969a721ef92d31a7a48e4b1e17212ba27548ac7963c580ce1e68c7a2e89f960d8810a40096f62c782fa0119f15471c79a31e87963d78ba25bd80ce4b19f166914f1739e83ea3c5949e3d794913c5c79a1e58c7a2e880ce3c591c67c54f170fa8e7931ece7a31e975231e8e7a5bd8f160fa947d3c5c0ce39e879a39f8c7a3c5914b0fa8dc13c5ce7a390879a31ea5ca3d892ce1e58ba20b08b2e441908e0f383ea508831252183624009a5601e914a5204b4b3458b4931ec0ce1e68e7e39096f61e58c7a311804600b92de4b492c60be949a2078d3a5d74c7b033879a39e87962e88f163048eba6b1974a48a83ce62883123f68c7a0d8574b0338f161e687963048ba26b197493c5cd4e0338f163ce94995d7c7963d892ce258889239e879a2e882c22cb910642383ce6238f0e0dc8812695869a622831a3af9d4a11387b55d2c7963d892ce3d780ce1e68e7e3908e7a5bd9ab66919a760b08b2e0f39106625908e6f9a56a23b9a564c6549b3d894993c5c0ce3c58f3e39e89660fb92cd3c5c0ce39e879a48a8f161e5974a2fa83ce62883826f9574b)) (q (ReplayFast.packedGroup 6 0x73546a70369e0e1a980da0c4a54a30080063b28b9600186a673980da0118c521b5877a1e38f5a4dd478f00e8c461299ce6449878e92994921d289651e3cc4630e8d323d693264af84621f28ce687a477b00b804630e82fa7baa4a6115814e3d693051a9c6a60fa871f3d692691a9cf5a47a468f118864286c4603898a22615ea14917ccb3288a45e73d69631076c20219d40b302c91f5036c00673740b303780da4ac400700180b248783e649a414f3cba0121ba86fa82b40b3001977e6ce85e605380b20f981da48845e702c800605391f2076c782258414f0019cfd02cc0064848c4e31185b63748e0202c814e07681d27838dd223385b63148046311803a1b592061298eae72691b241085e614991fa17ca1de1a787fa480887288045f316ea27a1dca291179cc4e01085b61568602179a23d076cc4e01085b61568c520118c4600ea61e1b59206129871e076a23e86f85e71dca251076c5e6170a1d1053c00603ddcfe47c40b33118c4e16d8e02484800602c83d60f9922102ccdd223380b2300802e011832a23b924a8bb82ee0cea11902cc8ce96a8eae72691ae41c8e5e963996e3d59381001c0b200180f617c81da46e91ea231814e3bf91ce3d5996e479414f47a9212374878205341db03d85f20118c52001876a1b580b24848c4e0108c4600e868e05395722a784a608b8e02076871e37486a51c7e082821877281d46a70fa92691a3d7860fa925517cc0b20dbdd0646f83ea488422b5d7a162851856a7f941d71bb81d61c794a9075c6ee1c294a903dd77e02c91da0fa923d001c0b22e8977e00191da4c2976a0f69281001c0b22e892123138042311803a03d80060db9cd23af976a23aa4ae08a855a38085f22bf81d517cc1223489d09075def275e9e4a33885f2075436f484802e31380460108c4600e91d20db931a0f6927a0c488f21e08dee553822e33893890dbc02e0118042311803a34683da49e8d3a23c896695085a657f400702c80f69778ba23138c520118c3a0c69cd23af87b21b49092001a4ae368414f010803a0c4957208b83bd03dc0b200b8046010803a03d836e00b8c520118c3a0c69cd23af87b21b48006114814e1cd8c2503dc02e011804200e80f60dbd1d20fa9d4d03dcc520118c4600e831a7348ebe30988ea12787b61b487361cf814d02ccba25df92122eb978602c830203d925659a976a0db40f7311844e1a3831203d468f311803a12892aa259897200b90024c9868e581a62a3d593211a3dce64c389722d087521d29316538975a2ba93110c0cba27528b864c640b3484977e2eb89625e1897202c83024e98b861a38b424e6468f00b8c3a11593061da8c4600e84a20118c521b5869e4af92c6923430302c92125df8bae5e18ba21a383021de811a739a49a0db4303484977e2eb97861a380b20c0876a311803a3d59772259881e2e184a21a9477b3d593551a9ceae48489c23d586a60f3897200b8046010803a4a3a62a75146a73c388924848c4e0108c4623c8a9e1568e023749c9a46a91b265e90fa2058aa607485c21799f591a3d2562e186a50c0c3723d5938502cd2125df8bae02c83724d392de1a9926902cd2125df8bae5e180b21a381161a98f561da8c4600e8116128811a0358b1e00b80460108c3a0c082fa65b92462ed93724e88452259975a1d48aea538937d0c0cb0a484900275a830299583ce3378fde4a146a70118c521da86d600b8c3a4898f564979cf265b8452033947a48c468f2c78ba200b804692683520be996e1a383ce3d5925d1a3c02e011804200e8f5675140b32e880b29269cd649a40b3484977e2eb978604693760458c460468c3a2c7868e34b89660358cde224802e011996602c90ce0c0830a42390024a7926a0be8a9e65b8872033988a6f1468f00b80469958eee2599d6a1d482f902cc9c21da8c4600e811612880d62c2823e25a802e65990da43390d24378ea233ea45239089662cb89f620790e60ac806e262900234e8b7a02c8f027bb8f3e62240b34238eb23aa912a20688162048a3a28f8c2a1a9877a1e3801e411a1c284980b217085621a34fdf3ab90d9113cba23af8c261138fde5714b872e8a4ae2e1a4a103dc02e011804200e80f54d5c9724daa62a4dc52870d48d3a04692854d3c3760dc92212ebcc4e3148c4630e989e25c98964d8a62a4d58b0a3138c523118c3a48f83722eb9cce4d68d864d3a4c63c393652ebcc4e3148c4630e90e24419cce4d68d864d5934e2eba57693f589f4d29ce6626dcce4d658973d59365623cd8a033588b3c38f0a4ec57873138c523118c3a73357830f783ee488577f3d883ee49a51ef0fb91ed5dcc9724e3a62a4e854972bb9cd94e2cafe827538725c802e011804200e9d5298a925d4e0c3e649753533a382e9492cb923af9d812d0ce8e2d0521348493520fb92492d0cb962d0521348493823d693893cbe0123cb86e61bda1894a2c50a9275213484977e5dc802e011938619694964a2577f65b93855dacebe) (ReplayFast.packedGroup 6 0x9899d26738806602a825a03b80ea277833e2039d89004ca862c0400300087727888b161da86d5000c012749804e3fea43200084b201c81220059ce202a87fe11a8cae79581a275885ce78641a37918aae3888df9005de1a068846a02b8015068c5ce005412316d846e11a8cae02b9e5618a9d6101cde4e329a44a1ff80ae73880174729d61004c04e0789e3e01c900a3f190068f690863f58ffa219a43200084b210485ca00485860059e22068876a2c3893204887e6762833201e91c1068c41212c80020138ffa90c88664028fc60789e3e01c85ca4018fd68f6801216180167b69e21048c9321a140170e587721178b6a2db869a1ed829a762807a0058b0e2c681a25c997d20bb812226097c50a7c07a6ee429b2078b1a0ac839a1d69791004de2e0049e5e1ce9e220a69d8a0ce838e56c429b01e87526ee401378b88922c182d2762892278887724488e3274b829a004829e11d8cb632c911e42788163c29a3d248cb162c687361b442d30ce838e2c882d11cecb162c6873a1b445cb01381e278f80724028fb212c85ca73841e34028fb20789d262c39e462489ce22818a7a8ef492301984b2172c0aa30641e340390b612c9e460238b0e4a88a7e7938c9226c8ca679789de3b68cf1013cb0e01381e201ac0720199e3e2529d25013c4b22c38069000c4b21178b0e2da8b6e1ee86b200090163ff804e01acc7278f894a749a65e15f9e19013c00240790864058ffe2da8b6e11787ba1ac9e361df84b22c38b1a078804e01a9d8a24887e60cc82ed000cb6a2db845e1ee86b278d877e12c8b0e17288663fe800291284767938c0607880720169e3e9899ce1000c4b22c3800202a81e22b99ce231c9e4e9899e3d1acc6da1b8a20a78845cb78d877e12c86b2172846d1acde361df84b230791d278886b200491cd474cb6a2db845e1ee9ed91b5cb1a1b551cf11a85cb1729e19472c0762c48b1a0559e651c2cb5277547077a39c491c0cc868fb46f330b8c3237c46ef3b386ed089c03a01082251bbcf5a585467b19e87021c1a0b21c4a115075c1d652a86ed075c6f2075470319e87061c0870a82e51c30a982ed46fc3fa5f383fe4ed517775ca02115cd2f615ca15a15aa13d15cc57e15ca2151a9c6a64b983ee48b46a71a992720f3922d1a9d17600182061e083be48b83121a9517747283ea48b440701784053bfc8c63bf49372c68935375c59245d4a4b2928dd546cc07e90150e725e90e536fcdbe00151331669e69358c176358493b2fb893944ac65e19292cd449c60a9178c3e99150fb2e5a06d280ca0226b49372db8935439defa00150df94084a6032a445434ccc6141976623850c33ae8cc69954e9f30b8c423ae8d0a9488e9d410c87694197ba4c1887a0f983ea59894d60c481123f690c22ba97f28ec8351409c0766244fdf24aa41d3d2db220fe962d3cfc8fa1e089093cbc6269994eb30fd8eb13c0cdc20fa958d2e1cb864f683ea5644b870fd8b853b2d8560f996dd3acc3e65054eab3ac8eaa4f04eb39698eab0fd83e64fe4e5b31a8e59368cda23aa9f2613c84ee7d14eab3689f3687084f687a4da33688eaa13084c67e14eab3689f62134a28d368c4be13384ca7dc44bb36884ba90084be133a169368cda293484d6139a1cd368e12684884f284c44bb12b84ba48a4ce32fd888d2edcd523e743bb8dc854a0e183b92ebdfc67f386ea7f04b870f9940d2cec5e66804a9f2a789612a9c3f66874a9f16688f26974a3f51d8f5651c4a3b3d697b127dd7b63d597b91eac32a1ea46870ce87e514dd04a1a1452314d83ce0f7852114dc5365c083fa55a45370fb8535204c1167d747fb2e8a499036c2fa012831645340070368f5a00140b302c91c1036c0da001c0064d140db03687fa20489f628e921200189723138c523118c3a7338f623d5933a4ca9342525a62a65b932e4cd92fa28f8dd23d292e28df878528fdd320b0923928ec0064cc49f7001927e0f3923925acc6244c481b2e68a251fec0da1fe8813001923a0fa91d51fec00648e80061fe83e648247fb001923a2e888125da87f9204c00600b8c4e3148c4630e803a733933a3638aea2e18452128975a4ab47fb0f3927d1e5c97200b80462e48bee40993522fb8b391e3d25e3d592691a9c3e647f465b1968f623db93b1196d8964d840db4cf80073148c3a00186a6036939e3138c4673340db1e380da19680da1e386a600192124a58c024eb8f0e1fe8312783931e3b288c62e78b964db93921e58a9e3e88d864de4797496897236292d673b8d864de81921e547fb1a98006036878e4eb8f0e484802e3138c520118c4630e921a49683721fe931e95882ea8d182b636292d673b8d864de8a367b381923f89d1244a47fb00186a648480da1e3925a4eb997e4c0887665f93022318eae3c3943a4bb9c9a46a997a6f192464b5478f00186a64ea871f3d593ad1a9c6a63138c523118c3a7338f5a4e946a71a9871e0f98f5a48746a71a9871d1dec31295246a71a98f5a))))) (q (q (ReplayFast.packedGroup 6 0x20f8e820b1969e3f38ede2739e4e1409ded028de2e7869e2624b805a2c3894a78f800276ba3c216a89667628b6e2d49e5e0288b2231a96960d784aa016829e1b69e1a0009dae472891e13f9d627939dee3b6819e7d08e6103cde5e3c89e2d028c33a789408f0009dae8f0805b02880f27869e26016808e12f9dee4348951023c0a22c3805a9899e3e789819603c9d260a79e2e0009dae2da8b6e0519d8a0e697322c89e5e1d09e225ca87f20239e35051c00276b9e2e74980a20659e2601680f20a78b6a2db873e78889520e5808f4349dee1ed8145016de26065800276b829e7869e4e13c805a1d5808d016de1a7899e4e13c805a065c0a27869e2e74985820a7800276b8b6a2d4843213f850a7899e4e03b9d8a0e681961d09e5e3bd8eda5d8419777b9e262da8b6e78887b61dc974d03bde4e77b9e260009dae2da8b6e2d487561cf9e5e3bd9e221ed8eda1dc9a61028c29e0009dae2db8b52028843a108836207840a37499ce20149e1a09780f22439e2e160829e0009dae0659e2613b84221d5873e7979e220239e1a13b800276b84461b684123b380a679582d277b8cc60009dae0299e5678684ee1048ece38c8b162c48b0e315961e34f8d7634b8c9a2779e3e25b8c6a10a8faa41e80ee1fa80a21da81e510ac40e219a39e30a80ee3ec90521a08dba1a544237389e1a78984ee78b9d26160829e0009dae2db8b52762835e0e6833e26942d378682d290c81210b4c0aa78684ee1b6800276b8faa41e80ea1fa833e1dc82d276244137869d221049e5677b8122174917d104cb162c48cc65878d29065de1a35684ee78940f37869e2e74985820a7800276b80f211092ce05ec92e78940f32c38b1a03c82ee03c9e1a78b9d26762839a789892e40b40f378b9d2603c9d8a0e69e1a160829e0009dae2c58b12789892e4b384325cb84f212f9e4e77b8cc6065961e7958e1260340f37869e2e74985820a7800276b8bda2f48b122c6873e789892e03c92ce10c84060988396501972e6b884f212f817a7939dee18790c5101cb6e2d483610a7cb162c686d20a784067899d267889e2e0009dae2da8b6e1b787b61049ce201f84fe77d429f0a78406749441f2c38b662d48a2628a8a7e32644070009a9a76b429f2c58b1a1b49e2278b800276b8406738807e77d84fe77b9e261dc86de78b829e762839a5e444072c58b1a1b49e2278b8406104c0d678b800276b8b6e2d49e261049d8a0d7839a0cf9579104cb0e2c68b6e2d480920bdc3620bd44071b79e250b4c73e78841e32c38b1a0bb419f329a40d04fcc763898d2d048c5d21c840a732e8195000c00278940732c3819d01ac6ee26a400f2798405000c00277b80720039e2e786892e15e84d60298cc601a90063ff908641281221a085b604f9d621779e56065cb162c48c768f1413f3319e2e786892e6b6a45e1da85061f983427384123786812275882660989ce24729d25048c23e09282527499ce2791807602f8506050406b78684d60039e2e15e807201a841d029de1a13580720039e2e15e9e4e31984223ff904a24b80a6738806a04891ca7588256117412378684d601c800e78b857a31984224028fc61048b122c69d2616c82620e58c0e4fc819604f80fd01acb0e01a40a77939e1a135800e78b857a1048b0e035851e35680a606785b103cde362448b6a2db9e221ec87f21db9bbd023de5e2da8b527938ef63b68165016dd267629d6e0e3a675003c0720009dee78684d6250805a749857e098a65e3ff904a1a5800e0488e16793400f7869d2615f8262135894201ca65e3ff904a1a085b64028fb23f1900642180660009dee738834200387e603a8cc61da80a2129405b78689421358b0e2d98b6e2d4808e73883620d0826603c894a0169e3e7938a2627995d503cdce278684d6104851e016c00277b8cc601680722c3894a31d9e3e31c842a401900a4218fb21fb80f23b389de3498e26791408f7868942135808e01c800277b80be4729d6209581e20b485067938c661088ffe412845f38586950b4cb122c68d5a21c9d7e51741e315781e10a6c0762d98b5204c812609d8a19078de4609d8719067c9de2799e3e19c9e45029c05a01c84d6107900a3ec800277b8e0e0299e563cb9d61029c0a609480ed048ccc67869d2615f8b162c485063568c765878d2e2849e45003de4e7869d2615f80662c39ce209780ea03c800e27789e60679e3e2959e11023c122762833a0489d6e02341a33b789461fb408f01c800277b808e7389e1a13595ce1418016068408f0489d8a01c800277b8b162c48b0e2db8b5203584e20cf835e57396520059e5e36c8b224029e3e3ec81a23318c7e786808e3159d26097857e03c95ee2778d7626b408f02392a279141a37978b6a2d49e4e3bd8eda59641232c382f22db8b522c682fa01e836101ccb161b6870e1b89d8a7809e21013c0866ee40173ce8701000c45e00086da24d86b1000c4b22c3804e4028fb20008c7231b8c6678f9e5e793894a) (ReplayFast.packedGroup 4 0x7888e3210386da2c58b122da8b523b38ef63448e5614080a634f916e77b9e5632b8c2903bc00276b8072016808a2c38b1a2db8b5203b83620bb40ef023800276b829e01c891e13f80ed028c0a20009dae0a780721d59e5e1cf9e2238c9e261b69e1a03c891e1409ce277b94a2418901e029812279540f312a9e2e786800276b829e01c9e2624b8756797873e7888e32016808a1b68b0e2c69e4e3178eda39585324229f99028c00276b829e01c875603c407378b9e1a05e9e2e02889660009dae0a7808e10c92ce2109d8a2db8b527898072793891e738835e0cf967501cde260168b0e78689660009dae023894a78f84aa0288f1e2d98b523378c6201c91ca13f9d6277b8ca6067902242d81462778a1a33b8a863819dd9051c08e12a9e1a0009dae01691ca75884fe77b819e40790860a784321b69e4609d8a86355833206840733379e26762800276b8b6e2d49ce20d7841e0cf80725a240a3016800276ba3c216a89660a79e2e7868b6a2db9e2624b80a21d09e22051891e13f9e4e77b87b61dc9bd63a08ede6f44147762800276b829e02887427888296259805a16a9e2e7869e2624b92ce2c3894a78f806e8f084aa1b68b6e2d49ce20d7833e59d96a2)) (ReplayFast.packedGroup 2 0x16c05a01c800216a9dad01ccbd62ee800276b829e01c87563d1800276b829e01c87567979e263b580f202380a278b80ee20f884261740f378b808e02880ee210800276b829e01c8756797805a2c3894a78f8c6a25b873e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28364526629),(1,105667),(2,13288137905831),(3,3699591022661129),(4,16520778424461),(5,32938752692),(6,27960610824),(7,276136600307031751799606276),(19,28367202957),(22,28369310762),(24,4476064309826630289),(26,66187456),(37,17419503757464),(38,16796194523781),(39,15146926027397),(41,62771923),(44,3609752219764674569),(46,13766483585673),(48,4439367835569164935),(51,88108),(54,1792582160349298758788),(61,26213953560),(63,6837401410671753),(64,6837402350457993),(65,52769415),(68,3483123046275674676),(72,20218437193225),(77,13766483845257),(78,24474904213),(79,16042563047592),(80,4204719950711295108),(82,16378768200327),(83,16791486146613),(84,29968112265),(89,33330098216),(91,2310156276534588028047),(97,16448426692230),(102,26757124263),(113,27425579149),(115,17419642190012),(117,16792832002101),(118,12047289496209),(121,16036109831814),(126,6837813727534724),(131,6837815472627332),(132,27824827531),(133,219929),(134,2032968233056112547972),(137,13423693340815),(138,6696735056362541),(140,14179607584911),(141,13689750181400079),(144,9293627406424585),(164,32125832847),(166,2143630258338048316038),(171,12252775786643),(178,15693453019797),(179,3322579573783420494376),(188,28501422229),(189,1996073755959576039556),(191,5676649689087748113),(192,8772542815068214),(200,8877339877325853),(201,3754291407953403012),(203,13356179985540),(209,9857472736277000),(210,2272956331817456446089),(212,40183944),(213,14867740567176),(217,7444243346351219741),(219,51199120),(233,19661703626254),(235,25945779855),(236,21381065870),(237,25543128214),(238,13080099640991),(239,25543126158),(240,13078081645710),(241,6766276462522896),(242,26213890073),(244,14041897835146),(256,20075359784997),(257,55390856),(265,27425327757),(267,17349552955457),(269,21247109770),(271,15828877659785),(275,8776740081848473),(281,32139219112),(284,567718890720012741398022),(289,2004972976303206110340),(302,31182112809),(310,11839114382980),(328,50412696),(331,24174422047),(333,7065589270026147880),(334,17065011638312),(335,26222869568),(348,11704359481389),(355,14041767813261),(357,16172475043465),(374,17343119423552),(377,32256356904),(380,2143341042663652663432),(382,17350638237736),(384,7331291516131882),(399,1783539954434531475089),(406,66160320),(408,8457466570416177),(413,21381067406),(414,16792828323893),(415,24333586565),(419,3068292138269955113),(424,8142874722520726),(425,51207214),(427,16035036089990),(429,29976250409),(431,33336360988),(444,32275024558),(449,27430812748),(450,17209454072986),(455,33337178744),(459,4263158111562269),(465,8531211577296047),(470,6627193233942674),(472,14664815948433),(478,13286388871825),(480,25954172462),(481,2616245391560315414),(482,17074703682728),(483,66160156),(484,576701642920025920130074),(485,17139791922840),(486,2272956331818542517910),(490,6697630563909266),(491,8811239547181722),(503,8248834239844517),(504,25543126155),(509,2021521471400058893),(510,33461973640),(512,13215385853976),(513,15349721888809),(514,11052161512006698),(515,32935873173),(516,8772542816397457),(518,8776878598490248),(531,8874991721673781),(538,2328764580842453392943),(539,8918446368716972),(549,24469078591),(551,8452923004845599),(554,8457458489781791),(556,8738939655454749),(562,17350635614238),(565,66122268),(568,31320526473),(569,33484826837),(575,6768549329185934),(576,15691170269833),(581,32543704604),(582,49903681),(583,31317904009),(585,4402422312391178288),(589,28368005286),(590,33480354509),(594,55675533),(598,25953398431),(602,290681581417453888958124066),(612,32927468181),(613,50412688),(614,33484810933),(615,10947106513543),(616,4403973595556319916),(621,7859263928879145),(622,581386839519579392987704452),(623,219935),(625,4331843775197945998),(627,3588920376148969138697),(630,15833181032070),(634,2182738330467457565),(635,2996110820121608),(637,33870080028),(638,2309849959596811950724),(640,14596634151593),(642,16383071298190),(643,8389227854764591),(648,2300951269983241969800),(651,13357121608836),(654,17066622740508),(655,17339894485008),(658,16592989691593),(659,14321486209675),(660,16108059989642),(664,22825489696780),(668,14041896524423),(669,8811376985584781),(672,4113944548963070609),(674,3230746234357879940),(676,2309849606241394168964),(678,22967089928777),(679,25953654431),(680,8883525435584541),(681,22588444689),(682,33870115380),(684,4294759445659458692),(685,16383207118022),(686,14321487285390),(687,16383207117966),(688,32928516757),(689,16383071587470),(690,27836912270),(713,7982888030732),(714,45656344596),(715,45664479764),(716,15965241806889),(717,2301077688878490558146),(718,17074686582824),(719,17418832654996),(720,17139789556377),(721,16797136160916),(722,4566420320913822361),(723,17419511114428),(727,21380015758),(737,32252174448),(739,16797136136333),(747,4401786243832358924),(748,29703210046490),(749,16863701850283),(753,8777842682063509),(754,8672216411090069),(755,15349719308333),(761,17418834507931),(770,12530342776457),(772,8918790232984770),(773,8424896092262022),(776,32931145907),(777,33468265108),(781,32677927084),(790,16036111405223),(798,4421283068725254309),(806,28507736741),(807,4367733624648847527),(815,7048441743351945),(824,15214568630444),(829,12674635349135400),(830,213845),(836,8777570231616681),(845,17074703667368),(846,33461973652),(850,16178931147930),(854,23129511976),(855,7048439326118534),(856,27291900075),(872,31182098473),(874,33885886636),(879,32263462030),(880,28491950096),(885,33885869733),(887,4367909200101213356),(893,32132910735),(894,32275012782),(895,32123737738),(911,17212950832818),(918,1108916345023677606404),(919,5588619562386745881),(925,34020880053),(926,14595962014361),(929,33875394632),(930,8777776389260469),(932,8918513877615797),(933,34013014681),(935,8883605860083881),(937,65134784),(938,24199110708),(940,33860679705),(946,17349560301680),(955,65399016),(959,4475982331013661),(960,14588967954456),(965,7473128781458061),(971,32122162831),(975,25683385390),(978,8457466834640942),(991,7859056560601129),(992,215893),(993,2996110820120584),(994,12389946037892),(995,15691170269837),(996,17338547058713),(997,4494256488447059094),(998,5318192614606393360),(999,16867732322988),(1000,2292126543291641391),(1001,14539743944270877),(1003,203529),(1005,8706572101655113),(1006,203625),(1007,1071444459882099792404),(1008,8177645703238280),(1010,13217526218798),(1012,8916930097650315),(1014,21380014731),(1015,5480325432886974504),(1018,219933),(1019,16513913905181),(1020,1192337413392882056915111),(1021,33484825289),(1023,201509),(1024,33460399252),(1028,1755833661009097944629),(1030,203559),(1033,11839114910345),(1034,15349720893485),(1036,32257929774),(1037,16037049354893),(1040,4564446416066900532),(1045,25682597543),(1046,185137),(1047,23399061133),(1049,213813),(1050,17349561874544),(1052,215863),(1055,32805067465),(1056,62771935),(1059,211771),(1060,17419512426677),(1064,222011),(1065,17350644529272),(1066,13217241003549),(1067,33349000238),(1068,17139791915673),(1070,8425033529381512),(1071,53304491),(1072,33480855193),(1074,16516061126702),(1076,16037592256137),(1077,32123213455),(1078,2129363844435553288),(1079,2273100447004600392871),(1081,14319869312144),(1082,7259957204163206),(1083,217933),(1084,219981),(1085,211791),(1086,8918442332754073),(1087,27017948296),(1088,14179604701327),(1090,4294045636832810511),(1091,4298139015328780),(1092,45788465164),(1093,45700749),(1094,4566173483504338057),(1095,29496514743318),(1097,11842745355919),(1098,13217237851665),(1099,29497051616282),(1100,49632923),(1101,539329297475363698656260),(1102,2273154701721233339030),(1103,8495816743920270),(1104,3501489288103136388),(1105,5922471102452356),(1106,28491950109),(1107,7507623408116362),(1108,8918789832168130),(1109,22962928652814),(1110,25549422234),(1111,567718889554801260761604),(1112,14041896262276),(1113,24337789573),(1114,17143959761079),(1116,12393570708109),(1117,4402419562538360844),(1118,7190004537305741),(1120,12390752086044),(1121,16040145817797),(1122,17419776673986),(1123,8777913276649094),(1124,14252498297486),(1126,26488166565),(1128,17144362944706),(1129,12939161532441),(1132,13766353039497),(1133,14041903602308),(1135,25809723457),(1136,14592593963652),(1137,17143552896681),(1138,28357499529),(1143,8775501788295826),(1147,26212336152),(1165,16386830994574),(1168,28635902614),(1169,50686637),(1179,12530342776463),(1186,31320001161),(1193,14252499099281),(1197,11565311006345),(1198,33888002168),(1200,34022468244),(1202,17350657110128),(1203,25814925356),(1204,1644756387011726436905),(1206,595841864648026702678659716),(1207,17133874262673),(1210,33887968302),(1212,17340701931566),(1215,8915070627129396),(1239,33887979200),(1263,1959072183070367490191),(1268,7188076605747213),(1269,4492424075128156822),(1282,16930540709017),(1288,34022482645),(1292,3104081186079185540),(1294,25953394335),(1299,17418571599042),(1300,3391712454533980680),(1305,65399013),(1311,1173364647401579100835974),(1312,6415535634976902),(1313,6624438387745288),(1314,44592568844),(1315,17136699139222),(1318,28491950105),(1328,23932512403),(1329,50687663),(1330,16516871413812),(1335,3392558803611570697),(1341,14250883759761),(1348,4566420529758962876),(1353,2338007311237534287036),(1356,8811378329082027),(1358,7187524434016781),(1360,17350657146944),(1361,6768341562759232),(1362,33467740819),(1363,27022144150),(1372,50683551),(1373,17350247147173),(1381,33327493240),(1385,33484804777),(1390,8455127409114141),(1392,21246311454),(1393,33484288183),(1394,6133646861818920),(1400,33860678160),(1405,8390053165866123),(1406,29039080072),(1408,591423189631719102507551),(1410,4422058845461389506),(1411,13011110677141),(1415,16662520235181),(1417,8600951756747309),(1418,17418833472196),(1434,32260022326),(1450,19360135184),(1462,17074682392600),(1466,33885859864),(1469,13213499949085),(1478,529828537933653616107524),(1479,17061790674973),(1489,17063669723165),(1490,17338547632157),(1492,23130361487),(1493,16593392080073),(1494,27960887337),(1504,51199041),(1519,8777430504675472),(1522,8178677567555720),(1525,5660997938939976221),(1532,7366886725853833),(1547,8739762410117645),(1562,26146317333564),(1563,11565283687960),(1564,39919647),(1565,6766965536346141),(1566,33862775320),(1567,17339898198056),(1569,64317077),(1571,66445868),(1572,11839114910340),(1574,2236387737540332716096),(1577,7614212821824145),(1578,16513104887324),(1579,17343117850688),(1580,10878116183064),(1581,17068245680174),(1582,7259957204163209),(1591,14179607584389),(1592,8774264563774097),(1593,8493684685091473),(1596,29976239749),(1598,3392558815444488733),(1610,12390749988892),(1613,31317641865),(1623,16035842445477),(1624,13213499686928),(1626,5660817893913029149),(1627,66421429),(1628,17419637979317),(1629,7189451020506249),(1630,213819),(1632,8460289044455561),(1640,13766481745545),(1645,17350644554798),(1647,4566454200288515226),(1648,17068247284788),(1650,2273100658525699920039),(1659,33878540372),(1661,17061790412816),(1667,7613181492802198),(1668,4494115953346694308),(1670,16524813914798),(1672,13214557417489),(1673,34022478005),(1674,4494292637446152386),(1675,20493313791503),(1680,295535712162958065968365078),(1685,11056628142729757),(1687,45701291),(1691,33481125529),(1697,17419504545461),(1698,8918789685602969),(1699,2338006959670036639938),(1700,33484300969),(1701,17418426616452),(1702,47270541),(1707,8388132652801695),(1713,33483509464),(1720,6836301899043977),(1727,6885977045511994415),(1731,16380782779533),(1743,25802866719),(1770,33885874228),(1771,8883536446681104),(1772,17350641381428),(1774,28367202948),(1776,5660923447027194394),(1777,5660817893910927901),(1779,16518491963446),(1783,22186109061),(1785,8774261609407633),(1786,8775229331034760),(1790,14182002490911),(1795,16521178949696),(1805,32262660112),(1815,16521161648193),(1818,17349581853388),(1820,8742242760060944),(1824,65392839),(1825,16515260764176),(1827,8776879538801800),(1830,13449173369910831),(1840,13286388871822),(1843,16661580728433),(1844,17140997254809),(1846,17143550808771),(1847,65111744),(1850,8918230654850180),(1852,66421421),(1853,17143540567176),(1854,24204102283),(1856,2217814751798360351369),(1859,7191376240384649),(1862,2217904083270107237518),(1863,7613177330476177),(1864,33348768424),(1866,16038668087956),(1870,27287956622),(1871,24607800977),(1872,14252096430734),(1874,14868013200017),(1877,6489096157701104168),(1878,13766481484425),(1879,16589222912648),(1881,15967122168456),(1882,64828052),(1883,55390868),(1887,6837676288580230),(1891,8918226897279620),(1893,8457464687157312),(1894,4186388964260782212),(1896,8389986461243046),(1897,8493755160682129),(1898,8495816744968846),(1900,14316103605383),(1901,16860475116164),(1907,11634164964492),(1908,33472999081),(1911,33885880384),(1912,5921439236297348),(1916,29175148210),(1917,24203315844),(1918,7613180284842641),(1919,4006810749039628455),(1920,32527967893),(1921,6132957785692806),(1922,24204364437),(1923,50687647),(1924,28507738309),(1925,17142341011592),(1930,16588411839116),(1932,6415535634980488),(1934,2051487103507484191878),(1936,16451776092296),(1940,3501173316352808070),(1942,16588946610312),(1944,20574184069),(1948,13769684058143),(1949,13214557434909),(1950,32132127911),(1951,27017948305),(1952,15829951401615),(1953,27025814161),(1954,16589228957329),(1959,4348835413800326276),(1960,64828040),(1963,1765056935134679604873),(1964,8600133716494996),(1965,2309849960703174187652),(1966,31197055017),(1967,17133872688273),(1970,27432946313),(1971,5118802021523403796),(1973,3500960628496994436),(1975,16383207119502),(1976,16383072346766),(1977,16589230792337),(1979,17209723291294),(1981,8918790503257282),(1986,16861684124292),(1989,8918790100594882),(1990,4494115953346693256),(1994,12531150970023),(1995,6696735323741704),(1996,17416687291012),(1999,8386960110411272),(2007,17131724417160),(2010,23399061130),(2013,12531150968997),(2016,1197068912471351846581386),(2021,65398935),(2023,529874654793837889986564),(2024,7332395190661777),(2025,16661581515970),(2026,44581034508),(2029,16797136160921),(2031,8879679303867432),(2036,12942121703469),(2038,6274107029609003),(2042,8175715634696237),(2057,8175716446294061),(2058,8879676340338712),(2090,16518489890862),(2108,3212336958408251945),(2112,24204102276),(2125,3068222044403683876),(2128,16518491439156),(2131,4401293109648187437),(2141,1959109057245781201468),(2177,33484301039),(2188,4401504215877311013),(2209,16035842443925),(2221,34022468279),(2226,4187375502147007121),(2227,3699787515171247238),(2228,24197004340),(2234,8916930101082778),(2250,3665026206698516),(2251,16654588274325),(2252,4511425704497862283),(2253,15692245060245),(2255,8811378329066123),(2256,16524813884583),(2259,17418568697005),(2260,17418568702658),(2261,25250002992),(2262,25543124622),(2263,13218340175924),(2264,33460399240),(2265,13357121610372),(2266,45700751),(2267,8140671262207122),(2268,23399061135),(2270,32930355365),(2272,53303467),(2274,156453),(2275,11841933744778),(2276,26486067365),(2277,7331704502825617),(2278,87693),(2280,16731107871918),(2281,199467),(2282,45176458),(2283,28506688165),(2285,27432946341),(2286,13012455741605),(2288,44124813),(2290,14868009003144),(2291,8460291861991589),(2292,26751087758),(2295,27019522705),(2296,2273154701721233337481),(2298,4566243645827679420),(2300,12390349482628),(2301,8742729321386152),(2302,5921439235773062),(2303,17144231355081),(2306,16860476164740),(2308,15693455116932),(2309,24204364420),(2310,44911242),(2312,15692245060237),(2313,26488164517),(2314,24204365989),(2315,24203315757),(2317,33468265096),(2318,25543128217),(2319,45176453),(2320,15691171057829),(2324,33484826777),(2325,1182643179880025184868996),(2326,3392699689545523247),(2327,15828877659791),(2328,11839786261130),(2329,15696548432516),(2330,3212407602299559465),(2332,7365372880950404),(2333,12389946035844),(2334,7047339143139972),(2335,38272275468),(2336,7050432593597062),(2337,4403895599917593),(2338,15695473642125),(2340,16524812327084),(2342,29032788616),(2344,14866129955985),(2345,22722979985),(2347,17144230531737),(2348,8918790100583577),(2349,16864778488452),(2350,17419511098025),(2351,17143540560532),(2352,1736990112672211292710),(2353,14539540475451930),(2355,3753903957592019516),(2357,8738113142679581),(2359,25953398447),(2360,7047339142091398),(2361,8493540665006216),(2363,2290879388185851357230),(2364,33484301031),(2365,33483494071),(2366,23126945836),(2367,23376050819604),(2368,29980716206),(2369,32259502644),(2370,14246312750225),(2371,15759486568584),(2372,8918226896753796),(2373,16513913909790),(2374,7332601490144943),(2375,8213862748890262),(2376,33484820693),(2378,4402139599398264877),(2379,4401504215877573157),(2380,66122298),(2381,16588423123601),(2382,15829952974473),(2383,1182753896725525078029450),(2384,8178604277584548),(2385,17419511114434),(2386,13286388870289),(2387,25951820958),(2389,3391636861363692044),(2390,8460701361315983),(2391,4546042442127009304),(2393,17062864154648),(2394,49888915),(2396,14321487258247),(2398,1876493555806275613),(2401,4403268670215762066),(2402,4403268670215775896),(2406,27417975433),(2407,4403688948722071564),(2408,14316372039813),(2411,5118802502559740948),(2412,14592727393421),(2413,3212555566740691498),(2414,14592727389828),(2417,2996164038048895526),(2421,3248858404953020971),(2422,12392635386509),(2424,6624298947344396),(2428,6625946055496231),(2429,28494080651),(2431,17349583161548),(2434,14041902029450),(2436,32265819813),(2437,31326309001),(2442,34022468292),(2443,6274095890325525),(2446,14389802781321),(2447,8178469798251177),(2450,8775843361131652),(2453,33484820633),(2460,29974671400),(2462,5921852599843869),(2465,4494257177252431029),(2474,25811287104)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32075,get4 s32075 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32075 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc8eaa0e3833711183360ce9f4d111df0e0d0a0cd0e3cf0e55e965258f83726f18b0a3ab909e65e912e46a8f5e28c8f52726965636d964e0819da909fc8760448a9e09f97ba0f9966109fc27e3ce9f9509fc876044892e0bc89621e0852e1498f5e09fa2168318eaa0cea22655e82760e39ff509fc87621e811224b82f224889621e0852e149827e8288eaa835857e09d9fb909fc9621e0864221d887a044892214b8526111827e1c0c076409943109fc0763f6827d111c87615c833a3ce96566a495cd09fc276072a24e0ce8d86595411314b887a21d831204487fa258878223c88ee149893209f9b6a8b48116302868e66e427f34e87fa01e831225082fa2d787fa258878223b894223c8446302827e200868e3d799b109fc7fa02d8d3a01e82fa0119bba2e883123009ac609fa3de63989da2e28eb6513427f1fe80b634e807a0be804625888f209f8d5e1c08ad62929ef5111c9222e892de3d794ca6b18445250cece2c7a62a39f88e64bf8eee3ae8eb644641130c4852e21d89aa25087820ef811293b49432699e0e25049a723389a526ac8764109bb5269cf0e3ab8f5a5ec93026f18f5e65e9ba646a9c9a6e598e693549436da8f5a6d94933152a37205c83b114bc8766df852e3d69b7514bc87621e852e63097960f996420fa94be0c48c024be869a1fe8ba26f992de23b892203e97f22c699ae78e975924bc876025452f21d852d248c07e247a40a3bb49132fc919a31e9629229cbf22d1486715aa0de83b86ea8384857215a0ce89586fe88d4857215a0da1b9a241215c7161baa0c9213cf3a6a448433518e1a686482f36181c5208dfee15aa1510aac02a0aa8a91200cf5e59a47ff1fa814d1fcc14e103a3a91f9c7e677046f71fc87fe83886f689d47ff1c386e283747f3856a62e82947ef00f802a06e47eb009a5b91f9dde602387bb1ba9db91eaccfe30447931c487168299d867ec95321dfc56a82847731c9a0e2158a0cd1d7c70e83b857e1589fce8e6a0d91d5cf5a611474f02582f11d0c502657473f01f84491cecba257147331b286c6312803e1554723331843e0c6a43643f8d3508cc0b608c822e0e1a43a4ad45e717981651c6c9924a28eed1accc428e846731ac867250747033008ba21fea65634e831201e9bba44e92d91bbc68661f432b95a832a0ef87aa8dba45d1b7d4720fa973d1b5cf6a68546b30f383da4fb469b0c493d690e46871a18f5662046870f386833d5974119cc3da0fa96f10a5c1160a58a81184c6ca3088e3a914427f44093bd020cbe22f081b22b482062a5808209f41030408351172c79a1ed43c720083f60f145a30bc91c21d7458716185a289f86e285b45a31c486ea85545878a5a15a1bea27514ccba242443c720083fa0f144d305a822d11dd8020fe958911cde72641446f3998e3d11ac206148445f2e68a1d0b2cc8e16982c9111cd1a950442b1ef869e10a443b0f38439110c02291d443b0f995a910cc3ea510442b22f84621e444230fa9425107c3ce632441312287b9103c0263e243b70f693fd0e6c3f6500435f0fd94150cfc3ea51142f70f395bd0bbc3ce63f42d30fb96f902bc0ae32985ce11c42cf0ed85210b1c5b20a7dfd20334297323a50d095c2be84141e37d984d28a941a30ca82020f0419f208884d065c85620b979505ec6128dc414722988ae6d540f31209a5d03bc3c214840eb05a855502acd521648c8e1f740a32c58b123549fa501cc77e6f4405b21d8ea5015ccce183849e00c8dfd013c79e01340533288c5e13c8eda0b3404f3338c15005c56a03340030009dae016801601385a6247404f0009dae01680160159e5e013805278f9e4e7868b0e2da8b527898ef613c8eda02880721d29d8a2c88dc267f81160ce96cd028c0023239dad01cc00276b805a005807e90440572c58b0e2da8b52325874e015404f0139d260989e19015cefa3a6404f0059e1a4729d620138256015404f0009dae005807e01685a27c29e5e0149e3e7938b0e2da8b520139d8a7898ef62c887163b69b9d015c00276b801601f805a1689f0a797805278f8b0e1d29d8a2c88dc209d9e45014c00276b80162c3a3ae2819e45005de26015800276b805a00585a6466401773880560149e4e0009dae0168072762833e2d48b6e0d78b6678f8a26279964a1c5801679740570149e4e738800276b805a01c9d8a0cf8b522db835e2c38b662da874e7978ef63b696ce2c89e3e326a3ae29e8a29014dce20009dae0168072762833e2d48b6e0d79e1a13b8b162c48b0e320805674980521408cc65768c56028874e7978b2278f8c9a35da391028c05a0009dae169995d01ccb0e2c68b6e2d480921d282f5014ddee02a8052786825e13b833e03a8faa01c808e78886e6273408f2c58b1a1b4407378684ee016800276b86da1cc89ce78840570009dae3209ce278684ee0168b6a2db8b5202285a240d845a0b285021b68732762835e77b87b678880560cf89ce02a87723ea907a57c80ea19b87e5) (ReplayFast.packedGroup 6 0x5eca0e86540632598d86018416f07281e5018c87a033817a21e801665b8d663e7806243e87ea0f48556782811215c8a92005996e05e887a7828d663e780623cc90fa1fa83d20448f420ad83762588d7a0c088ee23a843610781b205b8b522c69ae257e41b31ad9626059416f7e08ade0a1816e38a417b21e801665ba4a63618d663e78f423cca42a05e83a60c69d6e798835a2d59eb60338446044417b3618d6621e8f9e005996e06c823a05e887a929996e90a814e04441b33598d8621e8f9e005a4a665ba42a05e811206c814d07cdfb21dfa0a506cc17a0448f423cc887a005a4a665ba42a3598d863e78732111417b21e80cd018c01604683520059e2a018996e06c87620be830e79f40630058aee2d28062005dcf20338016259887605e81f204487923618d663e78f423cc85721118a9304e83ae2a0dfda96d47932598112005887607c879208e8d8645e814d229c5720ebc3ae16146a349b8c0a09e43af1b886ea20842b7001884e2ff82067bb423b1b1803e00a9ce9005c96621da42a2598876466a5362a081f205e89622a48022009807e024828e796827a2b78d663898f9e1468eee229861e2e9a50208e84a60eb87821a880020ad9d920059d150adc0ce04485260ad95820af97e92a4c96621da4152a0c96621d9a99072c02200c81c929fdf6615b9f49292c5c68144a3b89a85de81e405f017915d213c97a2134a338a7a02215da22128bd05a1a44a2b7d4a26a048a1b5289defe81481227fc4a1f1408cc67a04a0f180856685947f389885628a8432f25d897a2ad800505ec792259887673c81f21cc896205e832e21d87f204480cd1f6c15e1f64a0726c8c55277e042807857a7f949cf0f983d65bc49bf26fa17e89185628a049bf26fa21615ea13d26fc56e159a15926ccbf23c48e723d149ab26aa1b6158a1c526ac57a15ba1b1213c9761b480051d7cde60018745152ce8293c429b94a829a815856a89b429b160856680341f365b81f2259887a0a6832f6a6884e905429b0a6896225988ee3ce9a920cb95950aac03e00a81c90a6d96e07c875e0a28aea259887a09e917a2b7896223ba4fa04488ea1528f423ce8f320a68e26053808e1e784ba5728a0e3f482aa0e29f811d7c96625888ee21ea4fa04488ea152996e1e489aa1d785723d08f32361807645e81ca053815a058808e2fa86b699c475f1d7959526ac792259896223b887a93e811223a854a65ba2b63af8ef20bc8b522d58f423cc8d86111a33e1f6c07607247933ce89651d7c7d61f6956e0f395a11b0c5ce86d41f3259896223b88ea07c98de26a855e26c817a04486c208e80360ba855e3d08f3a3cc8d8645884451b0c1561038f423ce8f3211141f335e81f10cbcf5a1da41ff10e918107cc9aa157875e07c8d8645841f31d789aa259811207c81fe2b78bfe258855e26c817a23b828e3d08f3a3cc8d867bb86c21119e020cb944e3778ec60d38e29111c57215784451d7c9aa2598112258855e26c817a26f826a01e85723d08f3a3cc8447053875e023879211149bf25889aa157817a26c8ade25981120a380863ce89be860877289585628a549bf1d7a0b61c5a1a91d7c7121d749b323a88ee259887690a89b22b78c8e908a5a211649b3637a41526ac96273c88ee93e49372c399bd1b0cec201286c238f429b3d08f3a3cc8d8635e8e1e38682860a2917a01d8b8e91981ca00c815a05881320a6870a2fa8b72286484f01f82791dad5c20f389a9152d05e152a3720a1827a00c80262bb81311b4cade2ae452f2bb9fa1107de86697841e14b8ebe8fd452f24d9e860c6a4521ed8d323109e021b49e6200f81ca15c87921d78447208a16d107c7a61e78e3e327430335e8f323ce887a04582968b28d027a8879e38f944d044c3020f381110d3d0d21ed427f2e89ac63049ef691441130c0834e21d811249d843a09f8f5a63383773cea4b10d3c876044830210784460c0434b0d39bba0d2430309f887626c827e04488765be830221e992a0e997923ab8f5a5ec89620dd89090e9c96223a9a5d0c0c27e21d89b20c0827e04488765be992a28e94c621d97923ab837721d97920c2923221e83d655e89622e8884e9519ac65c8838e5ea83765d6861e76c84a10ddcaea2bb8ade5e8979e1e197a50c0c27e14b811221d96fa23483763c3881e5db85262058002427997a26f91aa0e9876a2739e1e64a8f5e5eb83020f58f5a55e97b20c68ebe1138ba23e543033818301273c64e190864a5c893fa0c0c3d655e830228e49b33d797ad0e9d76e5be88d23c3890a5e48eae0e98f52177a21d09fc11221d827d26bcba2571831a3099886523427f09f97b926ac3d656742b70b082b659e49a70838a2d250d4f6001a36519ac41619aa15924bcb96244444704488763d7827d0e3c44a5839e610cdd1a23bc427f0f398d5044c38e21d811209f83e60cd438f21d827e28e97b90cdd6623d6965909fca9e09f8876044892e0bc852e25888921e088ee14983365988526)) (q (ReplayFast.packedGroup 6 0x95996e531cc92a31c4ff340c9b4d3f9cc124688cdb3be8b5a33640c304b81362e880c13f7cf5a6164fd76058f5660644f713d84c287f4fd312f9f7d13bc4ee8784fcf5548f5a5564fcb4b28f663d69cc53f1d5563d995513eccf5657a4fab3db8f765574f9f5478f665464f8b3f29b293c7cf1e7e384ee8b84f1f13d84f27df4f03099945128ecf5668245c728e85c6170a0993bde2a6139a28114dc94614d4253094a0913b6e08e81fa09a82284028e28fdd0aaca1239c419f0aa819d3b1cc9a65c91993a6c16a8ea4a073238a0636b4e733888e713a2ce26660414301d82760504e7332e850a8f348d3322a48922dd77a39c97e5228c076778489b23488a222688b65fe48a35dd88a25e34e7314992cd398cd5242fa33215648d35de97e6233981922ec076915489f23488ba2279c6d234d91665388a263d48bb22e88d26ff4e5b01d9d9907ae0e61579fca0a1856a08081ea7daa0d1395c55e044888d112c73e11280920d44e3309a850d29aca6a3f942a70a9a5b1383dc2e2609c3d380c3ee06081925434d27308a589339c8fa6cb9b926f69c0a22f9011104cec61044ab379f8d351aec006081884e36f42d70b586ba5304a47339898295e41b706d9e59086ca460864a6b43b8a69230c8c2349406f01b8e59067c32e2ac4197067819537fc90e46f463f23c863d10bc42e7774c6b25d8c6936ec73604e446f3ad846d2edc26a40941a323d81a1166c59a2ed4db3005980935dc8c26904d5b295a175355cc423fc49bb30b89b934fce7e5444b373ae8b35349cf0a58049fb2de89f918fdd3e18f4cf30c49241037c0de7e24c6b30e8c5231a4ab725d897a2ad4cef6a5a62932dc0062b7832d0b9ce8e0b94cb36b89ed50b9df960b94b433a29a910b9ce8e0b98b4242c9f5e9858eed32bcf7a3db95550c9ca4e0c94ca7734914d327c3829614abb2ae8005324d07e34b4c7f00181f92d7cb5e0c94be72f08be531ee29a31cc9468b54c6f0cb91a12b9d1a29a1496f3ae8ae525acca225b896931ac75e25e9aae0014747345a3fe2bb8e2a3ad8d7a1d14c5f3d88c5d319cf6e5594c5f3db9bf5172c3123008ba274785ca0e0a50930acebe5024c1b00c84a5303c2c20ae96550c5c31603e83611c8c7b63bd85061c84bdb926810a8d998a68e588f9172c3122e88ebe3058c26477a3de2c682a61724ba723d915910bcf7a3db842d2e3c3123f683b20e09ae209e4b6f270a3292c7c552009845129fc59a697480381f910a88640af31880ad1fcc4e285747932f683b1121c20646440d37528b5a92981160c68fda45982d68d98486012879e07d80d11d5c4ae8654017005879249387561fc9842200984a359827d200c79230647f31e48c291d5c7921d5479b2e88e82689a2067c58e260cb47931e68792200879a1fc914a0058d3a1fe807a2e89ac60c48c0279f80fa29f82fa2c79bba01198e62768b8a2b9ceb65874a7f34e87fa01e80fa0c48fda303954a3d58b8d200c8021e64a0f2b79da51e6c0162e98a0e704938e2dc869a23c8799283ca7e4528ba60058312952879919fc10a19f458b064883e149864e162903a40f908e43c948a2c149cb2728e01271c9c62be4017283958e2b9984a6138f5e00598412b9cc1a283c3e62b98b6e2834c4b2ef8bde3d147571d5984d005c01652649af1e086990bfc8460dc82fe6f0434f0c68ba290d8ebe309a6563bc98860d389ad30acf5e6134c1f3d8984d306cf566134c173009cd263840830e080820124c0f4e598e12e3d39a0124b1f22389652a4c11a74048031e483ce2e3479b2dc8d3a1fe807a1e69e0e20083122e88b1e0fa8dc265b9cf22a486120be80ce24c869e0118526629a239301d08e65a4bd7953844f69b8d1a2e89ac61134bbb01d81292e9c3ce2e948032009be12e9d93a3d799412e3d9423d5993d2dbc0623c049ab26a8b6d2dccb723dc8f5e72d4b7372b8f5a7294b6f0f98a0d1e6c79a3d78f5672a4b1f6d28f5e6d04a936e68f5e6e84a0f5b58f5e5b249ab26a8a0d214ca922148f5a7164b0722f9bc526ac9aa4524ae75b48f565b549ab26a83e65b549ab0058f5626a4abf2baa3951f8c3121f89e5129fcf5e705482b29f88292adcac60014a974548eed2a4cf622144a7f3d89c0d1fcc7f23d58f5a72c41ab06aa2cd283c3e656383ee5a549ab0f996d1214dc623dd9cb520adc5e71847f372d8f6672e479b72b8f6a72e479301891491dfc7a21e987990b8c2e279847632e68129180c19618046b77f485b2356419f214819d065c1965ed882a6de46036db9b8e21197990c9c2062138ade0c983770a280760a141670598f760dd457b6708f623d69b8915be02a5a944473d599e910dcf763d89b5d107c2062b78abe44f8be28f44327081804a0c99d3a95c43a70e98f5a7109c322c99c590e9dc3a7188b2671243776788f5a67a43037028f5a70042b70aaa5b108ec9aa12b84b629f41b306c823a15e857e815423b853a2ad06ce1a285b85827fb417b180817a15b87f1) (ReplayFast.packedGroup 6 0x4b5c06a36280ce38186be19483ee048e01a0489ff14b2cd8a4b1cd860229161130c06a36280ce323a3c2114816601f86528069ff21309efd4afc6be28ec3ee0fa8a394aec2667bf516701a8d8a03386be19483ee8069efe0978a3938cc08a763465301a86be36183ee06491fd08eca3a0fb86bd06fc23a0b181be19491662598e31459cd1a4598e294adc27638a465325986514ace1b6174a269194c1be0b1823a1948e3338c85ed194c1be0b1806a36280ce19492ab1b0863610d41bf25981be4aa8ea610b82c608e8d9a2a18d6e21b832e68452af8a88e128c741bf4aa823a0b185ee05581bd4aac96608e92a201a8d1a14452a31d582c549fcf6a559503740d8f5e3da9b61073c9c649f8bbe2f781cd21bce6621b527f369922f35389c53ddd5163dd955147dddca79b8562000423b259823944acc865194fcf5b68f723d696e11adcfce3d78f72558465f304952508ec23a44682c608e91c205284b517bc6c218d9275052c0b605286c249d44b713991c205085b108ec4b6111823a12d86b617b8d8a03391f21b0865309b817917bc6527ef86c24a591f646485ee48b865e3db9471194cd8a03391f24a5912a191945d12dc23a470927e12d8f8a1b0929609a865255144b71398e26470823a3618d6636284b603386c27f480760cb843634581ca09f813149fc23a49f8f8a4a58652195907d4a5e1c688685ea8aa527f13991c208e8d8636284b603386c27f4807629c812e345843508ec63608e86b649f826e111928f362928705e80cd4a0c3ee45b527f08e844608e86b61d5cd8618ccd8a071429f33f87aa8fa423b18c8636470823a7ab826a0a745b38a8875687e423b08e85b24708636363a59908ec63612d80ce7f4823a0559d5a01d81c22b88e2a345806912dcd8636280ce7f4815608e826a65d423b12d823a84a527b304a3e949de0aa487cf7a48752733da951d3fcccc61e248030f39915171c5c62004f1f3318cd243095a63964b3b3fc8b3a3f3865620044fb3c7a2a68a084fa7d94ef73fc8b3a3f386563bda15d48ac622257405f7d9a07e8a0a29e8a98ede0174253094a2a1320cc82140845200880928f281e517fc5fe48a525790d8521493e64a3be524b13b8739490da6e43084a5136c022136503341f83ee4124f9b52c8f5a52e424f0939485048d0323e69efe048a05102be04e7eba5e202b4f030fb83e64f345fb17e9f65093cf02093a07d48ed4a60fb93f51b0c6c2916523301f9db517ec25a806453b17e8f6614e522f099945d131d71a86544bf13184be8b844ef3b88ee68f880c1132c4ca13b41e307884c61309f8d13ce1fe13ca1e113be1c613b9f393f4c3ea54744cb3f49f66132a2813f4c4c23f451df4779fae0939efd48acf4e6d552272e48b9a8eb52230fb9591487cf5e6cb521b7228f6270f51ff7128f5a7104a3b5468f5a54846d71b58a39446d16e0fb99de3d799e9408d11a4084fcb47f8fc9484d9a63d599a93f0c3ee15b83e241f49cb2e69c8e3f089c9482d16e0fb83ea51746d73d786d5481d0c2480cefa2e6813547fcf724ae51fb3dc9bad47de1fa89885ea8c751c312da4c287844b747084b6537a17d470df2212c9f7d134c0c613445f77209be917bdf5217b9f91139c5f6139a2e212ca19946fe32668ba09513ad1c27e4444746f8f6e11144e797c85f5138c4e28669f2213ea17d138c4ea13884e67e351f36648f6266a44eb8b884ea7df51df091825a7c151d78149ff217aa001474e19e81a85fe8634af793d9c822b18af53eccfb257951cf6b184a5470df5268b9f0546fda163d899e53e2cf8a3db8f626d845ef17a9f39178d1be17ba202178a26946fe25a8c185ea87c51937568ad662e45f787fa12a139a1e117bc5f617ba1b5206cac62068af5133e2a68a089561338622871517f0fe95993eacfaa774906145ee01a091a07d173e062173a0c145bd72e3d89741459c27614546bf1af915f3dd8f62618515b60391473d7981906fd14606f515300c802604c514b39a88e51a0c6825cf401b0978019451c076143513f733905944ec9663a9443710d98b5448ccae545511b3de954116fe24616fa2d522ac92a22a9915442c96610b4e9f3a78eed440d4ba3d594b543fcf6e53450cb3db93e1431d3e63d593e142ece8626099ed42de046092a08d42cdbfa643509367ba4ce3a1508b033894e41f864a3e25087253907f658951d3eace5a69b90613e7cfaa3e746c31b0a07a16ea07141ed0ba25546c317086c1097c25e81242530949f89418c512333a541396ce5a147505f3d3a299416d35a3d893a5414c07e45150235508f763db9cbd407d022407504b5aa9415410c6865cf503f5568f56555503b52c8f6652d4d773d699590c2c30a35d50374329b5128eca3a681503381485d27fc502f5668f565674fd73f590273db8f6261950233db8f62725501f7118f5671248d723598623d5985d405d4123d69419404d85a3d59855403d46e3d69475402cb5a2b1500757899f65574ffb))) (q (q (ReplayFast.packedGroup 6 0x2a823e38a8aea35485923238dae018824a12a8aee8ed80ce100827609c865202b4403052806e381816a02a823e38a8aea35485923238dae018824a12a84264b5424b1648c8e033a3c2114807e078824a45b40ab25980aa01b8e2a052816a1648c8e35484ae36b806a1968a86468a4ae168807e1008459168cfd60988f0112bc14a05a859212b858f90f85ed12bc16a0528d8616380aa12a806e38a85920338e0608e84ae98e8e9a02b818a132d1fe3d8870502be01a7fc80ae81144af08e8d86163826317e82624ae40ab05280aa05a44033368b4105ac06e1448169086c032938416b0868d8e01b8e2a2b380062b88aea1398d8635f814a354853a28f91a2995813605a421b01b8512086806e1398966111421b01b8512362806e0868062139814a3549da215388f219c421b01b84e638a8d8a0338e0605281662d3821a08f8ade2bba39a45b83ee09299d267399da67580d60648f85092c3ee28999d1086c06e1399209048d45e3d8947503acfe63bb406f052806e04880ea259859231d8d523a9916634287dd03ad9361648d523898d868e6825e086900603aa4e5086c59231d8d1a9104123052806e64da6123898122109828d048c06e052a612164993604884ca4934123052806e9848592389858e086890e64d825e38180ce09284aa048901660b8f5a54e424b132900d086d936389825e0868d1a08e421b1648c76910406f259806d06fc24a82440bb23a854d01bd00a31d814a35484ae1f6842e0868d9a985840202e8d223428116043806e2bc827206f406f342842e98a8ece0cb92ae3448c124868e2e168882a843867a8c2a322260806d02ec40240287da10b821a366814a16784ae31d911a3df85b22848af209c8d2e3ae8cc22b18bbe2f48bde3d18ee63e580ba63e915a14dc94e8d5440340287da10b821a366a6161578e8a4ab85b2865a2a28c7a1fa8c284021748ffe14da2dd086c7da10b84ae4028c760528d520338da64598bf63118d0a3418eba4468f7e26aa39a4a591522e88532947821a7e5830e29b8f2a8cc9ae1454d1528ea49ab668a3a9086cba20428cc23ae8d063118bf60d2a51e4b0830e0869ae11f6c4ae38985b247e44af402814a3a9806a7378e263618d8a98580ce12b8d02347944e26c87da045810e46d86be19483ee26aa04680d91fe26083a63b59c3146dcea601a8d8636291b51f6c06a3a98d8a0338d864be865281244af3a9806a36280ce361900a05281661f686528069ff212b9fe14bec15e65d500b25990094a5ddca79b857e74d527f314913d402d00a470850e446516710b8d52369886e44fa351402d1c2402814a3468e26459859e362825e0a38a3d459c14a40291c23899166493c0ce05291fa2438d1a4938d8605a8a3d493ce263468e06071825e04893ee064946147ecd163898d1a1118d862d392826749e12676a4ce673500b40291c214385e5402c50e402425f8a8825e7e2426309885f9459e39a0a3500b470900a052853a0188d8a403816b354a39a155816a477500b470850e0594e1301a8ea63628d860719165382ce123824cff3d7927d06fcab64628c124688f463bc8bbe402414b259814a06f842d13dc07e49341bf06f84f601f814a4a5865a47e80b64be827238a8d1a3458cfe247928a04c961e25b8e6e91452fb02d865a01f812e4bb92fa25b8ff692ba4794bec07e02d812e3bb8ac292f8fc14bdc5aa055a4714bbc07e3238452992896e3be412f3468d1604b44f7052842e05284f64b9c1e24b6c51a11151fb1b086363e24fc33f08fd513dc14a4a58d1a1328445052d29606f8c8e05284f601f85ee3bb8e82399a40a35c8fe6311913d475c07e6899df517bcc8e362845292ea41513dc14a17b81e21469119078c1e213da1c5289c19204845ef06f9296052851a178cd8a689a429052d29606f8a2617b91d6366814a1428d2247e92da2bc820a0819276178925624152db06f929628991d6052850a34891fa16a828d47ecd9a16a8b0231bc01a70d414b4758d7206f8a2617b92963238c6e47e807e052928a09ca64a3a0832e0cd4c6f4758d723668a2617b929606f8c8e47e807e4a29de23a28c6e14c51fb28992e5475ca2617b929606f80ce247886e4b984aa3488d0a4b6823e4bb91d649d820a001a3522bc92f68a891fa15a894689152f72bca0494bbc08a09b832e8d491614b6cc8e4b692ee7338d6e2c092ad4bbdc36416801a8d48b014b6c08a4b652e71329119289d29606f8e063468d8a389a3c2033891e00684ca4a08a268a852e36899a994b6c5aa05581c22a1832e8d44e0b8aa8e0a8a952bf02285aa6244e133848e168c944f707884f547eca26384a26a15aa0513f1d1fa3f152b315a9f514a5d29644e501b814a00268b9fad13dc4f67ce4a2b7f2a0462c8a055289d1d61a4904e4068a2615a8a2913cc24a15aa07912fc4be13c401b006a2a14a5c9664a552ab16a882d4a5c1be01a92aa4af823e13084aa4b292d6142827238a51d74a591d615a92b1) (ReplayFast.packedGroup 6 0x6164457003842e01b88420068d4632e8dee0828236074845609d84e6167862e13c8b7e3b88c4a94644f308d800e10b806e3518cba210801a37b820a18b82ce31d927a3048bbe3bc8b5a94644e710b8c7613c445710b8c7614385aa13c401b08d81d2003806e351801a2108df2332845614685123bea65601f8b9a91e445701b801a21081d20038512115806e00688420748236146851201f800e3518df233295a61399a26248a10236686c22c081be12f94ad139c06e003801a21082360748966139842d006c966006451733f903d006c236074800e01b8d4610b9c36168861a14582c6323801a02d807e1428eee3cd8e6612d8cca3bea6561d8401b351801a2aba55a37b8afe29e8cba16ccb9a5f24517168800e10b8516366a59a14585aa14381d1168c00e70d842e08d806e35185a247781be16c8d963668e8a5ef8afa37a927e6a345b30039c3616881be4778236074806e10b912a16c85123bb8e8224845b332e8d2239c91660b145a3003842e08d81d201b8d4644a84e632e8d221458d9a16a8b0214382ce7438ba20cdcc120cd451701b81d208d800e10b84e632e912a35184f321b82a9139d2e214444cf37f83f668844b710b913e49e42ab44f8d11095cf2a1c242370039139087e5066e98f5e6ed41d325981d107ae31a7e289e68c241d30748236003806e10b911a07a82aa8f08c8e10b8d462108cba37b820a0878aae70d825e4a2807e04985323ad913e46841eb44684e6470884202d861a12d82c5074c00e074896644641e339f8949074c25608d800e01b84e60788c8e01f81ea11485921b084ce68981d240d44cf689842d130d18a38fa34d12fe2a2385a319095c25608d800e01b8d4631d884232e846637b92a62b69d4236782ce2ef9279115cdd61b09035095c96609542bb0939c85095c236003842e446825613982ab3239a2607a42570039c3601b82568f091de0aa81bd095c06e351800e32e8dee1198aca44691c23a285b108dc06e748800e17984e63238fca07a996e3a941ef898823687e41bf81281be8a841eb13981e201f8455074c4be133416b81284f28a8400f259800d03ac0620714073899856a813400f01b8e1e386800e01c80ea3628d82363806a1968f8a40781d202d816a16492ee25b8ff63bea63e2e4a2a242ea1f616ea25d074cd8a3878e1a078844614585aa006a2a20a3908503ac00e01b8e1e35180ce43580ea4a18c8e01fa41611481d201a865a6a48ae62b08e8e2e88b9a67ba47a09a8fd60fb856e0ae81ea14841d301b8e1e003807243580ea4a1807e03385ee10d81d28a8865207b422f062a555074c26a38c40eb01b8e1a07892da01b80723878d4638681d227280ce00390d603a8c8e36192e22d385ee784801a008802600b80920a3822e48e8dc23778e6628a8926380864650141d301b80ce00390d607480e907bdff216ea001074c06a4b18e1e006828e08e40af6738f6267c407300381d201b8e1e386862a379800601c8d8a3608d8e01a901e02b80d602d81ee01f92ee1d7896e109a4ae3be8ff63bb99ee2d88e8691e95768c089ee1ec820222590b107bc00e02b806e01c8d8e186a59a0b140af01c8d8a01b8e1a4b9407301b8de60018de2003861a18a8e1e3868d4603380ae07b8c8e01f875e90584522d0806a3618e9239d91621af86528c083ee7fca036967807107bcbb60b140af033806e3798006378800e18a8e1e3868d4607880ae323875e07b91a210983a611199ee2d0a4ae6a6a336006a2a20a3907e43f90ca24a825507bc0ce02b806e0038e1e01a85ce36181ee982828d12bc4ca260885102bc06e003861a03a400f01b8e1e3868d460b3816a323800e3628592363806a1b0901e4688f8a1d784263fd84ad003c16a323806e38782ce35180ae01a91a20038f8a1b085522c7802692ba4166a4899a2b099ee3f583ee15b82ba168400f02b806a05a8c8e01b8e1e0b38d46378800e01fa4162d08451003c0ae01b8e1a01a816a3518e1e0b38c8e468875e10999ee37885b636b8a5607884462d0a4ae6a6919a8cd91de939907e43190fe0afa0c28449f12003a10902bc16a02b84c201f85ee10d9a5e1b044c302b816a01b8e1e38684c217b92e200991de0a09f6a1b09239130c4361b09116477828208e40af01b8d4638782ce37880ae0e9cc1288140af05a8d8601b8d4638782ce3788a0632680ce3868e0613084aa17486be19483ee02b92aa045811e8c683e60e98ed25a745d305a806e387828a173c23a4aa8019168c5ce839458f8d6852112bd9ee3568e85109cb9239a8ee9100c56289742cf25d897a2ae416b01b8e1a1448169092c4ca033823a4be818a812416b01b8e1a1398446362816a6978de6001844635e8d4605991a238686163788c1249e8eea2f08b622e882cd05ac06e38684e6111814b36280ce03ace1e05e40ab389828501bc96601b8e0a02a814a3548ea610b905a44a80e902ac06e0528d5205a8c8e1648e2a02a8aea36b858e052806e381816a)) (q (ReplayFast.packedGroup 6 0x2ac0aa074428325981d20068ab6014800e3628d8e01a8446407896e3fd828299584fa3be91b27b28b9242e85ba8a742830748d8a259806a0068ab6003896e3fd8d8e40780521118d6a3608cc6389961e0a0914a98590ba8a8a2da135a19246c928a2e88ae5002c00a0b143373318d2e2e68335074c966014911a10b8ea6074801a49d85c63548ab608f800e44a880617f91a23bb8efa3cd8f2a2d48e61074c966014911a10b8ea60068ab608f800e44a85fe3bb84fa3a092320b18d52181841246890c23be8b6207445ff44a8ab63318d2e2e6833635c8d520b180566a1874117ecd521648c8e2c744df80684de7f845bb8c384de864417b8a8a196137a319015c2c603384528e4802201f81e638284fa153401b014800e333801a2138e1a387828202f843e128860e0b18c8e01f92ee1148d8a9378069006c00e01480563338d460b18c8e05e801a3a9842e49f8bf649e401b01582c6323a5fe3238cce351801a3a9825611984573bb8412399913d095cada7508b9a0b38bbe197417b0038d462578cce1888df103fc2563be40f30fb915d017d05e8aa405303f845600380f201485064ad405303c817a03f84562138e0612a823e17e8e2a1478aea2bb8c8e98f8966017805216e9115014c45621380fe05e80f205f85fa1478e2a2ba8aee6a6808a25985fe12a8e0608f8c8e98f805e14d85c61a4904e3ee806a0038d6610d84822818e9212ba3168c4a30e014a2d917fc5ee6a48e8e390901e3a18b2667b45fb11585df3898289174df521589f21100e192100a29d03cc17a03380fe115884e003896617484fe141811e7f48e2a3548aea7b280f2175cdae44a806903cc5360339fd2354800e03c85cf35e8c5610489b217345d311580fe05e8966033884e38184aa08f82829398e262bb851e8ed805e15385ba69745cf12b865281145bb3238d5236ba3b600384821818a061048c7212ba3128c3a2da8bf8ede168cf4e71d454f01785c601c82ae0908ede2518a2e15344af12b858f70e8f5a70c454f3188cf633a89e63289f910abc2ae811417b03f84562138e0612a823e003855e363817a13f85060479eca38a8276259853601985433638d8a01a901e25ba52242e4067811a1928c380668a7417b1158d8a03f800e05e85aa1478d1a13ac96601a417b363855e38184aa08f82823898aee147a3b6164805e05e8946090e2e680d87f6891417b38184aa08f82c60a085022bba3b6017869641390463ee8fae8e9901a13a817a0ab8c622799d56090a0990abe3121fda25d05ed1be899414b5988f5659740ff1158e1e386800e3338d46213814a79e817a259806a2d09a9244a91a27208efa995854e5828e3639a86d22938b621478be20ab80fd019c0667e7417b003814a1158d8a6978cce213944e36280ce3618e1e150817a3339a9a9828e76306414b1158e1e386800e3338d46213847e1838622255814a01a8b4244a91a23bea6562d8854e14782c601d9142148454f13f9a9a0a0414b003860e115814a115800e38784fe0a245437f484fe0a0446b48a800d115d10a003845636f84f211a9116142c5c6259927511ac00e1158dbe13c896649d85c6354854e003845636f84f225992761718592366855e3548ea612a8542474846a3108cc67c68e0a0479eca1428ed9150cd523659056130848a23e42af0bc82ad142c50a8aa85fe8a6450b17785d68c144c34688c1213044f33518cce1bc86b2315445713c8d5200389663a9842e1208456142854216380ce05e89663a984f230c800e10b850a2ad8d3e1158482150858e21ba35209d85361478d222bc92362d68b822df83623bc8e820bc91a6167d6a63d7969913cc00e1208456142896610b8ea621b8ab613c454310b8ea615082c644a9165150cab621ba352323850213f8c5646282823538ec6150458f14092e1150de167209d19142c456003848235186222578ea610b886e1428c3a44f450b00384823518456188895e3a9842e21b84f33448411115c00e120847a115859e13c8ab618e89663a9842e35c8d96304927a7e58bc223f44f3115800e1208d46188895e3a9842e365927e06b8d96069800e120847e75f8c12462a34e8d69f9611b8a8a2048521115c00e12084560b18d5218386062ad89563a9842e11ac4121418279115c00e13f8279104cc123bb42ab06f8a1247742370fb987507bd12232b9271074c3be148406f3dd8f7271c401b3518ded003c00e259842e0aa801a08d81d201b8d4644a851a1448eee045810e3cd8e82399892284084b61578cca3be8b6211584be8a881ee37ea0aa11a86c107bc23e12a85b61a2904607b862a08084128c088aa59a41ef07ba091115c00e259842e0aa81d2146851208d8eee3a08922366806e3518f3644a8e6612d801a043a102047811609c8af21b08dea4878f490aac966115800e01b88420068d4632e8dee08281d208d8c7613c811614282c618591660aa8542314858e03f44f3115800e01b801a3518cba7908ded139cf62) (ReplayFast.packedGroup 6 0x147907a2558ab638a86062818a0215340a7002801a09386b5002c05200380ca02981a600280be69b8ba26b184a1002c01a00281223f041d344a91a23fd41a7048800a10b4123003801a01480ca02980be048a3fa69b90c21284123003801a01480ca02991d60488ab60b18d52061d12a10491a2481412302f860e0619a6e8fe90520b1400b00380a602f80ca014801a93784a2334a65613da3fa00240a701480ca029824e048417b03ba0262798401048c01a13e8121029c0ca0068052069a3c213880a60938a3d029c05206980a605e8e2a2a1801a18c41a7032805200691de06981cf13e8a3d069c05205e80ca00385e2002419f477a3c2138417b032805205e91de8f084e2067417b029805238280ca00684fa51a40a7006800e333862205e8e1e0b3825225580a640c417b0038cce35180ca05e803a30e84a2937927d05ec0ca014801a05ea3c213882b9067c0ca00682b905ec00e1838cce35180ca014801a47782c63238c5670d85160a0886d032c052006800e03284fe05e819e2ad8e2a0698a86072896e07141cb92b8ff639641a7003801a01480ca05e819e2ad84822598eee44a84fe11f82c63548c56468841239aa4ae3fd8e8667b821a92081a6260901e363a3a9069e29e42d9085067ceee13f847e387860e0b39a2a0b1a4ae3fd8bb905ec05200380ca3bb912a13f8482006896605e8ab610b84124628f36399a34e8d48d5203381ce0b19ed247d88b905ed12a351845610b40cb0038482014896601580ca093801a05b801a40c416f38a8ab635e8d86359942205e9a8e2d68b9a7848819032c056259800e120847a0068e1e18882ce09480a641f9086317a29a22b8c65029cd460e94057259801a0939c35014c01a0038cc631d80520298e1a3898ab6259805634c823a0aa82528f0a39a2388a1627f863a1e887a601a8d8a51380ce2c5902a2e240570298e1a2ad805231d800e331801a345805602f8136238812e1ce807e01d82c635486063158e3630a405700680a63898252259903225980a63868ab631d801a35987aa0a78bc2015873a2e983c5015c0a60038e1a2ad8c76359829e2f08d8a01481ca259801a07980ca015827e18183c20f140a7014800e331878a31d8d2e00680a605b8ab610b9c360aa819e09480be8e68076238a3fa7b4863a1e8873a13784ee1989e6d067cab62a181ce2718d7205e416f331878a31d8d4649f833610b40a7014800e331878a31d8d2e006a4de06681e6238802200e80a6094845e1459f32462816e0788f45029c00e31d805293780a6238801a06785164778a8648b8d9d067e4de079803a05b8a861378a7105bc0a62388cc61e291de17f40a7079803a331878a31d8d2e2e68d46029908246899c9014c01a003850625980523898d1a0948239014c9663a9800e141801a3489c3601491dd03bc5d27d940530048251006c052006a3c205b80ee067911617181a638a827613891f20189211069c052067800e05b8e263318255067c0ee05b8052006a3c206781a638a827613881ad069c19e014816e389800e331884e006a3c206b846601a8d8a51380ce11a8e7615e8416865419f03b816e014801a8f0800e0678e2a2ba8aee09d88d213881a61118d8a2d381d203340ff03f8eed074d16e07483ee8c4840267a8f4e181a2fd069c052006a3c205b80ee38a8276138806250e86ed067c0ee05b884e014801a8f0800e3898d16072846611184f212385de8e68076992863a04c87a2309873a20384d606980ce40a91f61df9ee606741a736381a6407914e42e44d78b6a29e135a19113cce2611ac8e20a24467003a4de23885de05b41cb31d8cc63618d8a3598c12513918a4688e3e07281e61e79b0d03bc16e014800e3338e1e03b825710f828906bc166018853905ecc1231240ef003862203b817a257806905ec00e183816e3878052006a3c24a340ef003816e3868052006a3c203b846a11184e202f818674f9a6e14840ef003862205b8e1a3338d462138d7a0189a8e49e8b622e88bc203b416f006816e445800e36f84f2142416f442800e014801a05e80ce05ba3c2259861505be3c23318c7634b8ff22e6886e06b8ab6315a35235491f640a863a259816e3af87a223d9a862e28d3e14882b674a41af31d8cc6351825637b417b442801a014a3c200384662ad84de382861606b817a17941af1378d7236591a206b4617446817b138827605e41af06ba3c2531a656066861613880be09da64a04c8eea0788a19185d5de175c3e65cd44df35c8d960cd8ff1119cd72365801a06b80528f0800e333862237b8256119895e3a944670038cce35c8d960a0927e4469a8e13880be99242833338d7236594c6689818600d803a1b184c1095ccce748825611941d345b83ee67499ce26099d902ad2b27bf401b25981d20068ab6014828202a8e2a2ba854a0b18d52175854a0b180ce7fa8bce4a58616059865213746173bb8f363ca9531152cc8e90a845201f84fa059844615285bb3598411)))) (q (q (q (ReplayFast.packedGroup 6 0x70d404f006800a0139e32774800e122851e259884249d80521e7a36a0b19f3e09b92ae90d891a5a6a2a20d085bd014c42e44a800a01482c609b92ae0cb853634f918a20a894a11ba352383a309014c42e354916649f84c1013c00e00280c600685024908eee259842e49d81a63a08e0a0138052122966a03f814631e40ff71b969a6e188da1f0a2d5014d05a1408eee10b8e66129a34e3af8efa8de9df1013c00e1408eee259842e3cd92e208f801a002804e334848a3be89062e682060ea828e03f8a6e2bc404f003850200681a6382905a10b8e823998e7e4b884aa00280c61298c128d3a3527748d52466921a029882a2608e0e0fb981d006c00a003860a189861e120804e006850613f8e0a0b18956054807605591ca014816b3a9a51201a40533bb80520728e2a9448eb62a1865a58781c1014c42e4168e663ca8f368d3a352915401b002800e189801a0148ea60138482182816a1478e26384416b12a800e140806a3238ea6381800a3618d8a3598e32737823a13280ce3158a060628e2e326a002813a046814a5e21028d4225a4053003800a006804e182805214782c63488d1a0049c367e282668a84053013800a0038626140805238a816a022c08a4bd416b00384821408052032800a187801a0138262246907d032c5ba00b85ed014c00e1408eee0028626382801a013848210b905a39f92e2399a3520148c6d006c00e0068009013c00e002860a015804e006820a0018482187862601a8ea635e8d863628d6646280ce032851e38a92ca3b18aee24685cd032c00e002801a1828056013806a120820a0018ea651389b236280ce361847a1878a1e3479186100891a12b405709a84fe0b1404f003800a189801a0828006080823e18284aa0138056382851e3bb842e38a8aea2bb826e8ed80a61508ac292f8521029c2ae8a74057003800a1878626006820a0018202120804e382851e3bb85ba1048e8235b8d72466889e7858af28c0404f080847a18786261828a1e34682c609b92ae246966a71b9916237a301006c61e257400b003805600280a610f8cce013801a02f92ea14e90061718656445917902fc43e33480be1ab924248040a701384ea0298ab605a8056003800a00684fe14180be03282c63c7918e07240cb02f85064908d5207480c9029c16a013800a0068e1e02989663e799b606f91168a8a262170a091029c00e015850600284fe351801a029416b0139109032c21a15640a74189a6e7748faa086855a0b1404f003805602f800a00680a6013843e1ab8cce0328d86362816a03340cb3828b3a17e8ef5013c0a6002801a0328d8636280ce013816b259823a1328436171911608b404f0328d663628d8635e805600384fe14180a6002801a333906238782ce513918a0138d8a0338d8608e824a18c8169013cec22c580ce02f895601380ba38f82c640a8f3622e40cb44e80a7003805602f800a00680a610f85961ab8c4606140a7003805602f800a006850613f924201b8ab60298d8a3599ef607481ca086816d029c00e01580be002850649084fe00680a63c78e5a77484a5029c056003800a141801a01b80a62ad912a13f82c606f8d5203291a256940a7006896670d406f02f85064908eee13f8d4633390623049dd200b8129015c1ce029806e002801a003805607891de094911638985c60679211078ca3e44085c635485fa13886ae00c8559073c0a601b801a0788e1a387825207341235428f6e54b40a701b800a006812244581ee17180a60939039029c00a048911607b85c601b801a00390364408d1a0948a8614785aa0298a7230f8d4e2bd84a507bc12201b801a35181ee09d8fc60948a860299c6a14742774018e1e09441ef0038cce351812201b896610b8e1a38782ce2d09d65048c06e00691de4018122477806e002801a145910234681ee17142570fb902507bc51e1649a5d048d1de01b801a25981ee3e78e1e0b38e1a0038cce351806e002801a2728122422a2a1048cd8e25b961e407842642e9e128c2406f01b801a1d5812200691de259823901bc06e078800a445812217190ad078c00a00381a7351a34101bc12200691de259806d048c01a0158d8636281c60488056361800a006800e06986ae12784963338e2a1788af642f82c5069cd8a008803217b816f7da82c5048c0563628d8600681c60158d1a00381220b38e2a33385b9048c0563468d8a0038b4e3618e06002801a387816e33591de12a80ce280881a358854d032dc822c08afe35b8a6e8d08ac5014ca02288400b002896601a8052002896600687563a94053002896601a801a002896608e80523a98d8636280ce05984ca199818a8064053002805213a40a732385aa36b4053003800a014801a02984fe0328d8636280ce048895608e84ca062882e25581be7fa89de8068e1e978866e168a051048cd8a181882e0b140cb0029139029c00e002805200680a6032824e08e40cb03292aa14740cb3598d8a36191de0338e0612084aa) (ReplayFast.packedGroup 6 0x62c3fe50641870fe959d05fc3ee0f79715059c1663da8f56707417b0e69581059cfca10b8f56059416f05a98aa5c2416b0f395b9059cf6a4048fee3da93a6404887203381663da83e640441675b88d3a1a698e20ac88921e082fe55641575fe81530f39901051c3e65fe413f5c7986104dc3e660341235c483da505405705f8055047c642885410f61c98b20fd83e64fa410703f82f656640ff0f98f9103bc9c227c90da43387763e940e70f99815017c4ce01740e31578889037c87292981161d29e32520828a09e80322ba83d1032c3ce0cf40c70fa950102bc3ea55540ab2e79e2a04681060d581a9029c3ce10c408b0fa942901fc526190a13688584b286c407721c80cd01ccc06441406f064a47e96b40673c18f0e5fd405793190e229840533c38815013d9120fb9705006d4f20fb9401004d6762319665003e56a269400b003800a03180123cb801a013926e1ab8966015805210b8e2a09c91920b180a61349a6e2b58135014c00e0028012006804e259805603186ae3cb805238a8d8a09c912646482c5014c00e004800a013801a25980563a9805201940579178cd230b80c61ab890213d806a3628ea5013c01a003800a004860a259804e0b18076055826a05a805309a88a2472807605480520c6924a69b405309a88a24309e81013c00e00280120068966013842e323890235a807e77d80c601a865a9928ae5013c012006807e77d8c8e240800e00289660318d8a3a991d69929a86287401b003800a0068012031804e1ab8966015401b0038012002804e03186ae2598f2e006a3c244584e2059911a3628b4e38a80ce252826e05e90ea2b580ad006c00e004800a013a45e31180c61ab896600682c613897523629119013c966003800a004860a013a3c2014806e01a844610b84e23458e8601c808a03380ee0389031022c966003804e004a3c2014806e111806a10b84e23458e263af865a1248d8e587901e234806a452909101cc07201a406f003800a004804e8f0860a259806e0598ea61388d8a389928501bc052013800a259806e3618d8a0718073080925501bc06e00380521248012013a3c2259800a44684e231d8d2e2e68ebe1828ef23998f3612d8d72033866203b87f226f406f004804e259800e0028f2e014820209ba4364ab85367654053004804e8f0800e002860a25980c67a081e6138816644684462d38d8a25280ce05e85b202b404f0148966003800a004860a0b1849201b806a3af842e1878446022a4f626684fa3a1813e8eba2a231c8072033804e039856e2e88c8101cc966196807210b408b0028052259800e004860a0b1849201b806a3af865a10ba42a909807335a8d8e5878966196842e004844601a84fa074914a38980aa8c2406f323896601b8c52313802e73785ee44f406f004806e362944e39da42901bc966004800e3a9911a32384fa0cd8d2e35c8b9a6a1a429014c00a003896600480c60798052015c4fa1114053002800e18282c600480c60799e82311801b259801213e911a3628549004c00e002801200684fe259913a029805601c401b004800e002806e01480ca00680a601cd2a201a401b032806e006800e00280c601c808a78140cb004896601a806e002800e004805225980a60b1826e4a340a75d48d8a01a408b2569e3101cc06e0068066002406f004800a01b8072055896601a85aa361a60901cc06e002815616a800e14080128e3800a09b84be2598536719a31a3b7a2dd01bc06e00484e901bc052004801a3618d8a033896601b843608e822e132406f003800a0068012014896636280ce032806e10d86528008a4a806405344e8013006800e00280c60048d1a01484fe49080de2e6807209a8e5901cc00e002805200684fe019e36a0b140530048d1a002851e014807238a808a01940730148012346851e00292be02940530148012346851e6a48966002800e01c826e6a68e2a39b8cce1969609037d1c647340670048d1a01c800e00280c600692422598065029c0720148012346851e259800a0038df60a4825e17d91c6048922607a4073003800a0048d1a14780ca014912a2598e0600684aa031823e01b8e2a32d8aea2bba63e029807202a8dae2e48c3e47184a5032c5925d440ab42e901d01ccd1a150406f003800a37d828d014c0126a48d1a147800e00280c6006924225984aa3618d8a35992e22d3a4ba17b80ca3998f2a3cd8c9a033975200a8cce1229ac6785804e1b38b5201480670988536017cf02501405338a98f20098e0608f8ade02985366378a522fa83aa339805e09080722799bca6e087c25a2404f02a9f65004c96610b800e0048506013801a01b8e0a00280c64908b85013c00e004912a1418eee13f84aa002823e015827209a811e0438d525d4896612f8536157935a70b91a23be8b9292d9c56019898e26284c68a84013006800a0149e32774851e01389662109c368da82c6004a43614d92ae70b80de5a64053259842e003850201389664b88262)) (q (ReplayFast.packedGroup 6 0x65e817a713405b000887662d401f02d800221d801e012c04a5bd9819012ca3a037401f000805a00482d602d831221d8e968f78fda1ae80c2031981a7189c7670e801e74780d20d48b5a67a82de01281f62678be21b49c522918d8671240c7000887603180df3d69811031e3de00082d621d887e4b38e962078f5a0c0885270c8526233837200780520d490960ac8f8293f8d8671040c3000887602d98b5016c0b6016800102dc00221f80120c4893221d8ba2400a49a0b787361d280c223e83be02d8bb609880c604b9a25031d2ce15c822a2a0876e6f340c30c490021cd8ba292680023a08ebe0308721004c01202bc3fa0fb8f625674013004800221d811d004c0de000887621f852223e83ba00480e60f9889a22d98125f087ce8924013000887e21d852203788fa0ee805e1ae80120f9889a5de88b65f0a36600880c692e8496048972d004c00221f887623e83ba1ae92ce004962259d80ae59985268d9a4ba00884965748123118a1b9037c00221d80de047c11e0f99819047c00221d96a5037c0de000887603983e61af40e73d6969d037c00221d819e00088761488e8239d805e1ae8a9602b80c73d7813502bcf5e07040ab02a852d000c0c600081e6031800205980c6000986607880c600080e673281ce0009c2a21c80ce02b95726d885260c481a603789326fd9a161f2811d039c0c600093b263881cd031cf6200080c617680c600080ca04880e604c88d603980c604881320f380023d6995104cc87204c80ad048c0c6000814217640cb0328121050c00203980ae2f58f5a2a888d5031c0c600095726058fd2000936203998e201a40c7031814201a80020558f5a70841570928f0e039800221c80ce02b867e1ae81563d688d66fb97d66398eae65e9c9e05ed1aa72641571ae8f3e8d9414303180020508f5a429414303981a609240c7039800203181560398ba2000817a03388724d8814105ec0e60c490021d287522e88362552800202b855e22289326a482423028d1605e8d5e00e89ae01f86dd05ec31206f415703980c202b40e703983ee000917d039c00262b8156039800262b800204180ae0008872033817a07283e64bc88d602b80023ac83e63c397de0618872033852605f41872bb8aea2b7982260c8fa260e417f02b800221c80ce697a22689386420ce81ee5cf417b5a0966e56696360748f0e3ab8b0665e91aa7268f525b08db60fa841e4f84157000957204140e7000815603388725a88002039415700081ea04141477578a0e7a2820a37981168e0819a18d414323e831268340c3309a4361d4873603041332e8867e258954a0c5824208b90d23438132283820a379a38218d4133001804a07e8ae637695f503bcade7a2820a75783762758131000c00203b8f56055413f5c583ee64840ef3d5800203b95060fa97f903bcf56000934603b96866388f6670940ef3d5800205140d705e83ea0f993c901dd32a6384003000806a3d5807605f80763d580029aa407701d8ba23d580d60fb926a77e8189035c0762e88f56000981a4d99dfa5bd40c32e883123058ebe45aa3fe1ed8d1a32f40773d580760fb818501dcf5606780030008075007c31a74f81bd000c55e2228f56050824e0508f560008f6604f4003007831215780ae55c8932258878214980022248cf20058b0a30081420978f561fe8d3a09080d61c082de1d28cde3438d1a3458c5a04b8572030807e00e8e263a88b36671974267c80ee67e4143007825e099825202b8962242867e157822e0908116434891e1a1975a343811603e954a2e88ade09c8e22050800618d8cb21518ae5099c01e3d5825e02b89621e08312157877a24c80de09985263f6867e3d9853a6fc86421a3a2267a786a1099c77a098c6ba638425f78380ae007844e094cf563d99746235424f09383ce0f69419093d7160fa9449092c8d60fa9005090e6563bb875275a422f2e89ea22f18351022c08a5bf421b0c487029188351007c01e077cf561da401f157888a55c801d063c18e0f983f6506418f56783ea4f9401f07a8f561578f0a02b881e08683e60fd9266498978e5f888d6506852608b8aee2ba8ade609983660f801e3c98e427e59a923bb974231689321a3401f28d88be1499196467908e43d90f26f0880a4558a9a2998a5e0df837a1aa81de3738dca0638986007422f5e3855e02b9a5e889a24e190833a5d081ef07ba0d5086cf663d58f0a02b9672567963a3fe83ea2c193e6426908e43b91960868aea2b796ba5b181927ea421b149855e3c280ae2079a5e88986423ec986a6a441ef1d49a9107ac55e7838889074c8c62339619059dc7a0fb986502bc0ae05981d2079d74a61941d302b81663d7906902bcfca07481662e880ae3d798664ec9dfa078c3ea55940af0748ba205998564e89dfa02b40c72e897f64d09dfa03141d30598eca0598f5e073d8660f996ed072d7f60f9968104dc3fa04d41c3488969906fcfda1ae9ae1069c8ee19f8941067d81a0f996a5) (ReplayFast.packedGroup 6 0xdc842a3c28f0e732914e1cb8015048c1ee3d981ee3d59bf1046c08207680621de86ba3008ba234e87fa25983166b1811a05189da25b8121003c8f2003420f259a4ae25b8145036cc0230b8c3e310845a3c68d8e2fea53d031c3ea03186b608b820e0319e0e01383121de8fda1ae80da031804e092811a34d877a7838c0a08b819e090873e12e424b01380c608b9e0e067877a1ae83123f6a3de0d48d36368802212540db55381169298022520809251f8c2e73c8459008c02200d80d9090dcf2083422f65b820f0318fc9081cc0249b879277f41c30518965031c04e34e87fa783831208386da04e81c208b820620d800a21e870234e87fa01e824223c9cc295a80c5090c7fa1b6887a24880ce0c48d3a04e893208eca8215c8f3a0eb422f1de86ba73c80ce216800a1de831273c89321fe86da34e9ebe1c69be65fc83820ec826a2a085723ce86ea1b8a1a9070c04e34e87fa01e820e1b69bba2e89e0e0c48c02145877a7af83161b59e3a1c681c209c9759083c0826ea820e08adcf208841c30ec838206f404f0fb804e01783e6070422301580cd083db7e3d79b7102dc0b63d78f7270942075418f5e53e4057061805507ed4d63d694cd07bdbf63d69bed079da92346a542325845a24880221299cf5070c1e601381c207b809607e41e701381e603541fb0fa818e3d693dd079c1e620d800a005804e07b887a0339e0e20d83720b083ea06393c63d79a562e1909e3fa839e36193d107bc3ea43141e701381c23aa404f0f9804d074c3ee04d800a180885e052c836701404f0fb814a15b81c2591804e59d88360028d8a050414b0f9804e01881e60529e0e07081ee5a181d2002814655c8062074800a0dc96ee3c2967258e842a3ec8d1a06681f7169a54107bc1c207680623d596c2957968259b83722318f0e20d8efe695800a37490a20518d8e1e096b695a8a361b19e9a2ec414b013806207083e605241eb2aa9bb1079d87a3fe41db2b781da2e0831e0c941db0818fda2d7404f0f9804e0fb859d013c3e655c9e0e07681c201396565b8966a58b967e6958efe4258db63748fce3e096be0818a0a5ab80960058c0e93f9ee25ac404f07081da78386ba3d7963a5a196725988836002887a584858a5ae8bf607982062b484867b78b6627486f2462804d079d63a5a19612149864e59896721a78dfa5b18dc689e873288b41e33ab88da6bf41db0f996e9039ddfe1268b0e03941d35bb885e59841c30f981c1073c3ee700884642941cb4868f5e71241c307080820fb859e362856d070c3ee02092ce000800a20f9e7506bc6ba47641a70028862033419f06b85e5066cd0a3a7418b0008759061c002395417f3a5892d05eceb645241670008ce1055c0021d94147000888d050c0022204137000888504ccf1211b40db03682e904bc31a329412301e8349047c0020e340ef1c48771039ceba35540df1b687e5034e52e20840c7088800608340c38ea9fd102ddc1e3d69c1902bd50620f949d02ac00225440830008965015c83e002404f2908ad295c87ae0e18081012ceba8d4401f3459a25004dc423dc9c3d000c00221d801e00483de01240130008876007852214f8012013980e02d86bd013c01200088764514013007800221d853e21f92ce1488e9626580120f3804e015991602a990602b990e02d991a27a8d8664240b76a2800102bcbfe7b99e8a2b78a0e0828b662ef8bde0a183767ad40ab000887e02a4057000887600783ce014cf5e648401f00783ee0ff805202b8012015801e0fb80c245740af02b801d015c01e0fb8f7a139401f0008876007923e02d805e0159a8a1af40b70008876007923e0049d3e01580b600088765f0981a3ab95860c186be0008876004923e3a0a4ba1d180ee5ff9806031a54636c40c71e18d8611d40570008876007805660340b763886bd015c00221d9146007c00221d83ea00780b601591da6a28239015c00200480b60078e9621d887e4b3a3de0809d3e2138146030858e0c088522c280563d69c522af89ea712405707683820da820221383123f69c4e71d8f0e6b88abe09e9c4212b8055030c20221398e102dc00221d83ea70d800221d8ea6007800221d80b63d7936663840b74d698e1016d34a638401f0f9800221d96a60f9800221d80e60f9800221d801201796763c38372483887e4b38e823d781c292e874603b969295196962c28d865a38192443401300783de004800221d804b3d8813d004c01200783fe0fb804a014cf62506404b00083ee21d82621af401f000801221d801e14f804a014981a00088763d69a8a6044053012800221d801e14f80120f3992200088763d69a8a646404b0008876007915a0f399223d79915007c00221d801e02d8049007c00202d88760c080120c480b600780520168f5a000887621f92ce149831224c88fa1ae83be07d83120efa56a6f687e222f99ea49b8121014c05a000887621f92ce207981270085260dc9c026f488be23e9c760ef8eae0148206))) (q (q (ReplayFast.packedGroup 6 0x16b86a1097c25e02f8242018801d097c0be0908062235425309497921f597d9094c7be1f297b1092d7ba1ef97e1090dcf200780e5062cbee7ed403f00fa5f6062420b0828c7d08cd7423d7973508bd7163d7970908ac16a49a422300497b9086c0124ff40af02b97e1083c01250441ef02b959106bd7e25fea46a5ee40bf73c80bd063c3ce50340bf06381ae00781ee06380be497820e03941af00781ad084c6ca3088e3a3bc4207075813a19e418f00780e623580be3d5878e083818d080c01605e86c907eceee368923212e41eb5c497f607a97dd073c1ce25840e740481fa3d7986502fc0be007904a0fd902d02fc0be007868102fc1ee2e880e60c68c2690d8ebe57194c602f8bc9039c01e07b820249780e616d89ae03240e75f781ee2e8978a25980025ed97f61ef869e184a46a7a580e5080c20255c820507ac7be07a42073d5824d042cba20428eee3bc928a7a8420307b8ba2259800241289f618481fa6b18962126890a3cfa5020c48d3a1fe865601e9bba1c684ba13b858507ecf6a40441ef00788d507acf0e07a41e346b81e107aceae0c240ff07780fd074d59e55a957a55f8eae23041cf23b810d072d5923d7959d06dc1b65c58f565c441b70f5902d029c0a606d41bf004973906dd4120f6970d06bc35e56641a7069a67a5bc41a7273986d036c3ea50f40730f383b5015c04a6188f5e614404b3dc8fdd007c3ce01c801200782ee00783ce0048f56640401f0f380da05a8b92004801e4a6804a0b9817a6b1961e01540db0f3884600281463d58012007801205a8b926b1929e05e961d015c1460368055054c1529459955036c0da002416b0fa8019015c14603381a60159b79054cf5a3d79945007c01e6568f5e65241230048439031c01201d401f3da8f56653401b006801e0f3801250b990200480623d598fd007c3ce007801a00480c601894423d69449031c01e01cc0122328f6635d401f0f3801a0058082004801e113837201c806208a944a50a82c220d9a56002909e21e8fea033a5ae361943501cc01e004844e01c83722c2995a63498ea3c389660b088366958146425909e3e08fea44b8d8e2ca839e296992d01cc0123c28f5663598ee0b08e4e2588b2e2248071007c12200480c6018801d048c012077410b26492320d440db21680cd031c012041407705b8f72565406b0618965012c0120c8401b004801a012804f0f398f5012c0123d78151006c01603183ce006837200498ca4a4994e0b088363d58f5a002994a651887a033804e0d3861259a813269590964278f823fa8b2e7b38e42649804a914404f0048169006c3ce3dc8f6a3d78012635995a512995620d800a21e80ce006834e63b86121a78f3a635a4523bb9f967a8928a7afa0f2620401f0f993b9006c76a004c3ea01380ae004801a007405b15781c5006c3ee0c0801a01d8109007c0ae01a801e02b81d1007c3ea0fb804e02b801201d94f1004c04e00480ae007805a0368d8a07440db3a582e601a405b01380122c380ae00783ee7778ea63a592c239fa1420b6873a20d86c600281320fa8ea61ce8059004c3ea02b801e00481d236280ae3a98012074804e0429c35016dc363a992de4468ba216985ae3658d7201682022e38c46626405b0c48c0206b820606fa34e9478b31007c14242a8009004c3ea016801e02b800200290aa3628f723b3800200280ae01383ee0488b723669c2e0048e0e0e48396444a4fd016c01e3b380ae01a401f0fa80ae000800a42a804e0fb80da0168122007a3de54641238f79c35016cd9a36280ae01383ee3a99c3620a81ca68985323ed8059036c8460fb80da547410b0488ba20c4a49a0d6810a2f6812f011897298a82f9048c3123f68c0204b9cd217240db0fb81ce21188362e89b8e4d89df9031c6da491822102bc3ea036812202b94fe3d6950502bc3ea0368122031804e55c8f9a78381ea02b81fa401831220d88be1a7800a21e8932033852606d880a65e91aa07b95621cb87c6005a2362e58dba0d641ef0c4954e21e80ce149957224c8f5a3c381e254f821208681ee7dd9ffa361982d07bd52a2a08dba3089f2a3618b3e1448e7a54d8016389898289c41eb5398f5a53b41b7033900e112841684f87be1f594e502bc002491800a03380ae20f8f5a53f412303683ea0319e0e01383122e887fa6b1957294e812218481b673c893203389221c081e607a878207b94da52f945a118a5c507bc0562a0807e1a7945507ac7fa34e807a0c4a56a0ef82fa08c8cee2b58d862d241b718487fa55c8ba26b1a53a44081b607a81ee0838a3e91a95063d5950107bd1ea3d591e507ad4ea3d594ed06dd4d63d594d1048c00265b924600281a6033883e54040db031804e046804e031806208b9e0e048808207a877a4ba81da1ae83123f6a3de259881e05181ee0678116929a4a206d82b2008914e2d4948200580921cb82fa0e080da129851a33782427289c7e2db9c91090cf5621a8efd08be5327088f5670941ef) (ReplayFast.packedGroup 6 0x30c57202b80761c587128cb812e030a0a5064c19280f86fa80b41931b8871280c409f1c586fe02741872198bad04be32e1b3a0ce836802a1c4a416828412b239a4520bc41272d58b763bc4103040a2561b8a241040c7121bea23503ed12a40840f701980ce7f4857200080f63f2821e3ce80d202b80763b5813a1e788ee0a5959503dc0660339fd203d8ba204582967739d4a1879e3103dc0f6025c0660339fd2000811202582f203440f701980ce0519fd103bc0660188145034c5723ce80ae03b871607c40c315a9fb102cc0020b29bde905409f975a27501bc74e053404f001806636a80ce0448f3a30d800203186ca013806e005809e323a6126a682ca90aa416369a492009802a215810202c800201980ce01581ca3bb82be1d08bae258856a1e0a0be17aa0e902ccd4e3ce8f423cc838a1c280c23528b6a02c40c32dd80b33bc8055027c06e000806630d80c61b28daa03381123ce809e1ffa3a9027c09e000806630d80c61b280ce36a823a044409f01b80020198c3603186ca36a80ce0448f3a0ad814d01bc0060198daa3ce8f423cc806e43e809e02c81c627e9e7d02cc06636a8f423ce806e43e89a235480c20008c3603186ca01980ce04480772298a8101bc06e0e8806636a8002025807501bc06636a8f423ce804e3cc80b23228da6353822e003806d02cc06636a804e98a805501bc002300805624d8b92327404f03180b201980ce36a81123ce8f42064816a004804e0f398da0dc83e656b8b3e7ed82b225f8a6a7b3404f0198daa3ce80b20008c3603186ca3d0816a030804e258801201980ce044881e224814e0ac8f5e0f399020dc869e7b3806e3f88baa0d9404f0048066033811205382b2013801201980ce0dc9ece3f8908e0f39a5665340c30b29eb102cc0b203080120f39925030cf5e00483ce64c40b360a8f5e60d40af034a23285b40ab0198186033404b0198145011d7ae00498ca0f397ad010c3ee004a35d00ec03a0fba35d00ec19a5be401f03e801e0d44033019a4a6045801e00694821298c2e8cd402f2a38189008c0660338112259401f0018032008401b146a286143400f015801e031801a0018d3a04e87fa01e831201980ce02b97fa61697ba1a789ae003864e1498932884401b3d7804a031985200697ae007d96e039401b00180660c4869a23c89325fb80ce26b85261fe8d3a2e8966a1b6869e04ea2361ef89222a097369288701001c03a00689660108bf20018bfe25c802e25e8b120008f3a8ba9fb68fc8b45006c046006935e007925d011cf66006871d010c01a00e822a0108f5a496404305a803b737801b010806600e801a3138c3a369403b006803a001802e31380463118ad20b3832e0828df1010c01a31480420fb8915010d23e004853d006c976001803a7a286ba08f804202c833214f806202a879600683c902cc976001803a7a286ba03d804225d800600e9e8a1ae8bd614f40ab01981c1010c976001803a7a286ba5e0403b00e812e01091ee483404300e804246e83ee47640430f8803a0fc923d00ec03a04b8c3a3138c523119cce06b403b04b803a31a810d00ec00625e897600e90e60898e1e2b1403b0308c4e0198042154812e00b8c4630e80aa116803a34681e67749d9900ec6a604b800600b8c4600e81261279f2e04a8ad638980b104ac03a311849e00b812e049832e736884202ccb3202c40c3019802e04b8c4630e803a23b84a60308e1e736812a73d845221085f1030c06600b804206e80ce04b80062ff897a2c48c3a00e832e2ad97562b383aa04a9cf611481c28ba804203041c33138c3a36b41af48583f6478412f06b81c20db802e34e996e04b41c302f81af0db801206b91b906dc93e00241af0ff923d066c3de5e64153216883221297e5031c0c6066834e01580120f38151066c0be0319e0e018834e048c0a63d6824d031c0be03180be01881cd031c0c68ad9e0e05a8121031c0c6015412308b83d6072411b1599fba2c8a009042c58215da0c62c8a22103fd7ee20c97ad02fc066070408324e8c91019c082019811a048806602f824201889f5019c11a042806678380be0908062041406702f8242018801e0429866019811a56697f65f780fe3ab88c60769572397983a5e29072078410b046810a78381dd042c10a02f82420978d1a018819a04681de55c81f6259411b02f8242018801e04281167a8a4ae235410b02f8242018811a04295720418242046957204280be018801e5318682460826603f81d2560410b02f8242018825e046801e2598ba2042877a20794c66b18316084904212889f606b8f5607a41af5fe97e209292d1046c24202f806200780be090825e01881b6076896225988ee1e082621a081fa3458d8e04698325f79866608983a0198fa1046c0be090806227d80be09080621a080be090825e06d896625888ee0988782046806240b8f565fe97e206ba48608041b702f8242018811a06d42671f487be55f411b02f8242097811a2f54263)) (q (ReplayFast.packedGroup 6 0xca03d018ca3215a858289740330278bae1b9a03100bca32159a009007c01e00b8049007c062354806600b80da3218c8e01b895e06c807a0028f22032801e041402f00b803101ec06623c811100bc06235480fe05c81760098066259800200e859a001a102044896223a807a01c8d02028802e01aa2e9018c966024803201b806615c80b2018808a00780663ce8d6603780ae3b580a502cc09200e800201b80660128f3a034896201d88ee04e40630188065024c03201980b2024806304380620224093019803203d80b20b2803a012806225880d623b8782149810a215406f25980360664047055867a0084043323809203a402301180220109799011cf7a011803a0fb890e3db800a5ed806e62340b302c807d02ec0ba01940ff030806503ec0125cb40f73ce8089038d81203388b101bc15201b883e2099799033c012604406b01a87121b89ea901addea1ba9dbd016dec61be9dc500bc1d601f812e161802e44c817605780ce771a2ea02281d500bc586075807e04b814e1b6806a15c8562056816277187ea103a2ea038801e00b8059033c57e06440ab6478f56648407f02a807d023c08e04b409738e9e0101fc06601f819a3ce80f60258ea602fa452148801203340e7039a0b686a871686040e7039a11e1c4a0fd039c70e1c9a2f9033cf7a45140ab019988e04d4097623800d01fc06602580f901cc00204c403b02a80720e8803901ec1221818026046851101cc072004807a00080aa5e6407b000807a3d8822100ec00200e407b0f78073000807a5be8072108407b00082d26314073000801e07f406f5e583ee6db404f3078db1003c07e01c804e003816d013c072039807e01c804e65b97ad013c07e031966a01c959201b801661682be1f086da0c18b0a3ab925201997ee03f869e2318f0e3978fbe002906e41d90723948e46013906665e8cfa085911e46b8a561ca880a2ca83463d4841a14a89e232a913501bc072015807201f807a5c2800e033804603180662e4817a2fc8e7e0508d2601b417b01c80e501ec07e0e8807905bc07a5c240cf01c80e665b807d01cc07e01c807e004807901cc0120f9807256d407f01f980e200807e004980d01fcf6201f401b157801902cc55e02c406701980cd02ec55e02e41671578f8d051c55e3c54143157891104cc55e1cc41271579531048c55e8ea411f1578165046c55e90541171579e09044c55e697410b157a3b9040c55e7dd40f735c80cd03bc59203340eb1578451036c55e36b40c3157855502dc55e154409736580cd022c55e0514083157814101fdc6e0fb985901ec16e00783da063407300780d900ac29a00a892628a856a8348b22897402b042811a45d4007019800290a802a018801e031800601980ce04481a601c866a05b407309987be1f483ce56b402b031800601980ce0448672105802a85687be01c808900ac00619c80c601980ce044866600a87be01c942900ac066033811200180c619c8666105810e0008122184a17201e802a05a407b4ff869e500402b5088081001c02a00d8006258403701980ea01340071e0802a0008066976807a033811200d8c020018b1a0e087ee007806201f80961b28f1229d40973ce858501fc066033864e19085d607b4007019a5da03386c600180ee1bd864219280b500dc00201980ce044803613686c600784423ce814d01ec00223b95720ca406b040a13a85486ea84f402b019800290a8a9e01980ce04480023ce80ae783807e08f809610586667f58246060825a8199f1e030806a778802a01e86c682986fe2a040c301980ce000825215c409701980ce02b8aa601a81be3b5857101acd3a03d806901fc07e04580b6007809502dc0124fb407f7838066033811201f80b608687be15c40b7030809501fde0e01980ce044811e018863e1a890ae01f80b5047c066033820e1f58571045c19e40340f701980ce23b8dba01d40ef1fb808691898920ba815a19d400700181a9037c00609f40bf00191a101ac0061a640330138965007c01e008c06601a80cd007c0be25986da018804e258801e2e580de05a8055007c006008801e045a4a6019801a752a4a200c830e18781aa77340df0188022045a4a6019801a1019ea22e8834e8d889623bea452430830e1d08e7e437a5b218180f5008c0ee008816a0308231008c0be03080ee00880de0b8811d020ce96019817e39f88e60818eee0138eba020411f0018066033885a2c3800a01385e639f817a98a81267e58eee26ea351037c0c203b8231030c96603b84aa01980ce047896201281123ce80c20d39e865318d3612e879e161864242b40c303b84aa019811e258804a3ce81ba0138bf63cc80ce044841603781ae364800200780c231084a212e8d2a2e8821204c40c3001806603380c21b281aa29d82a205341bb12a8b7a0498ab27ae41af29f89b654c40ef03b8965017cdfe017419b012813504bc12e7709ec21be9e9104bc12e1ee9de504bc6e21c49ea5027c8560278185) (ReplayFast.packedGroup 4 0x7801a002404b0078012600400f007800d011c01e038402f0078521000c00200b402b000802900ec0022f9403700497fd00cc0020b1401f0008965002c002002401b180819601b40170008045001c1b6000c0160038006012803a000806603d9a9a04580320318101005c07e005808a0204017001807e03d800290b811a0459a9a012803a027801e6a4809a006806200582c28369fce15aa0ed006c05602288d5001c07e0668f3a020819a001803600e801a2a180e5006c082066800600d811e00080863cc8a8e023806a0a88059001c0820668962001804a00e800215c80d20078d923ce8d8601d80ae04e9e02025879e3b588ee310812a144801a5658a92029405b012803a01d805a04b8a7501ac2ea06282f9012c07e0208002028804a01a9cfa906406b354803a3d08f3a258806a04980ba01c8059028cf32066406f01b814a605405309580a9003c052003409f020807d024c01236c408f00082a67ed9171022cd860074007001819901ac03a000808d016c06a0169e9501ed72e03e8235018c03a0058e4e392816a61740533de8f5e60683ce0fb8012014402f018802d009c02603a406f20e885e5f940330278856061803215aa27e1b9a29500cc09e))))) (q (q (ReplayFast.packedGroup 3 0x6238ba2002802e00c8002010803600a83ee013404700780060088e8200e800e92e805a3618b9a2e49e12359988e2e88b62004800a00b8fda0ec80b624f805600d8642000826e8ac4023006800d004c00e006800e001801e1e68021001c04a03c80063d680120118061007c05e00483ce0074027906802603b401f0078051018c01e04f405f0078fd5012c01e1af4037012805e00d40470079b3d001c0460f780460fb970e0078006033405f260809100dc006007803611c405b00792820078079015c01e004977900dc01e00d4023007805d006c01e008801a6238152002401b) (ReplayFast.packedGroup 2 0xe001801e0008d6635e80be3bc800e001801e3a08019000c00e0078d860018b9235e988e2e8802292e8e8200081460598015000c0062e8800200b804600780060088e8200e800e92e8d7a359988e2e88b9200481a2030802600f4003007800e00180223a0a4ba3618b9a2e49e12)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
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
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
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
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3349:=zb 2 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  intro h16 h48 h64 h78 h81 h88 h92 h93 h112 h118 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 (zu 47 0 [45,63,15] (by decide)) 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 (zu 47 0 [43,63,15] (by decide)) 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 (zu 47 0 [39,63,15] (by decide)) 16) 48) 64)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32075 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 2 (by decide)),(zp false [5,20,29] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1477,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z175,(zb 38 5 (by decide)),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z175⟩,⟨Z1019,(R (zp true [7,28,61] [] 0 0 (by decide)) u93 93),Z1019,Z1019⟩,⟨(R (R Z1622 u93 93) u127 127),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u93 93) u127 127),(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨Z2661,(zp false [3,51] [46] 0 1 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z334,(zp true [11,25] [32] 0 1 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z334⟩,⟨Z1174,(zp true [11,21,41] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨Z1875,(zp true [19,55,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2839 u127 127),(zp false [18,30] [46] 0 1 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z512,(zp true [25,59] [32] 0 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u40 40),Z512⟩,⟨Z1318,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨(R Z2101 u112 112),(zp true [22,26,59] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z3105,(R (zp false [3,5,39] [] 0 0 (by decide)) u40 40),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 22 3 (by decide)),(zp false [5,29,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z926,(zp true [7,14,59] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1528,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1528,Z1528⟩,⟨bk113.1.1.2.2.1,(zp true [31,37,59] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 10 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1071,(zp true [7,41,55] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨(R u16 Z1642 16),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.2.2.1.2.1,(zp false [5,30] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z354,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [20,24,57] [] 0 0 (by decide)),Z354⟩,⟨Z1202,(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),Z1202,Z1202⟩,⟨bk109.1.1.2.1.1,(zp true [21,25,31] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2946,(zp false [20,33] [46] 0 1 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [28,61] [32] 0 1 (by decide)) u93 93),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1342,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u127 127),Z1342,Z1342⟩,⟨Z2205,(zp true [22,41,55] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u118 Z3204 118),(R (zp false [3,18,39] [] 0 0 (by decide)) u40 40),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 27 2 (by decide)),(zp false [6,24,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z969,(zp true [7,21,26] [] 0 0 (by decide)),Z969,Z969⟩,⟨(R (R Z1566 u78 78) u93 93),(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z261,(zb 57 5 (by decide)),(R (R (zp false [17,27,39] [] 0 0 (by decide)) u40 40) u92 92),Z261⟩,⟨Z1109,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z1109,Z1109⟩,⟨Z1742,(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨(R u118 Z2773 118),(zp false [6,54] [46] 0 1 (by decide)),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z402 u88 88),(zp true [14,31] [32] 0 1 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R Z402 u88 88)⟩,⟨Z1222,(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),Z1222,Z1222⟩,⟨(R u118 Z1983 118),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u93 93) u127 127),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2985,(R (R (zp false [23,39] [46] 0 1 (by decide)) u40 40) u88 88),Z2985,Z2985⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [38,59] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1368,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1368,Z1368⟩,⟨bk107.1.2.1.2.2.1,(zp true [25,31,35] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3319,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u40 40) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 1 (by decide)),(zp false [9,18,29] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z995,(zp true [7,25,31] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1584,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [55,59,62] [] 0 0 (by decide)) u127 127),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z296,(zp true [7,19] [32] 0 1 (by decide)),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z296⟩,⟨Z1151,(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),Z1151,Z1151⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,26,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2796,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2796,Z2796⟩⟩,⟨⟨Z478,(zp true [21,25] [32] 0 0 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z478⟩,⟨Z1296,(zp true [11,38,61] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2047,(zp true [21,55,59] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z776,(zp true [7,11,25] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1416,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1416,Z1416⟩,⟨bk109.1.2.2.1.2,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3376,(zp false [5,9,24] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 0 (by decide)),(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk1.1.1.2.1.2.2⟩,⟨Z883,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1489,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk49.1.1.1.1.2.1,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z181,(zb 41 3 (by decide)),(zp false [9,29,51] [] 0 0 (by decide)),Z181⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [7,31,41] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1626,(zp true [14,31,41] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨Z2669,(zp false [5,9] [40] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z341,(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z341⟩,⟨Z1188,(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),Z1188,Z1188⟩,⟨Z1882,(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),Z1882,Z1882⟩,⟨(R u64 Z2849 64),(zp false [18,54] [46] 0 1 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,37] [32] 0 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1322,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1322,Z1322⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.1.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 23 4 (by decide)),(zp false [5,29,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z932 u81 81),(zp true [7,19,22] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1532,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1532,Z1532⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 51 0 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨(R Z1091 u81 81),(zp true [7,55,59] [] 0 0 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(zp true [14,59,61] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [5,54] [46] 0 1 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨Z359,(R (zp true [13,55] [16] 0 0 (by decide)) u78 78),(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z359⟩,⟨Z1206,(zp true [11,25,41] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z1939,(R (zp true [21,25,62] [] 0 0 (by decide)) u127 127),Z1939,Z1939⟩,⟨Z2966,(zp false [20,51] [46] 0 1 (by decide)),Z2966,Z2966⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [31,38] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1352,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),Z1352,Z1352⟩,⟨bk107.1.2.2.2.2.1,(zp true [22,55,61] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3237 u47 47),(zp false [3,20,29] [] 0 0 (by decide)),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 28 1 (by decide)),(R (zp false [6,29,39] [] 0 0 (by decide)) u40 40),bk65.1.2.2.1.2.2⟩,⟨Z980,(zp true [7,21,55] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1572,(zp true [14,21,31] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.2.1.1.1.1,(R (zp true [37,59,62] [] 0 0 (by decide)) u127 127),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z267,(m.conC 1 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),Z267⟩,⟨(R u118 Z1128 118),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1754,(zp true [19,22,31] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u118 Z2777 118),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z406,(zp true [14,55] [32] 0 1 (by decide)),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z406⟩,⟨Z1226,(zp true [11,31,38] [] 0 0 (by decide)),Z1226,Z1226⟩,⟨(R u118 Z1989 118),(zp true [21,31,55] [] 0 0 (by decide)),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2990,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z683 16),(zp true [41,59] [32] 0 1 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1381,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1381,Z1381⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [25,31,62] [] 0 0 (by decide)) u127 127),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3324,(zp false [3,29,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,(zb 35 1 (by decide)),(zp false [9,20,29] [] 0 0 (by decide)),Z139⟩,⟨Z999,(zp true [7,25,61] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1588,(zp true [14,25,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,6] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z300,(zp true [7,26] [32] 0 1 (by decide)),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z300⟩,⟨Z1155,(zp true [11,19,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk107.1.1.2.2.2.2,(zp true [19,31,37] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2807,(zp false [17,30] [46] 0 1 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z485,(zp true [21,41] [32] 0 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z485⟩,⟨(R (R Z1305 u81 81) u93 93),(zp true [11,41,61] [] 0 0 (by decide)),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2079,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z2079,Z2079⟩,⟨(R u64 Z3063 64),(R (zp false [29,39] [46] 0 1 (by decide)) u40 40),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [7,11,37] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1427,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1427,Z1427⟩,⟨bk109.1.2.1.2.2.2,(zp true [26,31,59] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3415,(zp false [5,17,20] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 5 (by decide)),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨Z905,(zp true [7,14,21] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1520,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1520,Z1520⟩,⟨bk49.1.1.2.1.1,(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z187,(zb 42 3 (by decide)),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z187⟩,⟨Z1042,(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),Z1042,Z1042⟩,⟨(R u16 Z1631 16),(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2674,(zp false [5,18] [46] 0 1 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z346,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z346⟩,⟨Z1192,(zp true [11,22,31] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1886,(R (zp true [21,22,28] [] 0 0 (by decide)) u93 93),Z1886,Z1886⟩,⟨Z2872,(zp false [20,24] [40] 1 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,61] [32] 0 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u40 40),bk107.1.1.2.1.2.1⟩,⟨Z1326,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2175,(zp true [22,31,55] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u64 Z3171 64),(zp false [3,17,29] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 24 3 (by decide)),(zp false [6,9,29] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z941,(zp true [7,19,37] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1539,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),Z1539,Z1539⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 51 5 (by decide)),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.1.1⟩,⟨Z1096,(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),Z1096,Z1096⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(zp true [19,21,25] [] 0 0 (by decide)),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [13,62] [16] 0 0 (by decide)) u78 78) u127 127),(R (zp false [20,29,39] [] 0 0 (by decide)) u40 40),(R u16 Z367 16)⟩,⟨Z1212,(R (zp true [11,25,62] [] 0 0 (by decide)) u127 127),Z1212,Z1212⟩,⟨(R (R Z1965 u40 40) u46 46),(zp true [21,26,59] [] 0 0 (by decide)),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨Z2972,(zp false [20,57] [46] 0 1 (by decide)),Z2972,Z2972⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [31,61] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1356 u92 92),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [22,61,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 (R u48 Z3274 48) 64),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩,⟨⟨⟨Z88,(zb 28 5 (by decide)),(zp false [9,17,20] [] 0 0 (by decide)),Z88⟩,⟨(R Z986 u81 81),(zp true [7,22,25] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1576,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1576,Z1576⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z272,(zb 62 0 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),Z272⟩,⟨Z1138,(zp true [11,14,19] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z1771,(zp true [19,22,59] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R u118 Z2782 118),(zp false [9,33] [46] 0 1 (by decide)),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [19,21] [32] 0 1 (by decide)),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u40 40) u88 88),bk65.2.2.2.2.2.2⟩,⟨Z1260,(zp true [11,31,61] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨(R (R Z2020 u40 40) u47 47),(zp true [21,35,59] [] 0 0 (by decide)),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2999,(zp false [24,54] [46] 0 1 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z724,(zp true [55,61] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1403,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1403,Z1403⟩,⟨bk107.2.2.1.1.1,(R (zp true [25,41,62] [] 0 0 (by decide)) u127 127),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3337,(R (zp false [3,39,51] [] 0 0 (by decide)) u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z160,(zb 37 0 (by decide)),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z160⟩,⟨Z1003,(zp true [7,26,55] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1592,(zp true [14,26,55] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨Z2645,(zp false [3,20] [40] 1 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z320,(zp true [7,55] [32] 0 1 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z320⟩,⟨Z1159,(zp true [11,19,59] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1841,(zp true [19,31,59] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨Z2820,(zp false [17,54] [46] 0 1 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z500,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z500⟩,⟨Z1309,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Z1309,Z1309⟩,⟨Z2087,(zp true [22,25,31] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z3080,(R (zp false [30,39] [46] 0 1 (by decide)) u40 40),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z788 16),(zp true [7,11,61] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1433,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z1433,Z1433⟩,⟨bk109.1.2.1.1.2,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3451,(zp false [5,17,29] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 3 (by decide)),(zp false [5,24,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z920,(zp true [7,14,31] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1524,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1524,Z1524⟩,⟨bk113.1.1.1.2.2.1,(zp true [31,35,59] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z191,(zb 44 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z191⟩,⟨Z1062,(zp true [7,37,41] [] 0 0 (by decide)),Z1062,Z1062⟩,⟨(R u16 Z1637 16),(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2678,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z350,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z350⟩,⟨(R Z1196 u88 88),(zp true [11,22,59] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1890,(zp true [21,22,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk49.2.2.2.1.1,(zp false [20,29] [46] 0 1 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z565,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),Z565,Z565⟩,⟨Z1338,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1338,Z1338⟩,⟨Z2201,(zp true [22,35,59] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u118 Z3193 118),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 26 2 (by decide)),(zp false [6,18,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z959,(zp true [7,19,61] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1556,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1556,Z1556⟩,⟨bk49.1.2.1.1.2.2,(zp true [31,59,61] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 57 1 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.2.2.2⟩,⟨Z1101,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,21,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u118 Z2769 118),(zp false [6,29] [46] 0 1 (by decide)),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z386,(zp true [14,22] [32] 0 1 (by decide)),(R (zp false [20,33,39] [] 0 0 (by decide)) u40 40),Z386⟩,⟨Z1216,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z1216,Z1216⟩,⟨(R u118 Z1975 118),(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2978,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2978,Z2978⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [35,61] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1362,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1362,Z1362⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [25,28,55] [] 0 0 (by decide)) u93 93),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 (R u48 Z3281 48) 64),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩,⟨⟨⟨Z113,(zb 30 0 (by decide)),(zp false [9,17,29] [] 0 0 (by decide)),Z113⟩,⟨Z991,(zp true [7,22,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1580,(zp true [14,22,31] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.2.1.1.2.2.1,(zp true [41,59,61] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z286,(zb 62 3 (by decide)),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z286⟩,⟨(R Z1142 u88 88),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1779,(zp true [19,25,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u118 Z2786 118),(zp false [17,20] [46] 0 1 (by decide)),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z459,(zp true [19,35] [32] 0 1 (by decide)),(R (R (zp false [23,33,39] [] 0 0 (by decide)) u40 40) u88 88),Z459⟩,⟨Z1278,(zp true [11,37,55] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2038,(zp true [21,38,61] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1409 u92 92),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(zp true [25,59,61] [] 0 0 (by decide)),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3357,(zp false [5,9,17] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z166,(zb 37 4 (by decide)),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z166⟩,⟨Z1007,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z1007,Z1007⟩,⟨Z1606,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1606,Z1606⟩,⟨Z2652,(zp false [3,29] [46] 0 1 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z330,(zp true [11,14] [32] 0 1 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),Z330⟩,⟨Z1164,(zp true [11,21,26] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R Z1862 u40 40) u44 44),(R (zp true [19,35,62] [] 0 0 (by decide)) u127 127),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨(R Z2835 u127 127),(zp false [18,20] [46] 0 1 (by decide)),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [22,61] [32] 0 1 (by decide)),(R (R (zp false [27,39,51] [] 0 0 (by decide)) u40 40) u92 92),(R Z508 u78 78)⟩,⟨Z1314,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨(R Z2096 u112 112),(R (zp true [22,25,62] [] 0 0 (by decide)) u127 127),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [39,54] [46] 0 1 (by decide)) u40 40),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1467,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1467,Z1467⟩,⟨bk109.2.1.2.2.2.1,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3464,(zp false [5,18,29] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 3 (by decide)),(zp false [5,20,30] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1481,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1481,Z1481⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z176,(zb 41 0 (by decide)),(zp false [9,29,30] [] 0 0 (by decide)),Z176⟩,⟨Z1025,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u93 93) u127 127),Z1025,Z1025⟩,⟨(R Z1623 u127 127),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨Z2662,(zp false [3,54] [46] 0 1 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z335,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [18,30,39] [] 0 0 (by decide)) u40 40),Z335⟩,⟨Z1185,(zp true [11,21,55] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1876,(zp true [19,55,61] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2840,(zp false [18,33] [46] 0 1 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [25,62] [32] 0 1 (by decide)) u127 127),(zp false [29,30,54] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1319,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1319,Z1319⟩,⟨Z2102,(zp true [22,26,61] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨bk45.2.2.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 23 0 (by decide)),(zp false [5,29,33] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z927,(zp true [7,14,61] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1529,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1529,Z1529⟩,⟨bk113.1.1.2.1.2.1,(zp true [31,37,61] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 48 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1084,(zp true [7,41,59] [] 0 0 (by decide)),Z1084,Z1084⟩,⟨(R u64 Z1643 64),(zp true [14,55,59] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [5,33] [46] 0 1 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u16 Z355 16)⟩,⟨Z1203,(zp true [11,25,31] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨bk109.1.1.2.1.2,(zp true [21,25,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2956,(R (zp false [20,39] [40] 1 0 (by decide)) u40 40),Z2956,Z2956⟩⟩,⟨⟨(R Z589 u44 44),(R (R (zp true [28,62] [32] 0 1 (by decide)) u93 93) u127 127),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1343,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨Z2206,(zp true [22,41,59] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R Z3207 u128 128),(zp false [3,18,51] [] 0 0 (by decide)),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 27 3 (by decide)),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.1⟩,⟨Z970,(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),Z970,Z970⟩,⟨(R (R Z1568 u78 78) u93 93),(zp true [14,21,22] [] 0 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp true [37,55,59] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z262,(m.conC 2 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z262⟩,⟨Z1112,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨Z1743,(zp true [19,22,25] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨(R u118 Z2774 118),(zp false [9,17] [46] 0 1 (by decide)),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zp true [14,35] [32] 0 1 (by decide)),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z403 u80 80) u88 88)⟩,⟨Z1223,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u93 93) u127 127),Z1223,Z1223⟩,⟨(R u118 Z1985 118),(zp true [21,31,35] [] 0 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2986,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2986,Z2986⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [38,61] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1369,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z1369,Z1369⟩,⟨bk107.2.1.1.2.1.2,(zp true [25,31,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3320,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 3 (by decide)),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.2⟩,⟨Z996,(zp true [7,25,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1585,(zp true [14,25,31] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.2.1.2.1.1,(R (zp true [55,61,62] [] 0 0 (by decide)) u127 127),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z297 u78 78),(zp true [7,21] [32] 0 1 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R Z297 u78 78)⟩,⟨Z1152,(zp true [11,19,21] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2797,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2797,Z2797⟩⟩,⟨⟨Z480,(zp true [21,25] [32] 0 1 (by decide)),(R (R (zp false [24,27,39] [] 0 0 (by decide)) u40 40) u92 92),Z480⟩,⟨(R (R Z1301 u81 81) u93 93),(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2048,(zp true [21,55,61] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z778 16),(zp true [7,11,26] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1417,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1417,Z1417⟩,⟨bk109.2.1.1.2.1,(R (R (zp true [26,28,62] [] 0 0 (by decide)) u93 93) u127 127),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3378,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 18 1 (by decide)),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk1.1.1.2.2.2.1⟩,⟨Z894,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z894,Z894⟩,⟨Z1490,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨bk49.1.1.1.1.1,(R (R (zp true [28,41,62] [] 0 0 (by decide)) u93 93) u127 127),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z184,(zb 41 4 (by decide)),(zp false [9,29,57] [] 0 0 (by decide)),Z184⟩,⟨(R Z1038 u88 88),(zp true [7,31,55] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1627,(zp true [14,31,55] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨Z2671,(zp false [5,9] [40] 1 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z342,(zp true [11,55] [32] 0 1 (by decide)),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z342⟩,⟨Z1189,(zp true [11,22,25] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1883,(R (zp true [19,61,62] [] 0 0 (by decide)) u127 127),Z1883,Z1883⟩,⟨(R u64 Z2858 64),(zp false [18,57] [46] 0 1 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,41] [32] 0 1 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1323,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),Z1323,Z1323⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.1.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u40 40),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 24 0 (by decide)),(zp false [5,29,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z933 u81 81),(zp true [7,19,26] [] 0 0 (by decide)),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1535,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1535,Z1535⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp true [31,41,55] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 51 1 (by decide)),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.1.2⟩,⟨(R (R Z1093 u81 81) u93 93),(zp true [7,55,61] [] 0 0 (by decide)),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk113.2.2.2.1.1,(zp false [5,57] [46] 0 1 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u16 Z361 16)⟩,⟨Z1207,(zp true [11,25,55] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1943,(zp true [21,26,31] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2968,(zp false [20,54] [40] 1 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R Z613 u80 80),(zp true [31,41] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1353,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1353,Z1353⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 (R u48 Z3267 48) 64),(zp false [3,20,30] [] 0 0 (by decide)),(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 28 2 (by decide)),(zp false [6,29,51] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z983 u81 81),(zp true [7,21,59] [] 0 0 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1573,(zp true [14,21,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [37,61,62] [] 0 0 (by decide)) u127 127),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z268,(zb 61 0 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u40 40),Z268⟩,⟨Z1129,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1129,Z1129⟩,⟨Z1755,(zp true [19,22,35] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u118 Z2778 118),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,59] [32] 0 1 (by decide)),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk1.2.2.2.2.1.2⟩,⟨Z1227,(zp true [11,31,41] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨Z1991,(zp true [21,31,59] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2991,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z685 16),(zp true [41,61] [32] 0 1 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1382,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1382,Z1382⟩,⟨bk107.2.1.2.1.1,(zp true [25,38,59] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3325,(R (zp false [3,30,39] [] 0 0 (by decide)) u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,(zb 35 2 (by decide)),(R (zp false [9,20,39] [] 0 0 (by decide)) u40 40),Z141⟩,⟨Z1000,(R (zp true [7,25,62] [] 0 0 (by decide)) u127 127),Z1000,Z1000⟩,⟨Z1589,(R (zp true [14,25,62] [] 0 0 (by decide)) u127 127),Z1589,Z1589⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,9] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z309,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z309⟩,⟨Z1156,(zp true [11,19,35] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨bk107.1.1.2.2.2.1,(zp true [19,31,38] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2816,(zp false [17,33] [46] 0 1 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z488,(zp true [21,59] [32] 0 1 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z488⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2081,(R (zp true [21,61,62] [] 0 0 (by decide)) u127 127),Z2081,Z2081⟩,⟨(R u64 Z3065 64),(zp false [29,51] [46] 0 1 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(zp true [7,11,41] [] 0 0 (by decide)),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1428,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1428,Z1428⟩,⟨bk109.1.2.2.1.1,(zp true [26,31,61] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3417,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 0 (by decide)),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.1⟩,⟨Z906,(zp true [7,14,25] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1521,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),Z1521,Z1521⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u93 93) u127 127),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z188,(zb 42 4 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z188⟩,⟨Z1044,(zp true [7,35,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u16 Z1633 16),(zp true [14,37,55] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2675,(zp false [5,20] [40] 1 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z347,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (R (zp false [20,23,39] [] 0 0 (by decide)) u40 40) u88 88),Z347⟩,⟨Z1193,(zp true [11,22,37] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1887,(zp true [21,22,31] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u118 Z2878 118),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(zp false [29,51,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1327,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨(R (R Z2176 u44 44) u46 46),(zp true [22,31,59] [] 0 0 (by decide)),(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R (R Z3183 u46 46) u54 54),(R (zp false [3,17,39] [] 0 0 (by decide)) u40 40),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 25 1 (by decide)),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.2.2⟩,⟨Z956,(zp true [7,19,41] [] 0 0 (by decide)),Z956,Z956⟩,⟨Z1540,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u127 127),Z1540,Z1540⟩,⟨bk49.1.2.1.2.1,(zp true [31,55,59] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 3 (by decide)),(R (R (zp false [17,23,39] [] 0 0 (by decide)) u40 40) u88 88),bk65.2.2.1.2.2.1⟩,⟨Z1097,(R (zp true [7,61,62] [] 0 0 (by decide)) u127 127),Z1097,Z1097⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(zp true [19,21,26] [] 0 0 (by decide)),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u118 Z2762 118),(zp false [6,20] [46] 0 1 (by decide)),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [13,62] [32] 0 0 (by decide)) u78 78) u127 127),(zp false [20,29,51] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨Z1213,(zp true [11,26,31] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R (R (R Z1967 u40 40) u46 46) u54 54),(zp true [21,26,61] [] 0 0 (by decide)),(R (R (R Z1967 u40 40) u46 46) u54 54),(R (R (R Z1967 u40 40) u46 46) u54 54)⟩,⟨Z2973,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2973,Z2973⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1359 u92 92),(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk107.1.2.2.1.2.1,(zp true [25,26,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 (R u48 Z3276 48) 64),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 29 0 (by decide)),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨(R Z988 u81 81),(zp true [7,22,31] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1577,(zp true [14,22,25] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk49.2.1.1.2.2.2,(zp true [41,55,59] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z276,(m.conC 6 (by decide)),(zp false [17,33,57] [] 0 0 (by decide)),Z276⟩,⟨(R u118 Z1139 118),(zp true [11,14,21] [] 0 0 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1772,(zp true [19,22,61] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u118 Z2783 118),(zp false [9,51] [46] 0 1 (by decide)),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [19,22] [32] 0 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk65.2.2.2.2.1.2⟩,⟨Z1266,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z1266,Z1266⟩,⟨(R (R Z2021 u40 40) u47 47),(zp true [21,35,61] [] 0 0 (by decide)),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨bk43.2.2.2.1.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1404,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨(R Z2294 u112 112),(zp true [25,55,59] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3349,(R (zp false [3,39,54] [] 0 0 (by decide)) u40 40),Z3349,Z3349⟩⟩⟩,⟨⟨⟨Z161,(zb 37 1 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z161⟩,⟨Z1004,(zp true [7,26,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1593,(zp true [14,26,59] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨Z2648,(zp false [3,20] [46] 0 1 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z321,(zp true [7,61] [32] 0 1 (by decide)),(R (R (zp false [18,27,39] [] 0 0 (by decide)) u40 40) u92 92),Z321⟩,⟨Z1160,(zp true [11,19,61] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1853,(zp true [19,31,61] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2823,(zp false [17,57] [40] 1 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z501,(zp true [22,31] [32] 0 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z501⟩,⟨Z1310,(zp true [11,59,61] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2088,(zp true [22,25,41] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z3092,(zp false [30,51] [46] 0 1 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1434,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1434,Z1434⟩,⟨bk109.2.1.2.1.1,(zp true [26,55,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3455,(zp false [5,17,30] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 4 (by decide)),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z921,(zp true [7,14,37] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1525,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u127 127),Z1525,Z1525⟩,⟨bk113.1.1.1.2.2.2,(zp true [31,35,61] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z192,(zb 44 4 (by decide)),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z192⟩,⟨Z1063,(zp true [7,37,59] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨(R u16 Z1639 16),(zp true [14,38,59] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2679,(zp false [5,29] [40] 1 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z351,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z351⟩,⟨(R Z1197 u88 88),(zp true [11,22,61] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1339,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z1339,Z1339⟩,⟨Z2202,(zp true [22,37,59] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u118 Z3201 118),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 26 4 (by decide)),(zp false [6,18,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z960,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),Z960,Z960⟩,⟨Z1558,(zp true [14,19,31] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 2 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1103,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,21,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u118 Z2770 118),(zp false [6,33] [46] 0 1 (by decide)),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z392,(zp true [14,25] [32] 0 1 (by decide)),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),Z392⟩,⟨Z1217,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1217,Z1217⟩,⟨(R u118 Z1979 118),(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2979,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2979,Z2979⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1363,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u93 93),Z1363,Z1363⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 (R u48 Z3283 48) 64),(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),(R u64 (R u48 Z3283 48) 64),(R u64 (R u48 Z3283 48) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 5 (by decide)),(R (zp false [9,17,39] [] 0 0 (by decide)) u40 40),bk65.2.1.2.1.2.2⟩,⟨Z992,(zp true [7,22,61] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1581,(zp true [14,22,55] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk49.2.1.1.1.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z289,(zb 62 4 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),Z289⟩,⟨Z1148,(zp true [11,14,55] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1780,(zp true [19,25,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨Z2787,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z471,(zp true [19,59] [32] 0 1 (by decide)),(R (R (zp false [23,39,51] [] 0 0 (by decide)) u40 40) u88 88),Z471⟩,⟨Z1279,(zp true [11,37,61] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2043,(zp true [21,41,55] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1410 u92 92),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [25,59,62] [] 0 0 (by decide)) u127 127),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3372,(zp false [5,9,18] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z167,(zb 38 0 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),Z167⟩,⟨Z1008,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z1008,Z1008⟩,⟨Z1615,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1615,Z1615⟩,⟨Z2653,(zp false [3,30] [46] 0 1 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z331,(zp true [11,19] [32] 0 1 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z331⟩,⟨Z1166,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z1166,Z1166⟩,⟨(R (R Z1863 u40 40) u44 44),(zp true [19,38,59] [] 0 0 (by decide)),(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,⟨Z2836,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2836,Z2836⟩⟩,⟨⟨Z509,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),(R (R (zp false [27,39,54] [] 0 0 (by decide)) u40 40) u92 92),Z509⟩,⟨Z1315,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨(R Z2097 u112 112),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z3102 u92 92),(zp false [51,54] [46] 0 1 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1468,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),Z1468,Z1468⟩,⟨bk109.2.1.2.1.2,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3465,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 4 (by decide)),(zp false [5,20,33] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1487,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨bk49.1.1.1.2.1,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u127 127),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z178,(zb 41 1 (by decide)),(zp false [9,29,33] [] 0 0 (by decide)),Z178⟩,⟨Z1031,(zp true [7,31,35] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R (R Z1624 u93 93) u127 127),(zp true [14,31,37] [] 0 0 (by decide)),(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨Z2663,(zp false [3,57] [46] 0 1 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z336,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(R (zp false [18,39,51] [] 0 0 (by decide)) u40 40),Z336⟩,⟨Z1186,(zp true [11,21,59] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1877,(R (zp true [19,55,62] [] 0 0 (by decide)) u127 127),Z1877,Z1877⟩,⟨(R u64 Z2845 64),(R (zp false [18,39] [46] 0 1 (by decide)) u40 40),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,31] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u40 40),bk43.1.1.1.2.2.1⟩,⟨Z1320,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1320,Z1320⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk45.2.2.2.1.1,(R (zp false [3,6,39] [] 0 0 (by decide)) u40 40),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 23 1 (by decide)),(R (zp false [5,29,39] [] 0 0 (by decide)) u40 40),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z930 u81 81),(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1530,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1530,Z1530⟩,⟨bk113.1.2.1.1.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 48 1 (by decide)),(R (zp false [17,20,39] [] 0 0 (by decide)) u40 40),bk1.2.2.1.2.2.2⟩,⟨(R (R Z1089 u81 81) u93 93),(zp true [7,41,61] [] 0 0 (by decide)),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u64 (R u16 Z1644 16) 64),(zp true [14,55,61] [] 0 0 (by decide)),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(R (zp false [5,39] [46] 0 1 (by decide)) u40 40),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨Z356,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z356⟩,⟨Z1204,(zp true [11,25,35] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,25,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2962,(R (zp false [20,39] [46] 0 1 (by decide)) u40 40),Z2962,Z2962⟩⟩,⟨⟨Z593,(zp true [31,35] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1350,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1350,Z1350⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [22,41,62] [] 0 0 (by decide)) u127 127),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 Z3216 64),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 27 5 (by decide)),(zp false [6,29,30] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z971,(zp true [7,21,31] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R (R Z1569 u78 78) u93 93),(zp true [14,21,26] [] 0 0 (by decide)),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp true [37,55,62] [] 0 0 (by decide)) u127 127),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z263,(m.conC 8 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z263⟩,⟨(R Z1119 u54 54),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1745,(zp true [19,22,26] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨(R u118 Z2775 118),(zp false [9,20] [40] 1 0 (by decide)),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [14,38] [32] 0 1 (by decide)),(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u40 40) u88 88) u92 92),(R (R Z404 u80 80) u88 88)⟩,⟨Z1224,(zp true [11,31,35] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨(R u118 Z1986 118),(zp true [21,31,37] [] 0 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2987,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1371,(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(zp true [25,31,59] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,(R (zp false [3,29,39] [] 0 0 (by decide)) u40 40),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 4 (by decide)),(zp false [9,20,24] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z997,(zp true [7,25,55] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1586,(zp true [14,25,55] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.2.1.1.2.2.1,(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zp true [7,22] [32] 0 1 (by decide)),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u40 40) u88 88),(R Z298 u78 78)⟩,⟨Z1153,(zp true [11,19,22] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2803,(zp false [17,29] [40] 1 0 (by decide)),Z2803,Z2803⟩⟩,⟨⟨Z483,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z483⟩,⟨(R (R Z1302 u81 81) u93 93),(zp true [11,41,55] [] 0 0 (by decide)),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2076,(R (zp true [21,55,62] [] 0 0 (by decide)) u127 127),Z2076,Z2076⟩,⟨(R Z3047 u127 127),(zp false [29,30] [46] 0 1 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1422,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk109.2.1.1.2.2.2,(zp true [26,31,35] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3382,(zp false [5,9,29] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 18 2 (by decide)),(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk1.1.1.2.2.1.2⟩,⟨Z900,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z900,Z900⟩,⟨Z1492,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u127 127),Z1492,Z1492⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z185,(zb 42 0 (by decide)),(zp false [9,30,54] [] 0 0 (by decide)),Z185⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [7,31,59] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u16 Z1628 16),(zp true [14,31,59] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2672,(zp false [5,9] [46] 0 1 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z343,(zp true [11,59] [32] 0 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z343⟩,⟨Z1190,(zp true [11,22,26] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1884,(zp true [21,22,25] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u118 Z2867 118),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,55] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u40 40),bk107.1.1.1.1.2.2⟩,⟨Z1324,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [22,28,61] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z3153 u93 93) u127 127),(zp false [3,17,18] [] 0 0 (by decide)),(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 24 1 (by decide)),(zp false [5,30,33] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z934 u81 81),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1536,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u78 78) u127 127),Z1536,Z1536⟩,⟨Z2522,(zp true [31,41,59] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 51 2 (by decide)),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.1.2.1⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [7,55,62] [] 0 0 (by decide)) u127 127),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),(R (zp true [14,61,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(zp false [20,29,30] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1208,(zp true [11,25,59] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z1950,(zp true [21,26,41] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2970,(zp false [20,54] [46] 0 1 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [31,55] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1354 u92 92),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp true [22,59,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 (R u48 Z3270 48) 64),(R (zp false [3,20,39] [] 0 0 (by decide)) u40 40),(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 28 3 (by decide)),(zp false [6,29,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R Z984 u81 81),(zp true [7,21,61] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1574,(zp true [14,21,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.2.1.2.1,(zp true [38,55,59] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z269,(m.conC 7 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),Z269⟩,⟨(R u118 Z1130 118),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1756,(zp true [19,22,38] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R u118 Z2780 118),(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [14,61] [32] 0 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk1.2.2.2.1.2.1⟩,⟨Z1254,(zp true [11,31,55] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R (R Z2017 u40 40) u47 47),(zp true [21,31,61] [] 0 0 (by decide)),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2996,(zp false [24,30] [40] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨Z688,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z688,Z688⟩,⟨Z1383,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨bk107.2.1.1.2.2.2,(zp true [25,41,55] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3326,(zp false [3,30,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,(zb 35 3 (by decide)),(zp false [9,20,57] [] 0 0 (by decide)),Z158⟩,⟨Z1001,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z1001,Z1001⟩,⟨Z1590,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1590,Z1590⟩,⟨Z2626,(zp false [3,17] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z310,(zp true [7,31] [32] 0 1 (by decide)),(R (zp false [18,24,39] [] 0 0 (by decide)) u40 40),Z310⟩,⟨Z1157,(zp true [11,19,41] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z1833,(zp true [19,31,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2817,(R (zp false [17,39] [46] 0 1 (by decide)) u40 40),Z2817,Z2817⟩⟩,⟨⟨Z489,(zp true [21,61] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z489⟩,⟨Z1307,(zp true [11,55,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2082,(zp true [22,25,26] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z3067,(zp false [29,54] [46] 0 1 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(zp true [7,11,55] [] 0 0 (by decide)),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1429,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1429,Z1429⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3418,(zp false [5,17,24] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 1 (by decide)),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.1⟩,⟨Z907,(zp true [7,14,26] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1522,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1522,Z1522⟩,⟨(R u49 Z2505 49),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u93 93) u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,(zb 42 5 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),Z189⟩,⟨Z1051,(zp true [7,35,59] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨(R u64 Z1634 64),(zp true [14,37,59] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2676,(zp false [5,20] [46] 0 1 (by decide)),Z2676,Z2676⟩⟩,⟨⟨Z348,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z348⟩,⟨Z1194,(zp true [11,22,41] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1888,(zp true [21,22,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R (R Z2891 u88 88) u128 128),(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1328,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1328,Z1328⟩,⟨(R (R Z2177 u44 44) u46 46),(zp true [22,31,61] [] 0 0 (by decide)),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨(R u118 Z3189 118),(zp false [3,17,51] [] 0 0 (by decide)),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 25 4 (by decide)),(zp false [6,17,29] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z957,(zp true [7,19,55] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1541,(zp true [14,19,21] [] 0 0 (by decide)),Z1541,Z1541⟩,⟨bk49.1.2.2.2.2.2,(zp true [31,55,61] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 9 (by decide)),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.2.2⟩,⟨Z1098,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z1678,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1678,Z1678⟩,⟨(R u118 Z2764 118),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z380,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),(zp false [20,29,54] [] 0 0 (by decide)),Z380⟩,⟨Z1214,(zp true [11,26,55] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨(R (R (R Z1969 u40 40) u46 46) u54 54),(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1969 u40 40) u46 46) u54 54),(R (R (R Z1969 u40 40) u46 46) u54 54)⟩,⟨Z2975,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2975,Z2975⟩⟩,⟨⟨Z618,(zp true [35,41] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1360,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [25,26,62] [] 0 0 (by decide)) u127 127),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 (R u48 Z3278 48) 64),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 29 2 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z989,(zp true [7,22,41] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1578,(zp true [14,22,26] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.2.1.1.1.2.2,(zp true [41,55,61] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z277,(zb 62 1 (by decide)),(R (zp false [17,39,57] [] 0 0 (by decide)) u40 40),Z277⟩,⟨(R u118 Z1140 118),(zp true [11,14,25] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1774,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1774,Z1774⟩,⟨(R u118 Z2784 118),(zp false [17,18] [46] 0 1 (by decide)),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [19,26] [32] 0 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk65.2.2.2.2.1.1⟩,⟨Z1267,(zp true [11,35,41] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2026,(zp true [21,37,59] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨bk43.2.2.1.2.2.2,(zp false [24,57] [46] 0 1 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z764,(zp true [59,61] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R Z1407 u92 92),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.1.2.2.1,(zp true [25,55,61] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3351,(R (zp false [3,39,57] [] 0 0 (by decide)) u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,(zb 37 2 (by decide)),(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z162⟩,⟨Z1005,(zp true [7,26,61] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1603,(zp true [14,26,61] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨Z2650,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z328,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z328⟩,⟨Z1161,(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),Z1161,Z1161⟩,⟨(R (R Z1858 u40 40) u44 44),(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨Z2832,(zp false [17,57] [46] 0 1 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R Z506 u78 78),(zp true [22,41] [32] 0 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R Z506 u78 78)⟩,⟨Z1311,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z1311,Z1311⟩,⟨Z2091,(zp true [22,25,59] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨(R Z3099 u128 128),(zp false [30,54] [46] 0 1 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1435,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1435,Z1435⟩,⟨(R u109 Z2328 109),(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,(zp false [5,17,51] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 21 0 (by decide)),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z923,(zp true [7,14,41] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1526,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z1526,Z1526⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z193,(zb 44 5 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),Z193⟩,⟨Z1064,(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),Z1064,Z1064⟩,⟨(R u64 Z1640 64),(zp true [14,41,55] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2680,(zp false [5,29] [46] 0 1 (by decide)),Z2680,Z2680⟩⟩,⟨⟨Z352,(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R (zp false [20,24,39] [] 0 0 (by decide)) u40 40),Z352⟩,⟨(R Z1198 u88 88),(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨bk45.1.2.1.1.2.1,(zp true [21,25,26] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,30] [46] 0 1 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1340,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1340,Z1340⟩,⟨Z2203,(zp true [22,38,55] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R u118 Z3202 118),(zp false [3,18,29] [] 0 0 (by decide)),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 27 0 (by decide)),(zp false [6,20,29] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z967,(zp true [7,21,22] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1560,(zp true [14,19,59] [] 0 0 (by decide)),Z1560,Z1560⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z244,(zb 57 3 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Z244⟩,⟨Z1106,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,21,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u118 Z2771 118),(R (zp false [6,39] [46] 0 1 (by decide)) u40 40),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1218,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1218,Z1218⟩,⟨(R u118 Z1981 118),(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2983,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2983,Z2983⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [37,59] [32] 0 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1364,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1364,Z1364⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 (R u48 Z3284 48) 64),(R (zp false [3,24,39] [] 0 0 (by decide)) u40 40),(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 11 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z993,(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),Z993,Z993⟩,⟨Z1582,(zp true [14,22,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [18,20,30] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨Z1149,(zp true [11,14,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1781,(R (zp true [19,25,62] [] 0 0 (by decide)) u127 127),Z1781,Z1781⟩,⟨Z2794,(zp false [17,24] [40] 1 0 (by decide)),Z2794,Z2794⟩⟩,⟨⟨Z472,(zp true [19,61] [32] 0 1 (by decide)),(R (R (zp false [23,39,54] [] 0 0 (by decide)) u40 40) u88 88),Z472⟩,⟨Z1283,(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),Z1283,Z1283⟩,⟨Z2044,(zp true [21,41,59] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z774 u80 80),(zp true [7,11,14] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1411 u92 92),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [25,61,62] [] 0 0 (by decide)) u127 127),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3373,(zp false [5,9,20] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z172,(zb 38 3 (by decide)),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z172⟩,⟨Z1009,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z1009,Z1009⟩,⟨(R (R Z1620 u93 93) u127 127),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨Z2654,(R (zp false [3,39] [40] 1 0 (by decide)) u40 40),Z2654,Z2654⟩⟩,⟨⟨Z332,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u40 40),Z332⟩,⟨Z1167,(zp true [11,21,31] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1866,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1866,Z1866⟩,⟨(R Z2837 u127 127),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [25,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [27,39,57] [] 0 0 (by decide)) u40 40) u92 92),(R Z510 u78 78)⟩,⟨Z1316,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨(R Z2099 u112 112),(zp true [22,26,41] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [51,57] [46] 0 1 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1471,(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93) u127 127),Z1471,Z1471⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3488,(zp false [5,20,24] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 5 (by decide)),(zp false [5,20,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1488,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp true [28,38,62] [] 0 0 (by decide)) u93 93) u127 127),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z179,(zb 41 2 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u40 40),Z179⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [7,31,37] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1625,(zp true [14,31,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2665,(zp false [5,6] [46] 0 1 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z340,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [18,39,54] [] 0 0 (by decide)) u40 40),Z340⟩,⟨Z1187,(zp true [11,21,61] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1879,(zp true [19,59,61] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2847,(zp false [18,51] [46] 0 1 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [26,35] [32] 0 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1321,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk45.2.2.2.2.1.2,(zp false [3,9,20] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z35,(zb 23 2 (by decide)),(zp false [5,29,51] [] 0 0 (by decide)),Z35⟩,⟨(R Z931 u81 81),(zp true [7,19,21] [] 0 0 (by decide)),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1531,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z1531,Z1531⟩,⟨bk113.1.1.2.2.2.2,(zp true [31,38,59] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 48 4 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk1.2.1.2.2.2.2⟩,⟨(R (R Z1090 u81 81) u93 93),(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [5,51] [46] 0 1 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R (zp false [20,27,39] [] 0 0 (by decide)) u40 40) u92 92),(R u16 Z358 16)⟩,⟨Z1205,(zp true [11,25,38] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,25,61] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2965,(zp false [20,51] [40] 1 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z606,(zp true [31,37] [32] 0 1 (by decide)),Z606,Z606⟩,⟨Z1351,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1351,Z1351⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(zp true [22,55,59] [] 0 0 (by decide)),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R u64 Z3220 64),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 28 0 (by decide)),(zp false [6,29,33] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z979,(zp true [7,21,41] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R (R Z1570 u78 78) u93 93),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp true [37,59,61] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z266,(m.conC 0 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),Z266⟩,⟨Z1127,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z1746,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1746,Z1746⟩,⟨(R u118 Z2776 118),(zp false [9,20] [46] 0 1 (by decide)),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zp true [14,41] [32] 0 1 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z405 u80 80) u88 88)⟩,⟨Z1225,(zp true [11,31,37] [] 0 0 (by decide)),Z1225,Z1225⟩,⟨(R u118 Z1988 118),(zp true [21,31,38] [] 0 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2988,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u16 Z682 16),(zp true [41,55] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1375,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u127 127),Z1375,Z1375⟩,⟨bk107.2.1.2.1.2.1,(zp true [25,31,61] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3322,(zp false [3,29,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 0 (by decide)),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨Z998,(zp true [7,25,59] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1587,(zp true [14,25,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,5] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zp true [7,25] [32] 0 1 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z299 u78 78)⟩,⟨Z1154,(zp true [11,19,25] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,31,35] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2806,(zp false [17,29] [46] 0 1 (by decide)),Z2806,Z2806⟩⟩,⟨⟨Z484,(zp true [21,31] [32] 0 1 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z484⟩,⟨(R Z1304 u81 81),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2078,(zp true [21,59,61] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z3052,(zp false [29,33] [46] 0 1 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(zp true [7,11,31] [] 0 0 (by decide)),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1423,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk109.2.1.1.1.2,(zp true [26,31,55] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3412,(zp false [5,9,57] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 3 (by decide)),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R u1 Z18 1)⟩,⟨Z904,(zp true [7,14,19] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1519,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1519,Z1519⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u93 93) u127 127),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z186,(zb 42 1 (by decide)),(R (zp false [9,39,57] [] 0 0 (by decide)) u40 40),Z186⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [7,31,61] [] 0 0 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1630,(zp true [14,31,61] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2673,(zp false [5,17] [46] 0 1 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z345,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z345⟩,⟨Z1191,(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),Z1191,Z1191⟩,⟨Z1885,(zp true [21,22,26] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u118 Z2869 118),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,59] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u40 40),bk107.1.1.2.1.1⟩,⟨Z1325,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z2155,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u93 93) u127 127),Z2155,Z2155⟩,⟨Z3158,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 24 2 (by decide)),(zp false [5,51,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z936,(zp true [7,19,31] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1538,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1538,Z1538⟩,⟨bk49.1.2.2.1.1,(zp true [31,41,61] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 51 4 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk65.2.2.1.1.2.2⟩,⟨Z1095,(zp true [7,59,61] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(zp true [19,21,22] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z365,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(zp false [20,29,33] [] 0 0 (by decide)),Z365⟩,⟨Z1209,(zp true [11,25,61] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨(R (R (R Z1964 u40 40) u46 46) u54 54),(zp true [21,26,55] [] 0 0 (by decide)),(R (R (R Z1964 u40 40) u46 46) u54 54),(R (R (R Z1964 u40 40) u46 46) u54 54)⟩,⟨Z2971,(zp false [20,57] [40] 1 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R Z615 u92 92),(zp true [31,59] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1355 u92 92),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.1.1,(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 (R u48 Z3272 48) 64),(zp false [3,20,54] [] 0 0 (by decide)),(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨Z87,(zb 28 4 (by decide)),(R (zp false [6,39,54] [] 0 0 (by decide)) u40 40),Z87⟩,⟨(R Z985 u81 81),(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1575,(zp true [14,21,61] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2575,(zp true [38,59,61] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z270,(zb 61 4 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),Z270⟩,⟨(R u118 Z1131 118),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1768,(zp true [19,22,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u118 Z2781 118),(zp false [9,30] [46] 0 1 (by decide)),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk1.2.2.2.2.1.1⟩,⟨Z1255,(zp true [11,31,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R (R Z2018 u40 40) u47 47),(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2997,(zp false [24,33] [46] 0 1 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R Z696 u46 46),(zp true [55,59] [32] 0 1 (by decide)),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1397,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk107.2.1.1.2.2.1,(zp true [25,41,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3328,(R (zp false [3,33,39] [] 0 0 (by decide)) u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,(zb 35 5 (by decide)),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z159⟩,⟨Z1002,(zp true [7,26,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1591,(zp true [14,26,31] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2628,(zp false [3,18] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z319,(zp true [7,41] [32] 0 1 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),Z319⟩,⟨Z1158,(zp true [11,19,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1837,(zp true [19,31,55] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2819,(zp false [17,51] [46] 0 1 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z499,(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u40 40) u92 92),Z499⟩,⟨Z1308,(zp true [11,55,61] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2085,(R (zp true [22,25,28] [] 0 0 (by decide)) u93 93),Z2085,Z2085⟩,⟨(R u64 Z3070 64),(zp false [30,33] [46] 0 1 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(zp true [7,11,59] [] 0 0 (by decide)),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1432,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1432,Z1432⟩,⟨bk109.1.2.1.2.1,(zp true [26,38,55] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3437,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 2 (by decide)),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z908,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z908,Z908⟩,⟨Z1523,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1523,Z1523⟩,⟨bk113.1.1.1.2.1,(zp true [31,35,55] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z190,(zb 44 0 (by decide)),(R (zp false [17,18,39] [] 0 0 (by decide)) u40 40),Z190⟩,⟨Z1057,(zp true [7,35,61] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1636,(zp true [14,37,61] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2677,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z349,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z349⟩,⟨(R Z1195 u88 88),(zp true [11,22,55] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1889,(zp true [21,22,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2893,(zp false [20,29] [40] 1 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1330,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1330,Z1330⟩,⟨(R (R Z2178 u44 44) u46 46),(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨Z3191,(zp false [3,18,20] [] 0 0 (by decide)),Z3191,Z3191⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 1 (by decide)),(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),bk1.1.2.2.2.1.1⟩,⟨Z958,(zp true [7,19,59] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1545,(zp true [14,19,22] [] 0 0 (by decide)),Z1545,Z1545⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 57 0 (by decide)),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk65.2.2.2.1.1⟩,⟨Z1100,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,21,31] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u118 Z2768 118),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z383,(zp true [14,19] [32] 0 1 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z383⟩,⟨Z1215,(zp true [11,26,61] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨(R u118 Z1972 118),(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2976,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2976,Z2976⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [35,59] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1361,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1361,Z1361⟩,⟨bk107.1.2.2.1.1,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 (R u48 Z3280 48) 64),(R (R (zp false [3,23,39] [] 0 0 (by decide)) u40 40) u88 88),(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 29 3 (by decide)),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.1.2⟩,⟨Z990,(zp true [7,22,55] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1579,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1579,Z1579⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z285,(zb 62 2 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),Z285⟩,⟨(R u118 Z1141 118),(zp true [11,14,26] [] 0 0 (by decide)),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1778,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z1778,Z1778⟩,⟨(R u118 Z2785 118),(zp false [17,20] [40] 1 0 (by decide)),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z455,(R (zp true [19,28] [32] 0 1 (by decide)) u93 93),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z455⟩,⟨Z1276,(zp true [11,35,55] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2032,(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),Z2032,Z2032⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z767,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z767,Z767⟩,⟨(R Z1408 u92 92),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [25,55,62] [] 0 0 (by decide)) u127 127),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3353,(zp false [5,6,29] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z164,(zb 37 3 (by decide)),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z164⟩,⟨Z1006,(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),Z1006,Z1006⟩,⟨Z1604,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1604,Z1604⟩,⟨Z2651,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2651,Z2651⟩⟩,⟨⟨Z329,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z329⟩,⟨Z1163,(zp true [11,21,25] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R (R Z1859 u40 40) u44 44),(zp true [19,35,41] [] 0 0 (by decide)),(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,⟨(R Z2834 u127 127),(zp false [18,20] [40] 1 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [22,59] [32] 0 1 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R Z507 u78 78)⟩,⟨Z1312,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),Z1312,Z1312⟩,⟨Z2094,(zp true [22,25,61] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [33,57] [46] 0 1 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1439,(R (R (zp true [13,28,55] [] 0 0 (by decide)) u78 78) u93 93),Z1439,Z1439⟩,⟨bk109.2.1.2.2.1,(zp true [26,59,61] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3462,(zp false [5,17,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 21 4 (by decide)),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z924,(zp true [7,14,55] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1527,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),Z1527,Z1527⟩,⟨bk113.1.1.2.1.2.2,(zp true [31,37,55] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z194,(m.conC 4 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z194⟩,⟨Z1065,(zp true [7,38,59] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u64 (R u16 Z1641 16) 64),(zp true [14,41,61] [] 0 0 (by decide)),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2681,(zp false [5,30] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z353,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(zp false [20,24,54] [] 0 0 (by decide)),Z353⟩,⟨(R Z1199 u88 88),(zp true [11,25,26] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨bk45.1.2.1.1.1,(R (zp true [21,25,28] [] 0 0 (by decide)) u93 93),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2942,(zp false [20,33] [40] 1 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z579,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z579,Z579⟩,⟨Z1341,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨Z2204,(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),Z2204,Z2204⟩,⟨Z3203,(zp false [3,18,30] [] 0 0 (by decide)),Z3203,Z3203⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 27 1 (by decide)),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.2⟩,⟨Z968,(zp true [7,21,25] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1563,(zp true [14,19,61] [] 0 0 (by decide)),Z1563,Z1563⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z247,(zb 57 4 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z247⟩,⟨Z1107,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1731,(zp true [19,21,61] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u118 Z2772 118),(zp false [6,51] [46] 0 1 (by decide)),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R Z401 u80 80)⟩,⟨Z1219,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),Z1219,Z1219⟩,⟨Z1982,(R (zp true [21,28,61] [] 0 0 (by decide)) u93 93),Z1982,Z1982⟩,⟨Z2984,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2984,Z2984⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [37,61] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1365,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u93 93) u127 127),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3318,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 0 (by decide)),(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.1⟩,⟨Z994,(R (zp true [7,25,28] [] 0 0 (by decide)) u93 93),Z994,Z994⟩,⟨Z1583,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1583,Z1583⟩,⟨bk113.2.1.2.2.1,(zp true [55,59,61] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zp true [7,14] [32] 0 1 (by decide)),(zp false [18,20,54] [] 0 0 (by decide)),(R Z295 u78 78)⟩,⟨Z1150,(zp true [11,14,61] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1782,(zp true [19,26,55] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2795,(zp false [17,24] [46] 0 1 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z475,(R (zp true [19,62] [32] 0 1 (by decide)) u127 127),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z475⟩,⟨Z1284,(zp true [11,38,55] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2046,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z2046,Z2046⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,11,22] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1415,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1415,Z1415⟩,⟨bk109.1.2.2.2.1,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3375,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z173,(zb 38 4 (by decide)),(R (R (zp false [9,27,39] [] 0 0 (by decide)) u40 40) u92 92),Z173⟩,⟨Z1018,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z1018,Z1018⟩,⟨(R (R Z1621 u93 93) u127 127),(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨Z2659,(R (zp false [3,39] [46] 0 1 (by decide)) u40 40),Z2659,Z2659⟩⟩,⟨⟨Z333,(zp true [11,22] [32] 0 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z333⟩,⟨Z1168,(zp true [11,21,37] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1873,(zp true [19,41,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R Z2838 u127 127),(zp false [18,29] [46] 0 1 (by decide)),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [25,41] [32] 0 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),(R Z511 u78 78)⟩,⟨Z1317,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨(R Z2100 u112 112),(zp true [22,26,55] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [3,5,29] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1475,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1475,Z1475⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3489,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
