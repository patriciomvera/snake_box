import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s25714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 57349) (lf 57349)) (node (lf 1008911880453030032) (lf 16107724912) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55530505183301) (lf 7822284265248361283614) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892515) (lf 6493893502061884063756) (lf 1892515) (lf 1892515))) (node (node (lf 9731907719) (lf 3162419) (lf 9731907719) (lf 9731907719)) (node (lf 3020251149) (lf 684626316519211024) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939107644646129676) (lf 16644014200) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742795) (lf 855771900063236116) (lf 7315742795) (lf 7315742795))) (node (node (lf 927828394321764486) (lf 3539297) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12148170917) (lf 9150404799263056248856) (lf 12148170917) (lf 12148170917)) (node (lf 102762089264516544363790356) (lf 918836586887086138) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 8707655926492527198244) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268893319) (lf 878307490654584856) (lf 10268893319) (lf 10268893319)) (node (lf 4362559533) (lf 1080962874132037660) (lf 4362559533) (lf 4362559533)) (node (lf 679963) (lf 950356289404665892) (lf 679963) (lf 679963)) (lf 9372063017957968363702))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1116999922052169780) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 116559775957036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 6493992581253686394892) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3375425) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125901) (lf 7379508356586416799760) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339946054) (lf 9150422829054728552500) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792478797) (lf 9002893894868871446548) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956873) (lf 3162479) (lf 9731956873) (lf 9731956873)) (node (lf 11437512780695877238806) (lf 7600959361861928157208) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974937) (lf 1144037459111149664) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 8707908134668730171440) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805780629) (lf 107214463729692) (lf 10805780629) (lf 10805780629)) (node (lf 8389042221) (lf 918839882200645660) (lf 8389042221) (lf 8389042221)) (node (lf 2056395) (lf 1044951123838697520) (lf 2056395) (lf 2056395)) (lf 8523849851))) (node (node (node (lf 10000375941) (lf 3424537) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 1008913531397734458) (lf 11879637129) (lf 11879637129)) (node (lf 57729259970569) (lf 116560312827956) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 9002893890470824935436) (lf 7449927751) (lf 7449927751))) (node (node (lf 80999653353768227677749252) (lf 3490121) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369155862660481040) (lf 927825091356753944) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16174932169) (lf 9371864822732938641460) (lf 16174932169) (lf 16174932169)) (node (lf 1080994218402152652) (lf 1071947981517602854) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 12953510041) (lf 819741997224149020) (lf 12953510041) (lf 12953510041)) (node (lf 1630359) (lf 1062965519932293132) (lf 1630359) (lf 1630359)) (lf 66528305913909)) (node (node (lf 837756402512576650) (lf 13087522846) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672799) (lf 954876376337989660) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 720654014831771656) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347548))) (node (node (node (lf 13355786375) (lf 3227941) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380184383522) (lf 1144024269602144328) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5167996939) (lf 113262583201856) (lf 5167996939) (lf 5167996939)) (node (lf 62129454227529) (lf 6493992582353198022670) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 17043571204107) (lf 3490133) (lf 17043571204107) (lf 17043571204107)) (node (lf 102816619585683) (lf 136349643374616) (lf 102816619585683) (lf 102816619585683)) (node (lf 1008919579920498832) (lf 837769594571014198) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 140203773452495) (lf 1044939577892864062) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341811) (lf 13690830876) (lf 4228341811) (lf 4228341811)) (node (lf 16711885013) (lf 91270203203622) (lf 16711885013) (lf 16711885013)) (lf 2023543)) (node (node (lf 8191210140627843104918) (lf 12080021539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592305) (lf 102265185058846) (lf 4362592305) (lf 4362592305)) (node (lf 193520556818520) (lf 1044923083607834632) (lf 193520556818520) (lf 193520556818520)) (lf 17114734817)))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 1015875) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 900806795214782494) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 747685508469276684) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3309875) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 900799095143366672) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980237) (lf 7527091336166825705524) (lf 13758980237) (lf 13758980237)) (node (lf 16846266603) (lf 1098966279941685268) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 3309923) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 7527109335172172431384) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007239381) (lf 8265060184905422045248) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194289) (lf 9002812838871671652388) (lf 16175194289) (lf 16175194289))) (node (node (lf 12282224791) (lf 1080971123154092056) (lf 12282224791) (lf 12282224791)) (node (lf 3959857181) (lf 864791188308672540) (lf 3959857181) (lf 3959857181)) (node (lf 104576584825608356753915930) (lf 1098994318561935396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988264583256))) (node (node (node (lf 2483101701) (lf 3162383) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 1144021519816441908) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 11543740460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 8781388846397831544844) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 810727106085814288) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197967) (lf 7527136372163099492404) (lf 13893197967) (lf 13893197967)) (node (lf 68727060930605) (lf 792723705108496420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 88520417976457) (lf 3441009) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282388631) (lf 9150503878454858579992) (lf 12282388631) (lf 12282388631)) (node (lf 974919) (lf 87970057805832) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 8707746012778725933118) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969714099905612644488) (lf 102265520603164) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11658900736126495391788) (lf 1080969471201902620) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1810525) (lf 950363986925699122) (lf 1810525) (lf 1810525)) (lf 8523833459))) (node (node (node (lf 13221666949) (lf 3375389) (lf 13221666949) (lf 13221666949)) (node (lf 1450149) (lf 900827140743299136) (lf 1450149) (lf 1450149)) (node (lf 12101532535098123534344) (lf 12080611380) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040927463) (lf 9002677718788222386190) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 3457357) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686381) (lf 1116976278524887064) (lf 16174686381) (lf 16174686381)) (node (lf 16174932113) (lf 8265096207105371308084) (lf 16174932113) (lf 16174932113)) (node (lf 1080994217999302828) (lf 882798996190953514) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 16711606425) (lf 1008893184392282140) (lf 16711606425) (lf 16711606425)) (node (lf 6510288981) (lf 87970460459022) (lf 6510288981) (lf 6510288981)) (lf 112434676543674628493180980)) (node (node (lf 1302559) (lf 878301993499017246) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 1080980466318344220) (lf 140200686117051) (lf 140200686117051)) (node (lf 778319) (lf 7010402333927667777544) (lf 778319) (lf 778319)) (lf 14093884496544365527102))) (node (node (node (lf 11208417415) (lf 3162407) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 1144026468625399884) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772262603) (lf 136352327729216) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 7231916388498450808846) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 43432789794827) (lf 3424599) (lf 43432789794827) (lf 43432789794827)) (node (lf 8929043885775664726162) (lf 7379508360984463310872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080987069563076752) (lf 864791192335286326) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1144046262788374734) (lf 1071964474192019524) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087250813074) (lf 79169333723152) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911276715) (lf 16107044892) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 96767761342512) (lf 16711885001) (lf 16711885001)) (lf 8523800691)) (node (node (lf 88521357598865) (lf 13087719478) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953460897) (lf 7379508364282998194206) (lf 12953460897) (lf 12953460897)) (node (lf 1843361) (lf 6125057697579801018376) (lf 1843361) (lf 1843361)) (lf 16712081601)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 819754099167117364) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1080950780309930014) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 855771899526365196) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268844169) (lf 3522871) (lf 10268844169) (lf 10268844169)) (node (lf 3020201997) (lf 86871082516496) (lf 3020201997) (lf 3020201997)) (node (lf 13758931085) (lf 9150404814656219037748) (lf 13758931085) (lf 13758931085)) (node (lf 16040943819) (lf 9002749779680795328532) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225005488064806924) (lf 3228009) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 16443154581) (lf 837753101896597528) (lf 16443154581) (lf 16443154581)) (node (lf 134704470204565) (lf 1116998269026631744) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974509) (lf 9003056033251550101540) (lf 1974509) (lf 1974509))) (node (node (lf 10330573011789929414664) (lf 107212987154460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8389091357) (lf 1080963973643681820) (lf 8389091357) (lf 8389091357)) (node (lf 2056413) (lf 950356289807319082) (lf 2056413) (lf 2056413)) (lf 16712130805))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 1324114369164140578) (lf 918841538581725238) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15503843527) (lf 7822230229749414133804) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 6494019602851450667020) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907596) (lf 711652306021744664) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131405532717199) (lf 7527172400960118521908) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 1044925284241702948) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805715081) (lf 3195253) (lf 10805715081) (lf 10805715081)) (node (lf 16577388711) (lf 8265096191712208519192) (lf 16577388711) (lf 16577388711)) (node (lf 1777875) (lf 1098994316682887176) (lf 1777875) (lf 1777875)) (lf 68727597867123)) (node (node (lf 2080595987) (lf 107215269134364) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244511) (lf 954873077803057180) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321693) (lf 1099008065611399276) (lf 6510321693) (lf 6510321693)) (lf 17114816747))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 1908901) (lf 954870336271843392) (lf 1908901) (lf 1908901)) (node (lf 14564270277) (lf 131953610063926) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 792721504877281294) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3440975) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 9150296712871999160344) (lf 16174686353) (lf 16174686353)) (node (lf 16175079629) (lf 9150666023434607001652) (lf 16175079629) (lf 16175079629)) (node (lf 69826438324303) (lf 882802294725836848) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 2039989) (lf 810742494416699420) (lf 2039989) (lf 2039989)) (node (lf 6510288969) (lf 122606285127700) (lf 6510288969) (lf 6510288969)) (lf 136905641074869)) (node (node (lf 10551960982613777367054) (lf 954870333990141982) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866551) (lf 123153624596508) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 8781316786604770230280) (lf 1827023) (lf 1827023)) (lf 17114816703))) (node (node (node (lf 13745036271623) (lf 3326247) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053936882281627786) (lf 1080987068958376032) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 116561923440716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145189) (lf 8781532962685419290638) (lf 16175145189) (lf 16175145189))) (node (node (lf 87420906365063) (lf 3391835) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557187621) (lf 8264952076524132401176) (lf 3557187621) (lf 3557187621)) (node (lf 679955) (lf 8265096208204882935862) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 1099005863165591656) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 900827137522073616) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 819754091852234780) (lf 138001260109995) (lf 138001260109995)) (node (lf 778333) (lf 116011631378500) (lf 778333) (lf 778333)) (lf 17114800375)) (node (node (lf 123705863954577) (lf 12886237248) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 9150395795362336374814) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8707601867903835865096) (lf 1892581) (lf 1892581)) (lf 139654621692096)))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 900818886352863267) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 105564659515436) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 1071944681640542220) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3211583) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 105562780467216) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 7379535397975390371892) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 9002812830075578630164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520417992845) (lf 3195245) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638307680295) (lf 7822284261949826400280) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 1080977168588996686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145137) (lf 8707718980185845383210) (lf 16175145137) (lf 16175145137))) (node (node (lf 1261056275853246472) (lf 1597468) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4362444829) (lf 864793387331960860) (lf 4362444829) (lf 4362444829)) (node (lf 1826971) (lf 1044951123436044330) (lf 1826971) (lf 1826971)) (lf 2040053))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 107214598537270) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 102266661453876) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 7231916387398939181068) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932939) (lf 3293511) (lf 42333143932939) (lf 42333143932939)) (node (lf 62125695672337) (lf 837753097467166744) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101190349) (lf 9371846808334429126708) (lf 15101190349) (lf 15101190349)) (node (lf 130307900154029) (lf 792724804620124198) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 3375481) (lf 3422724115) (lf 3422724115)) (node (lf 1499317) (lf 1080947481775046680) (lf 1499317) (lf 1499317)) (node (lf 1728711) (lf 1004392886252634124) (lf 1728711) (lf 1728711)) (lf 68727597867109)) (node (node (lf 10671579275) (lf 123158389325852) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 1144024264971190300) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 6493884492663606050824) (lf 8389369933) (lf 8389369933)) (lf 1144052310303654074))) (node (node (node (lf 4765048839) (lf 3490079) (lf 4765048839) (lf 4765048839)) (node (lf 15637815433) (lf 918844288233209928) (lf 15637815433) (lf 15637815433)) (node (lf 15638012041) (lf 123157785346106) (lf 15638012041) (lf 15638012041)) (node (lf 66528037642343) (lf 1062937482520002574) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891648401546) (lf 3375445) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92487031301390908245950482) (lf 100065759117336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101141137) (lf 9372062981116543303732) (lf 15101141137) (lf 15101141137)) (node (lf 140203907735787) (lf 1098975076840013872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840616371454885892) (lf 3408255) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711688345) (lf 12214255644) (lf 16711688345) (lf 16711688345)) (node (lf 5973286937) (lf 1062965520469164052) (lf 5973286937) (lf 5973286937)) (lf 1117027414004367540)) (node (node (lf 105014166282391) (lf 11543085091) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287689398) (lf 1144050653250650140) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1585320401457348696) (lf 792721504474628104) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054))) (node (node (node (lf 40133852274697) (lf 3178801) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703019) (lf 1144046259834699888) (lf 3288703019) (lf 3288703019)) (node (lf 12249124504285601153092) (lf 131956428636256) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16712016073) (lf 9003083042754686468110) (lf 16712016073) (lf 16712016073))) (node (node (lf 711647915559436422) (lf 3440993) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987412501) (lf 9371756720948718764056) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 7379562422871689527354) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171696) (lf 6494019616045590200356) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3691192343) (lf 107212584484888) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998013082) (lf 918833285130780700) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778315) (lf 129757338665068) (lf 778315) (lf 778315)) (lf 16577880247)) (node (node (lf 123708011454609) (lf 13691805772) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630403) (lf 9150404802561591132190) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 8707718961494147710984) (lf 1876131) (lf 1876131)) (lf 136355549806784))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 303139) (lf 16644595832) (lf 303139) (lf 303139)) (node (lf 42336097181701) (lf 8265006123018195828766) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 7231763265011608305676) (lf 1990891) (lf 1990891))) (node (node (lf 10268778631) (lf 3195187) (lf 10268778631) (lf 10268778631)) (node (lf 7315234859) (lf 9663905808) (lf 7315234859) (lf 7315234859)) (node (lf 12249124504285601103884) (lf 17046683772) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742763) (lf 882793497827508244) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394254614662) (lf 3162467) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12148170901) (lf 819738703387082776) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400632852) (lf 927843786141843514) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 8781442902787499622436) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282175639) (lf 900827138058944536) (lf 12282175639) (lf 12282175639)) (node (lf 4362559517) (lf 1116991671687872540) (lf 4362559517) (lf 4362559517)) (node (lf 1007691) (lf 1004399484933111844) (lf 1007691) (lf 1007691)) (lf 2039929))) (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 107214464319540) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 123156845821996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 7231862344203410636812) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 7527082309176361648144) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322848423038629232654) (lf 837768495059386420) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930661) (lf 9003056024455457079316) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 97317584773263) (lf 3285391) (lf 97317584773263) (lf 97317584773263)) (node (lf 11437512784544503480342) (lf 7822320290746845429784) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 729111) (lf 116009886015530) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 9003074054247129382960) (lf 16577896691) (lf 16577896691))) (node (node (lf 14563877013) (lf 100059182293020) (lf 14563877013) (lf 14563877013)) (node (lf 8389042205) (lf 927847081589604380) (lf 8389042205) (lf 8389042205)) (node (lf 1663131) (lf 1062965522348212272) (lf 1663131) (lf 1663131)) (lf 8389615731))) (node (node (node (lf 11074117765) (lf 3473689) (lf 11074117765) (lf 11074117765)) (node (lf 15637815463) (lf 1080971125435793466) (lf 15637815463) (lf 15637815463)) (node (lf 12101532535098123534404) (lf 123157382692916) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449927719) (lf 8707908114877520871436) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136196747268) (lf 3375437) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1369155863667154960) (lf 954846689523630104) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 13893181585) (lf 9150512901047276126260) (lf 13893181585) (lf 13893181585)) (node (lf 1080994218402152620) (lf 792727003643379754) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 3506553) (lf 12013723795) (lf 12013723795)) (node (lf 16711688375) (lf 918821190502694940) (lf 16711688375) (lf 16711688375)) (node (lf 2023575) (lf 1098994316951322636) (lf 2023575) (lf 2023575)) (lf 68727329300565)) (node (node (lf 1946378253) (lf 810734797835231262) (lf 1946378253) (lf 1946378253)) (node (lf 11732417495893935570974) (lf 1080977167783411740) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832804045) (lf 6051171642093026263048) (lf 14832804045) (lf 14832804045)) (lf 2089087))) (node (node (node (lf 10134610055) (lf 3260709) (lf 10134610055) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 954875284275494988) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7181295691) (lf 116561118134336) (lf 7181295691) (lf 7181295691)) (node (lf 66527500738633) (lf 7231862345302922264590) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43431850270731) (lf 3539285) (lf 43431850270731) (lf 43431850270731)) (node (lf 133603213631667) (lf 10201563160) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080977173958426768) (lf 7600923349557583544374) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 9372026984762366017742) (lf 1062953976402378814) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283269) (lf 1597475) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341803) (lf 13825064988) (lf 4228341803) (lf 4228341803)) (node (lf 14564368537) (lf 116009618112550) (lf 14564368537) (lf 14564368537)) (lf 8121147507)) (node (node (lf 8191210140627843104910) (lf 12080930868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028272) (lf 105563719991326) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843421) (lf 1062937482117349384) (lf 1843421) (lf 1843421)) (lf 17114734785)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1597564) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 918821193724297246) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 765699906978791436) (lf 1990819) (lf 1990819))) (node (node (lf 10268778629) (lf 3359031) (lf 10268778629) (lf 10268778629)) (node (lf 3288702989) (lf 954842291477118992) (lf 3288702989) (lf 3288702989)) (node (lf 130305886871749) (lf 7600878312461798129716) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 6493992585651732906004) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 3342691) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573461) (lf 7600896311467144855576) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 918839885421969472) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 8707745998485074772004) (lf 16175194289) (lf 16175194289))) (node (node (lf 6715326495144419672198) (lf 107212585271320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389091381) (lf 900819985864507420) (lf 8389091381) (lf 8389091381)) (node (lf 1827037) (lf 950352991003951142) (lf 1827037) (lf 1827037)) (lf 13872496543863466164312))) (node (node (node (lf 4630585349) (lf 3375377) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 864791188308672547) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 139649520484396) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 9002749775282748817420) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 792728653582860428) (lf 9371756716550672252944) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 7600923348458071916596) (lf 16040714439) (lf 16040714439)) (node (lf 68726792233005) (lf 801730904363253796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731940489) (lf 3457393) (lf 9731940489) (lf 9731940489)) (node (lf 16577388723) (lf 918817895189413912) (lf 16577388723) (lf 16577388723)) (node (lf 581655) (lf 950352988990685192) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 9003056047545201262654) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080612379) (lf 107214866432028) (lf 2080612379) (lf 2080612379)) (node (lf 11658900732827557789724) (lf 1116998268757737500) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6510321749) (lf 1062977069569114216) (lf 6510321749) (lf 6510321749)) (lf 8523833451))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 918841539252813888) (lf 11879620745) (lf 11879620745)) (node (lf 12101532535098123517960) (lf 139650057355316) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257831) (lf 738678309348737038) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 3490125) (lf 112711552835723) (lf 112711552835723)) (node (lf 132504104607917) (lf 1143997876691763224) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101173961) (lf 9150539922645040398388) (lf 15101173961) (lf 15101173961)) (node (lf 1957999) (lf 1062942981286101034) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496403) (lf 3375485) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581237) (lf 86869740339228) (lf 1581237) (lf 1581237)) (node (lf 5973385289) (lf 122606285078542) (lf 5973385289) (lf 5973385289)) (lf 136905641320661)) (node (node (lf 10551960965571011592206) (lf 864777994168983582) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691372703) (lf 1117009263874179100) (lf 106115691372703) (lf 106115691372703)) (node (lf 1040479) (lf 8781289765007005958152) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550))) (node (node (node (lf 13356032135) (lf 3211559) (lf 13356032135) (lf 13356032135)) (node (lf 129204227498123) (lf 1080980471888609364) (lf 129204227498123) (lf 129204227498123)) (node (lf 13758980235) (lf 12885917760) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757368004680) (lf 8560081961807954444302) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 43432789794823) (lf 3473751) (lf 43432789794823) (lf 43432789794823)) (node (lf 8929061900174174208146) (lf 7527082313574408159256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728595) (lf 900819989354315830) (lf 1728595) (lf 1728595)) (node (lf 1144046262788341966) (lf 1098986071956291652) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7822230218758660702340) (lf 13087408144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911211163) (lf 16643981340) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 116010289201200) (lf 14564270233) (lf 14564270233)) (lf 8523800679)) (node (node (lf 106113677910169) (lf 12483584058) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581233) (lf 7527082316872943042590) (lf 1581233) (lf 1581233)) (node (lf 876647) (lf 6493992579054663139336) (lf 876647) (lf 876647)) (lf 16711950529)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 819754092724666420) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 98967589650476) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 882793497290637324) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490135177) (lf 3244349) (lf 13490135177) (lf 13490135177)) (node (lf 7315234853) (lf 711647914283483152) (lf 7315234853) (lf 7315234853)) (node (lf 15906611405) (lf 819754096549871668) (lf 15906611405) (lf 15906611405)) (node (lf 16040943787) (lf 7010555462912068419604) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225005488064806920) (lf 3309929) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702322458773) (lf 7379562404179991855128) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 918844283468480584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177905) (lf 9003074047650059616292) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261056275853262868) (lf 286748) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362510381) (lf 1116992771199516700) (lf 4362510381) (lf 4362510381)) (node (lf 1810587) (lf 950357389318963242) (lf 1810587) (lf 1810587)) (lf 2040055))) (node (node (node (lf 2483200005) (lf 3522833) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368157466630) (lf 954870335600754742) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13893165191) (lf 9150395803058917769260) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 7010528436916257636364) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 10200776728) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532684431) (lf 7600959377255090946100) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623227781164) (lf 1062939682751217700) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11879587985) (lf 3277173) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 9150539907251877609496) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 87970326142988) (lf 1827033) (lf 1827033)) (lf 66528306159701)) (node (node (lf 2080595979) (lf 109964249595932) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956091) (lf 1080973869248479260) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 5239505895649074839560) (lf 6241820749) (lf 6241820749)) (lf 17114816699))) (node (node (node (lf 4764803079) (lf 3408159) (lf 4764803079) (lf 4764803079)) (node (lf 15637717129) (lf 1080971125838446656) (lf 15637717129) (lf 15637717129)) (node (lf 15638012101) (lf 12214829110) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 855771899660582926) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3457359) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475564863632) (lf 711652312329994264) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101173905) (lf 1080962874937835572) (lf 15101173905) (lf 15101173905)) (node (lf 69826438291535) (lf 1044931881311469616) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711590041) (lf 900814488306286620) (lf 16711590041) (lf 16711590041)) (node (lf 8120967257) (lf 950349691261059092) (lf 8120967257) (lf 8120967257)) (lf 134705544077493)) (node (node (lf 88521357615255) (lf 1080971123556745246) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551866527) (lf 1117024657037197340) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 738678308946083848) (lf 2089183) (lf 2089183)) (lf 17114783983))) (node (node (node (lf 40133315338247) (lf 3162411) (lf 40133315338247) (lf 40133315338247)) (node (lf 8633913990596238000266) (lf 123158389555296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 13825441870) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 9002893891570336563214) (lf 16712016101) (lf 16712016101))) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187605) (lf 8855247886883911794712) (lf 3557187605) (lf 3557187605)) (node (lf 1745107) (lf 9150593966940080570422) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 1071986464424575084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677910035) (lf 1080971122617221136) (lf 1677910035) (lf 1677910035)) (node (lf 855786745484361882) (lf 837768490630152220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761931) (lf 127554087092307) (lf 761931) (lf 761931)) (lf 16712130791)) (node (node (lf 123708011454623) (lf 12885450816) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 810734802667208734) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 8781388844198808289288) (lf 1925349) (lf 1925349)) (lf 139654621561024)))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 900818886352986164) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 109962706092076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 1098966279404814348) (lf 7315693605) (lf 7315693605))) (node (node (lf 1812045835) (lf 3244351) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577771) (lf 116557896908816) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 7527109350565335220276) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 8560145015501272629268) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 3244397) (lf 9731956877) (lf 9731956877)) (node (lf 11437260579116744491030) (lf 8265006119719660945432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 1117009264142909524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145137) (lf 8707718983484380266544) (lf 16175145137) (lf 16175145137))) (node (node (lf 10268893333) (lf 98959536447516) (lf 10268893333) (lf 10268893333)) (node (lf 8389140525) (lf 954865381221548060) (lf 8389140525) (lf 8389140525)) (node (lf 1728715) (lf 1062965521945559082) (lf 1728715) (lf 1728715)) (lf 16712114409))) (node (node (node (lf 10000343173) (lf 3293461) (lf 10000343173) (lf 10000343173)) (node (lf 1368229) (lf 1144021519950659638) (lf 1368229) (lf 1368229)) (node (lf 57729259987013) (lf 105565196386356) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 8707655913298387664908) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143965709) (lf 3408201) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446929) (lf 864774695634042904) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174932173) (lf 7600977391653600460852) (lf 16174932173) (lf 16174932173)) (node (lf 132507057823917) (lf 855775199403425830) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282405017) (lf 1116976278794076184) (lf 12282405017) (lf 12282405017)) (node (lf 2023635) (lf 950352989259120652) (lf 2023635) (lf 2023635)) (lf 68727597867093)) (node (node (lf 12550660251) (lf 131954482479132) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 1008918473160097820) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241755165) (lf 7010393326728413020168) (lf 6241755165) (lf 6241755165)) (lf 8389615725))) (node (node (node (lf 9597689991) (lf 3522847) (lf 9597689991) (lf 9597689991)) (node (lf 1908873) (lf 954873085252239432) (lf 1908873) (lf 1908873)) (node (lf 8560262138234951729288) (lf 12483264570) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454243913) (lf 1071944681774759950) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319405306755432466) (lf 105563317338136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16174882961) (lf 1144013269855338548) (lf 16174882961) (lf 16174882961)) (node (lf 140203907735783) (lf 855781796473192498) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235091) (lf 3441023) (lf 117108257235091) (lf 117108257235091)) (node (lf 2039961) (lf 12482723868) (lf 2039961) (lf 2039961)) (node (lf 8120901657) (lf 1098959680724262932) (lf 8120901657) (lf 8120901657)) (lf 9150688575524852891828)) (node (node (lf 105014166282383) (lf 11543273516) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019871287689374) (lf 94568603549726) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457348696) (lf 801728703729385480) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114800369))) (node (node (node (lf 9739988966106397196292) (lf 3211569) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 139651063988348) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052438445024641036) (lf 136354475212896) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9150666052579048063176) (lf 738678309751390228) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600770206283894702214) (lf 3473761) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3557072917) (lf 6863008534118911098904) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 7822284280641524072506) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138928) (lf 8707628904894762926116) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3691241495) (lf 13087473688) (lf 3691241495) (lf 3691241495)) (node (lf 1126002723126591642) (lf 927840484519739420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007711) (lf 130856044986478) (lf 1007711) (lf 1007711)) (lf 17114783975)) (node (node (lf 1008894837821472912) (lf 13826023502) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663171) (lf 819742001921966110) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 720654015100207116) (lf 1925351) (lf 1925351)) (lf 3162371))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1015843) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 864777998195752990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 8781289767206029213708) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3227955) (lf 13490004103) (lf 13490004103)) (node (lf 3288703013) (lf 810727101253779472) (lf 3288703013) (lf 3288703013)) (node (lf 13758980293) (lf 6863008549512073887796) (lf 13758980293) (lf 13758980293)) (node (lf 7449960491) (lf 1044923084413141012) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 3195235) (lf 1187857) (lf 1187857)) (node (lf 16443154611) (lf 9371765728147973521432) (lf 16443154611) (lf 16443154611)) (node (lf 102762974708232082422267924) (lf 7822320312737077985344) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194345) (lf 9002803831672416895012) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671546515) (lf 918841536568459288) (lf 10671546515) (lf 10671546515)) (node (lf 8389140539) (lf 98964368424988) (lf 8389140539) (lf 8389140539)) (node (lf 614427) (lf 950357388916310052) (lf 614427) (lf 614427)) (lf 13872496543863466164312))) (node (node (node (lf 872488965) (lf 3293453) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 1144013269854748707) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 131952938975276) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8560027917512914272268) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3506497) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 7600869285471334072336) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879339945998) (lf 9371783757939645825076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722662989) (lf 747687708834709540) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10805715087) (lf 3342703) (lf 10805715087) (lf 10805715087)) (node (lf 12819292339) (lf 9150485864056349065240) (lf 12819292339) (lf 12819292339)) (node (lf 974931) (lf 87970057707528) (lf 974931) (lf 974931)) (node (lf 16846332147) (lf 8560145031993947045938) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805780617) (lf 100066497314844) (lf 10805780617) (lf 10805780617)) (node (lf 8388976669) (lf 954868679756480540) (lf 8388976669) (lf 8388976669)) (node (lf 2056347) (lf 1071972721602969648) (lf 2056347) (lf 2056347)) (lf 8389615723))) (node (node (node (lf 13221601413) (lf 3490073) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 107214866972730) (lf 1368201) (lf 1368201)) (node (lf 12101460469257547055112) (lf 131953475846196) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798631) (lf 9003083041655174840332) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017453136398098436) (lf 3391821) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12953460909) (lf 1008889885857382424) (lf 12953460909) (lf 12953460909)) (node (lf 16175079631) (lf 927840487606960180) (lf 16175079631) (lf 16175079631)) (node (lf 8855504637150434525356) (lf 801734202898137130) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 1499289) (lf 927828389891653660) (lf 1499289) (lf 1499289)) (node (lf 9076798002143725928598) (lf 87970460360718) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727329169461)) (node (node (lf 1946329101) (lf 810734798842003486) (lf 1946329101) (lf 1946329101)) (node (lf 11732696719620923932726) (lf 1144027563506122780) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 123160135106764) (lf 6124958618387998687240) (lf 123160135106764) (lf 123160135106764)) (lf 14093884496544902529118))) (node (node (node (lf 11208351879) (lf 3309861) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 1080976073842098252) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302214667) (lf 123158187999296) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642313) (lf 8781388847497343172622) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43431850270727) (lf 3359063) (lf 43431850270727) (lf 43431850270727)) (node (lf 6863008549520194945170) (lf 6715425574329711493144) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080987069697327248) (lf 7822284278442500816950) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1144046262788374758) (lf 1044942876427747396) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 810731505810817156) (lf 107214597963811) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840811) (lf 14227767324) (lf 3959840811) (lf 3959840811)) (node (lf 15101272265) (lf 116009886548010) (lf 15101272265) (lf 15101272265)) (lf 8523817079)) (node (node (lf 8191210140627843072142) (lf 12080144436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581247) (lf 10604216350) (lf 1581247) (lf 1581247)) (node (lf 15101304993) (lf 1071944681372106760) (lf 15101304993) (lf 15101304993)) (lf 17114603713)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 927828392979054622) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 792721504743063564) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3424567) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315267629) (lf 1080943082922541072) (lf 7315267629) (lf 7315267629)) (node (lf 14832738501) (lf 8264961099116549947444) (lf 14832738501) (lf 14832738501)) (node (lf 15906726059) (lf 6567779561946705330196) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 3178857) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148056213) (lf 8855274908481676066840) (lf 12148056213) (lf 12148056213)) (node (lf 134705007206597) (lf 7822347334334842257472) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175177961) (lf 8781532974780047196196) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 1253401) (lf 1253401)) (node (lf 3959791645) (lf 927841584031383580) (lf 3959791645) (lf 3959791645)) (node (lf 1810643) (lf 1062965521677123622) (lf 1810643) (lf 1810643)) (lf 1693419988264484952))) (node (node (node (lf 1409392645) (lf 3408145) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 878307492667850806) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 6862999537914772619308) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 7010510422517748121612) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907620) (lf 819734305340571664) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893165199) (lf 8855301945472603127860) (lf 13893165199) (lf 13893165199)) (node (lf 110016824881924623630630956) (lf 855774099891798052) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10805715085) (lf 3482023) (lf 10805715085) (lf 10805715085)) (node (lf 12819292327) (lf 9150512885654113337368) (lf 12819292327) (lf 12819292327)) (node (lf 974871) (lf 855758701561626632) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 9003074061943710777406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 105557411520540) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 105561438289948) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1062977070374420584) (lf 6510321741) (lf 6510321741)) (lf 8523833403))) (node (node (node (lf 1105927) (lf 3440925) (lf 1105927) (lf 1105927)) (node (lf 15637815461) (lf 954868679756480547) (lf 15637815461) (lf 15637815461)) (node (lf 13490512069) (lf 102266795671606) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 747685508603494414) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 3359055) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030833297) (lf 6715326495137909162008) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174915785) (lf 9150593965840568942644) (lf 16174915785) (lf 16174915785)) (node (lf 69826572574827) (lf 801737501433020464) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 15944596496389) (lf 3391869) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953493657) (lf 1144001175226662940) (lf 12953493657) (lf 12953493657)) (node (lf 8120901717) (lf 950352989393338382) (lf 8120901717) (lf 8120901717)) (lf 136905641205973)) (node (node (lf 10551960982613777399830) (lf 878307491057238046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 116556554731548) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 9002650693891923230728) (lf 778271) (lf 778271)) (lf 17114816759))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837764100167843978) (lf 116561319788628) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772278987) (lf 139650862661696) (lf 15772278987) (lf 15772278987)) (node (lf 16175145191) (lf 9002812826777043746830) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961593089371192508422) (lf 3490135) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8929061901273685835922) (lf 7600869289869380583448) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 918834387863830582) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 1062977066146562152) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 878301992559493136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001528610987) (lf 1015836) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 97867272970290) (lf 16711884953) (lf 16711884953)) (lf 8523800631)) (node (node (lf 123705863954585) (lf 13087752250) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581217) (lf 7600869293167915466782) (lf 1581217) (lf 1581217)) (node (lf 942115) (lf 7010501413119470108680) (lf 942115) (lf 942115)) (lf 16175079617)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 878301994975412276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 100067101294636) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1044923083876270092) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3277117) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 94567664025616) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 9371765743541136310324) (lf 14832738445) (lf 14832738445)) (node (lf 16846250155) (lf 8707655917696434176020) (lf 16846250155) (lf 16846250155))) (node (node (lf 1225005488064790536) (lf 3342697) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1098977826827436180) (lf 7527136356769936703512) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8117540287063797563540) (lf 1008916276016054344) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177905) (lf 7010555475006696325162) (lf 16175177905) (lf 16175177905))) (node (node (lf 10330573011789929414664) (lf 1335324) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362510365) (lf 100063880069148) (lf 4362510365) (lf 4362510365)) (node (lf 1827019) (lf 950363986388828202) (lf 1827019) (lf 1827019)) (lf 16712114409))) (node (node (node (lf 4630683653) (lf 3391763) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 1008913531129298998) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503777927) (lf 7822257251347178405932) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 8707628891700623392780) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 810731499300290584) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092016033906830) (lf 9150485879449511854132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 1071946882005975076) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6493974569610265067656) (lf 3309941) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653868811560468630) (lf 1008889887736987672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 116009215295500) (lf 2023641) (lf 2023641)) (lf 66528306159669)) (node (node (lf 3959676955) (lf 116559171977244) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211743) (lf 1117002666804314140) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 720652915320127496) (lf 8389369941) (lf 8389369941)) (lf 16846315707))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 1450121) (lf 107215269625920) (lf 1450121) (lf 1450121)) (node (lf 13490495625) (lf 139650191573046) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 882793497424855054) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774698310208405636) (lf 3490127) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 94568200896536) (lf 1466419) (lf 1466419)) (node (lf 16174915729) (lf 9372026952319524274228) (lf 16174915729) (lf 16174915729)) (node (lf 13503584177088541573222) (lf 1062946279820984368) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581209) (lf 954857684640038940) (lf 1581209) (lf 1581209)) (node (lf 6510288921) (lf 950352989795991572) (lf 6510288921) (lf 6510288921)) (lf 1117027414004498644)) (node (node (lf 88521357615247) (lf 107212987924510) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551833759) (lf 131949717749788) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 747685508200841224) (lf 1826975) (lf 1826975)) (lf 17114783935))) (node (node (node (lf 40133852209159) (lf 3195179) (lf 40133852209159) (lf 40133852209159)) (node (lf 1053944578863022218) (lf 1144037463741677664) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 8781695092272004923406) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 3375457) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171315) (lf 9150395792063801491480) (lf 7852171315) (lf 7852171315)) (node (lf 1728707) (lf 1008906380411404342) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 1099008062188847212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080579607) (lf 107212048400400) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078634) (lf 864790088797028380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007709) (lf 127557510103144) (lf 1007709) (lf 1007709)) (lf 16712130743)) (node (node (lf 123705863905425) (lf 13087801408) (lf 123705863905425) (lf 123705863905425)) (node (lf 614467) (lf 7084369466302363254814) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 8707655911099364409352) (lf 1990885) (lf 1990885)) (lf 139654084690112)))) (node (node (node (node (lf 1597579) (lf 3178765) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 954870335466537012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 112161729380396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3326271) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 9664692240) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 7600896326860307644468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 8707718968091217477652) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 88520417992841) (lf 3309933) (lf 88520417992841) (lf 88520417992841)) (node (lf 11437512784544503578662) (lf 8855301930079440338968) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778329) (lf 1080987064193646688) (lf 778329) (lf 778329)) (node (lf 1974449) (lf 9002866888664269963312) (lf 1974449) (lf 1974449))) (node (node (lf 10805780631) (lf 98966985670684) (lf 10805780631) (lf 10805780631)) (node (lf 8389140509) (lf 102262903357468) (lf 8389140509) (lf 8389140509)) (node (lf 2056403) (lf 1071972721200316458) (lf 2056403) (lf 2056403)) (lf 2040041))) (node (node (node (lf 11074084997) (lf 3375385) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 878307492936286266) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 112162266251316) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 7231979437793722482700) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 3424585) (lf 42334217707533) (lf 42334217707533)) (node (lf 1369129474381414416) (lf 900803493189877784) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 13893214353) (lf 9150503893848021368884) (lf 13893214353) (lf 13893214353)) (node (lf 132507057627309) (lf 1044926383753330726) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 16711606453) (lf 10603446300) (lf 16711606453) (lf 16711606453)) (node (lf 1728663) (lf 950356287794053132) (lf 1728663) (lf 1728663)) (lf 68727597867061)) (node (node (lf 12550627475) (lf 13087244316) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 1080976068271767580) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369885) (lf 7231754255613330292744) (lf 8389369885) (lf 8389369885)) (lf 8389566573))) (node (node (node (lf 10134560903) (lf 3178789) (lf 10134560903) (lf 10134560903)) (node (lf 1044931881714614408) (lf 1080973874818842696) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302231115) (lf 109964048269376) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755017) (lf 1098966279539032078) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 918828891648401540) (lf 3424597) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816485367955) (lf 116558433779736) (lf 102816485367955) (lf 102816485367955)) (node (lf 16175079569) (lf 7822257256844736544822) (lf 16175079569) (lf 16175079569)) (node (lf 140203907735759) (lf 1062947379332612146) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (node (lf 1116998272919437464) (lf 12885426204) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15101272277) (lf 116009483894820) (lf 15101272277) (lf 15101272277)) (lf 1103514964915290292)) (node (node (lf 105014032031887) (lf 13087637548) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019871287656606) (lf 98966650126366) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348696) (lf 855771899257929736) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114800353))) (node (node (node (lf 9740205138888510980100) (lf 3244337) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020251173) (lf 684626310076760080) (lf 3020251173) (lf 3020251173)) (node (lf 12249124496039062568972) (lf 15033401440) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1925227) (lf 792721505279934484) (lf 1925227) (lf 1925227))) (node (node (lf 927820697673220230) (lf 3490145) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7852171301) (lf 7084369463003828371480) (lf 7852171301) (lf 7852171301)) (node (lf 64327135043605) (lf 864793391358541882) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921200) (lf 7231916400593078714404) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10268893331) (lf 878301993096364056) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 954862082686615580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 134151156957267) (lf 680011) (lf 680011)) (lf 17114783927)) (node (node (lf 1008911880453079192) (lf 14228676692) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 7527136360068471586846) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 6051171644292049518604) (lf 1990887) (lf 1990887)) (lf 3227907))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 1335420) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 9371810767442782191646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 738678309214519308) (lf 1925283) (lf 1925283))) (node (node (lf 9731907717) (lf 3277107) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 819734300642738192) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 7379517383576880857140) (lf 15906480331) (lf 15906480331)) (node (lf 16040960235) (lf 1071944682177413140) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3228003) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 7379535382582227583000) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 7822338327135587500096) (lf 121510599237829) (lf 121510599237829)) (node (lf 1974511) (lf 8560090981101837107236) (lf 1974511) (lf 1974511))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 10671546503) (lf 10671546503)) (node (lf 3959857197) (lf 1144013269854748700) (lf 3959857197) (lf 3959857197)) (node (lf 1007643) (lf 1062965521542905892) (lf 1007643) (lf 1007643)) (lf 1693419988264583272))) (node (node (node (lf 1409359877) (lf 3326221) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 1144013269854871604) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302198343) (lf 136350985551916) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 8707601870102859120652) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 9150395787665754980368) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920488879339913230) (lf 7379562419573154644020) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930637) (lf 765702107344224292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11879456911) (lf 3375473) (lf 11879456911) (lf 11879456911)) (node (lf 12282388647) (lf 900803496679899160) (lf 12282388647) (lf 12282388647)) (node (lf 778263) (lf 116009215262728) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 9003074055346641010738) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563942553) (lf 107214597963804) (lf 14563942553) (lf 14563942553)) (node (lf 11658630516849915559964) (lf 1008911876090232860) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 9224371956932425629850) (lf 1098994319367241776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8389615675))) (node (node (node (lf 11074183301) (lf 3522841) (lf 11074183301) (lf 11074183301)) (node (lf 1908903) (lf 1144021520219095098) (lf 1908903) (lf 1908903)) (node (lf 12101532526851584983048) (lf 136351522422836) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 6912794663) (lf 720657313769357326) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 3440973) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686289) (lf 1080947480969052184) (lf 11879686289) (lf 11879686289)) (node (lf 15101190289) (lf 9371873829932193398836) (lf 15101190289) (lf 15101190289)) (node (lf 1080994218401956012) (lf 855777398426681386) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039991) (lf 954849988058529820) (lf 2039991) (lf 2039991)) (node (lf 1777753) (lf 116009215311886) (lf 1777753) (lf 1777753)) (lf 112434676557187077582389300)) (node (node (lf 10478164980977407000588) (lf 819744752982736926) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405471) (lf 1008922871206674460) (lf 106115691405471) (lf 106115691405471)) (node (lf 794719) (lf 6493893499862860808200) (lf 794719) (lf 794719)) (lf 14093884496544902398014))) (node (node (node (lf 13355835527) (lf 3326245) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 112163273277516) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893214411) (lf 131954281152576) (lf 13893214411) (lf 13893214411)) (node (lf 13282196226605860044900) (lf 7010555459613533536270) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 43432789811215) (lf 3408215) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061901273753084066) (lf 6862999526919656341528) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1080987069697294480) (lf 8855301946572114755638) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1080995317913796814) (lf 1062957274937262148) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954846693886673028) (lf 878285499884830736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 15033171996) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 122606956314666) (lf 15101272217) (lf 15101272217)) (lf 8121147447)) (node (node (lf 8191210140077751713934) (lf 13087703092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691323553) (lf 6715425577628246376478) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843417) (lf 1098966279136378888) (lf 1843417) (lf 1843417)) (lf 16712081633)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 819754091852234787) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 9150593953745941037086) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 801728703997820940) (lf 1876069) (lf 1876069))) (node (node (lf 13490004101) (lf 3506487) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416781) (lf 1143993478645252112) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480325) (lf 8855256909476329340980) (lf 15906480325) (lf 15906480325)) (node (lf 16846282987) (lf 8560027921910960783380) (lf 16846282987) (lf 16846282987))) (node (node (lf 1224988445433233416) (lf 3211625) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443154597) (lf 9150422813661565763608) (lf 16443154597) (lf 16443154597)) (node (lf 121510330671253) (lf 1080969472007602240) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 8707908128071660404772) (lf 16175177961) (lf 16175177961))) (node (node (lf 1261021641035644936) (lf 86863767650332) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8389091373) (lf 954863182198259740) (lf 8389091373) (lf 8389091373)) (node (lf 1810635) (lf 1098994318696153126) (lf 1810635) (lf 1810635)) (lf 1693419988130267224))) (node (node (node (lf 2483134469) (lf 3440913) (lf 2483134469) (lf 2483134469)) (node (lf 1324087979878400006) (lf 900827140072210486) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13490512007) (lf 7379508371979579588652) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 7231871351402665394188) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 8855301925681393827856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714383) (lf 864790092823658548) (lf 16040714383) (lf 16040714383)) (node (lf 110016382146554406048989228) (lf 882795697656070180) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11879456909) (lf 3506545) (lf 11879456909) (lf 11879456909)) (node (lf 12282290327) (lf 927825094444171288) (lf 12282290327) (lf 12282290327)) (node (lf 103367511432038938879508502) (lf 1062965519663857672) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2007157)) (node (node (lf 1946378251) (lf 105557613084700) (lf 1946378251) (lf 1946378251)) (node (lf 35738356244535) (lf 1144019866924613660) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389402717) (lf 1099005866588143720) (lf 8389402717) (lf 8389402717)) (lf 17114816755))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1006706695) (lf 1006706695)) (node (lf 1351817) (lf 954868679756505152) (lf 1351817) (lf 1351817)) (node (lf 13490512009) (lf 105565330604086) (lf 13490512009) (lf 13490512009)) (node (lf 16040911015) (lf 765699907113009166) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 3408207) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460881) (lf 7084261376612771282968) (lf 12953460881) (lf 12953460881)) (node (lf 13758963857) (lf 1008905280899776564) (lf 13758963857) (lf 13758963857)) (node (lf 69826572574799) (lf 855780696961564720) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482905) (lf 11543085084) (lf 1482905) (lf 1482905)) (node (lf 5973385241) (lf 1062965520066510862) (lf 5973385241) (lf 5973385241)) (lf 136905641205941)) (node (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 1117015860944044060) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 720657313366704136) (lf 1843423) (lf 1843423)) (lf 17114816751))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204834) (lf 1144030866671910996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893197963) (lf 13422788680) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 7231979438893234110478) (lf 15638257865) (lf 15638257865))) (node (node (lf 87420906365067) (lf 3359067) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 7822230218754297856024) (lf 1482805) (lf 1482805)) (node (lf 942163) (lf 927841587118587958) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 1071984265401319528) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087250813060) (lf 878307490117713936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816351084699) (lf 17046683676) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187708924056) (lf 104464342736958) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 16712130803)) (node (node (lf 106113677910161) (lf 12885426211) (lf 106113677910161) (lf 106113677910161)) (node (lf 1597507) (lf 8855247890182446678046) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 7231862342004387381256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139654621692128)))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 10773348927599370608674) (lf 878307492533633076) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840311429) (lf 102266124582956) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 1062937482385784844) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3162431) (lf 1138699) (lf 1138699)) (node (lf 7315234829) (lf 98965710602256) (lf 7315234829) (lf 7315234829)) (node (lf 15906480269) (lf 7084387492795500675124) (lf 15906480269) (lf 15906480269)) (node (lf 15772246187) (lf 9002803822876323872788) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 3178861) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 7600923333064909127704) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1080973870054113352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974505) (lf 8707655929791062081578) (lf 1974505) (lf 1974505))) (node (node (lf 1261056275853262856) (lf 548892) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8389140533) (lf 1144014369366392860) (lf 8389140533) (lf 8389140533)) (node (lf 2056415) (lf 950367284923760682) (lf 2056415) (lf 2056415)) (lf 16712114393))) (node (node (node (lf 4630814725) (lf 3178773) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1080971125167358006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 100067638165556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7010555458514021908492) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 819738698689249304) (lf 1450033) (lf 1450033)) (node (lf 13893214409) (lf 900818889842688052) (lf 13893214409) (lf 13893214409)) (node (lf 132507057873069) (lf 1098968479770247204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 12953510069) (lf 9150666008041444212760) (lf 12953510069) (lf 12953510069)) (node (lf 1777815) (lf 950349690724188172) (lf 1777815) (lf 1777815)) (lf 68727329415253)) (node (node (lf 10671579283) (lf 116561319460892) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 109959484866588) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820701) (lf 6051162634893771505672) (lf 6241820701) (lf 6241820701)) (lf 16846250171))) (node (node (node (lf 2617434119) (lf 3473695) (lf 2617434119) (lf 2617434119)) (node (lf 1908913) (lf 1144021520621748288) (lf 1908913) (lf 1908913)) (node (lf 14564270217) (lf 105565599039546) (lf 14564270217) (lf 14564270217)) (node (lf 1908841) (lf 1044923084010487822) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3539279) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92484965266054652776169490) (lf 98966247473176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16175079625) (lf 1116991671956865076) (lf 16175079625) (lf 16175079625)) (node (lf 13503521126143666995278) (lf 1071953479075741744) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2040001) (lf 12080021532) (lf 2040001) (lf 2040001)) (node (lf 8120901705) (lf 950357387842568212) (lf 8120901705) (lf 8120901705)) (lf 1117027414004498612)) (node (node (lf 105014166282395) (lf 1144021518340046878) (lf 105014166282395) (lf 105014166282395)) (node (lf 864796144299327646) (lf 136347764326428) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 765699906710355976) (lf 1843297) (lf 1843297)) (lf 17114718399))) (node (node (node (lf 13745036271621) (lf 3244331) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 131954482577520) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 14228095060) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081641) (lf 9003056021156922195982) (lf 16712081641) (lf 16712081641))) (node (node (lf 113810124955783) (lf 3408225) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 810731504132325400) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 1144014369366966326) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171752) (lf 1099009161700474990) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1677910023) (lf 1144021517400522768) (lf 1677910023) (lf 1677910023)) (node (lf 1126004372998078618) (lf 900818886352863260) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761883) (lf 129756533358700) (lf 761883) (lf 761883)) (lf 17114783987)) (node (node (lf 123708011454617) (lf 13423370312) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 7822239229252087496734) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 8781442887394336833544) (lf 1876163) (lf 1876163)) (lf 1144050660901912768)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 1116991674574110772) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 113261241024556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 6272631652368769122316) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033271307) (lf 3350935) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125925) (lf 6715425569931664982032) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 8855274923874838855732) (lf 1695823) (lf 1695823)) (node (lf 62129722712141) (lf 8781532965983954173972) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 97316511015049) (lf 3342701) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437512784544503578646) (lf 864774699660869656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729159) (lf 1117015861212676192) (lf 729159) (lf 729159)) (node (lf 1990771) (lf 8707746005082144538672) (lf 1990771) (lf 1990771))) (node (node (lf 88520954912905) (lf 98960543219740) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557138461) (lf 900825483422728220) (lf 3557138461) (lf 3557138461)) (node (lf 1728667) (lf 1098994318964588586) (lf 1728667) (lf 1728667)) (lf 2040025))) (node (node (node (lf 13221568645) (lf 3408153) (lf 13221568645) (lf 13221568645)) (node (lf 1450151) (lf 954870335869190202) (lf 1450151) (lf 1450151)) (node (lf 57729259986953) (lf 113261777895476) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 8781532961585907662860) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3457353) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155863667154988) (lf 918817891967795224) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101190345) (lf 918833288352202804) (lf 15101190345) (lf 15101190345)) (node (lf 130307497500845) (lf 1062940782262845478) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 1581239) (lf 810734797835190300) (lf 1581239) (lf 1581239)) (node (lf 1826967) (lf 1004399483322499084) (lf 1826967) (lf 1826967)) (lf 66528306045013)) (node (node (lf 12550627467) (lf 139651063988252) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 112158508154908) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 8781280757807751200776) (lf 15101305045) (lf 15101305045)) (lf 8389501021))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11208302727) (lf 11208302727)) (node (lf 10994520700901422022666) (lf 109964250021960) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7181279307) (lf 112163071557696) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642341) (lf 6125057700878335901710) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 123155503644696) (lf 133603213615283) (lf 133603213615283)) (node (lf 1080987069697327304) (lf 9150422830154240180278) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 140203773485263) (lf 1098976176351641650) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 13422362652) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 122606553661476) (lf 14564368585) (lf 14564368585)) (lf 1117027413064843444)) (node (node (lf 8191075032088930599054) (lf 878301994438541356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 100066161770526) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 882793497022201864) (lf 193520556818524) (lf 193520556818524)) (lf 17114800321))) (node (node (node (lf 9740205143286557491204) (lf 3309873) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 6641512492847125954576) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153036) (lf 16107143280) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449976939) (lf 801728704534691860) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394321764490) (lf 3514795) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852171285) (lf 8264961083723387158552) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632900) (lf 7822320309438543102010) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194349) (lf 8560081973902582349860) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671562903) (lf 878304192119652376) (lf 10671562903) (lf 10671562903)) (node (lf 4362559541) (lf 1008905279020367900) (lf 4362559541) (lf 4362559541)) (node (lf 1007699) (lf 950352990869733412) (lf 1007699) (lf 1007699)) (lf 16577781943)) (node (node (lf 1008911880453079184) (lf 15033983072) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 7600923336363444011038) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 6124958620587021942796) (lf 1892547) (lf 1892547)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p25714 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dfc804505791420f8a81bc54f206d414e45290308a2f13cc28b494da0a625327bfc7b307a206ec7bf9060877f0efc7a3c5cb1e8d3d462ad9056908321047a881c6a0cf156c2de84ed02a21cec2819065a0961e22826c4ed02a24132831c16302ba0082830c5d5031206ec0f3505f8176071a82ec4670b4d416e2d1849ca0b31e2417f81929fbf154c79d87411fbd40b62e385af0f4240b246dc5b511b5415e0c990559f4e1e22829c94f1275236e3d0876509da153439d88daa0a316dc0a881751fc9409681287849e8f3d1c0e6504f8b22164c1bb504d8e76140a7f7c5d51fdd3f6e0e68fdb07c53ff633286a71dd9162e2c9858b1ff9236e28188db11c2253c47f893b12b2254c3c287c50dde1f02825cf591275412627683ff09fd4116822831e9117255c445504792761e22822cfa51115410e7fc893891cb255c472852ea0831ddc3bd860c914b22941f14ff18b0e3fc2453c8a9114d40fe4ae88d3925a234a81ec1510e763f9281dc7bd090540e603c8196a06f05440c943758b9a0f041ba50358176385a819c73d0f1140c62a985b10bb940be2e387670f5a0ef4816c7c71ff617727bfcf7f06f140ae2ea83d31e7d145e0b08516a053155c813c6650f1940962948448a0471e847f8502180f2064280fc5d5203d0dd63d083751e6d176e2a885daa03f0f1c79f501d8b6217627e3c4f31f8d406e2ec81751202073442dc8a910b5406642a831f111b24fc44650178b6215542ec8193202b23e4809c93f108140463b9876f0c190dd61ba8ff09fff14bc41e895711c93f667ec895490a33ffc428500f895e1b9a3d7c7b10f5e1832806c04102ca006406d500b89ee1ebc396483b89e620ea804c5d30f660f4c3ec500789e6170c28b500589e6145a289c40b0a25400e279851291fb23fc47e4f499e92064a800c6d90db618327f0c5cb1fc13ffe4ab88f49ffb06240f04fe18bba23d44ab885112aa3f827f2c54f09da3f92448c8a91121229647e88ff11493fee47a8ff992ae25527fbc107038d3fd62e5876d076e1f1a7f9c1bb0baa3cfc1bb818503120ba27f8c5cb0eda0f043e34fef879e062479f4fed929e25327f5c0bb00f236d27f4c0bb0d4e385a7f3c8db1177253c45d48dd927e23727f2c50303263f8e46d894f107d3f860e6852d0f8d216647f88589097253c4254fdf8f123f7647e88ff12853f6e4288fd992ae22827ebc17f1e7d086601b82189fab170c20585149fa7156c0cb486980a23dd4085865380fa21a44a388128ca3194c32885449fa31a4c37241458c06181c0a282ea9f9f010406d4fa79286211647f88449f3f029c06a491f923e217a325c64b1f4d037605885a681b3036400480dc90c33e7c4304fcd8d1a09ba7e5c0630a8922564918894814302841314fc983b60f5a7e3c5bf0a2d3f1605682709f870fc423b84089f8321cc42e4fbf84220c1439382e8916723cc4594fbd90da21727ddc14100820592356c6ef0d593e6e3778f9a9f7310bc0104fb7813a030a7dac2110bf6180c11b801305d93ece1088011003208dc2fe82ec9f63080c30f82fd042d1ab633f86ac9f5f026408480c0842b080c10a4fad8c2e3cba7aec0491eb9244649b89109f571a1c3614fa9837e06f40104fa780ca08da40fc949103d3e964ab89388ff71fec0024fa3837a0dda7d0c62d0d853e7e49b88929f3b1a542d3491b926e246a211c3f70936108a440c4990916169a423c947110120464088846926b1d240ac880712693e6e33f86390d5a17bc48b894712053e661fb84229f2f01ac2a24933924624ca7cac6ad057e246448fc94910f5242e2f7886b12922412405c80b123d21b64a388688fff1ffc43646838bde202c48544b387f2019c259864d086d098634182609f271b04344868b0b4d3e463c187f09f1f0afc434894710f109ee04e827b04bd21d6435894910e9221e346827085af04e416b48039006221a7c6c3f7009618cc20f4f8b87ee012c31984209077158428c4807900e20ea439c94710e53e2634686c4910721ac4a488828d631ac448ec0c3123a209647988249f0f20847c2c937115d3e0e48d8f81926e2182483c7ff120e17ba7bfc0ad1efb1a4c13846c990e6251c48b46c78d8e17cc3644f7b840e01541194f7992ae2142080c6491e8503fe07f80110201344e689873d19613dde5538af500f232d2747c2fd05fe3a3a7bac0510c7e08ca7b9c0b30b4d3dc6056868d04e9203e49e893f114520364a08943101a203c45f884508923dbe29581949edb25047b5c92d117d3da65f48bf10cca2fba7b3c5cf09e615742a24f658d261b9a7b1c69504e13d867a281e71ebf06e40104f5d87ee144431784228d231f543fb468f8d221a3c2d34f5b91ee3d664a788da9eaf06e405a4f558b6e14047a9c1c711ba3d4649f884c9e9f117423d4f4d8ba615143e685a691ab203c46a45278a5a149c3e346eb8d2609d2374c6eb0bf61ba27a5c1971e9321444ab883c9e8f1f1c1bac85911fe257a1b9c3750b4a0dca7a2c185036e079a7a1c6250cf53d062e681ab0ae13cfe0dd81e09e7b156c3c44571876a3cda28ec4ed0a3a15c42814f3b8b8e15242d585dc9e7307840db81649e6f05ec0e64f358b5a11ea2ecc5550bb102a605280a90b4d3cce30385f3008e08aa798c14105d13cbe10182189b7b3cbc01780291b793cbe71180251bdd) (q (ReplayFast.packedGroup 6 0x445e2d0849ca22b1df41ea87d8a227016c04a51078f421d948835111812a443e0098164a21b234c42b510b8f421f12884c1930a5a1e22883c6cf0f89440e2dd884b118a440a882c5bb0ab605e47a881930e5e20fc801884b118a0ff4881c1c70b0a11ea880c04101a943fe7f1818ea1fb128487dc5830f8943e67bc8ff91fe33fc479b47b786ee0dcc3db8fc4a1ef23cc48750f58f421d943e250f388761e12878c3710b4d43be86d8fa7210543b60dd81e6a1d700640b250e98c4a3d0c2fe87549efb02b47be50e790aa234449250e5a1b63e9c85250e38a56065a818c665206143862958444a063112c22483fd0a5614a40c88785029240c286fc7650f8d43763978fa489631a3c25884709eb70ffc7ad50db82f2065a86cc7652059435e21384a2a1ab23a448750d38e76409633290249ea716f40a88f53209943460ba81ab03953d6e2d5873b1e763d6c27f50cf8b6217740d590cd91ea3de40e550cb9192237a864c501218f3d6447b85dca18b128437b88d591aa24ba45dc443117611e2861c185004143063b290bf8f421f1a1ecc1df03760f6285ec6a70df142ee2aa85e0a17318bc20f504ba09613fa3afc427094d1d663af85f50eb142de2a7873b0b6a411e2818fe51eb214b482350b58ece153c276873b0b6a429449c893b11ca3d6421e84fea16716142514fe79fce1112858c64f046d42be40288eaa15b189c20f507fa02623c42ad907f206d42ae2ad8151209a42767f181909f873f0c3c24f6191e23ce47b083fd20631cbc28d502f8ff620da7aacf55032d405e025863304553d568098f549f9b3f742f04fc38a52110a7b0c6650f1d3d5647c85e09e7342244788665088614a43c6495788ba12824a7c049083d252624385a6928f1b3c250493f8362422a49ec7fd104124de01d803f0a2924c60308544925b1cbc0a48518924b172484e49238b8e405a406c559101924862ea8f60923313b47aa49158baa3ce2484c553205d08663108218920b171c81846ad8c221ab247fc20f1f99028610280a085af18647e1427b84120b5a103c20704f509861038260839f17340e7422f840a08ba2f0c5c70bc10b6610482d885b7082416d4233840a08ca118c2050461098e103826284bf081c12f4265840e0992202c3f10809101e1f8840688130fc4204450589da141210bc203042d0876101821c89471724251450389da140a27fc4ed09fd177e2e385de8f8f172c3e341cb8b9a072a0e8c5cd03a11f262e587c88f8b172c3e244a78b92129a250c5c9094112962e484a48437080c10d48b791fe22da460c8ff11811ff649b87fc902f24dc40b48e9929223a2481c949126122b64a488ac90bf252442f48f392922462464c92d119120c64968830917324fc45c48f1927e24f2473c94f11cd04ee4a7813a918b253c462458992ae162244fc89f124923be44f8914916b227c45a480991e6202240cc8f3103120e649188388bdf251c2f74429928e10a23fdc9470ff523b64a38920912f251c44b4829928e20a22f7c9030bdd23ae48485ee91d324142f7458991de1622473c8f10b1114be475852e917323a429748b791da14ba41ac8e70a5d10a645b8428901322e4214413b906a04ea002c8090009200640080048ffb1ff400243bf8eca1eb40da83be846b18fc10282348bb7171c2ed50a982f607362e681cca14f15542ee4143860a1c9c0a1832905d1144e2af85c30a251f2e2e587caa14b1d9c79e45718b9a15c27ebc5d51fad192e106864a9f8b083c7e24f71841e3dc2851c64f1ec93d8e1078f628dd7083c375422b841608aa20dc3f7083510861fb84208e5b13dc396414789f2051a11bc20d046d09b6107826c8a3713cc28d451589e6145228cc4f30a3111c61fd8470883b0fdc20e441f87ee107a21bc3f9086d09d6107827484df083c1374273841e09ca138c20f04e112d62e884b48fb3174c3ec42eb84220baa176c21105d90ba610882e885cb084417242e784220b9a798c2111e6107962ea81e483bf17540ef4f3f8baa3cfa0f0c5d503c1078e2ea81e2a0c30f3c830500b8eee402a7a2c5d51e8942860be81a883cf17540f3509f885a151284ec1cb0b0a128a84dc5550bb3171c0cb90150bb141de82187888b170f542c5491b82f20c8a457c91b115d254e0d58374917b41dc45e48cb91fe232a470c8e112a542662138f4f088a22ee45d88c4a12f1b2c37b501d8b8e407245fc92d0a5222fc224509581de03c4010504d8ab616f4826509382fe40aa2eec5c70bb942460cb8fa70f19423e0f68feea11b173c0f68fd6a11717340ba81cc9fb33f641f14fa582924012466cfa51199422649f88bc915340540c7484f9152213a843c383182d42163c6893912ab255c2e589550f8d221649b8884877b1eb42e583bd0eda1f1a7f0cfe10a4614847a350838ece1e32067c0cf004114062768500a10305447f24fdb8b9a3f6a83fc52d0f1941f62138448a0f741bc415505f8b76417a83cc6fd127a41de49f8928900b00144798804a0eb16c40d5901b8b9a406a7bec20f1ef941ce0ba81929e6f17341e08f36a0e33dac42148e191fe2382419c8a9106541be4ab88cca0db19243714887807203520ccc20f110d063e0cc8523031d41ae276854d02aa1d042db85028a2713cc2895069817604427eac4f31fa924ae496892aa0a7171c8294f7f8efa) (ReplayFast.packedGroup 6 0x2b163c5843d06ae2b145e74b018dc2101257fc3c703c52b760c2901e958b1e2c21e8355158a1e2c21e91d106ae0d2c5e381530e820fb43ac8e888f172b745808bf7087a0d541a5833f0a3a1e2c56f817b029e064c41f8f5920d631d23c5caff19e21e2c0ba814f16652b7666e85b106aa10f4580851d0bba23dc7ac906b15b933765fb8c0f82ea464a580cbf706ae0d5419f88dd181e33745808175124533761aa8357181e23748c28cdc981f0d5c21e8c7a97ef356c1aa835717ee237421e833f19e6303c582892299e733cc1ab843d17ee0d5446e8d5b230a31ea679c33f06ae10f45fb835511ba356c679838919be0fb480f81711245356e5fb8cdd86aa0d5c5704bf7887a0d5419f851d07da2fdc19f8355087a2b7428e87410b6e41ac0aa91291eb21d9c47b85dd15fd2fde0a78bf70e8216dc83591291eb21d9c47b901d074633d25fbc14f071231d4491817102f22fdc80f8cdc922719a403e88191225346e25784e497f31174252443d87da10f25ecc72f1ea12efe0bc817517cd2cce2db8fe4960b05e45fc48dd91ba2f2c0a98ac891bb053c0aa8b32887b47441ab835506960cfc21e8b0507d61f943f688dd177e332c1d18d1a977f1d645df8c470e8a32025e9c72b05d12efe0a88e88972f061c86148dd8eb22f2c5c18b9317b22f5c5e9854f02a61db43a2911b0f4216d474b88d911ba3fe44a887c50de21f024a3c45d084e251a5bdc7ed098e33443678cc2960b2b2457a83a3167510f61aa833f16f610f45cb8add0e8216dc0aa854d0fca2c148944b238a9a155c5914b9786aa2acc21ecb7b23a20d5c1a5833f23761f943ac8b650e82054c6ad843d0ece1d945cb443d8ab644a48d185b3172a2efc0bc84cb087a2eda8ddcb7b23760e8c63b48b7916e1e328ddcb7b06960cfc8358f59127616dc3a0814f0fca42941d191baa0cb1cec832452f9ed614ba66accd50cca32e28ebc5b702f2420284bc69b212d46d62ad807921b52dee1a583570eb231043f2835506960cfc5bd8b7115ca324c64a876520cd2dee2a687ed0fca0fac1aa834b0ece475c8ec85b50e7646d43d08789127224ec7fc8fed0f8a1f045bd815115e61bc476c4b7b97021a9c8838b7909722dea8ecc34b1891475e57c8cdb20ce2e1a832d06509fd465e0a99196a3ab11c42d350cb8b660ffc86551d385e239ea8e8c355069605a27a4c17b1e9242a2893c427224d473e3b391a28f631ec43ec51cd84da2cc28e5cf81104143ce1558f71056933de3b3876519ed2cc6598828504fa0a447184b31966238841408ef8966309e41458e1e91c7011c318822a8f1733c43a08c8c8a3b154c598443d89da10f446c88e31eb22394408893b032a10fc3c5450580923e6221ec4ed0a3a141421e8195107a2044472894521e510f621e844111ca24e43c5512780f2449a8e4c7cb238f3fec2ee4b318a9a156c59851ad918a11fa430c861042d3b7e8d68edea38b1db40b7c16f0bb946b617a91aca38718b4154822aa38305d40bc8c95079a2f9a8d7c17903253b7e8d78edea37f064c80a85dca37b0ffc28050778f4241dc3e351bb8a9a324c67b87410eca44a28dcc789236f3f742ee4b058eca1d9c58251b58e7644a28d9c55b11e2404c3c6852d032546c61bb8f6306e52fe60ba8bf8a32f16d48cb51af85e23ada8d6c2fd1d5546ae15081989e8f15dc2ba8f46a3530b1415a51a784d218328d2c89112c1468e2a6873b0b6a44a28d0c1791ea1467e29b81e0a33b1d9c83b83bc8173056405c8804a33737ec6e0810d1ca145a68b485dca3330f0483a4955829e064a0b7c95511e905a60b7800b02d1465e0bc87451fc93fde1f68c18909f05d40d5854f02a216dc84e850311b2238c7bc884f1fee072a8cac7eb184d464e0a78922800b22d40025191808603528c7c197231b1a0c0388004a317054485b51898d4e11fa8c3c5ef115546160bc89229f431a347d0518382ea46060a88922a2ff43e447a517d863e222c41e517b87f6169a8bccfdd1e7545de1e0902ca2eb1cec872517380f2199487751718d2e02cc1384ff192b63fc28b7c043045545b63b287888cdf19bc33a860ca2d71a1c30651699fba42928b3c7b306ed44ce073913309494596073810ea2c7039c0e546e1916a219a36fc6e10dbe18328b0c6650aae1d9422e84270d9e12848ab88d09e6f06ac79b515f835607327b6c4431eda1e128aec4370a89432e27f90cb0905456e2d98f4f219613fa8acc47f1197232c4af515791e21e3245bc8b7128544d689a81caa2ab41a4378847ea2a7241c44951518c4a3d0c8a7c5fd0ead4536235849ca297216c4a251498e4a1d5a8a3c0a301a945163d987d8a23f23c48448fc28edf1a9c88f84788e5b1dbc39651438a6a150c0d45141808a107289fc42712ad431e8638502a27b0b8c396513b8eda42fa869d08911e2434a89cc6331f313f7e3b38fdea26f234c47d51358a56128a0dac3bb036a42a2899c585039544c61fe872f200544be41f91038176440a896c179206d44ae1ea81e0a2534194281503180f240c2470c8e10f8140fe250903f0f89449e0ba80e70322439e80990e6a24b14b484d5123884e039c89190e6a13b42742815123a11211227b7c44b089213f47b7512188fe447e2c187c0a23b1b3c3748ef2a23716d40a987450a0544662ac872f0a360ff4871d0e30889))) (q (q (ReplayFast.packedGroup 6 0x45dc57c4a25988a1f8c5128cdb23322e12512c17b0ece154c27d85af0bba23d447b88f91ef23fe446288f12026408c8529083032e289c51287390e622e1c0d581cb15ca2aac26a84db198232e432ec65d00e92b9603c80e7197213046634aa786960d5c62348cd8b5e17723dbc3ed0f6d15f642b88d310aa17342be48cb8ab6199403c819720e2112a2bec0e7084e22e42be84a2901b156c0c947b786961fb43db8b8106961f943db8b8706960d5c3db8b83067e0d2c1aa835701721f943f6880d0f6e232c26384bf119a2bdc65b8a9f1551233605c834b06aa1f943f687b7067e0d5c40688cb097e12e42638a97119a2bac6588a9f8ab645ca466c6a70b721e8405c834b06aa16fc2ae87e50fda1edc19f8357101a232c25f84b9119a24ec4628fed0f821cbc801900507fa3e340248483083e02dc05e862b23522d42466c76d20522dda465c55d0b7e2a7c46584cb170a23344ad88f120262b945538aec95cb15742df88cd12b6404c4788aa315d62a9e0bc8aa58ab62bd48524aa38b722a9a54fc76d205224e48378ff9119a3314367842721f929fe2c184a0919b441c61f48cb8eda15742df8cb715d232cc0bc855b0d9e441c696895b0e5e404c7af480d95ca32446498c8f192a1d944068c8b220e29fc4ad85b9119920362ad855d0b7e131c25f8a9f190e01e43329029101a25040a48f6b0a2a0ff422547b7817216fc3f687e506ae0d541a5833f0f6e2b946488c93191e32542de87650f42232c53f8c8b097212fc6448c870d4e01e43329029101a24ec4a0894302923fb47b5884522321f0253fc765220e2a9c4ad88cd991223c42659029190d232e3b28a9f09b2131c6459107154e256c5bd88f120511ede3f687e506ae0d2c19f87b71196335c67b8cdb19a62aa426c84d3098e32dc65f8cc5128e233481448cb86961fb4622834b06aa02e41f287e50fda0cfc1ab8eab0f6e232c573876714fe327c5bd902912723fe48838aa309a6131c65d4aa3954612e45524c9f899613645514b7b9542134c6584ae78ece2be455581790ab613642638cb919aa331c21385c9116e35bc6b68d730632091c6b04a7f8d4e0d2c1ab80b90b7e15743db88cb0ece16f41aa87a1154e2b9c26384bf14fe2a840bc855b0cca1e3449d89431fda21143e08af5a1ba064a573c34b06ae1edc465876706aa2bb4552855b09b232cc332878d12723de47fc8f37077a2fb464e83a51ffe304a553c7a10d4e15742df845d220e25644628fed15ce11e2465c7ed0fca33646688aa70eda1e845bd84d909a6131c3e28cb5197a330c4ae88d3128d1ede05c87ed0fca0d5c1aa834b0f6e2bd466b8cd919a205e42de876d0f42327c2ac8cb5099612fc65e8cc301761a9c4654c9f8f4216f40828ca5197a02ec64f4ca595ea132c25c8f771986065c367883d1ff21f1264fc7a115ea15742df86a71196330c25f8f77032e20fc4628fed09062b9e89887c091971174367847f11961f123dbc0b90aba16fc3f6835506961d9c3db8af719a6156c8b98cb7099612fc65f8cc5017616ec22e91050292145480283fd0e5e11ec85288f1118d1ede1a583550fda1f943db83910b7a2b9c64f8ca50ab645cc64c84cb097e326c64e80bb0d4e11748ac91068f6f0cfc1a5835501721f941f290950f6d3aae2ae85bf1d2e1c9c7988eaa9e671d9c8d047b7a08e2f3c0dd8f330f6e078a84ac7e506963ffc82350818e4e41ae3148756a08f2f740d58bdd06ea312a7ffc0b90aba16fc1f583e506ae0d541a5833f179e407c0dd81871e660dcc1bb820f04ce3f948a485f10bee088c3178625046e008428a803b04b93f962ae85bf1fbf400c73f90049e6715742df8f329f4b0d2c6214f5f9f4a064a799cfbf1d2d3aae3ab862f0a293a5e8029003028239fe02481648d8718b436186c70c063ccc2e1848f0eae146a696c7a10f12410c3e24ccf8ca208da087c0bb021d33362e481790ece156c2138079236a34b47ff4ccb8abe3f52664c68b08e132362fd867a96ff0104022851496672f3c84a878a95e304d4043878b979e07940f181871ebd14760438081004110f602191c281731e2c21e834b017214741ab8ccd19920cfc6468ccf0b6a1cec0bc908116fd2b1605180fc81731e2c1a580b906ae147419f8cca91d7136c65b40b991d61e2c1a5851d01720cfc57848eb817214743c5834b067e1cec56290b702a22dc23d2c2db1eea0c8209bc027118a16bc2e386a71666117c23c8407115622c42f788390f4a07140ac84f1026e239a22fc57d08ba117c47288eb00a62022599c47f0906117c8c38406900f1ef423f40b986962cca03ac5af0aaa171c84d8193004e10fc03a844111ca15f4278847b08f21a84475880701712bc6649817923022e12577c66911de219a28ec34b06ae1e2c21e8355067e2bd45788aef15ca2bdc28e87670e7645e43c44d5b86aa0d2c56b4cf38376078a678c5370a82116a665cc9102f2332c8c08b8299bb429463acfdd20392cce3c58c40958b45e485248dd8c2e3cbc7de82328f1723745628355087a1474599878b0e8216ac0a990468f172b1459988dd06aa1e2c19f8fdf156d2fde5fb82f323a52fde73f82fb1d552cce3c58b6491bb1e2c1ab8bcb158a1e2c1ab835511ba2cca5e7c1b7030a0782599c35706aa2b2419f8b930b5615245994bc78b56431a599c179237d) (ReplayFast.packedGroup 6 0xf940f041778146035a0b9d01f0abe32dc1c88c98800b1edc7d2901d11f2404c47888f7118a16c41f685550cb202e427d835706960cfc6488a0f14262f9c0bb8c89017600140a5814d02e60ff479a84830d02118431d87bd192505ce27d85b1203a23dc47c8a0f142605dc64480050292240441988f102e6164c649840b190e01e4087909b01be05c40ef440ba03a23e480988f10aaa157c28c872f0f1e1e241c886570a5a32140cb901f00de33c2002c0bb109600148814177a03a23e4809908911e216c42aa85c302ee05cc0a4880d031e14b403c8789190e1cbc28941778aaa0ff42058c8700f2438484d41738aaa145428d855f0e5e321c3c4807922490016809880d038e46cc0c7817302ee06bc30a807700f2001231dc78f0f121844296863b0ec6463a2f7c0a701ad119605d85b10e5e14641fe903a826f23142e386130c7e04dc22f866908f2243435085ee887f155403c85e10853405486d42c3869601045424005800a101a080d0d50cd1014e106820b04b9010632c834b008207bc5ee404180a61f0c16787b71f4a155405c835706960cfc02081710a5a05e45df91c103c207946488a1514222dc42c985a501e603c4599901d09de021c47c88f10f121e34397865704ba1194023851a80830d5c1a58c470082014c19f834b06ae196408083cd0f6e3e942aa80b90ece28545088b711666407449188f9029223c41618c8708521e3c39787e3191e3ce47b083fd0b26467c28c44298ece19943f18c8e8587021c2af84110a2a14642c9872f03c21e3c32b8cf082032fc43b38be68083014c3db8fa50aaa196405c8357069610a40208bf1167e16c466e901d124623d447b88f90292231447890130f1a04042af8aa50c261cbc4e189c517e213ec2e182c317d62fcc28c873107fa19745f484c317da117423c86a709b62fba161c55f02031f8c7b440418852014c16787b71f4a02e41ab835506960cfc1e68bcf020214dc2a18187008210fc161863d010e197c12e823709de17c48a490050092400a32fc0470096145221fc5370a86010402983cd0f6e02e41a585910b26170c3ec81e30fc603cc21f860b13c62cca305c5ff0c0a1b9a21fc08708ca33c426f404180a60f3416787b71f4a15541ab834b0cae094402085910b2616a43ec81e30fc619240798f650dce1a1c156811b0bba2cc447c91571865010602983cd179e1edc7d280b906ae0d541a582c30c7a010431284192005010605c800f079a0b3c1ab834b087e0124020900315e21d5c8a480f30bfa180c3ec87e30dcd10fe80285150eae10443f185fd0cf50b0e2fc800d0c1605943ab90048203014c1e684290f6e3e942aa80b906ae0d541a581e10b26197c32b81010c7a287c4ce8c750f1904061e681e501e610fc080814905851b0e2f986e682030f340f085a50b26146c28a85350abe1f643f181008cbf0cfc02983cd03c216940f280f109de03cc2d18593059e1edc7d280b906ae0d541a589e30c7a021c232825d0236011c11085150abe1f8c26f86c3093918f65e78b3302ca0fdc4d08a210a361cbc66e44ef846e1dec32787d888cb02e421fc41508221f8c26f442980a60b3c3db8fa50aaa196405c835706960cfc6488a1514222f9c5b883cd203a248c59988f90292001c04388f10f121e343978657087e07842c985a5200a146c29a804b085110fe00385370a861464802804b0b2210a612e90b10fb1014e1a5833f186e0d5c1a58c47059e1edc7d2855501720d2c50d842900a6436c809865e885305e4161c92316ad014e08284fb16ae009c3b381790aaa171c2d88cdd203a052c48488f511ee23e44458ff911e22b9c3c68613058622e41f9863d00a610fc03e8813102a206c21487fb120623bc0d784650cd2239c88387a90e910b0e57383df0afe13bc3e28a25058621f444287ff0f4928961f68d6885871bcc1614a1b8696312a50cc17b0ece154c1e08f4710d345fc2ee41b3804e422c0e88581035606cc0d8804f117205641f9902e8cbf23e480e8b568cb30cfc1a58c37144a0fac1f283ed0f6e3e9455385530b8e02e41a5876702f6356c5768ae5155628642af8aeb1436177447a88f711f2222c46288f120262a9457390a5210620340cb872f0cbe196437a8149004e01bc28c83fd10d2120c23c80b7021a16141fa845f03961cc406f8135155121a60bd8ae7036a326c5bc904f03560b540e588690641286e2d785ad197d28663b38aab15da05ec2a984fb1436286465b85af0bba23d447b88f911e2404c8529083101a065c39787390e6219640a4806f026e344c5bb85c30356146c0e580df02162a84248813495cb05ec5724aa591e2404c5524ae59ad21d9c57685530b8e13ec57985af0bba23d447b88f911162394478901315ce0fcc8529083101a065c39c87310cb204dc5748ae51a252bce3b38aed196e2ba65758ae895db154c7e6902695d7157c2898fd50e5e05247994ae58b861d9c2a985af15ca177476a88f911e2404c8529029101a1cbc0a485130a362ddc24d81c51c192ba66b487670aa6171c27d8c490b5e177447a88f711f2222c47288f120260fcc8529083205220340cb87390e621964573813718792b9e102820906412b962a985af0f7a45a2555c5531ef223d42f04a27a35a23da512c7b71f4a2a9c05c835506960cfc61b85530ece289457987e315ee)) (q (ReplayFast.packedGroup 6 0x1d5a7b9c5d30f663dcc1bc50598e82140a825c441090515d62ba87c6926f24dc0d4503d8e763f527ecd0790f1923a60ba87651fb23de47fc88e8914f0ed40ba8f75214a24e44a28f79114e40f2823c175111e222c422885911423f4c81ec1d102160f8a81dc76702ea24e449d89431ef2222c7f6884521160c7c406858705aa05243e0872f062940be17583349fb3156c49c883d20b123a61dc86a5a1be161c845469f8d4a1a7c47443b387663f643d64c938ab6324a4a6c94d0f81409e33686710f5d406e780827d1e2d403e1fc84f50a89402e2d685da9e57031c06680209e4b158c0ad90a0939315344e44e9b9e4a3a6c17c8f2a9fff14c429e81a8828f05f40a34f1f9dfa0a4c78f4fe189da16cc47349b5936a26dc01049a5934e269401047878f0e14843c74fd58b66153433283ff1393412c3c749c7938e27240104fcd8efa1ddc1744fa58d4e199422e842721893e6e2dc83ff20c93e0e2e58ff911ca15fc86f4f778b6646f2696c7651a5925560bc89549eeb156c8724f5b8aa23d6a2c7c55b21dd02be2c780ae9013156c84144f18ab6436a09dc4f102750fce1f988089e67174c79945118c5e14427b4c7a11fe9286e2378a1a9647156c5914f61815a09b27afc189225508662a7911a8407080c10c42d780620b5a46dc5cb11b515262a485ab219107ae0bf81ea99af157466b48e38626238a3d6c7ad0766437a7a3c2df201529fe2de903c8f931b3c53f87c89e871e841dc8fe083d707ac80f44b18b4e02be05784b09e7306ec0ef4f3588ba435a799c4f507f215b43b8854494473ccc50e873b14453cce3a0873d14d9360e4ac8fed0f8135e62ae85bf200535ce1fb86090bee158c28a900302c21d5a6b7c6e5096935b606f806f026935a65008d618d9e28326adc7671a7f16b43404d3984260a4c3a4436b86d6169a66cc77d19b134ce2b085149a2715b427a83f90eea33660c18544917b41f445e86fc91c316d4470850299af16fc28a45118a22108266ac6a90df1331e6638c1e99a340747fd83bc998f039c54a45758aea161c80d4423808a18ac2114cc38ba6173c3fb4a07940e282c3064307860e0dda660cd790526357a65ec211041e0dea65dc0a7235532e61028f7496f716642cb85d30baa2dec1bb4cb5814e09b2659c72105b532c66588d3f050a34e2658c2910516360a652c81910c932862e985cf0e3a1fd264fc45d0f42267264cc02f0132321410e4c9382ea4242648c6cf16c5323e1808376991319fc3574c75869631d226fc43909bd321e30f87210e8d32168e580c098eb0d442e985cf0fe530ce0288b7697e310e420f8bef8be609d21edc5d30baa0f6a5f6c10501fd2fae2e885d30dd12bbe30b86f30c722bbc10b4be98de62f9e31c8668977f041406b4b7b865a0f725bcc05504652dde321823296e31bb450f4b518d721832588c05515f318fc1194af58e0e1ba2579c0ad0dd52bc63c187ee95d319a4572c8ef10e10c760178214820702b4032810286370c74296831a95573e0c3574aa78c72185c5778a3695431a1c3278701201d28de0178f2e944b1c9c1744a218bfa1d2c7a14a1f8d0e1b0250dc0f51ead28562a590ca942715444664a118aa21782507c6111f35271603284ee938706241e581ef03c9267e2ab8665223d2676367899b0f8a148429485dd226e12824cdc95d12be234c47e84a10a3e1772362c68d0c5a0a7c362490d9de63b5c37a8eee921309d4155490394d628dc4c491d713751ede49588fa8f4b10e433d47638c620c3c3ad47498e920a041488efa8e9338d413e8e268d43001c00981668d03154c8dc4659802a005c820463d9066240231dd1b70f19171e349826e88cb03cc37342c3961e1cf458841378aa61772002c34b06aa001456b4071894a01062b985dc800b0b0c1fe83f7000a0fb43db8fa50aaa196405c84fb06ae0d2c19f8041167e26744cf899b150a2e0c5b8843f0ece05e485d8b7711ea23dc47c855f15d6104444588f120262a945bc90a52106436c0c985930b5201dc0388b850e6204dc190832302720eb40ac8bcf03c6078441b80630ff6025c01042c3800a1edc7d2855501720d5c1a5833f05862e0c5b8843f02f242ec5bb88f90abe23c480990a5125a064a161c0050585102e1e68b3282e716b42ee400580820d2c54b87b71f4a407447c901311ee231402085b107da155432c80b906ae0d541a5833f000a05e44918197029205cc5108a1f17e23ddc2af8fd5197a02ec20583fd08223d3c1f28cc3179e1e2c230c0f701ea0082205c5190a2a16442c98cd7072232841e38add1f7e0dda0b9c7b71f4a155480e88f9202600140bc819700f2248c0a483ed0cb202e41a58cdd0e5e118420585190a6e05ca230ccdd0aaa407447c901302f2065c03c8923029223dc4628be90abe2bac5f5846517e5102e3db8fa5000a05e449181c50f6e3e940028cdd0e5e02e40bc89230292102c29b90050b26401c0c2818706960fb42aa901d11f2404c0cb807907ee23c4841865711ea222c3b38ae700e201bc0a6814b11ee231402085c707ca0fac0f1805302ee38447068d3311ca0fcc31d841108c2008231dc72f200e32dc2328cb088c3025c05687fd1c1621dc1b1827904bd05de022817688170d2c05c87b71f4a0fb40028555203a23e48098179032e01e466e872f124605240b990050b26) (ReplayFast.packedGroup 6 0x429c3b388f511ee23e434088c511e2404c32e4ab9a002451205fc1ab02ea065c0e5806f01be04d438a82cd017e3062545c7670d012a260ba8f4b03952a1e0338fca8e331c643fc465d90121cc439c865c94fb016c010476f8b721dba4aec54d12331cec83848bf82ea05ec581485981760ffc48c43f38fc245a454e41b387e606cc1c18b6c87e721648be83f3117d2356248914091970ed40bd8fda917f06cc8de82ef18a62b8c7a085cd10a9220e63980e7153921665b681b3873a21640d9839d237a0bbc1c28553119a23e447888f511163de45ac8767076a05ec44791e30ae20c8c3c681d10e6201560d880550c7e0b6c4418232914f0e744a645cd82ea468a0d9c5cd073a25340d983df0f06467a42cc1b316cd17360d983df23bd02fe35580bf1c2d06ce0d983f3869e46f20d9c3f322ea257c42c895b111a0ee43b291bd05de17340ba81b321162b9c0d58339134517361f987c307be1e0c8f283f30b9a0e7445384c5157e29f44ae8ac0914f0fcc3e183df0f0641122e6c3f30f862d4a1f9c3f309a20fcc1ef87830fe20e7426588bf164646f455988cb09a60ce446a873b02ea17344538a871fa62a22453c1751f4e229c5c548d597622a2c8b98b8e843b188410e48cb82ea17342658bb317920ce47e98b90917f23541ce84cb09a611cc45f81751195235625c84d309960e7446a8385157123565608ac7157a29f40738427057619948a488d5156e2a3e365919887e746d41f983df0f06411426284d715960e745478bc517862ee2565c39d159546d61f98b5387be3e421f9c3f3073a2d821f9c7e107e525361c28b5a87e747a41c2855b0b720e748de91eb22fa47c43538b53087246d45ac876707e62a2c39d894d214946d68de839d23d247ac8be91f109b22d4a81dc3b516b12d4e353855b0b7246d41da839b16a647cc10f903aa3e71d9c83890290e762ec28dad1b5171d47c62ad8bc917221cec3b388a71f362a3426c8bb2a3df019407c4b5396aa40f45a951eba2fa2da435391eb16b147b65bf80d6a3d716fc2ae81750b722a9442a88c712a215c42c28587227311e489c87c0a2fb0ce48de48cb9506232c5af494da2fa25328f4c39d1565479e2a988cca3cb13443f851e1882635e2447c76702f60c7c44788fd10b247828f1d0711272250c7bc88fd23c315c42bb85dca3bf1e0c3fc51dd8b5e1a028edd19f0ff1476607388d4a3a70ed462948d58df62354253514981ce155c3b383b502f615f40e84bc382ea45225dec6e7228922fe0ba8bbd17662a3425c8079117e2f0a8dbc5d30efa060c8a284ab89561512651d1b7194547461ce838516e5470e1ca839706fe2e728ded1bd23832d5c8ddc39d237546fe2eb87f2a37b0e5c8dd50d5a1aa1b9a8ddcc49072a2db28dcc6650aae23c42218529205146de1c18b8496fb0e741cb8b7ca36b2e2c81e8b90a3572d5c0a88ad6a3471d9c1da87c68e831d0462451a18dba466227fc3ff0a9a16cc27f517fa2fe169a84fc77f213d467e3f9870723331df41e89144a31f18ac20d4fc38aae3f0a8c3c7ff10413f0e27f88df1eb23dac49d8fc292bb039c22e83b922ea25744af88d310b2128c29581d0a2ff1ecc7b9837908e31a5c238517d8b0e24e47bc8570a2eb0ee48605159884e22ea1f9c6a507e5411e33288089fa742d48ba432986521512444c73d0e7631022c0c55d1f8d0fce45381750ab617343b383b50f8e4564823885506460c7c2b881d100aa1c842c081b101ce042c16d8fd30b1e222441e863f07e623927dcc3f91f7144864628fed224145e61fe8cd6a2ef15745bf90b8a26324e4814478f903e2052221c8f121121e3c8988442a2b305d48ac5169857631fa8acc767076a1f1c8a7c8a307c5452603c88bf81ce109c8738fd29087324c45f88429197232c7d3913987fa1cbc6bc4fa78ab601e433281971f4e1e1a822c4dd0fe1406645187c791e2404c4468809214a20347e9831f06461c8409c87c68ca732e402886528f8f0b6c4418cb88d4b0ed43b381750d4a0bfc17a917d10191a963b38175214a411486b41b382ea156c2e6876507721e843e386a512b6257c49c883d10b21e247e981930e7606ca352cf791ff21a927a4c1751e9242a4179901891431d9c2ad88a11146222c4789013063e429417c8192a25717c48a751298bee18243ab51258b3612d2218c2370862193c25a45fb8be217ea88fc5ff0c121e04807511b8bee17fc33d4d6f8bfe0fe430283fb1add442638384b4a08b0bcc8225105809644e287ecf8d1af128868568a211af13c8e79182851e2542e62ae8fc72172335a877c0b304e9120e105820f055511f623e85730905439610f91a8a15b114c85648b382820c0c17444a98952169a345c62b0d161b0210dc0370c42101c459886504060e8410d50dd8d1a1b022fdc5fb0d8128863128a210ead436e3468274810b10bc042845aa1af05d47a850d58be6180c3ab50cb81ce128a864d0c520d5360e3d08d82a143431485050c782ea458a6c1cd83218143162fa86030d81266e4cd87caa0f31cf483c50c38c5a08aa85bc76702f63d424a6c94d0f1142c61338378a14318a43aa4ff190aa3fc2219c4330969425609c82daa12333ac03c8aac8d6f1adc30640bd8d5602f423f50798aa6177447c88f120264422825c5ad209514163158504a0e31d9c3c446318c62)))) (q (q (ReplayFast.packedGroup 6 0x30743538c2b10a2131c88e8c1e90a30f7c60e8a95184a1b1c16986a705763b5234fcc2507be1f742698c2b036b2a5416984b90576307c37486cf1dad01d64288c2918262d3c50c8c2b0ece479c47b8f59069a2b548268c2100ea157c60d87e315da309203acb4f23ce23dc7ac8c13069a2b548268c2111f2404c0bd880d0292337439c87310e5e13c44788809036a305c50c8c2b0792231447a888b0b62154c3b389d913b62a948038519209e30741fe82d5064218fc65c87e300ea21ac612845f0d3e11e2428cb4f074630a20dac1b510a2479a857c7e5185542762d885dca08741c48218f68a04730640d98bdb0f061bb43f89093070a305a7dad19518521d947da84cb0972306c60f8665220e42744ad4fb59852408c61090a70dda30743538b4f0d8e30747da8a94a04730a42da873b0a9a0d0460a902317b607ac8ce8c16a0471d941e090231b06256c35388f1183a1e1426586651835429e26984c7154730745518c1ea0b3308446d8151169d40d66128105097230743638c290d4e2d3c7dac0d92069331e6638c1f1f671b3c72d41d187723fe47bc81d09a0b41bc7bc8d0480e3215c03888d30a3e129a2b9c5df0bc215cc82c4f9b8b5e177a0e7cff111ea073a7bbc0b906b902be2d180ae8ef306f47cd468b8ef244f2245c48b0d151a5e2a58f768af31a5c877433386660da47d98fb504e9117e2bc845ea13b155c8ab4f6f8ab23dba845c54b21a542160bc90b49e8716bc7a1505d8a9e42727f9c6a51fe53f46037867908b52496393875c8aef193c7e841cf81ce24942f085770ae6147c0e7910d2195416629185268cbb15dc2ef452781ce197425241d1839e07442c38526924b177c7f888f48083039c2a885db084e23d4020906f1249412e42885dea04b13e427b82e88f931f2c29487c88867119c21950018ac2401a7f8d06f1ef2039c0e881cf0a5642ca7f0c55511992af62a98abc91af03a436990ae80ab235c02a43b5876a0f8a7edc46b01693f4e27a917a9f9719343734fc78cca1bda7cdc2e1028d223e36e87f880ab154c8f183b5111e1c842f083b50ece05ec47a88f91ef2222c47881b50ae2074419180550f192af62d5905887630ec455e4f5b89f213dc1764f558ba241727a9c4150a293d2e03c8f549adb05245ec490f915a243a682c0e71a09341e03c90249a0b44cc29584a6920f241c44d4ce780f2044a020c8571ef2234c47a80410945339622e80e7226932b60e591330aee41bc47a90a680e3215c7bc88d311ea01c2485cb770c86242a655c38918ad32a61c68c18994f1cbc69f4c9382a2140a639caa51fe12f160378196978702a406d447588ea3f825d9c62b1f31011e023816c973f186c10b4511809214425c8c2951da92e2e3b3902896a723d4508489f8d962c52438c89f10e12c763b38f41229640a258bc6650df52c562138a11162723d4837895695df1d948424ae782f60ed40e84acb8422083419a437f87060dfc5ab4abd876a313255cc28515dd235e2a983b523c60bd444746a58422083c1b945cd8ae2215435285cc817f2af405f84d311ad293635e82cd056902fe0d98c5f11ae06cc5738acb017e1cec2a684d9149a3f5467387671f35293652681b3173e0d3c55c40bf836602fc6314ae789ba235a565c345149911162138444817f02fc0d98acb162a0d3c65483a317412b2e46b84d903662b2c2ab8c5c959706cc05f88d70f062b6c26c84dd098e2b2c589834f15722c5c3538665163a057c5108ae6963b15747e3915115cf2b9c7784b17874632b2589c78315b6136426e84c70b722ea45cf8ba30d4e199422e842711760ff46bc8cd702be05845108ae7a1923bb2565c5b90aba1cbc39e8fc71af20ff45738161194e32b45658caa95cf16e458e8b13162e2b2e35385570cca11748ac4a4f8c5618a480148d7949e235c0d98ac1874630ea55fc73d20e12ae61d18ca6949b02fc5264a4f817e06cc1a78ada91af02fc0d98abf1576154c46688f911e2154c1a78b750e7a41c41a28b88817f06cc05f8c6a8cbb235c42d81ca817f02fc269865d035605d40d98a4f1ea642ac82683a5016e01bc46c8c191ef2072c06f8ab8949f19740d98a4f18c6197456080bf03661e0c82284d90b7e15740d5855b02ea2b2c62e86652372215449481cb039a1bdc37e80df075a1b2c15b91450ec21e34649894300de211409a8193029245da565c6a718bd2b0656081b318cd2b0626e80bf836602fc6324abf83662e9a05fcabd0bae1e0c3fc84d50bae063405f4abd836631aa55cc2c70269293e1c88c56949b06cc56d40bf817e1e0c26d87f8935f0e9460c49ad8efa0f4455c465d83662d7205fc553036626bc4d680bf157a233447a88f711f223144789013157e2b040ba91811a0e2934527833919ca1d9c32e8cdc95832c547ad8b18957f2c4c8c18d04957b2e845d28f5b173d26be3c182ef06ba0e8c0d987830716476c5cc40bf817e26b60d9878306ba476c5ba8391192d02fe3c187f909f6154c0d98c5d067226b446688f911e202fc4d787890ece313a05fc8cd11f2404c47a8f7903560b4405f8b1502ea065c6b681ca817f233447c901311ea3de405f8ada935f154c46688f911e223dc46285af0f7a317c05b847f08ba26bc2648b16935f11fc22e81752136412c40484c919c526b62d78ba1135e26b455d8b8902ea) (q (ReplayFast.packedGroup 6 0x234249ec4f315d627123e4c1610a311cfe0ba8c728e671d442c0452b9ff241bc36787c88a4f24f406044a381ce0aec293852b0945040639f87330201236e0a888da9fef05d42934fe78b6e15647f385009f9715648104fb581ce109c0ba90e7119d3e1e03c91228e4f175c07f457d8aae05ec2be46519f2e1942185c727061521ce01d91108a4700ac439418b802e007c0c5900e8397072c47a85230bb9068e2aa89548337068c0cd8544957b054c55e49158abe400c802841112293dee4368cb899671c743fc4ad585062b547538249051a3b0a56ac69b15a922d609c8cb2903722d440d807e9d333ef46194ad5852609f47654aa58c7e2b5249ac6030eb9234e13b80d8914310e404a403589fa00d409c872105f224d2421c1750ab6199403c8843119d216e42d901883eb07d405f44498892233a42dc1791141215e0bc8aa4894b216c4b0885711a6039c36784a48dc31b841014e7580ca03f2458c077231922ae7af85a522291d1e10081ff02fe43b22f6cb970a8902f622e80bc82770fc430e8405115622c449987470bda1c8409d87fa9b7b15346d3c73b0eca41da672cda30f7a369a280c1510a0133660fe80be992740ac1e987b30a863a640f14c278b7a053c83c4c258376169a611c36f21e1307e2db8c92905702ec672882b22c9306e3a89000838f16dc0a881c6982716ec05d8f4e831f44640a4818e97c305fc0f48f388c7b18f42ef4aeda026453a0bbc49102ed2b9625786e890e7185460f45eb83761ecc1e98378814321b44398f7b0bd6028256ac23315ca199a544c1ab01ce2a22251c45d208a128a54ace751ce211046e549db8eca1f2a4ecc02b1b7922a645485dc919706ac46548e98422083c1be488989ee0baa428c17f03bd1d0670681071bb10ec61d88bdf075e2f8234fcf87018517362e98cd880c3113c0308436877722243a08c7686cf315c5f183bb189d0c661b38319189912a62a2868f1f950f5e0c1817f07ad110e38e82d2877f077425440ff98460efc56a80ff03ee2bb21dfcc23077e2f6c07f81f315d90efe5a78443184e03fc0d5869f18563fdc0ba83bf11d21734609833918291a7e5a787e518320e7461444438fd62bb20dac559235d03fe4288c25088603fc61387dd0fd6134c61581b5183103fe4288c250886132c60d869f15aa199407f87e51832134c54a82d300f20aec6ec825b1da503fe4288c2518521a7c07f8ad490a31344221c69f15aa110c3f087e71856276c613444398521a7c56a89d9184e110c612885118321f9407fcc2b01fe41624ecc7dd13b21fac60c469f9f6a1a7c6134fb5a0463ed461250238fda2bb65768c189f6b30a48118fb5215d1a7e3f387dd184a30ac7da8c190d3e27664ec8c28a07f03cc4e150398372077a487c0211f5242c2203c1e92125069e0138613088213f4203890f0cd506760d3819d0a890a5630d8295146d2bfe0f98afe9e1305fc0f68f3892af41bc7fc89570a521f12763c55321b13a6625887d899530e0c6544e918fae1ba2746c45308350f761b083651d8d0f661ec83dc9c3f387c17d82fd05e23a6270fce1f05e60bfc7844e1f9d1a0bd474847498e920a5c1418e1e994b1bc464442d98e420b624a3c02b194a01f2467c559207114960db81de83871a9c22e85bd0d9e1e842e58427128e40fc4678525118a239c0e1847e9e63054c87f821899cb41bc7bc81ab19c9055e09c815686170c2c798446d88da12d2886c013003203f2883c13f038143360d590cd0bbd329665282028c77154c31d50fb8e7a43be3b391dca1a71cf48ee50cb8aa6433a513c45d0d4e289c2ef50c3a0aa18f631e811084bf097c43a82309fbb154c33285db1fba1e12853c3911891426627c84f302d940d624e8aa10e221f643f74ffb891e0ac249bc56302be24da713c04f004a041c03e48ad8c2a32e420288ad10d5331e0568274982f418c2c04aa3a132389a4e2c3d303761ecc2e9917e8893148c295844889df13bc4e2818703cd145e2b1851681ff1bb43c187c318521fc47da8ad5154603fc5ed4aa3a14e2a545518c1718352a8e26584bf1545305e54f8c151fde2d3c1c88c1681ff1bb482c90a7152a40d40e486ed0f861ba407f8cc680eb308c60a8c2700ea2f6a3d6d0b51ff61eb285ac5530bc142ce8378ff9094942661428293052238ea713ce27051a0a5c7104e279e020a2c71346518ca2457283dc76d064541a634a826ea0ab16b42ef5045a0f641a2821c13f02c93f5627984f70eb93086002835c90a71df43ec44a5894e129429490fa85c30b8419380210442097232ec8f51ff21eb447c876502f20edc3e345739a0a23d432e85728a4f117407385bb017606ac0e5852710a6215c462883122a9307e2208404983b0a7c8614aed98520e745a749db983a276c54a8fd50eca156c61485b915da30842ae84d7098a306c60f807920860ff428a8d7902921cbc82a818ea08701e484c80bb169d3f562df8c2115db2bb47ea49db8f86276c7eac7ed1831110e61284431856307426c8c1b22c2131c60f44439852309460e86a70d8e3f54610855d0b7e131c26c87e5183e306c60c80bf084e155c3328bdb088624a437e838507c2305c1e98ee29fab307439d8fd509b2306a576cc290e7615340d9838515da2f6a4edc3df13b64112576cc171fde410c60a49db98521f9c4ecc6c7184a) (ReplayFast.packedGroup 6 0x280c07181cb140201c44e081050fbe1dc44fd860b233245141d68a0b0d4e16b422e83ef0bbe289c47a88f71ef22314799847913ea258c4f4803107362b9c2b880eb01d206c429340719402283430485f70c0a17fc4fd8071140d072e50181a38fd2065e8b289f482770e744cc40e38082280c4fd896b01c604ec0cb87db1419065e4e081cf07721fa44fa413b8bae1392071ca03008245242eb84e50fd227d489e896b0fd2038c2d787db0bbe23d48a888f920263fe41fb83f90276455c2aa81a3147605e4467819714c201bc33b856908b5068e2d785df11ea3fe47b489e882771f6c0dd85d50ada05fc807876102fe007400b80fd03ce0eb485f8a0c81c728f403bc39d135501c62d68c9e8083280c4e3896b13f6280c4e385d7008201dc071813b034607fc03889bf03961fa453c4071938e038c2eb8077034607fc3f489fb00e215ca0d1c077138104ee3ef81fe81c701dc4fd813b02e2038c2eb89c1137243344cc413b93f601dc0718017138e007407d8d4b0ada1e4c80740e381ce270203bc9cd141642c450681eb0ada1dd4007801f003a005c03b89a5073a28b203bc7a10bae26e42ef88f51ff23fd44d883a306a6285a020c97b140601dc4e38017139a010400e914f13f6175c82589c701c6039637684e681c7003c00f8167002e02542eb801d01c6314451789a5146601e40a88dcf0fd20802071c5550bae26e42ee88f9202623d42e4800f003e007400b817901c626d44d989bb09da109c3ed88e50eda26fa071c1790aaa46bc0a888cf14b501de50180410aaa175c1fb83f90ad213343ba89b92096177447c901300ee26ec62889cf02f23f440c840778aaa27ec50185d7139a010426685690eea07ec4dc85dd11f2404c47b8f5911ea3fe430285ff138e08043ef86e3078e0f7c007801f2096059c21c81c908e644f41fb89910a561b3c85980df01ca038c876817108c626f48a08a6d21fe3a7c0c88c1f03461f1403b85870275118e367855507de003c00f801d002e1e8488587c5133a1dac3b489a512ca28cc1e18463183e1d0c4834991937e29ec1d18351145107ee02085690eea13344e685550bae0fdc007801f07f2007400b89b9209617740b388f9202607ec4e789911349273e2b4855507ee0fe40a88a33132305e433c8bc508b507ee4fd90590c1635a474340718d9e2802020c9cd138e175c4fd800f003e007400b80fb1372412c0fd8167008215a42668071132227440a889d31aa21dc4822818a80e315542eb89b90bba23d47bc83f7001e007c00e801701ce01c40ba8ff122c6395472386cb075a06ac4da89bb09fa1b3c72e89bf0f224512020c5550bba23d47bc800f003e059c2eb81fb002e02544e7817522c601040d589b2939f273c4c889d100f227523e2c6cf0eda1f124eac1511b9d271e4e389cda27a27b24e3c9c70692175c69c89d5139a07f24ebc4db140127560078d61003e412c0b389fb0c0a17fc26a86e31332283450086cf1d0e43c44bd49d393ae27ec30285ff0dc642bc4e949cd8686271e6b085d7001e007c00e80171372271c4e689bf134a0f043b689bd0f4205bc2a89168939b271c2eb89b91ac2273453d8a3921f223d42ef49cd938e06ac6b08a0d06ea27a24e3c5d71372358469c89fb001e007c00e801713ae271c3b69075139a275483c87e913a541e6367910b12be23f42ed84cf139d41d63b683b7099e273c2a8902d13a9358669c8d611381412e1fb800f003e15842e1900320f2170c6994f33835641d40e690a902e23ccc4be4d618fb6175c4dc87df0c1646644fa899913d2412c7a04d3993f6458482c8fef13d245944cc86050c1217fc2fb8d391ac2281a69cca5703d6407c4c681711a72248a6b0c76d0f4227d40f5897b203a23d47fc87c51ac243628b2d165133145a626789b2a2cb0e748a451618c0a17fc26a91610ee21b9c804516189aa07bc8aec5d70fe945661ce83991851455e4c585df12fa263447a91559ff23da269cc14f1a7228a2682c2d5064132b60dd8afe80e305d407380711959072e2d881ab01ce01c468281caa2a3007400b914f81fa41828a5c9fb0c0a17fc3718a7b0d9e17a474351498c0a18242ff85f7140d45060a48151199629b289ec9990c0a18242ff85f70722281a89ac9b71536296c03c882a9d070544741513394de1cec53d512394d61cec53b511d8e76297a53ccd6114f10f8e15d83e2a233087c12e4ef18bd23bc26b9c5c31ae5283e27a83f90ac61732471ccd711c635e239ac735141d444607e81e6a1ff0d0c51c50f182a227f283bc98b00f2297a76dc3dd1db534e61fb814902a241dc53747499a721d2286cc7e9140126e686c89b90b7a29ca86cc5af21b1439e3f589f4a1b316c44de50b182fe3cca857c6cf1d0d41e63a88164a0ef15843a88518a0b31dc480487db0c15415e2b185149fa717540dd8fd2a08b182c8cc50238e5e1f262b187c88eeb1dd42ea8189201d165e2ce85970a89408609680d88d6f1aec35b50198eea1df43fb501587123122084c1091b692326464847a8a5f109c2978444826f05e44069015026d40065b6838b16ad3dae1c88c7c98e746c41388aed8c060ba242dc17900f215645768196901f0aec1db852b20ad0ece0bc8767076e0ecc42d83e2876b1d9c15d9029101e0ed24a0c0790cca40a44a089431ed621142244aeba372))) (q (q (ReplayFast.packedGroup 6 0x28cc26e876703f644c448142cb801e0fdc6bc801f02ce0ffc8ad8eeb1d4202ec0fc815112cd05be239800f003e059c1fb816f0e760ffc183898b03f23a0a0b7c4730f0618142fb8a6d130e44d40fc87ed0d82448c88d8ffc817b29943678a6880ef27a450c8a0c80e301dc89e8041059626ac4bf8a4500e2462c51f4071a27a01dc4fd8041059602f45208071148e26ac4bf855b07ee35e4397839d1a5a28f4367816e80e31f9403840778a26270400e801700ee3fbc28a9060860f262c4ba89bd14da299c52f9077084e0ffc7f34077938206ec00e801700ee149c18344a7801e007c0b3898b137a29dc536815122950c1e03b851922ca01044e082cb0f06260452a8a2d136225bc529876720ce2a7c5288a490b7e24f43f840778a3245944fd913d0082270416584a700ee150c26984d90c1640246b4830714aa292c5298fa514910c1e3c186090bee0c1c3aa834b14463bda28cc4dd13f601044e082cb0376129c89e807722ca134400e801709ae1464293c0fd15fd14660078017012a007406b8981149626c44b78feb1491076666b83111af101de0b881f103b2146403b87b30bca3f4a03bc07713160e744bc407787ee01dc29485271476335c6bc87671ad914a6007801f003a005c294839d134914a63b28397076e3da43e3895a80ef003c00b8975147229ec03b83b714ee135c04a8ccd14bd14660f983f71302295451689b10ece29fc5288cd71ada35e2253c9c1003a005c25383d3205643b428ac1f101f9129e4e082cb0baa01043c1911f0a8e15942ae9165094e407c79f8a5514a2295c1d68da6894f07c40f9896f130229545168a51149226c403c817921550b2e4e085d500821e0c0bf82cb094e144c2b3908f223d144e05e89fe894f270425382cb938202f489e8a41227a0104165807180e228f2165c17f0baa159c80787830c1217fc3f283410f0105be3f68a42817b27040b7913d017a07ac4f640bda27a02f44f641fb8ece05e447240bd817a01042a985d713f6007400b83c70a2607bc16585e111ea23e480980fd20c243b428a81fb02e2150c28c804122661f8c1844519884e154c2e4876511ca13b44fe45158596144c0f780410a5614a42c342cb8a2607bc00e8017229e144c0f783c700821e0c1fb801d002e03f4876853705950c4e80183130a29144e7f780410f060c1c1a58f76861301043c186050bfe2ef43f74307a03e14dc7f783c707ee0b2e00f82cb0ced02f60208783139a0f1c05e872f060e07bc80f85370a26086c18445138696288a184c55f0ced0c1e18380bd0e5e2734020855313f60fdc007801f003a005c8a880b90abe144c28c9003029216a42ee88f711f223144789013061215c44d28a391462117405d88068613154c8d7896c860f02f4020855313f6259c18389870e76262a183c72f0a26262c4bc89850b5e11740b980bb11ee1ef48d640bd939a01043c185730abe19dc4bd855f078e0fdc00f80bd1fde0b2e10d83110a2a3efc827421b87ee14648018303209d02f6020855f078e06ec2a989fb07ee003c00f801d002e07bc8a8821b0622332c28a80d70b52413c2ee830911ee23e446288f1214a269451c896d1462117405d80bd144e11fc4ef8c510d360b2c15a421b8abe13ec21c855307ee003c00f801d002e144c28c900301ae16442d483070bba23dc47c88c511e242944d28a3912da28c460980bb043638aa33bc3f7001e007c0b291290a3115ce4e6804112f615cc0f7852922a2161a294c0410aa614a479d88f922a223c485289a68ae7154c7f785730b0f28cc66e89b68ae716ac2948a8b134d14ae02089790b6207bc8a88a8b12f914a60a88bc682df27044e6816f00821e0c8df452794de29ec4df918b1319148688e8a5a88c71d1c679416f8f663f4c2d480410aa60fdc2ee88f511f241bc478901302de118c290852b137a269c2b88abf20e225e481189a08a431ecc7e985a90082154c2ee88f520de118c0b788f911e2003c00f801d002e26f44d3895d1369118e3d98fd30bae17540c4877d201e14ac29485c482df1ecc7e985a90082154c2ee88f520de175c2ea84630312418488a877d0a52037c365900f0b8a157c0b744638a42149c1e981bb003a005c231898a8a4f14841e981bb003a005c1ce85268a4314843d98fd30b5201042a985dd11f2404c47888f520de0fdc4fe852b13d215c6852892d235d14ae3d98fd30b860f4c0dd85350a6e157c80481e70d96037c0b745218f663f4c2d480410aa6177447c901311ee3d642eb84fb0b8a14a4290912d209a28e2294c0410f06007400b90610ff2135407e452788c62602290c7b31fa616a402085530bba23e447884a7131624644be44a787a606ec00e801708c705fc203911083f7296c4d98a2f225a260a0b7c9fb17f2129c2138a5881c72b5476a4077901e28e2020c0411406459487389fe80e301dc5224041940601c402089cd20b22832020c9cd0082038c03889f913f616b422e81fb0a421db44cd876d03f616b42e486cf0a4e15540bc85dd02de23d42bf88e5084e118a293c4630aa216b42ee88f520de3cd406f8be112f514860e789e883f7073c1d6852113d20edc0fd45218b5a33cc7eb897b01be15542ee88f520de42cc79a86cf08c7275c4fb41fb83de27d20e7cfef024a41820e5c5ad0a4214a458985dc80e301044fc913d13da) (ReplayFast.packedGroup 6 0x24ac47a8f7900820fec1fc8473070a1a9c36089ed01d212d436581978dee1be41fc804107f612d435387d707c20fda074c04101be12bc573919913d102f62618040803f025402084c3003e270404a89ff008227dc2a880bd0a2a283406f84bd13f216b443489e9133215cc1a0817512f502f604a8041097a27dc04a85f70c0a280402083fb07f21b0405e84b5024e049409d87df223502f63658a0113fe27e480588fb1256282c3538746803f025402083fb0c0a182400f83f9003a17fc2fb801701e607bc4e183e5096a33cc11b82ed097a09d45058a1f0c3a02f204ac0e909d2065c3b585ff0c0a28044ff896b01d227dc50888fb125623e4478860b01be18f43728a0d012a280c3b29028812b27fc4b589f714222404419899911f2404c84488f71eb223d47fc800f003e005c1ac83bd12f60254825807913fa059c0a885191ba21bcc7b743bd8082174468981eb13d20ef44f6435999ce0d644bd463d832e18f40cb899913fe282c1aa86b28c1727dc500804107f60fe425a85150d961f7c5018fc714160fe402083fb096a1b2c809908911e227dc50085ff0bee1e0c305476b8bfe17dc50089ff12d6065c07489f7142223ec49588f920264224478804107f60fe400e801701f212d428a84e90d96282c3b587df1406182e33d86650df61dd43058d7312f51dd65018665141618242fb89fd0eaa1cec845810b1ced1dae4ff8a1107f201041fd8017003a03e425a86cb11f624ac3a3cfc70c7b1f7c50140e98e8e28044b5863d057227740cb800f003a266406b86050bee282c36090e501d11d1e25b80408d6725ec61380048c7b27fc4b580410d66037c4cc89b90e8e18f2359c9ff1402010425b89f920aa23ec49586b314151d1e05d84b713f11ace02083fb07f212d425b86cb217a27e2345c0d71fd1187602084c9097a280435389f88c17156c02086a713f212dc2e1903113ed0fde1fb8f290082130c4fb84411bf204c477145e58146046c2578e748bc3184431c86ad21ee19a21d8c70b1a350d9e1d88366881707bc2054587805622b22b9c5b1219915c62ac8f4a87df16d41f742cb806e0b2a29ac55b235d00d630e80348a03153c28042f785ee321a295c399210d14a61438a368633188418c4527853e3e82290c2f91169146e03789d882ef046c0bb45198a9e307a28acd6f008111c62638040815f166c05740b3816611c2289c4c90081117e36888d687eb0fd422f44a78aae341a252c3d1236d10263b28f8287df153483243c98ab640ca1e2c1bf1ee50d360688a4c866f16fc8bb4319806e1022184c7b50d150c1e30a847705ae1bd445786b28597188458082028513159c2b687f88437465c62841f985120a3c70341f78b863d4a0f0c5d50b4e14f40f0418b8be624d20b7c20f00120074056878a8277243409d86f10de63bb209dced50dde3b4a046c56b011a06a2072c829103902f67718edd1d960c6475f4077a056150c8044071878e03cc67940418c0a18242ff85f7140e04ec4fa899902de0d340208071133202f40d580e5031601dc5398a3506ea29d20c5c33702df4524074c3a313cd03964e680e50fc64112072c9cd07921ecc4fd804100e2266405e80e501720fdc4bd855b02ea1f8c5388c51120a03a447c872f124623c480981490ae2146c29a855f0b861f6452e889f14c903a666e89e881cb02e405e80e901ca01043c1855f0cee0bbc00240e9939a07dc0b783c90ba602f403881c9008203a42af84cf066e062c3b0821b13fe329c4fc40e9939a05bc1e487c3017a0104376807113320f7c89e89fb03f20c243be89ff0b6218ec48288f9202623d47bc85b10aa60fbc29687672196457c1e2897d12ca426c83980eb01d2226c013814b0ff907e633289f683ef27340b783c90dda02f402087830cee14d4184416f817a01043768af0817b18242fb80410f0602f43ab83f70eaa0c4466b40bd87ee35e403881c913f6181400e85ff002e05bc3f684d901f602f453b897501ce1f942538a7b0dc607dc7d940bd8fca0b2c02089fb00e226640b781f90e76005c0e4801d0f061fb426c80fb0aca173c30286090bfe17dc3c086e3031607dc2658e5d1dee02f436080e71dea1a9c4b942cb808227ec038899902de07e439d8017039200743f684d901f618142ff87e506821b8c1658977109e2632165c73b0596259c46d89728597039c4278e790d9e26220fcc7ed09b20fdc6bc81ab14da29ac54d81f914661f941a08a6f130e129486341f983560b2a0b7c3f71af201c44cc81ab008227ec0b7834103f229b451982cb86ea1f9453741f9933227ec020807102de0d042e484ed0a9a07e421382cb14721d9c0bd88b910aa3cdc3f28a7a85970104038899913f605bc39d81f70fca1fb44fd86050bfe1b8c6b48ef683f306ac52f8a2f0fca0dd4530416f87ee35e4007801f02ce05bc4c1852114b605444278e8903f225c20b7c3f71af205bc16587ed1646003c00f81670f06448c88d8665060e298c4c3817509a63e1c54d43078e76262c0a891271d0a07e44ba42cb801e0fdc6bc801f02ce1e0c18387ed22360b2c4c58a7702a2199475142cb801e0fdc6bc801f02ce1e0c88d82cb131205d40a890ab1d421104751430787ee35e43c187ed14d6446c165c6651de105be21383f71af22c8c2e4816f059629b44c383a3226a28740fc83371afa)) (q (ReplayFast.packedGroup 6 0x11c0878d2b006635fc27982511b32047c13180b919f1011e27c80331afe13cc0238d3b09ee13e41758d93008636541b08d55038a0bcc5b9404380860c5c03f832d1b1634ec01d8d91006635fc128824f1b3234ac086802500f501fe0878d2b006635fc21e8d9b062e00ec6c88251065a36646c586f50c22098c028863f15d208d2021c4f709f20bac6c980331afe13cc03f8d3b0086056417982f51aaa028c6cf415980fe34ec08780331afe0944695803b1b2200cc6bf843d1b360a346cc8263023e30bc1118fd5196e1ef46cf411f89e614e4298845b09224412087c033049e35fa03fc0331afe01fc1278d2a80ff00cc6bf807f0476362a03fc0250076364408680b700fd028e0b5835b0ec501fe01d80331afe13cc03f80b9014644147fd90168147366431f80511b2e110403e88131aca21b40e8407f806609446bf407b80a200cc6bf84f3046a21bc40c807d087211047c58d96807700cc1248d7e806700cc01d8d54806701ec0518d4d006601fc6cc831110ba21b4588819e814700cc03f8d990c2e01ec0ac8213023e35940d2822f1b220c4443388ef055600e40519113041a10e46c58be907ce043c6ce86ed0bd2346a117c25500f5067e1228d8a823f047c08b82aa821f185c31f8668807701ec01d819e80ff096c03dc07f00f6095c6c8407f9a5605641098d99048e36641178d2b00520c4443388ef0c2e01ec6c8826502b2167429d807f1b3a18e4334866b0dda1bbc3c18d9b07d60a9c3fb8d3b021e1f6203fcd99045e041469580290622219440c807b1b2209941578d4d009e01fc6b2818d07d20802157c07b1b221c2c6cc822f020a09940ac82130a7214c42578d1b09ce0f9c22d848f056508be695802900f63644188886510320564109822f048f098c1a082b2845f01f4028836c80f734ac014831110be21ec432881910ba21b415b824707f2366415783bd1a9a013c085807b0ab20d6415b815904ee084c69184eb16f2191c322822f058205e44728927212e0ab21decd2b056e091c1fc8d99055e1c1421c8265095e0fdc27342af9a560adc12383f9077a3662123cd2b00520c444328819056e07ac6a683fb1a76043403e80511b160abc1238d9887f734ac014831110ca20640f58d4d04ca046c1fd8d9907ce11c43828d1a88e3366469583bd80520c4442e886d077a36721f3c15904ee0f9a1fdc0290622219440c81eb1a9a219c477885d10da185c5f48d9d0bca32e46c542af9b22056413b82131a760abc5508d9d0de62a9a1fcc1590426098c1a082ae87ef04946b243e788e612441658d96877b30cc1acc2471b150d0627984390882365c247918e8623056413b8f2f042a187c30b82ef1b3e0c446cc42d38c920d02132c5e91ac9098e279826282b3056438e815906b20994169436d847e362a1b5c4410b0d0d660ac83e91ac90c4627b84f30c4a1e6c3ad42f7834a35920accd910b3e167427b84f309f20a141ac8d990c2e02e460c83e11b2a0dac10b8863126605643c183470f320d441748d9f1b260dec17b83851859056614284f3017230641f08d9502b236743eb8d6504f717a43f9415986b2366430b828509e602e460c83e11b2a0dac10b886711de218c41c885d108e348c2cf859d0de618e455c866706da0ef43978311060a35546c9837b006604e4614852b070a055c0ac827b210a3dd21dec4f31b3e30a41ce873b16a90db62798c3106da367c39d8c2886db13cc3ac436b89f20bbc17882fd1b26367c1928a2486b30a1427b84f30f3a091c6c5825b017234ac60c802907c236541ac8d9d186621ac42f82151e5e3ec4177860f0eb6367a1acc7030fae1c9c3fb41d196f207421a0c4f709ea188c8b5426582663592131c439088223546cb41eb809e042c03e41d19f923532087c107021a35346b2810f1b21067e0cf8d64814700e427a84f9014629f20cfc4f309f2067c0b341a383460a5c1418e30834738ec1408f16832f0e7463b410f87ce048c0ed85e903fd03a62f885f30dc9035e2a59048817b3f0413240958d0a0274619887504c5007e1b6836a802f06ec8b3400f812a035c00f87f307f201041fd809513fe035c5018a0b003e283405e86cb096a037c2a985af0bba2404419800f099225ac26089f7097627e400b89990722043c4f6807903d625ea00fc3f900820fec00786dd096a037c50584bb13f2035c501809513fe154c2d785dd120220cc264896b003e043c4cc401f801e010426089f7141612ec4fc80d7140602544ff85530b5e177447b8f59003e27f447c88f1099225ac03c897b141e0d3c4f48abf13cd005e020800f09920fec1fc801d002e03e488440d78346003a05ec5af0aa6471c87a409580821314007401f8e7613fa007c041003e003c25c89f8801f02545018a0114161a9c2fb860508e61b0400f8041001e00742ff8999098e12fc4b580d713ee19ec05d86651c85025604a87dd003d025600f8a010082003c302801d0bee005c28a847101f225ac25c89f922ca27d40f98a0b0d821a2c4cc401f808227fc04a801f13ea02f428a8a0d01be03cc26189c113ee07445a940bd9416007c4fa80950bee181450089ff00820fec1fc80bd138203cc26184b513ee1b2c25e861d142627e436088fb1256065a05ec095008202f425e89f8817b17dc3028a0113fe282c04a801f13ea02f44fb8a1311f6) (ReplayFast.packedGroup 6 0x7e605391ec81b31c9c06c81f890730e5c61b48378b7e173c27981f70c0902a605491ec906716fc2ae84eb10ae21547a0482985762f94411c8cb18a5203e1ca8aa88fd70f7c7c884ea8ef3405c47141f787a606ec3d985bf09e607dc7aa880e896306ec3d99061096246623a9c5bf0aba13ac42b88551e822f923a3c5bf0aba2bac89f447b829245e423d41f78b9e16fc27981bb0f66169c234846b07a623a47e9855d03ee2e5c01090ed00ce3d9c32c875323c118160dd8c9283ef058c0fb451d82b61de2283c4ad0a8913ae402874688330f4c3d981bb11d2144c2f5801704ce09a416e82df0a3a103e47486050ce213aa184d1990e061bfc36e906103761ecc3be85d309e60c244d6822304ba18d4209840f083212c428387ea8c3b18747b4481d8576232a1accfa90042099c1ac480fa21a3d12400c80117f120161ce839506a23122401c4f3149e3e4a400d1370bbd051e0ad81468ffb1e7412e47fb8d7224223f5c0410baa08345cb86508f8b0344077846b04ce3d5a3cdc3df0fe51e4e2c6859b09391e062cf81e68da7003c01046d18da21b4c341477f873a320a3bacf6917bd1dae1ce8395069e31222a5c54b10b11d8e35f8b508eb707b4849439987321c9a3a3c39d19010b6e3be87b307a20b6a091c70902451bde2db90371fc61402091c0770dca048c10046e5a0120f4c2a190ec8dc30f4c0dd837c81631bac57980b08d0b122424a85a682ab13ec0aa45fd8bfa1a12359c39d15391abe1ef83950ae51a2e1c18c5a8d0b180c3734681873a314a2e2c5c5096105560aa84708cf70e541ce8bf286c30e0c1b0422f872a08ba336c39d17c919ae1ce8ae280db03c4036466987a6118a329c5d70ff1191663b839d0c7b02e4631461f8bae1fba2f7c5ef055918764af88fd20a9183e0078b328c03180430386e68b4302ec86143f58c820fd21bbc5a10b460dda304c0b90c11182e3b887d88c1318245b240cf8192033a304cc77073a318a302cc8f04b917fe24882b480e307bc03845f78bee0a4c14b8e248bef390c1488f0e8b670ad41558a4f21b90f2e1e58b32844b089400243139f1a0c4a167c6cf0f4216e4353845d12ae230c4a59138844b0bbc1aa87eb09a608942df87ed09b216cc16785f70e4e17fc19b8aa28bff403455145f7859e1fac26982250b7e1fb426c85b30aba13cc2e791a9019a0cdc0958a2102ca0974009813d067e333a112c4c70b7e157426c84f30b9e3e3432f821319ae35e43018725044916ce2ae90c9149e0d0218cc6e1063115ce2c385728b57175417482e5204a1cac6124587a3a2328a117caf7073a2ad20edc22f03b62aea2b9cc97195e0e445ba453b8aaa22a21bdc59306f514ae3b3863a8a4313cc5bf8bc28a2b014431f891285b3110416c44ff89fe145413c828d1df5145678082831df113fe1428293203513d616e8fa289d719b430640d78b66035a0d1c1a304f20a341458e34896b17f43bf902e850f2b5476541f9896a07e475982871c2d12d67548b911c1911c68d58c40816302c40ef40d58032002c06a4225844a410c8ea43fb8ece3f721fcc37317a60de21eecedb07ba0d8c76243f78e221b021f4c5c30ac2400a0a5c76719ba20240a584f1009e2004402880310de148465c832087cf0e5c5ee43bd8746316a1b6c3b723890d861ce8c5a86b31ecc1be426f84e245c413781bf0b4d0d066bc894f0b010cb62ac90892026438a00bc3d3002d0c463778c8885ef02b407e42db8e121f6216cc0250ca50b062e18f54855f15842a242a9873a3122132c7532009098e7ef8168848f451c0038ac4846b001c887422f82aa053c58c4225801243aa109c63121f9069610981a507221ecc61c81a50746084e1098b5707160692109c7b316b5076e0a98ba4834b2db462487b3034907461c48cfc834b0e2462d419f833e004c11b419f82ca001c11b416b80ca333a0acc7990eb1055e27c88888273076c09281fe821f0d7c7b840c58c4e3a32051c5ab0d0101fe30c86f10cfe11dc357407b8f7a36ba021c003046500ee8c38b10806b028440e4033895e1c1c748402d806635fc021830d005a010c0198d7f0b3e16742798d55006a00ec1cd838506020c3c1bd8d9f0f7a366c1548423186a13f46cb403b806a01ec6aa802d008600ec6c880331afe167c2ce84f3043e3064146838f1b36108c6cb8301061e0dec6cf84fd19f500d601d8d91006a366c14680331afe01fc021403580f635540168043006635fc2cf859d09e60aa42118d9706020c3c12782511b260dec6cf8d2b1b32047c01a84fd088232a467f407f843e30a2016c02d00f713cc05c404790fe0af2016c043006635fc11284f309f2011c0b380331afe093c27980331afe35542cf8d3b038a010c1808d930b3a0dec1878d9f00f6365c88284731f161c8409c8209005a00ec6c8828b05de34ac08680c51042207444282db05b20d8418b8d9500fe3f246b2407f8076364469d8d2b021a353402780990ff6133c4b4407b89fa00d45cd83851749011e01d8d911a760a2c02182ef006635fc2cf859d0a7a14c40c680471aaa00b40e28301061e0cec6c9837b1b3e04e40ab8721106e20e4423882305b63ebc1b08d4d1b2a0bdc7e481a8808f00cc6bf830d008713e427b859d0b3e010c1bd82e9064a0de2021c03b1b2213dc27c82eb1b26010c6ca83e106c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2e382867a870719fc1c14681814e0a748c840438c7e010a274c43909d119ee32484b08cdf2a64336c0211505047608e8b688cd72a340108aae8a771bc429d405d80ba24c2328c591222d079e0bf81e68c8f31940108b668bdb247418842af89e60aba251c4a316d117862078bac8b9b3ef458845958baa17b22c3cb9703cd15f622081ea8ab30dc439582ec81cf039c59e453b9f1e30ca271c43909c514a67b08fc523de06ec7ce441f8872107a07cc10501f1147628e91cb146d14760178fb68a2700a464283be8a131edc0b9433186621512280c6ef17cd13ae001807c8143028442e8202880b00c434f84048183026408380c089c310e427040598c8e016411944b1895e3d921d7cb5d16b60ebc5ac44a396ba0aec541443b99222dba073ca8301ce2d8a0a2c1450b4d103e5d5873b05c110262bc8f9c87a31a543dc43bb804216ec2de8d0a855301e42ac908920260aa21ccc27707310e760f78fee87332a8c5988a4f1f110be617c831e815313cc0544309928214b47d342db98ce1b3c63042a9a1c23f2a117c02118d5073641f8fca832f215c4ad411d8042319a077c0211875014e56d8021a2b2201401083df0ff20aa419c839d01de014c1cc8c49181e2f92029c39d202a316c0e682a9034a445436e80410e060e74077822f11ee3d6447c84eb0b620e640c6802107be3fbc02982010c8a2af40a8907f06fa14ec22088ea81df0aa419c830880a70f4416d877d031241847f7820101e203bc08e819700a60cd21b0c21f05920972154c2a90d010c8e0d98bde85530aa41dd822f11f2404c47a8f79039a0e64275818d004220141ef8cdd1e8213c4397806f073a0c8c1d6800f06c22f943d98f470bd606ec3fc826909de048c2074323873208bc47c901309d613c4037855b11e2420c32b81790ece23d444584a306460adc116911885530eec204822f11f2404c1cc84eb0ab6255415444099072314a1f9d0a718710eee1ce802118f90e663b5866a872b016402b84088707190c11988710da90c261ca8021188507de36790b283eb0e8c57141cd804220143cd4197a0c203bc3d983d1037623a40c491a10efa174c28982cd09e60c2426a84b10a12136c32841018cd240ac03b81870dba0bda05fd0fb159902162db85bb18e100863b5880500421f0c1ef87f1073a0e5404286ed09d602fc322854d073a00843b28395070628145048ae318a60edc89691d702f207dc41e881108121bdc4ad888b128a437c4ed907b0f1a1eac321843b020100861b084eb032e00841ef81f507e5065e01084eb073a065c05f81cd15c6414419c83ba839b06ac1ce819723a622fc0e6885520262b8c275854d02a241ca010c399073a008454e839d17ca02be3d981f107a606ec269807719e602bc2f181e087330e643f543f380421aca1ccc39d0fc2320a010c021073a04141f98c8280430e7401083951046021619c8c488043065c3bf839d06c22f9401085e91fdd00863f081bb0f660f4c474875b0bd6005c63f8c530732099c134810509d60e543b38c4905be0b74571894102f21bdc0078c6f07fa12fc2b2866f010a0bdc01090ed011e33c20cbc0bf032d0d062ae85bf20060d047c6862704b9129637785e08763470c2c343118c220c42093c1270761128e82984ea88bf1ecc37043bf80523eb21bec5b70a010c1e30b852885c302e45d240af8b2a02ba117c90509d507ee36d86d90dba0104306405380a60b820fbc1790f8d03ae075845e830717441df410b8ab607ea06cc28f060d02fe1ce868b0bd2042c7f784eb0f060f7c06c84d309b2137426380bf0fe24664365839d181630246088747181903662f4810b1fde03640c184ea821713ac1ef839d021607dc11781f517c908be06c834f101d07de1ce810b0bd213ac1ef81f7017e2fec3a98ad283ef03645568a9310662a02085c0d90bd213ac3c183df0216424c0fb410b81b217a42df85cf09e613ac3c183df021618140fbc7f109ba2a720c1c1b31521042e26884b909a61fc40fb837c81b3042c06c834f0d5d03661ef85e909d61e0c06c87f1021604142df855d09e608bc25181830a3a12943be85cd07a224dc56584e3078a3ee2251c3df0bd213ac3c180d90fe2042c849839d105231fa117c3df0bd213ac3c180d90fe2042c849839d0aba13cc26584b9072a08bc19d85cd233219ec6698cb7198a109436582bb0cca4762117c3df0bd213ac3c180d90fe2042c849839d105213ac6288c111a2e34643b3857d1e81042e1b0822f021619b419c80d9073a13ac3a0883319da3144251884319de12fc675474196722074581466d87be13ac3c185e9020a03643f8810b106e19b2117c3df09d61e0c2f4810501b21fc40858837073a132c25c822f0ab61d4c3a08339020a42445448cee8e830ce45fd422f89d60e741ef85e90f0603643f8810b0aba12e42658105106e16fc5938b2f15a62ce411780e7163a23443af8a8f160508be59391b91671042e1ef85e909d61e0c06c87f1073a16fc2e784f3021618141ca867b045e213c6698cbf097e3fdc662410b89d61e0c1ef85e901b21fc41ce8105099612e41be884e8213466c3a0810b0211213e27583950cf608bc6698843196d0df63d981bb1fde40ac1e981e31d56061c17b837c81b304142f485bf0aba134426b87110e3a46ec18980d9108f16fc2ae82b5055a) (q (ReplayFast.packedGroup 6 0x16fc1a1c3a318f90b0e05f8355000a0cfc1ab82c30e5e1f9456f8c7b029e05d41d18f510ece33d2161c7b306aa00141a5833f01720d5c16185470aba157c1a1814f074641cc68f8d1519ea34744088945208d0d0e1d18b34817f0d54002833f06ae02fc1aa8005067e0d5c6078ae10712154c1a1438995c21cf45714343981e427447c88f115c241c456c40bf808202fc2aa80410b62177447c88f1017e053c8c991850a5a2c141e48bfa817f2b4c05f8ad085873a5c7d18fde8583379c3de8de283ef1a9448741018aaa05d42ec40ed81da316c1d180ed069630e2076c34b07224052072c5970fb1022607280ec808302240108c6b008204020fac3cf0d4904060448021158101061a78040819f17bc15a408986aa0102038c5790b4d01060108071011207d480e80410aaa194a020c5d7008201c41008fef019e02261de807183ea01c42aa901d11f2404c4aa81f718a60e8c038c10100e202240fbc1f707da3fba0fbc0710fbe07d4002833f068501c603881f503ee407447c90130aaa255419f8c5283ef040462441858d4a06ec0c281cf172d01c61d180710202312a0e7c26707f101c61d18071039e0d5c0fb81f50202311c610901d11ea3fe487a8ec70eca27844f286ed0f420d7c47c88f111ee3fb42aa81c90b62008418b90610786037c44c889d112e23cc43c83a5058230f425d86d1187d0b0601082bf0b4107de1ab861e839f0e8c0208101152d01c6038838918b60e8c038c101189204041c88c3880a713cc1604041839e01c402080210fde014a0e7c1cf03ed014e020805283ef01c402080cf804232aa038c10101de01060fb87df0fc6010403880cf03de0d0c1f9902a819f040403881f701131f7c6104071820207dc3f183cd0fbe07bc0d285d70efa3d7c2c588ab073a270c81f86cb019e037c03883890746340c4008d0080e301c44008c9b072232fa038ccc507223272020c4650e7204040fb83cd0fbe07bc5e781a50baa16c42eb84b5058606ec03b902b00e233cc47486cb0a7a010420585c50ade0fec1e58411011233c4324867b0dce2bb422f43fb966e43ec59c43cb87960fec3b390d308322c9a1fdcb25162a2ca21e5cb2f165a2c8439e83fa858707dc3ef873908ca12d41e5856f0d1e2c3c1618d5a8d1f0e2439c456f87462c0a25ac10103ee0f343ef81ef179e175425e84b5037601dc81585370a7a02e42e1868f0ea63f7a25ac4cf08ca1ce425a856f16720e2c586456f83ee1f7c39c85b10ade2c3c16183fb160d15be39c81f70fbe16c42b785db11f223c44148b8b167520a61c587388adf0e2c59344b596060e2c57d44658e7204040fb83cd0fbe07bc0d285d50bae06243be8f5f0b1622ac1ce89c3207e167c06780b9079611942af8915213e4352232c0df0d9616c425985450a8e177447a906f17f22c2c1c88b2e87972c241c58b2a819f40fc020818915960f2c4e180f10b46167c1ce81ef179e175406784cf096615142b78415093a40d434384b508c91fbe2aa901d0ca723e4809865283ef07dc08080ef00420e8c63543bd820203ba0fbc10103de07d40fb83bd203e0fce0b89192877b407447c90130aaa25541c483bd189907de08081f7077a1fa461043bd873a0fcc1c483bc87e70e741f9473982022b5a329c955189d07de0fb915c8833199431d4343a03a23e4809855512aa0e2466f8c2719c107de0f7810103ea155480e88f511f2404c1a181bb078e0e74038901f03c605c406f841912aa311406f8c4b03ee30fa20cd01d11ea31448c98c9503ee322a1a1c1f50bae1fbc1a181010832407447c90130aaa255461c8cd10722336a20cc101186e0e2462641f5820207d456b412398e60fe2080c6530696175c43785eb10d2048c10081008247175c437834b0ca621a409187390f660ce40dd83d309de1062404c3510ff1194e1a580210ca6315a3b5c21f0629194e3b5901d11f2404c47888f511160ce41a88739069620a4329887502f214d43b38cdd101213c40a4872f0cae01bc438487580420e446744829872220a2438c361043e08b4682831490df0d441a591be90d30d441a586528f0b0e94117438d80420e323b5c34b00a50e361c68c568e730d2c0108c6b069600844d74731801e418a368c6d10f820c443c246d18e721cc4368450180ee1dac2f542db8dda0b6a0a9c4fb02a50306010903a804b0094060428f8c22140203fc28f00fd1f1e05c87c68297052c29a46058baa1812400c5ad100121662479104865b0cb447c4855969a0084603484f980600845a448398b26416a1e5c1ef07951ebe00787ae906f2e9c0d98b48894f072466c418f80f223c48449013031e129a419c8df0b0a232210dcbd5158e086c5c0411580f20452414cbd700423442411cd0f00422f5240ecc0500422d2a407c64517991b862da86e0900b1f8408e41918a9e05440c847eb80422d6a3e3cc0100422d1a3dcc6e91bc91ede2f98c8c85b70b6c636479b8b3e2a1a3bfcecf1c2204346ee476b9efa33ca3a9d12b0dcd1d1e3b3891a8e8300845b044498cca01e422447238fce1aca382cdd91da2110476946f78366008459e46e18b7231c2367c02116dd1ace0108b6a8d5f00845b6469f87722cf2238c02115650cc60108b5e865f05d42aa90ce82ab0cbc198415388e205540a98ab28a4b061429246318e4618c2138c27704e1) (ReplayFast.packedGroup 6 0x313c5f1895318d50ea678684411be50e363d787d886bb12cc2ca4283990a3cba113c5d10955086e2498948842b14cc29f81a883df06840fe415b82b61b4a0dfc3cd2289069e05c80ee80e30f4c3e8807082cb00a410a40c9875600841d4406d81fe13541c685d7008201b43eb8165034e17ac0f782490e8e0ebc06441a78cee171c393801682cb0e342eb84d5101103260648f1b04f23c62064c28d050501b616380ff0fae0e34020806d097a2d8a036c21f0416088430781e907ca3d140b284d5071a175c24f87470bfa034411d824f06ba1e7c2678799200e3e2c0648011030e01b42c384350b26168c2c5849c819313541c68041043e082c110860f03d203fc2eb849f0e8e0f947a2816506ba1e643cf90070436093c2678f8b0f0609442fe82e9044e1b4c0df80c90a4e3d9431b86bd034e1bd478e8e9305fe15ca0d3cdf91e5a3a740d38f288d7b3a6c2b943e5841608841f2422784160e3402082210bae13543a383af03761af42c380f30bfa089a10dc21b17911d1e1a387f88e7f01045ad4727a0c23d1417484bd0bf9089e07f87d70f9e082c11383e5824a183a113c227024a3fca1c6c4d30c8d0e1e1c6872683df18b413b40ff8e7e0d2c1f281ef0172082c3078bcf070e002407f473f89aa134c3fa47398ade0aba064c0c903723f6a393c72717320e3c5d6472980420e6c5b6472787360e045ce400596d2047405c839f000909de13b8faa858b09dc8e64075858a01d2007c00f00e90bde17b807486ab09dc1aa4715a1e601d2067c0cf00e9073e0e7807482e305c403a401d803a01d205cc0b900e91b7e3b580748a0309dc28046d184ee221a294c2770a511b1e13b91008a4309dc29046c384ee1de21b0c36100e906fe0df80748d7f211c03a46bd8f8a01d22c5c58b00e9066613b819884df09dc13740d584ee035235dc2771969091e13b82468a8f151c03a46b984ee408235bc277202d1aae13b916e888709dc221469384ee41a2347c27722e10d361a680748cf709dc47f44b5896a01d22e3c2770b8d19de13b8f7c8cbf09dc7b0465384ee3dfa30fc2771f9d183613b8f628bff1ae403a42a5854a01d2110c22100e9089e1138074845709dc115429d853a01d2151c2a300e90a9e153807485430a8403a40d381a601d214fc29f00e90a6614c807485370a6c03a426984d201d2135c26b00e9032e0658074843f087c03a426d84ee09b2166c2cd00e90b2616480748bdf1af403a45d984ee1b1a06dc27701b509ce13b8272856b0ad403a45c58d7e01d2111c22300e916ce35d8074845308a403a42ab855601d2163c2c700e9031e0638074819b033403a426784ce01d228cc8070a310e661cc85b300e9034606880748b4340e43694387800a0e1c1d0839f17390e76706828d1c2d0a0e1418f1481ff02e41ce81bb01fd0df63498418801f003c1be4461801e11822cac00f0b29161e00785868b17003c3b1456f801e40422a3c00f0d6d14d60078b968a5b003c60b4509801e26b227fc00f204d12d60078f2a8907003c7d44481801e1e2a23ac00f0dbd1196007904088bf003c4904419801e1832205d0c1234a1d1a204cbb51b7a2eda1fdc3a5189103b600780ec87f30fe414282931e410fe6787828d1dfd03a63eb80e887e73c4c1468f0487270e841c98bac87d3207435583cf97fa00845a143cd8ee21fe20a2c157028908363be820d04220f540c4833485670acc1e5c02113290ace15989f087931c5409143c79c3e1e643f943c3841e082c2418b3100e90ab615684ff00e90ace1f282b3077b083c108837313d50ace15989e286eb17c4361433f816e1202077c0ef16ad0ace05c838700e90ac628490bc8347068c158807482470acc3a4807481ff0f1c091407581fe2d3c0208bdb169e008460c833f182a2d3c0d58021183201d461487df06ea30aa03acb4f077a2d3c1e18727004201d460c43c3969e008419f8c188783223c3f9432d80f20cb450843bd808203fa0cbc1971ed10e26684802117750df610791a6850f010432340e381c609e4143437786ee0a141498ed486ef3aa41468eb286b30a0478a43579c1a0a14703435595463e7c27f43439eb2212c0e3847506f90d063a883e885ef1fec15a42c58cbe2dfc15a42c38eca1d9c62a4225881209d20fbc38b07462d6a0f0c17920b903b63d98fa906f102e605c80ed069602e40f041f396ce3dac62c41e1a0022d6a0e7c48f0bfd06fe0078358830b2e145c18dbd170d05c60df8019039d053e39488b2803b00740088009003207da05fc5b90f8102e60a783e5017202fc1aa834b067e0d5c3f2818502e22daa0c2ceab06e60ddc2ae8677044a16fc16281bb03e632b40f0901f15ba1ed40c381851fca0bdc110906b0972211a0b8c5bf0aba2dbc5ac8ab30e7e2cf20a7c14f06ae02fc5b5414f817e001419f8b6716b243ec5b6413da25e14d205fc13d06aa00141a5833f01720d5c05f87e507462b8c0a78c8119ee2f940f9901f15ba05c45ec8fe4817f02fc1a18004827b0f941aa813d0fc602fc002833f06ae1fb41d181ab071104f60d580bf058a0d54002834b067e02e41ab82c307460e241128ae3029e32042ae85cf117e13cc67b880d21ae20f43978f791fca16048688013027a220c66784bf097221cc1a043899a42347c67a8b3507821db42ad8f48858702fc00280b90586))) (q (q (ReplayFast.packedGroup 6 0x33cc166843d019d18de04382210ff918ce19c83de87db2a841f6463181721acc3578021072e0d441b0461b817219ba198c3310172317230cc0b923421fe2307c0b90ff1181e03087f0840302e410045198b7a230c46c85188567054415944098172102201cc039007a033a140c0b90501179605c87b30fe5172605c83c68b8f354417d8d5e833b40940ce45b58172313a1c4c0b9174201041c445878e3a068a2b9c0b918d5152e0c08f968a6302e4323452f81721fda1d0c0b916b90e1e05c8386873f069c1cf83a116d914b61a781668a530d3c100417d82fa1b4a291c1ed092e0ab221ac4350a8a01a432a451d8e123a42143c287075d145633884ff07a114461e985868a0f09d423290088963186c5558b9e88c71c2c572440b877e3dec42e43ed8c9e1794258812287d710e4288439d8be609c2139c12d06ed047e2b983b1023d091e06a871d055908e60ff837681ab0cdc05386c707ce035413988d309a202e435d868f0c1a0dbc24a84bb048e118c0ff82391982169a1a5c1fd06ed0cde38e80ce81df1fa41a880ee84e70c941b482ed0c0609ca149d13714210a0e29a8f38850331e40208ba883a300bc14140ff83fa03fc100411f823e07445d641f98bf2181c360820a837b3a541498e8a833319cc31a40ef8a5a03ba071c0190d1e037430681bd0b4d02e61f6819901c6029c1f580b906960cdc0fc850706ed09e613c828b05023b0a0ccc0b907d60a5c1ab819901c70fac07180b883330d2c0cc4297852e3b541458e16852f0a5c1ce42799c1609e4706435986b2102a182c799060a42021f9cf2305260fca283c5f30d55009e013851489f31744283447784ea1bac3d844719aee35d43778d7a887b046406380cd0b0d10ee72b8e5b0dde39620a9c15316c9106655d804116351026632815f80822d720adc15f02b50f4623287d8872700c430c84770d610e2e25c87dd15e90bce3cc87f8856702ec2dd854b0d2e0ffc41942918ea20acc3a5874d0e7210d420c427d8006251a105c20b041e0ab2125c5b51391028e3b280a2845708ac6ab82fb1b0908ae17982f11aa505b6204828b0522360208fc38b07462e62025c2490096093c128811f08760f42025c21f02da092c0258633045609f4279910509ee1d74128824f099e047c266848f19ca18241c987451b62350c6988daf021a1bd433543938b3e1634622836100f61bd41c9416d8496012c27984f9061a05b213ec251049613cc88284cd0496012c319822b104613cc88284cb099e123c12487f906b609f221dc4f310b2092a21bc7bd1a610f461e88d41051a34f21e8c28b052e368a1c9cd41038a35621b5cbcd07360b8205ac0b50da5092e29c8531049e092a13ec2011aee35ac37a8d748497094422d423989e6234c239827d0d0210dc01684231ae209e46b5824d049608e46ba8d2706d6358a13ec39304fa0f421c9c393086f1a0456a8d7687a332ec016435987a20d62205c3d11c6d102669e82851a6d08ae05c834b04550fee76f81a687cf0c5470f81a687a30a2c13c8e328793058482b40e38696038a1c9cd77052635721becbcf08c212021bdc7d9228a1a4a015c4410a4600ac40d416f9e7e05bc29a427d84fa3572136c3c903d90376347869301ba09b21b0d1c116e90cde34681f881c7038c19b828b050a09e4753843d1c150cde761828104fa383421e8ea8833306640048c1c863f1c6c38780ce862713e423040b38166332415641a7834e0fec5ab42b587a633ca13fc27f0a39039e08280e6855712ac5ae420d841a194a116c72b07a1087601b821c8427083c1be41f984e202e20f6cb310555053e195814e832b17242974185815a14a206bc43b0009033e55182b4815316441bd406180c20d3c06b406181ae1f9c3e180210d5e1c8c0cb806116fa0e5c5b98075167e0ee40c2407587264232030c723032a041435780d70ace1f9c26885cf09e616fc0f681b3098a1c4426b871d00ea057c0fc80cf0d7e35e4109863122561c941f380a902fe1514030843700ce04220fcc6c306a901d62df8cd7066e42e47c68aa300e907b62df87230b8e1abc2dc80d70ace07b41cd822d0b02335c39783e70772360c34d81f9059201d2116c1a101ad07e60ca8105019d065e1c286ae819f134426b871d1f1a033a0cac6af00420e5c26e8a8481af00845b683df01ae11c20c9c55d0b7e134426e871109ae1c7418982ad0d7e07e455140d78672035c357855d0b7e1f9c010819716d5035e19c860f0fce008406b8bcb101e2b0c5c7876521821e842ad81790816256c577822d11e2404c446865707363cf418f872f05aa1b7c0a4819500de0d8206bc6af07361f9c3078dbd00422e4c564876d02f244ec4b08891063e0b544ad901312b23d642a785c70f86064c0a486df0e5e135c06b84088c1f00841db833916b1171e01084d116c10e4e1d68dbc81df0e4c077458b929a2db2296c0210a5914fe1e48b308a67155c7b6452d874a0e7c65743d186e20f42280c5011b020a346c34501850a0a4c6d143e59b1a1ef46c7407b8b3a166c03d83e4897b36243de8d86896703dc296440988122ec2255c0210d3e2dba0cbc19716b10f7e1ef839701dd10262048bb88927124c14682931bd5124e6fa82851be10d5e249828b06ad124e1ab82911d510f966d68dab0b4d0df6324837c879b0f4c28043ab98da) (ReplayFast.packedGroup 6 0x3c42f0839b17a2193c02a8b94811b02340c2823984e6033a114c4cf066106fe00f81be830b0ab406780a711a61b1c2e186aa811b033c046818511a50236037828504520d3463a808d09b21e543074185855a033c0538c75050a08a430683870a02033c2658685037608e2046c3870a020ab4067825d19e2023424484cb099e12540c283c70c8e08e2046c2ad019e029c469861f01b61ae408d84d9011a3ce4077434d850a08a406784db099a234a114c3870a020ab406780a718ea0cc422083f90452183434281bb069a134426a8238869b1e5487442298452033a146c3310f6e19941fc412982520dda142cf1f051a0a120dfc1bf078d0a1678f82851e1502be24d83a5015d012e025834c8d5f1bc41c142db96c6008421e40d781ae008416d445b88b60cc215cc61b05720012355ccd720ae08041bb469f883207ba34cc4cd06611a5e308805107062a943e18783094509261248122845709240ab822a864b2fdc1928ead05f63a02185cea905fa0bec1788ed91cfa0c2c7664693819e18a433d460b8e220f1a09ac60b078d042609a81090c351a46028868f8c7e2372340c17f0ad9168626d83308adb14942d043d78ada0f5c2a2467b819e43740f644bf897e0cc232fc8a5217510ae215833084d7197c23b826b198d19de3ee80f08acb0e8c0d345298aca0cc2190c52900422d12036c32100d919c61a880f08643136c00242118422083c35283dd1351009e1908613004d19be3a0836e850f1f9c07840b981720a1a1edc0b907b519b605c8784847302e411c441981721062117c0b9045d0bce05c82f286c302e41b0466b817232ca1e7c0b9079d19a605c884e8bc302e42f041bf817206fa1f4c0b907d10f0605c83c0855702e4155465581722152329c0b9106d129e05c84a68c9f02e440e42db81720b6a207c0b9081d0eee05c83ba875f02e41d74647817219a208fc0b9023d076e05c81da86cf02e41b34139817204e213dc0b904f50a2605c82888c6f02e480c46338172330a318c0b90e310f5e05c83d687b302e41ec46078172476a2f2c0b91941176e05c8b7a8b4702e434841ff817207fa2ccc0b913e5162e05c89ee8b0f02e44e54573817227c20fec0b903f9151e05c8a2a8a7f02e4686452981722ffa288c0b919c513d605c8afc89df02e45d344b581722e2224dc0b91575126605c8bae888702e43f843c781721fd21bdc0b918750dbe05c8c5e86b302e4632435381722b6a1a5c0b917e909be05c8c00845b02e45f141ef81722b3a0b6c0b918d903fe05c821f023d038e19c81a681bb0184367404b8096164c2cf85990b4a038c07f849b0d6a037413781ec81bb1adc1a880b901ba13443f940ff8172038c06e84d10922033c35b87f30172033c1a980ff052d03be05c834a81c702e407140dd81720374071c4d50885037602585a50b4616642cf859301c61ad436c869901ba02e407186b50db2012c2d285a30d321f6c30185f309a206ec1b780ef0d6e0d3c0fe8491052d03be05c80ef0eae0d3c1a540ef81720f9c0f7837681c7012c077849101c503be2d285990b3e164c13740e3891e068a025c0b909a212441bd871301c61adc02580ef0fe61ecc3e8816d06b20ce4143836682db1ecc33d40e389220dec38984d1096a14fc07185e50cf5038e268837b09221c4c25a853f09de069c3ed835b02da32c424c80e3017212d41168e7f078d13be33d83510bc9012e35b804b18ea22021bdc49109a213bc35b804b18ea123424285a70e0e161c07780b90fe61f443e6837a89df02e424880cf05a2110a25accb1019e05b444044a381721fca21ec0b918c1012e279804b1f150bfe21e8eb705fe39ea21ec2fd05f63a22203c71105810eae1a980f0871302e41d5409381260cc21aec4c100d903c635980f08613132c19842df81724794265806c859b02e4303406d81720b345ae82df072201b216fc573059b1abc1c2806c85633704140ce550882395a10cc35f02bf1024010858a80db057c010806d16d9057e0368572815f02e458f406d817201b40578c56823b199415d855700f20c243de88bc815f1fac036c0af00da14c408e866d015e01b4298811d0c6602e4057806d0a62047431880210eb60cc45598b59153e201208ec7dd01e21f8419880b915321d6c1d08adb18ce0e8c54f81a70672313a078c0b918d102be03680d1017202bc32340d181721fac62b406d808203c408e8b5b0172175c03691df0c6101b605c83d30bae06fc36585af00820cc42ed88f520de0344830806d0ff1034605c80df01e61d7c5d1406d81720cc42eb83d3037e0a0403682b70b5e176c47b8f59008202e42038abb06a22dd410c82e10ac20e7c00b8351204a1dc42f583d303761ecc13384ef0c6e0f4c35281bb06ba1442036c0b90b5e176c47d892b0d9615442eb82b119aa1be41c4869b01a201b416380ce823b02e407880410e7e2d7405c80410bae0f4c0df84a30d960cc431891e711f624ac58b811c81e303c405c815e84531ae41bb40f1859a229c05c8021072e0d841cd85d70f660f4c2f580170d4a451403b826909ea1b9416f877b08ca151c11480f10a510b361c280210db61b745ad83d30d4a02e4010839706c20e6c2f5801705be003c11483d30f6613d413385d70a8e10f407880fd000e14a40b740f1859a03c425a80ce887b02e41e981bb0cd2)) (q (ReplayFast.packedGroup 6 0x3ee1c8812881c30604265404180420d64094804101b30e440684095867a03c202bc35b01e1010e1a781a680670e1427340018002010c06c8033051a015c07082970446088404a80fb0656134420f87170e0903ee070800101b200cc1468057012a3b5475c86ed0e2e1a5c7694095852e1bb40868e171c12014429d86af00c21c5c04a40e18e22015a033c4411c29015e021800500ce149c02b4067800a00cc070804280af00cc14680d900860004033825100ad0386128813a80cf09e403340958d2e3852033cec31d7202547064033808604241e181590c5a1c0413b821f04420a7c019877f02b603ec03385290712183a033c0330e021a1c257806717d6038483686e30c9a116a07dc7010c5a123c50f406786e6034403383631acd019e257806702ae006407d415782ae1c0417586d30e5602ac10d8a1e80cf055c009806704e60b920adc1090e0218b413b829f0442087c25784210b9e179c01984af023e2bd4070c7cf0fa603843cd837882b30424257804303460a5c579822117da00cc07640d98476010a02cc48f083d015e08686f31c29010e0848357019e07b405680431542019438a80fd01f23fbc11b85f1019e01dc30580cf0e2212e433d4043821207b412e868b051a010c75c8ea9019e0d5c0008e9902ca3ec41788ed9060a3b32021c10903da0974345828d019e0d5c000810d1c0e3824619886b10be05947d882f11c360c147074001800207b40218dd502120974345828d0c863764067870f000a36d41458dd3063a21744368233009a015c02c82310f3a0aec32b80ad1a4a34a41e181c501e2373c2c78767116e0d4c1d0854d02b61912021c109000207b405680cf1bb236d41458aa100ca0a3438a80f91fde192c6f086f307a900066ec8db50516087c110800104a205c411d8dd48003378c0d18dd9021200043458717051a1bc400240019bc637646da828b0442088c10f8d251bc2184437a8005034e1c1c11d828d1baa190c33f804309f6000415f887d10f224443ff8f8511da0a3c3338af905ae1b5c36a85570eca015c0ca4001851600841cb84a50d5a036448b8ddf10da107c57c84730002000c2f640438cfe1bd400286110516056425286ad1f2a107448b80211bbe21b4021839282b3056420341719bc237646da828b053e375c04e863f051604241e18711000a1bcc14684af00661dfc1b180d1040e097c43b83170ffe05c457c804d0da603ee5e780fa863b0c747d882f11bce0c146ed41c59b6a071412e8dd30cae0bec1b0835106720d3c07884b50b1e126a274c2ff02823b7a273c3910741139612780ce89c7128c270c351034d13768cc80d082df00840b78b6e89b71c5c00244d9814e2efa1eec45700090f56388800486e70f741b980d083cb06241ea88ab095e079226bc4d100091356249800489a71da407544cf8fce0012266c62f0839132e1d1854489931f6c00244c785920012082c1051141130e08284e28983041427044b7820a13a2210c1050841129e08284e481f7041407d40fd820a03f20ffc10503fd08060828200845308a430d442f885e186a249c5a10c35117e26a861a88b3134c30d44578992186a22ac4c70c35046e08d861a824b049430d412d825a186a099c1330c35046608c861a825f04bc30d443989ba186a090c1210c3504c6098861a825704ac30d4087810e186a0f8c1f10c350b1e163861a8103020430d4117822e186a079c0f30c35031e063861a819b033430d41e983d2186a168c2d10c350f6e2dc912087af0f6c1eb4367841e141a166c249034501ee2c6807a82df0b3425140b981720d9a076c20f02dd038635280ec80830104070422b85de08aa117c045045d108621c84e6883710e420d441d88721082208c43908390cc6208833088a712dc198445189820cc2227c4530661113622a8330881b1034198442f89860cc2216c44f066110a62268330811f023c19844198cea0cc21fcc45906610fce22883308797115c19843a58abe0cc21d1c42f06610e762168330871315a419841ef89ea008455b406d80da07ba1b5c51100422e32197c5470042268a194c5870042263a17bc58b0042264a162c3cb0ae505ee2cc8021132d01c62e98070829b0b1417b414b9fc2155421440e186520d3c010836b071208b42cc858b0b6a0d7c1a980e101e21f6c43440e18bae407447c901311e223d4445832f02f616c409b84a7029a186c070814a86f70d44307436b80420dac19c837a870f008411643778dda183a1b5c3a302510d5629c9124866b0cd419d82ea869b19e4198434b8662136430d432b89ae0cc2048c0910c350ca62b28128857343ec2da428d851a3b5a06bc0d700090a366f2810d1c310a1617f81a684e70cac19441d38e1a00120dec1d3037909c64288418848f374c2208eae8473123c5d9422f89223e620dec1d503ae117a0c2c53d0f0105a61a88168825308bc5b640ef82ea063425385710c35036e7128dfd1622387206ac56b066102365a08021069501b60108ab08097033c156804b0926029c09486d080970ab406780a700da011406d8355009600141a880f1099e0ab406780a7051a09c2036c351011a0fcc14282ad019e029c0368d7904721b1c12382b9037a13f4336836a80db0234156860f01aa128c15680cf014e0e7404683871e8e1bb41f9820b0a1201b407787c90cda) (ReplayFast.packedGroup 6 0x107c2fa85f1215a01640628041051606fc1688457019e05dc095825d0166176c19388b281670a2c168825d0092107c2fc8283055a033c05b80b30be2104428584f307d604a41fe8c23032201ac03485450ec2067c078855703c223348ee88f7118a1ef423e866e837f0b1c067812b04ba183c0cfc35b06a20d1c0cf413f87d6012402c80c500820a2c2488485039e0b1c38e8123041e10842e8813f01da0a0c189801e827f10842e88123027e12bc07c8013037e13cc2969098827f1744091813f184642641aa8351078104fe76f837b034d0316145804900b2010406282e10922048c10782750dd617cc34a841d09e60bac2108f55027e441c369846108650bae02480c505d30164172c71d014d0b8625b841f177e2fbc13640a78516073c05340c58092016414580c5092204bc20f8bef0559064639883fa818b012402c828b00e90166315805880830104002871d0082001421c84d105161c44053c0cf055a011426c404182520ff40538041091e124422c84b90516048c06287bf0f7a0adc0c880f1022a0b5e1cb84e083231bb41fe8665133e3f0c49486fb0d96035c08a838501a2099c134919905ae0dac0c883b50642104c1b342d78cca109c299876703290b3e3a884cc818b1bb4062866501e21f7406b86e90bd23bca164c0ad04f3016c07e40c5856e1bf449788c104f201e408a83970086063a020c2c9008218bc20d872f009204a41fe81590e6603c44cf88c712a21dbc3374041814e0b24024800b056e0a2c2c0841b018a17d416781a71c3e01041748665068e03c2167c12906a20ce407885570cca19bc353903d1fb21d9c0c942c98252107c208862f0b7e15748028115072e069c0b082c90672063c0ca8a9f0ce10b2616380a78dda0a2c0e782bf0c56189c06782ad008a029c5df8455056604ac12e90a302750afe20f80450cf50ae6353866e856704b409982ab819e18ac33d429f805e472c06141db872e076a147c2b90a6107de09481a70c0e07da0dec1ff0baa06f42d3415982b2069a146c39708110a2e10f815a815302a4068428787a6034213fc5eb078d005e00b80d082df05bc08a424b85a20012103c0f1025218f4103824a806700cc0944279888e147c2254277825209be01980d084cb15bc232844284bf1ecc1e3424d8e3a001211dc703000908ce01881ac8463006c07e402180423262108c0210421074601081d082a700840a94221804209fa103c0210bc1039e01080e683e3008415541e18042194a0e6c0210bd9071e0108512838b00842074025804200920e1c021080906be01083ae835b00847d741ab80420e9a061c021018506560108b58832700845c7419180422f020c7c021156505d60108b6e82e3008459e4135826a183a0b6c2c902cb088c0674159804205620adc02102520d840acc397074103ee01080fa82af08045fb41518402000208ac021074103ee15d83a08147008427782e10146126206cc021049a14745f680e7087502ee1ce8596810b0da47f94075858e033a020ce8f1d460bec788402182521594336834f02ae02140c680d908e6054407d802100ea08b40a8808501b202ec2dd8041035605d408a8733029221047e54115810a01042df855d01b20544159807902b2056c00280bb08e603c40c7884d105e087c82f811502920adc1328cd70732011420f415b8082008426281930a7d0566239808500ea0104010849f1056130c0c9826e82a30104042807501b212fc010832b000a08b47fb82da827b215c46340d98082008409e808501b23ed4020802105b612e41b7413d86120dba086c3510885036603a8386810b04a4020845900420dbc02084390696115400286a70b7a01d40208021045a0b6c042845d084e1f74078903d0aae19947d2863d11761b2c2df83fd0792335c6bc835302921cbc1c880d1233242dc2da407580ea01040f8845908720d2c22a8005008200841b782db010a1f7407881291f4a1b2c03b80d8810b0b6c002802102da070c0944075827a00841b7807502a2043404281290c8a0104010816d059e12fc16d4151821a04f4322812901b201042df84f30bd21812086c13d0cde021403a8339004205640bd858b0b6a05e4086816d0eda04a42e5854f02a202ec2db84ed0d4e1e8447087370e86056c2c281ad035e14648c48ff911ca231c885864120261b34458819082b71e842e5854f0b6e13b40e38343109220fc4ac88350b1206441fa910a821b01043ee80f1231604a2042c13d069e021407dc02106a618f4159836e810b0214397813d069e0ce4020855d0b7e40146bc814907fa00841a985b506de05e488181cc810b021407d80d0810b04f41a78075067206ec042802106de01042df855d0dda173c09488030d4e043402087510bd23bd2042c13d069e0ce4042802106a618f40a8802106a616d431e807903c104f61a8813d02b5043608680f082b70c240204159869e055e0108352827b03c403a834f067204360108353153e16d203ac005008204340c980210c7a0a1c020802102521f841c8816d00ea0342086c041000a134419c8021021a03c40ab81590b0235e40a483fd06a60dbc09e85b482b3010426883bb06721cbc02085bf0aba1344262802106a60dbc2da82db02f202ec22e876710ae3d44463847a82af03c419c80210c8a0d4c2da817914fe04a2086c4cf0081)))) (q (q (ReplayFast.packedGroup 6 0x1425f8309008a008c03d85e901561ba409482b9022a0e5c2f1851d034e029c7718339009102ae020800b0656113c011807b0bd20d2c25f83090bc604540948005072e069c08680a717da039c21d40a7938a09da03dc00b0bd2045431580230082002c19583090b9e122c360868900f6178c2d340a5870a021603b80d080f718ac020800b06560c24360867d218a04a4022829b054e008c1a584bf0b9e113c214844d07e60a2c03d8bed015607740dd837304e60bb203dc38501a206ec0738e571b82393c6fd8e4b077e027405e40238082002c1a584bf0a7a13cc2cf80230472001c00480fd0bd2077c0738d46804704a400580410656167c27b84f3069612fc184844f089a0a2c05287dd014e0dd47cc822f0eaa001c0048023024612f403d80fd214602141f28691086d029e00285e908e102962f480d70dd235ea022c04100160cac1a5830907e60a2c053862b0b9e19ec0228423177e02942df88028017002c02bc0570a620d140ca834f0ece069c8698128809303040b8400b822a01241458041089a113c00580a7016202cc298820108520fcc0c790bb11f2404c07b81330172065479f8cf3076e150c0bb81752012048c093840d01d904ce19c8fef076103de298818f0aaa12ac0b885d3018241cc19c814902a6069c0ab84f304e503be7f780d0816708fc1008ebb1bba3b842058eac816314c41d680490016029c15b81150cbe063a042cd411a5e041c6a7400b816601040428451091e18ac214800b09e602c428683f70d0e1a242368183026902c602083f3089a0124247808508a2002c19882c509e602c4059862b08520a2c07b80ef06fa0d3c0a8829b143616541a885a281df13cc2e881a705fe143c07740f784020d6c335867a8017010404284510ba2123c315804908520a2c11c8505001603dc1008345069e0d6c0d381330a5e387c7e6819c81ef123c282862b051603dc0d382ff0267062c1fb40f78082021422882f3016201042268049091e14141a781510516031433540b38082021422885d1091e18ac0248429089a0a2c0ff80b1000203dc11c8007001203e405983f681ef07fc21483f3026603dc0d382f305fd04ce27981ff091e3d7428780ef01ef0d4433540ef834e13a476f8263029e066a058c085091e18ac0248041089e10a422683f30516011411782a709e602c2059c68708d902ae0558013036e03e2058c5d104ba05dc5df8155002211bc2184085891e012438884a680eb0eac0d340498082012424982f28093010402483510926183a024c04105160b1c0248493045210a40d382ab05fe069c76f804521323eec0a7835b0c66066a02cc0d71b4901260208493051608a41594041851600fc0208133039e0acc145803f008204b4099804880830a2c02c81cf008200fc100835b0cd5016602c8041096e106c2d982e480b301041458059008a105425b871d00910166020805905d212da02cc059014e00fc020828b092212342428123041e13cc10081ff02fe02140588075037a1c741a781a5078d01d60ff80110dd601d2058c5d5003e43b2042c20f040213cc0ff85d5015a075411285a718461ecc0a384630da601d638e80f6807f0a2c09f8075027e0a2c0428045007e0b44024c711019d00fe14580b1010a011409f831f007e001c0598049008213042e880ef0e3a033c084815104ba18ac86d8fff02fe106c7f7856302d503be07c871d0211021609f80b1010a03c4059804900820a2c02c82e5083e18bc1f3841109e642b402c820f07fa0b4422b80cf016e05dc095825d064e0ccc24080ef0ac608548a18f250a961b4a077c1e1028642d447b88c5028a015407781ee828b0f3c19085ad1e9d050e298822d01de0d4a058c0b300820a2c0a28045024609b4058408581660a2c0428145008a09b40a1414580b20ab4091812f09222efa0a1c08500820a2c0228123016307b424784b7058d02160248041051602c40a18191033e18bc20f841b00161d443a587db034e05141b88a25010a07c4192419f80920a2c062419182860a2c03a414380920a2c0a18191082e10540628351034e24945fb419182860114020828b096e0b1c067862b057d05162e481a70ea20c520a1c20f01660a2c02480b1028a1b4c13484e102861e6470f41438b8e0bfc0a18291099905160a282dd034e1e64274414597ee069c1678314816302cc02480b1001609d42f9841f083a306c08f40b181660a2c0588045028a436c19b4145816202cc02480410516064416384b7084212342428417082a174413a86030d2a05141a8875c828b0d440d381451c3d064602280b30516436c06740b181660a2c05881cf17e102c60588579032102c602080b30e3a083c36981c10a6a02c416380f7896e108407b8432832302cc024828b0322069c115824d00821bb416384b7084209d424686951ea9064663a82cf062a0cf47ad855905da169c2fa848d083d02ce059813f80920104307828b0f3203161a882848167002409f40758e3a073a024c0c501660a2c024805900ea1244091826707d6052402083fd032204a406881f3023e0e14509854911f218f4154851706a506461458075058e073a03ac0c50166012402c8041051604fc25b80c700e904fe02c828b05d2031c16880ce818b0124246850f082102ce0248059008204fc05980a70e3a12da059c049027e) (q (ReplayFast.packedGroup 6 0xb407c805b0002006c03d800b001a008c01e85d1097612b425780b5001203e403180150ca220e402987930026001c1e3860f0f3204d402c81670189005600a85ff0c1e09943cc82af06b61a84062402d802212ec002802300f6002c00c801b005a0a6c02080351c0e37ec70580a11c12090412180671b6900d605a8473006201147538e4b0182027412080c3006a3a92022c0310c42080c11088651c9e209407b4041816a11cc72a8e131d5e3b2408382211bbe198412c8ee4805b004425d80190036008c006807b001611cc3288839197a01040168e551dce3abc04c829f052901060948e170f7a0bcc70d402d80620044233807b001612742d484bb016a001407d81290046003423983c70c1e00b4061809b0132027c6a48d451cb21eec3de88e71cba20b43ca8281022500b61f88821104e3e041018eb301821a8c34e825904823ac4752865b0dde08143418eb50e3e11d200dc07b00160a9414c8651107200b200cc0b5000a03ec011807b001611cc0008ed11c1a39440188099018620847c08203049e3aa2008c03d0046003403d800b016a11cc5f680e7084239546fd85ef0e3a1c1c38b8031019e39640008e511cb6395c03f81cd047a245c0018e4d10da2dda004c03d00f602d400880090032006c235804517da010413b404580360024008800d00f612ec13b848304ce097c016c4bb0ba20114124802300f6002c23982a5043634d46b8802d021a3572022c0b5000a03ec011800d1ad6068c1e387b3043500f601e802300f602cc04780ff004600f4059808f01a2079405a8453039204a4006808301be07cc1c280450b6a10fc34f408380f6002c00680b5007a12ec00280fb004602cc047808b125620c406880ab0106114c09484730226044403c80e1107202ec1c2827081c31a6c14d86fd0882198412382211d9102ee01e84af095a008c059808f0976003403d800b0ca220e43c980530c1e1e6409a8771018a0f5c0b440b3807a12ec00683c681570954041408b825223ec7cd8530810702d401e84bb08a6008c006807b00020f1c041808b011f0ad42578076811703fc0a640838022002407a81b910a2041201ec023001a01ec00580b508e600f4002842101f6020c1e18d6b00020f1c7688e0d07f2023c1e5842d0c1e3b4c3b886150b2a025c0e14083807a003413b827f016a0034011803d010609dc0568039078d020e12a80b5001a008c01e8421025201ec00580831e7209ba041c5370a82095c22d403d804601ec00580b50d3217bc41c871d019e068c00082c9007a21440ef8187020901ce094834f02b101663ea828909f101160bf8f39069e047a01cd02b056a018c07e402b80f6002c05a847317da039c72582cb1ca9008e0068023078e01ec00680b503fe17bc38e80cf043e069c1468128804702d400681ff004600ac01c87070dca057a01cc0b5040207fc01c85a50fa2079a01cc0b50402108406a81ff02fe175403d800b0c1e1dc401c859f1072075c2a285ff026a0e743734039825202d40ff82010156079a015c023016a00340ff80b3097602d410081ff02fe06140f385a5026a0a243e982268047003405a820103fe05fc09c81d5004612ec23384ad095e04d42c8859d05123d32011c0b5001a07fc09c807b0016016401185ef0e3a1c1c328812903460f44134802b01a1008e0068139016a08040ff817f0baa01ec005842100461ecc00e85eb01fa00e413486588047003405a82010842035402c813903fe05fc2ea807b0016011431b826b0072006416680230bfa2a8419a403981aa02d402c80fd00720e8c0724059802a08c2022c00d016a080421080d503fe075409c817f0baa01ec00580450046194409a40238bfe04d413280bb004501160d780d100f6002c3e787d30bfa2bcc01c801905da0b3410d802d06ca36a201cc0d5016a03f413c83a301c2116c2c6859b05a61272015c385081100362f4800d003f0c2405a807300f2134400284b900f6002c2398115003e035c374803900563ba201cc11501f604a437d892702ea45540c783450329007e3ee80f103660b7c0b8400d801a134425c8309016a00e400f87dd02521e94324825702122fb40528114803f134425c801e80730034268800509720c246f0866501e21f7400fc0d70f71003612d84d1007201ec2ff80b50612020c0068265000a03ec24384b904aa007c6d0866501e21f741c58058803f134400280b501f6179c2f484b9061217042e78045001200f413c814d0a46007c67980e71cd6399c332867703e1020e2688005016a03ec2f484b90106022c093825304b2148c1e182c90d02039c728412784aa134400280b501f617a425c8309024e199407887dd0716035c76b412789a2001405a80fb1da500e601c85670b8201ec005849d229a20e426884b90b9e02d42f4808b0106166c002827910a2049c57a86010fa605f4254412781ce09e4093843a80730c2405a800d0b8201ec005849d08d2166c26885cf0bce099402282550071049e1298259019d003600a800d02090436310822081ef026406140ed9b8e39a42208e6a8183374c72581071c0d02f62f4860a816b116422f837b02b502ce1e9815e81630e5c10f81a681570f4c13740a784d2034203dc1290736045202ec26701a101061338040808b01740824041890602d2011c4650719002e020800b0656) (ReplayFast.packedGroup 6 0x11fc1f883ff004e04ac02a805302fe065c033405589aa045450888f511ee23142d680331e9e1174213906f0942100c20083f1002e154409481751ff20ee487c90c11e8640b407881b10ed20d2419780ea80a70004125869b0416045400883290caa1f1c1f48f250ac6033406386d3030206a40b081a700a603c41cb87650f1a1cd48b64053822a0d243ba81288067004412580b7004f0244084401785263cd2008c11500d203c402d8027002207a400b81f11d8e04a2013c175002f000400881e900b601a407885530bae00cc0b8866f00aa16b40ca85dd0676043426e88f9034e04a416d86cb11e2072c8194011800219bc00b805b0bae07f40088033142223d483780271e6a44fc06f86cb016605d2013c05b0bae005c0fe8175020e0b6a00bc05b00d203c400b80110eca01b469f8a1111f2404c47a888b0eca063c0ca81b502f20edc17c865c802f0004008803300b6175c0fe805901be03cc3378a1111ea41bc79a82da802300cc02d85d703fa01a400b8059023200442514017800219bc02d806901e2014c2a985ad02e623d447c888b11e2404c02d85d703fa00cc0c78175032a005c3b38179026e14ac85284f105aa009a029c05b00d21f0c2eb84a28023036400b84dd00a6004400f8127017501a6034818f02521e0c1cb807480db00043374069800219bc02d84c900d20184019805b0bae06340fe805901e60b6a030c1291fc223d47fc806080d3016c2eb81291fc223d47fc906f006606340fe84c909aa3cd406f805900c306547b4817480bf037408a405b822a0136298806102ea00ac298403580f60a2a009c7d7000d00261a981b300d9000600280f100e6000426b8309016a03ec00486cb162e24bc42288c10892063a004c0b5000212e418484d700e6001400480f1025217a408a818f023a210c0528320800b0d440ad4001800a0ddc1ad80d100260d040d38001029204a41cb853106a616bc2ef855511f2404c8d783470b69004e000835b02d100361d1845a8003001405a8001001a0802000c013016a000403d8005092a034401a83771a660d4409481a701f6076c73e403585460ddc07480c480270014006c35b06ed00160948035034e0014006834506b603c4009835b015a016c251401383c20a3c87d8322801b001401a800100f6131c244849501a202d40ff80130a4617540d3834506b6068482b87591c3e40942d5811104f6008c0db800d034a1ddc03887d88027000403d80b503fe001401a81a702521254068829d06b6068407890570e7a0e5c05680a101450016000807b006a069c00280d3016a08040268105002608d4127815705fe3efc1a381f6809b000403d80b5040200d40d380050252125c239804d053a136c0118397015a0d4c03c8dd71bc237946f182610d920c42026c07b016a080401a81a7000a04a423983970a620d4c03c8f31065a0c646e940358002125c03d84c70416001401a80d30196034405a821f069e013426d805f0da603f4100852501ce0ac202fc25d0402019403482b101ce0864033404d800201ec05a834f0402034c24b84c7043e0bbc0028473020a017c026825b06a203c427180230f8605340a281471dde3af41c18eec828f00dc33181470d1e3ae20a6ceb31d6a0e0c7524147806e080c34788671d823afc4058ca4828b000424b807b01a202d423982011dce008c258867f1dd1034603d800a807300e40684143856a034209fc6ed096d04e637684de826b1bb425340d78dda035a099c6ed0f49001634c8004824f05b400241238872001208fc6ed0d25037606e800482271bb433d411198460342086c61901a1041e1ae800481730d7c05c40ff8a2a001207cc6ed07d903de1af847681eb1bb40fc40e98dda0bca030c0610009039637685d881c31bb407440d983ea0342007c00f01a1007600e80d081870f3406840c18dda15da05dc1fb000902ce37280d0815b0d7c08f40ab8dda0e62050c5eb01a1027e4e280d0813b1bb42fd409b997a0342047c3c501a1022e37690c481071bb4850407f89fe001203bcf4701a1019e79c80d080c71bb4362405ba126034202cd06101a1014e10680d0808b413c06840418dda428a01ec35f0dd500d625d8004805b1ecc068402b8fc20012011c7070009007e37f800480371b74002401986be09d200ac36901a1004617180d0801b0d7c17340098dda110a003c6ed078d0006006807b00021714004807b0002002c2e28007002a02d400c8011015a0a6400d8199003d006e05a807b0002171400380150022006c00fc60f088612e42f4807717d9006e03d8001016a002c2e28007002a00642f280110f261e5c3c88a8701fa03e425c9009078d00662e28164802b12bc1ba40118be6331c004c2230245001e00485e900f600042e28007019e002c33587990331003603d80010b8a001c19b400980f600042e28007019e1c74094807b0002171400380cf0016002400686350cd61d3c0ac400d8ce618c2004c07b0002171400380cf001218940948259003e0b02004c11500f6002c00085c50b82453425c8309000e033c15b81230f2620e405a85cf000a0dd4112843b01ce3c240f18fef031e0eb442d8194800f000403d8222800301ec00580b5001a008c01e80010d32114c0028bed04ee00641e387b300560a9414c80d910720de2000c2770022002401e8023016a))) (q (q (ReplayFast.packedGroup 6 0x9408480310006027c2f4800708820efc7018e7310c6074417e8895012e00f40d583e1001239ba003c08305360a840128109001600642f48053013e00fc00980310c2e36cc6e6830703a20bf44318097112a02f400487d301ee37241f081aa8007020c1508019007e004c00580250062185c2178041000e36cc6e2802f03a2000c34740078c2e0efc01488651032001c03e80511bfd00c632b8dcb1ce22a54702827d038d009604180530536195c012808300a60a6c12e810f00ca018c11b84dd068e05ba011c07f004d004e01181310d1a004c0298eaf0072008c098801901060a84029803b1d4a00c4703403b80a6008c09881211c9500e61228023803200fc04182a100a60a6c32b802300160ea40128039008201d424f803b0882146c7118e63035a026402780888077370c6f78db70fae08cc6f6882507c2011a01cc65704b90096550825c8047006401f80830542014c32b800b085e008c01280410072370c6f78db71bd200c6018803b035900e632b851b007237f472f82d91cc500e60f58813102a21b440f81ad01b5009601f8f0d1be63994714803103d61e3c0d640238106014c14d812504ba025475a401981060a84029829b0cae00640058efd004637ac220842f004a049412e80950206043c01c8f02804b020c0058efd1bd611047108e61004a208440b8e268047020c14d801900a604c4754401981060a8400c829b004636e40988e0c8047020c14d80190542002c71c8441128e013c70081251c1900660418023012e0062011c61703a10066041829b0016026400c8e69024a3b4200cc0990006195c041829b0046002c00c844101da04946ec40198106014c346829b085e251c6e3812504ba010408180191bee00e604280a28047185c041801701060a6c09081311ca1005e04c81d0802718ac013400789d60742000c12900020e5c0214001831e001c09483df0252004c19c8129070a04a4000801701e2007c2948657007206541d9805709e616fc42b88a3125201c401183ad0d960ef4036804902ea16e40268067011e02cc39784b280af000400b801f0a52195c03c804d0e761822026d0a51eea24e449d806f118a3fb43e0857b0afe042c212806d08b60ff40264017800200e40c78129000e03c42ad83df0026005c02d89290ece23c48d9878702921cbc39d83390b02064a009c02b00d9001e16b81288003000402b820080031ca401c80a50002002c215800701aa024c1a7834508b6069c12b82510615001e29880010e52002c00980f1069a0294215838908b601bc0038171025216bc080818e80271e0c00e4007800e065c10080a5028612bc042400980260022000c001027e0022055c009000204e2052c009000204d2051c0d7001102860998008813f0024000811e813b00240008112812b03e400440918012000407a408d81d20022045c0010a41020e00080e5001101fe070800880f30004370407581820022039c009000202aa038c3e3001101a681e800880cf000404f40638012000404e40618002022c004405f8002020c004405b9fb2002202cc13b00110156004800116e1014e004800100c501363b7800880830104004403f8de6002201cc2bb001100ce354800880571a9c004402780020fda011c6f90011007e3328008803b0ddc004401b80020dba003c0070011005e37e800880230004394836e801304540268001002204a4004866f0c3a05d2008c19502520f7c04a8011128623f482a806c8023154c004801705861e243c68613003e1c84104806d004616b482a88f51ff21ca4008801b032a05ec1db836d1ed247243d580c90c72454a00bc01d002d008e00487ad02e9007e00b8009003a01b42d68011058618ec309806d20aa23d47fc888b0b5a154c0ca817b05ee0edc1b6831b072a1f2c3d587a912150076071801b8e7a04a200bc553001245b40ba401182ea002608a812907be0d3c01580110012080400b8009010a006c0618287005a007401c401780560864008c11509921bdc0784009822a00441258017004601bc00f802b099203c409481e103660244004814b07aa04ac04680cf052e087c0fb401f803e005c0158218803f008c00b80110496050c0428117003e1392011c4d5022a1ca40198017022a009c008812307aa008c2648ee701e204a43de838503661374042866921de0232019c011007d009e1fe81150e52005c008824b004e0eb4108803304a201fc01581d304760ab407f88530172029a019c3e10e09009e0088115002e00cc22080271bb900ce0088115002e136c7708027899203c409481b3070a0a1c0b84017802e017c2984017800219bc1ee82db022a00441258027002e037c01983c30212014c0c78087010215b40c4806080a7005c06f824b002200cc26a810900de154450888f92112111420183f120fa1854213845d11ea41bc2508ff91ef2009c02981148067005c013845d0b5a045405b84d51422109c47a88f71ef241bc7fc88c509423d3c1f88401080600cc029c4ab02ea063c0b882f70aea24fc2694033849611742d680b700220454013801701be135450888f7118a11fc34d820b031e00cc07780608067004408a8381019a031c240853507b20ce41bf4027804e037c00bc01709a9009e22e85ad022a004412584d50aa2284421388f511ee23e48378ff9118a23c425080331e9e) (ReplayFast.packedGroup 5 0x15742df83fd05160cfc0394005800a0bbc0018129003600ac2dc80f100f6000432b800d0c7a0714103854d0f0e24ec7ac8fed0a06004c3e081ab0f46224c7c08885043a425478983011e4d001603d80168003000c094800d00020ff400285cf000e00241cf8729071e0d44103816f0b0215742df802d061a022c2fb400980160002003c0010016001400083fd02520e7c394803300220d4419c834f0b7203c42da80af003e1d9c29483ef0c7a16fc25f843d08ba04f423c4005803a00041a8839f0015000608a8129000a0b5c036812901e201a40004005800a00343048d7910760072002c00d0006001431a812907360e5c1c281a70606182463a84f31af205740b1801d0ac2400c2c8859301520114396809b001e01743b986d3001210d2002c129073602c2001c0830516000c041800a8007001c0018061000a0064094800301e21cec0068025003900661a88347034e3a3c17e82f511663c1a002c00501e2007c08a800180020072003c00700c6188c3ce80a10041000e00c80030c46094412b809c8007001c08a8019025200340018397034e0d44778801c8007020c1638129000602c40f64019803223dc011806d20aa14c2011c06d001a008c05b869b142a020c00580259af21822011c115000300041a54019816e1a6c09483db00d900363978799001a195c09480f10f0e24ec00c8251013e02dc036802b07b500861a5801c8033095c006c12902b200643cc8007061e0ce401082c7004618a402f8063004e0154095811b0016097400b823700d611b405583a50019008e00c80070f320c3c01082c7055a04ac096825d003a115402080588043020c097804a80331e64078800702b60c3c04f82c7010617dc046801f0695005e00581d880271e9c1c2801b005602fa003c0010229000e00180130032020c15080530536027c003800b0041001e0418617002e00fc72282fd000d0086041829b00a60a8404f80130c2e006400180170d1a0094014820310ba217c436887b162200840118e2c8053390471785cd1f610096041829b00a60a8404f80130c2e00640018017008201d421787d7004a38f47208021123e3ec2012c617002e080c220885f10f600846dd81311c2100861f082bc800f020c30b821710ca2064010803f001638fc01b8007026215f46df4007807e3862001c019007e000c09081311cb6000c041829b0032004c04380810262048415080530d1a083c003805d0da6185c041809f004a218404181ab07c2009c03f8e52804b0bec17882fd1c92050473640078006004c30b81310242020c1508dfb03a2025c01e40038106002c00c80130c2e00fc15080530536)) (q (ReplayFast.packedGroup 2 0xab400080070012084a003c1290002001c004c06d0c1201a420c40078252000c1c284dd005a0e5c0d3800d00f60ab4053809107a2005418a8149032a473c304400581e201ec0008657000604a4006801b005616e400281a70e7a1e1c49d88c51eb23fb43e08583000e18f42a6850305f6094478940079af2) (ReplayFast.packedGroup 1 0xc12b8000800700043ce801d00f60034001800b1af1000e00280f1006a05bc0948003070a0e5c0d3800d00ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25714 : (runProg 6 (evenMask 217) (s25714,get4 s25714 0) p25714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 15] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h104 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z829 u78 78),(R (R Z4408 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1743,Z5271,Z1743,Z1743⟩,⟨(R u113 Z2514 113),Z6889,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3553,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u30 Z1103 30),(R Z4749 u126 126),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1968,(R (R (R Z5584 u23 23) u87 87) u126 126),Z1968,Z1968⟩,⟨(R u49 Z2687 49),(R Z7180 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3764,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1335 92),Z4999,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2177,(R Z5730 u126 126),Z2177,Z2177⟩,⟨(R u104 Z2869 104),Z7430,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u107 Z547 107),Z4084,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1521 30),(R Z5123 u78 78),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2308 45),Z6302,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z921 84),Z4460,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1781,(R (R Z5425 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z6934,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1131,Z4829,Z1131,Z1131⟩,⟨(R Z2017 u40 40),Z5605,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2742,Z7276,Z2742,Z2742⟩⟩,⟨⟨(R u104 Z386 104),Z3818,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1384 u28 28),Z5022,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2213 43),(R Z5868 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),Z7678,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4140 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u30 Z1537 30),(R Z5149 u78 78),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2325 109),Z6474,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z4536,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1853,(R (R Z5515 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u49 Z2587 49),Z7020,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z268,Z3658,Z268,Z268⟩,⟨(R (R Z1224 u20 20) u23 23),(R Z4914 u78 78),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u104 Z2081 104),Z5631,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2781 u126 126),(R Z7317 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3862,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1445 92),(R Z5061 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2239 107),Z6086,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2962⟩,⟨⟨(R Z665 u78 78),(R (R Z4200 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1591,(R Z5172 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2357 109),(R Z6732 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1064 u23 23),Z4620,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1899 45),(R (R Z5544 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2640,Z7070,Z2640,Z2640⟩⟩,⟨⟨Z302,Z3713,Z302,Z302⟩,⟨Z1292,(R (R Z4976 u23 23) u87 87),Z1292,Z1292⟩,⟨(R u104 Z2097 104),(R Z5661 u126 126),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2830,(R Z7372 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨(R u30 Z1467 30),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2271 107),(R Z6237 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2999⟩,⟨⟨Z773,(R (R Z4369 u23 23) u87 87),Z773,Z773⟩,⟨(R u30 Z1627 30),(R (R Z5224 u23 23) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6774 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4415 u23 23) u87 87) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R Z5283 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6918 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,Z3560,Z180,Z180⟩,⟨Z1108,(R Z4759 u78 78),Z1108,Z1108⟩,⟨(R u104 Z1973 104),Z5590,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u113 Z2712 113),(R Z7186 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z356,Z3773,Z356,Z356⟩,⟨Z1342,Z5004,Z1342,Z1342⟩,⟨Z2193,Z5763,Z2193,Z2193⟩,⟨(R u128 Z2875 128),Z7442,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4108,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1525 30),(R Z5128 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2312 45),Z6342,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z4468,Z927,Z927⟩,⟨Z1807,(R (R (R Z5429 u23 23) u87 87) u126 126),Z1807,Z1807⟩,⟨(R u113 Z2553 113),Z6943,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z4836 u126 126),Z1140,Z1140⟩,⟨(R u104 Z2026 104),Z5609,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2749,(R Z7295 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z390,Z3828,Z390,Z390⟩,⟨(R u92 Z1389 92),Z5033,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2222 43),(R Z5967 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),Z7799,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z613,(R Z4146 u78 78),Z613,Z613⟩,⟨(R u30 Z1541 30),(R Z5153 u78 78),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨Z2329,Z6502,Z2329,Z2329⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1026 84) 92),Z4556,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R Z1862 u40 40),(R (R (R Z5519 u23 23) u87 87) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2602 113),Z7051,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z3675,Z277,Z277⟩,⟨(R u84 Z1240 84),(R Z4918 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u104 Z2085 104),Z5638,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R Z2786 u126 126),(R Z7325 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨(R u92 Z1449 92),(R Z5068 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2243 43),(R Z6107 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2971⟩,⟨⟨Z724,Z4208,Z724,Z724⟩,⟨Z1602,(R Z5179 u78 78),Z1602,Z1602⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6740,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1077,Z4648,Z1077,Z1077⟩,⟨(R u109 Z1924 109),(R (R Z5548 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2651 u20 20),Z7111,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z315,Z3719,Z315,Z315⟩,⟨Z1304,Z4982,Z1304,Z1304⟩,⟨(R u104 Z2101 104),(R Z5670 u126 126),(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R Z2837 u87 87),(R Z7380 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z508 u78 78),(R Z3979 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1503,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1503,Z1503⟩,⟨(R u107 Z2276 107),(R Z6245 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z808,(R (R Z4376 u23 23) u87 87),Z808,Z808⟩,⟨(R u92 Z1668 92),Z5238,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u128 (R u104 Z2481 104) 128),Z6779,(R u128 (R u104 Z2481 104) 128),(R u128 (R u104 Z2481 104) 128)⟩,(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4422,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,(R Z5308 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z6924 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3579,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u30 Z1112 30),(R (R Z4770 u23 23) u87 87),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u104 Z1982 104),Z5595,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u113 Z2719 113),Z7200,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3795,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u92 Z1349 92),(R Z5010 u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2201,(R Z5786 u126 126),Z2201,Z2201⟩,⟨(R u128 (R u104 Z2880 104) 128),Z7481,(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4124 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1529 30),(R Z5134 u78 78),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2316 109),Z6402,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3079 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z958 u20 20) u23 23),Z4484,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u107 Z1827 107),Z5437,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z6959,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1145 u94 94),(R Z4904 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2038,Z5617,Z2038,Z2038⟩,⟨Z2759,(R Z7302 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u104 Z397 104),Z3843,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u92 Z1395 92),Z5042,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2226 107),Z6022,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2947⟩,⟨⟨(R u45 Z631 45),(R Z4152 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1575,(R Z5159 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2333 45),Z6694,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z4568,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u104 Z1874 104),(R (R Z5528 u23 23) u87 87),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2616 113),(R Z7056 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z3683,Z289,Z289⟩,⟨(R u84 Z1246 84),Z4934,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u104 Z2089 104),Z5647,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2801,(R Z7336 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨(R u92 (R u84 Z1454 84) 92),(R Z5089 u78 78),(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨(R u43 Z2247 43),(R Z6172 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2988⟩,⟨⟨(R Z749 u16 16),Z4232,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,(R (R Z5185 u78 78) u126 126),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6761,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z146,Z3506,Z146,Z146⟩,⟨(R Z1091 u87 87),Z4696,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1939,(R (R Z5560 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u84 Z2667 84),Z7155,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z331,Z3735,Z331,Z331⟩,⟨(R u30 Z1312 30),Z4986,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5693,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,(R Z7390 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,⟨Z1510,(R Z5115 u78 78),Z1510,Z1510⟩,⟨(R u45 Z2297 45),(R Z6266 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z812,(R (R Z4382 u23 23) u87 87),Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5244,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6789,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R Z3312 u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z906 u20 20),Z4433,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1777,(R (R Z5421 u23 23) u87 87),Z1777,Z1777⟩,⟨(R u49 Z2528 49),(R Z6929 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3608,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,(R (R Z4816 u23 23) u87 87),Z1122,Z1122⟩,⟨Z1986,Z5599,Z1986,Z1986⟩,⟨Z2731,Z7246,Z2731,Z2731⟩⟩,⟨⟨Z381,Z3811,Z381,Z381⟩,⟨Z1371,Z5015,Z1371,Z1371⟩,⟨Z2205,(R Z5848 u126 126),Z2205,Z2205⟩,⟨(R u128 Z2884 128),Z7608,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u30 Z1533 30),(R Z5138 u78 78),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 Z2321 109),Z6430,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u92 Z3091 92) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1016 84),(R Z4508 u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1837,(R (R Z5510 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6975,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z256,Z3649,Z256,Z256⟩,⟨Z1217,(R Z4910 u78 78),Z1217,Z1217⟩,⟨(R u104 Z2077 104),Z5624,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2770,(R Z7308 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),Z3858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u84 Z1441 84) 92),(R Z5052 u126 126),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u107 Z2232 107),Z6044,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2957⟩,⟨⟨(R u109 Z659 109),(R Z4172 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R Z5164 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2337 45),Z6719,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1034 84),Z4592,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u104 Z1882 104),(R (R Z5537 u23 23) u87 87),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2633,(R Z7064 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R Z297 u78 78),Z3707,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1278,(R (R Z4967 u23 23) u87 87),Z1278,Z1278⟩,⟨(R u104 Z2093 104),Z5651,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2815,(R Z7341 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,⟨(R u92 Z1458 92),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u43 Z2251 43),Z6218,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z2995 u126 126)⟩,⟨⟨Z756,(R (R Z4313 u23 23) u87 87),Z756,Z756⟩,⟨(R Z1620 u87 87),(R Z5191 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6767 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3263⟩⟩,⟨⟨⟨Z159,Z3545,Z159,Z159⟩,⟨(R u30 Z1097 30),Z4720,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R Z1964 u40 40),(R (R Z5577 u23 23) u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u84 Z2674 84),Z7170,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z347 u87 87),Z3760,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1317,Z4990,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5708,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7411,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4052 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1516 u94 94),(R Z5119 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2303 45),(R Z6280 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u107 Z3041 107)⟩,⟨⟨Z823,(R (R Z4392 u23 23) u87 87),Z823,Z823⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5255,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6859,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u128 (R Z3316 u126 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4412 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1744,Z5272,Z1744,Z1744⟩,⟨(R u113 Z2515 113),Z6894,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3555,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u30 Z1104 30),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z1969 u40 40),(R (R (R Z5586 u23 23) u87 87) u126 126),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u49 Z2688 49),(R Z7181 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3765,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1336 92),(R Z5000 u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2178,(R Z5736 u126 126),Z2178,Z2178⟩,⟨(R u128 Z2871 128),Z7431,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4088,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1522 30),(R Z5124 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2309 45),Z6304,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3052⟩⟩,⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨(R u84 Z922 84),(R Z4464 u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1782,(R (R Z5426 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6939,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z4830,Z1133,Z1133⟩,⟨(R Z2018 u40 40),(R Z5606 u126 126),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2745,Z7285,Z2745,Z2745⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨(R Z1385 u28 28),Z5023,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2214 43),Z5903,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),Z7683,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4141 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u30 Z1538 30),(R Z5150 u78 78),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2326 109),Z6478,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),Z4540,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1858 u40 40),(R (R Z5516 u23 23) u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2588 49),Z7027,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z272,Z3671,Z272,Z272⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z4915 u78 78),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R u104 Z2082 104),Z5635,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z2782 u126 126),(R Z7320 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1446 92),(R Z5065 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2240 107),Z6094,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2963⟩,⟨⟨(R u30 Z679 30),Z4201,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1593 u23 23),(R Z5174 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2360 109),Z6733,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1065 u23 23),Z4628,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 Z1904 45),(R (R Z5545 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2642,Z7075,Z2642,Z2642⟩⟩,⟨⟨Z304,Z3715,Z304,Z304⟩,⟨Z1293,(R (R (R Z4977 u23 23) u87 87) u126 126),Z1293,Z1293⟩,⟨(R u104 Z2098 104),Z5665,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨Z2834,(R Z7373 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z505,(R (R Z3918 u23 23) u87 87),Z505,Z505⟩,⟨(R u30 Z1468 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2272 107),(R Z6238 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u43 Z3002 43)⟩,⟨⟨Z774,(R (R Z4370 u23 23) u87 87),Z774,Z774⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5225 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u104 Z2475 104) 128),(R Z6775 u16 16),(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4416 u23 23) u87 87) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,(R Z5290 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2519 113),(R Z6919 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3572,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u30 Z1109 30),(R Z4762 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1975,Z5591,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7190,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,Z3774,Z359,Z359⟩,⟨Z1343,Z5005,Z1343,Z1343⟩,⟨Z2196,(R Z5766 u126 126),Z2196,Z2196⟩,⟨(R u104 Z2876 104),Z7470,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z559,(R Z4116 u126 126),Z559,Z559⟩,⟨(R u30 Z1526 30),(R Z5129 u78 78),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,Z4473,Z934,Z934⟩,⟨(R u107 Z1815 107),(R (R Z5430 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z6944,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1142 u94 94),Z4837,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z2028 104),Z5610,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2754,(R Z7296 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u104 Z392 104),Z3829,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u92 Z1390 92),(R Z5034 u126 126),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2223 43),Z5978,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),Z7810,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4148 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1544 30),(R Z5154 u78 78),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u45 Z2330 45),Z6674,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1027 84),Z4560,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1863 u40 40),(R (R Z5520 u23 23) u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2605 113),(R Z7053 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z3677,Z283,Z283⟩,⟨Z1242,(R Z4920 u78 78),Z1242,Z1242⟩,⟨(R u104 Z2086 104),Z5640,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2787,(R Z7328 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,⟨(R u92 (R u84 Z1450 84) 92),(R (R Z5071 u78 78) u126 126),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨(R u43 Z2244 43),(R Z6108 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2975⟩,⟨⟨(R Z746 u16 16),Z4213,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1604,(R Z5180 u78 78),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6745,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1078,Z4680,Z1078,Z1078⟩,⟨(R u109 Z1925 109),(R (R (R Z5549 u23 23) u87 87) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2652 u20 20),Z7113,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z318,Z3721,Z318,Z318⟩,⟨Z1305,Z4983,Z1305,Z1305⟩,⟨Z2102,(R Z5678 u126 126),Z2102,Z2102⟩,⟨(R Z2838 u87 87),(R Z7381 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z509,(R (R Z3996 u23 23) u87 87),Z509,Z509⟩,⟨Z1506,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1506,Z1506⟩,⟨(R u107 Z2277 107),(R Z6246 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z809,(R (R Z4378 u23 23) u87 87),Z809,Z809⟩,⟨(R u128 (R u92 Z1669 92) 128),Z5239,(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u49 Z2495 49),Z6781,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4423,Z883,Z883⟩,⟨Z1774,(R (R Z5418 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z6925 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3601,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u30 Z1113 30),(R Z4782 u126 126),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u104 Z1983 104),(R Z5596 u126 126),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u113 Z2720 113),Z7230,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3799,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1353,Z5012,Z1353,Z1353⟩,⟨Z2202,(R Z5794 u126 126),Z2202,Z2202⟩,⟨(R u128 Z2881 128),Z7484,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z4133 u23 23) u78 78) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1530 30),(R Z5135 u78 78),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2317 109),Z6406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u92 Z3085 92) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z4492,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u107 Z1828 107),Z5440,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z6963,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1146 u94 94),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2041,Z5618,Z2041,Z2041⟩,⟨Z2760,(R Z7303 u16 16),Z2760,Z2760⟩⟩,⟨⟨(R u104 Z399 104),Z3847,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1397,Z5044,Z1397,Z1397⟩,⟨(R u107 Z2227 107),(R Z6037 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2949⟩,⟨⟨(R u45 Z633 45),(R Z4156 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1576,(R Z5161 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2334 45),Z6713,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),Z4576,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u104 Z1875 104),(R (R (R Z5530 u23 23) u87 87) u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2617 113),(R Z7060 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3684,Z292,Z292⟩,⟨(R Z1251 u87 87),(R Z4935 u126 126),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u104 Z2090 104),(R Z5648 u126 126),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2804,(R Z7338 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨(R u92 Z1455 92),(R Z5093 u78 78),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u43 Z2248 43),Z6174,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2992⟩,⟨⟨Z751,Z4240,Z751,Z751⟩,⟨Z1614,(R Z5187 u78 78),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨Z148,Z3517,Z148,Z148⟩,⟨Z1093,(R Z4704 u126 126),Z1093,Z1093⟩,⟨Z1943,(R (R (R Z5570 u23 23) u87 87) u126 126),Z1943,Z1943⟩,⟨(R u84 Z2669 84),Z7156,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨(R u30 Z1313 30),Z4987,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5699,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7392 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z516 43),Z4036,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1513 u94 94),(R Z5116 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6273 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z813,(R (R Z4383 u23 23) u87 87),Z813,Z813⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5245 u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z6790,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 (R Z3313 u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z907 u20 20),Z4435,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1778,(R (R Z5422 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R Z6930 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3609,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1125,(R (R Z4820 u23 23) u87 87),Z1125,Z1125⟩,⟨Z1988,Z5600,Z1988,Z1988⟩,⟨Z2734,Z7267,Z2734,Z2734⟩⟩,⟨⟨(R u104 Z383 104),Z3813,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1381 u28 28),Z5016,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,(R Z5860 u126 126),Z2206,Z2206⟩,⟨(R u104 Z2885 104),Z7663,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4137 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u30 Z1534 30),(R Z5142 u78 78),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2322 109),Z6434,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u92 Z3093 92)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z4512,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1840,(R (R Z5511 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2577 49),Z6978,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z262,Z3653,Z262,Z262⟩,⟨Z1221,(R Z4911 u78 78),Z1221,Z1221⟩,⟨(R u104 Z2078 104),Z5625,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2773,(R Z7312 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z429,Z3859,Z429,Z429⟩,⟨(R u92 Z1442 92),(R Z5054 u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2233 107),Z6050,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2958⟩,⟨⟨(R u109 Z660 109),(R Z4176 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,(R Z5167 u78 78),Z1584,Z1584⟩,⟨(R u45 Z2338 45),Z6723,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z4600,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1887,(R (R (R Z5540 u23 23) u87 87) u126 126),Z1887,Z1887⟩,⟨Z2634,(R Z7065 u16 16),Z2634,Z2634⟩⟩,⟨⟨(R Z298 u78 78),Z3708,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1279,(R (R Z4969 u23 23) u87 87),Z1279,Z1279⟩,⟨(R u104 Z2094 104),(R Z5652 u126 126),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2818,(R Z7345 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z489,Z3883,Z489,Z489⟩,⟨(R u92 (R u84 Z1459 84) 92),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨(R u43 Z2252 43),Z6227,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2996⟩,⟨⟨Z758,(R (R Z4315 u23 23) u87 87),Z758,Z758⟩,⟨(R Z1622 u87 87),(R (R Z5208 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6768 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3546,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1098,(R Z4732 u126 126),Z1098,Z1098⟩,⟨(R Z1965 u40 40),(R (R Z5578 u23 23) u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2675,(R Z7173 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z348,Z3761,Z348,Z348⟩,⟨(R u30 Z1324 30),Z4991,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2155,Z5711,Z2155,Z2155⟩,⟨(R (R Z2865 u40 40) u64 64),Z7419,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4068 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1517 u94 94),(R Z5120 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2304 45),(R Z6282 u16 16),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z825 u78 78),(R (R Z4396 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5256 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6885 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4413 u23 23) u87 87) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R Z5275 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6898,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3557,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u30 Z1106 30),(R Z4755 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u104 Z1970 104),Z5587,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u49 Z2694 49),(R Z7183 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z353,Z3767,Z353,Z353⟩,⟨(R u92 Z1337 92),Z5001,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2179,Z5755,Z2179,Z2179⟩,⟨(R u104 Z2872 104),Z7432,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u107 Z551 107),Z4092,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1523 30),(R (R Z5125 u78 78) u126 126),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2310 45),Z6306,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z923 84),Z4465,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1784,(R (R Z5427 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z6941,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3618,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1134,Z4831,Z1134,Z1134⟩,⟨(R Z2020 u40 40),Z5607,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2746,(R Z7293 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R u104 Z388 104),Z3825,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u92 Z1387 92),Z5026,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2217 43),(R Z5965 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2924 113),Z7707,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4142 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u30 Z1539 30),(R Z5151 u78 78),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2327 109),Z6482,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z4548 u126 126),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R Z1859 u40 40),(R (R Z5517 u23 23) u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2590 49),Z7034,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z273,Z3672,Z273,Z273⟩,⟨(R u84 Z1238 84),(R Z4916 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 Z2083 104),(R Z5636 u126 126),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2783,(R Z7321 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R Z5066 u78 78),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u107 Z2241 107),(R Z6105 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2965⟩,⟨⟨(R u30 Z688 30),Z4203,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1594 u23 23),(R Z5177 u78 78),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6734,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1067,Z4636,Z1067,Z1067⟩,⟨(R u45 Z1905 45),(R (R Z5546 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2645,Z7079,Z2645,Z2645⟩⟩,⟨⟨Z307,Z3716,Z307,Z307⟩,⟨Z1301,Z4979,Z1301,Z1301⟩,⟨(R u104 Z2099 104),Z5666,(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R Z2835 u87 87),(R Z7378 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z506 u78 78),Z3926,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1471 30),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2273 107),(R Z6242 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z775,(R (R Z4371 u23 23) u87 87),Z775,Z775⟩,⟨(R u128 (R u92 Z1658 92) 128),(R (R (R Z5233 u23 23) u87 87) u126 126),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u128 Z2477 128),(R Z6776 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4420 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R Z5296 u126 126),Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z6920 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3575,Z182,Z182⟩,⟨(R u30 Z1110 30),(R Z4764 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u104 Z1980 104),Z5593,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u113 Z2714 113),Z7191,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z3793,Z365,Z365⟩,⟨(R u92 Z1347 92),Z5008,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2198,Z5768,Z2198,Z2198⟩,⟨(R u128 Z2877 128),Z7471,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨(R u30 Z1527 30),(R Z5131 u78 78),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4476,Z936,Z936⟩,⟨(R u107 Z1818 107),Z5432,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),Z6951,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1143 u94 94),(R Z4847 u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z2029 104),Z5613,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2756,(R Z7299 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u104 Z394 104),Z3830,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u92 Z1391 92),Z5039,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2224 43),Z5997,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,Z7813,Z2942,Z2942⟩⟩,⟨⟨(R u45 Z625 45),(R Z4149 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1572,(R (R Z5155 u78 78) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2331 45),Z6676,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z88,Z3454,Z88,Z88⟩,⟨(R u84 Z1028 84),Z4565,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u104 Z1864 104),(R (R Z5521 u23 23) u87 87),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2613 113),(R Z7054 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z3680,Z285,Z285⟩,⟨Z1243,Z4925,Z1243,Z1243⟩,⟨(R u104 Z2087 104),Z5644,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2789,(R Z7332 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z470,Z3874,Z470,Z470⟩,⟨(R u92 Z1451 92),(R Z5072 u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2245 43),Z6118,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2986⟩,⟨⟨(R Z747 u16 16),Z4216,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,(R (R Z5181 u78 78) u126 126),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6746,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨Z139,Z3501,Z139,Z139⟩,⟨(R Z1089 u87 87),(R Z4688 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z5550 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2661 84),Z7126,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z323 u23 23),Z3722,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1306,Z4984,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5685 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z7388 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z510 u78 78),Z4004,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1507,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2278 107),(R Z6249 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z810,(R (R Z4380 u23 23) u87 87),Z810,Z810⟩,⟨(R u128 (R u92 Z1670 92) 128),Z5240,(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u49 Z2503 49),Z6785,(R u49 Z2503 49),(R u49 Z2503 49)⟩,(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),Z4424,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1775,(R (R Z5419 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z6927 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3602,Z189,Z189⟩,⟨Z1114,(R (R Z4799 u23 23) u87 87),Z1114,Z1114⟩,⟨(R u104 Z1984 104),Z5597,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u113 Z2725 113),Z7234,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3800,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1358 u94 94),Z5013,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2203,(R Z5809 u126 126),Z2203,Z2203⟩,⟨(R u104 Z2882 104),Z7570,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u30 Z1531 30),(R (R Z5136 u78 78) u126 126),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2319 109),Z6418,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3403,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z960 u20 20),Z4496,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1830 107),Z5458,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2574,Z6967,Z2574,Z2574⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R Z1147 u94 94),(R Z4908 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2048,Z5622,Z2048,Z2048⟩,⟨Z2763,(R Z7304 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z400,Z3848,Z400,Z400⟩,⟨Z1412,(R Z5049 u126 126),Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R Z6038 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2950⟩,⟨⟨(R u45 Z634 45),(R Z4166 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1578,(R Z5162 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2335 45),(R Z6715 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R Z4584 u126 126),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u104 Z1876 104),(R (R Z5531 u23 23) u87 87),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2626,(R Z7061 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z294 u78 78),Z3686,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,(R (R Z4952 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u104 Z2091 104),Z5649,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨(R Z2809 u23 23),(R Z7339 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨(R u92 (R u84 Z1456 84) 92),(R Z5096 u78 78),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨(R u43 Z2249 43),Z6182,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z2993 u126 126)⟩,⟨⟨Z752,(R Z4248 u126 126),Z752,Z752⟩,⟨Z1617,(R (R Z5188 u78 78) u126 126),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨Z150,Z3519,Z150,Z150⟩,⟨(R Z1094 u87 87),Z4708,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1950,(R (R Z5572 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u84 Z2670 84),Z7164,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z341,Z3758,Z341,Z341⟩,⟨(R u30 Z1314 30),Z4988,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5700 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R Z7393 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z519 43),(R Z4044 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1514 u94 94),(R Z5117 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6274 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3035 107)⟩,⟨⟨Z821,(R (R Z4384 u23 23) u87 87),Z821,Z821⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5248,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),Z6825,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3372,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z4448,Z908,Z908⟩,⟨Z1779,(R (R Z5423 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z6932,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3612,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,(R (R (R Z4824 u23 23) u87 87) u126 126),Z1127,Z1127⟩,⟨Z1994,Z5601,Z1994,Z1994⟩,⟨Z2736,Z7268,Z2736,Z2736⟩⟩,⟨⟨Z384,Z3816,Z384,Z384⟩,⟨(R Z1382 u28 28),Z5017,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2211 43),(R Z5864 u126 126),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u128 (R u104 Z2886 104) 128),Z7665,(R u128 (R u104 Z2886 104) 128),(R u128 (R u104 Z2886 104) 128)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4138 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u30 Z1535 30),(R (R Z5146 u78 78) u126 126),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u109 Z2323 109),Z6438,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u92 Z3096 92) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),Z4516,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1841,(R (R Z5513 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u49 Z2578 49),Z7009,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3654,Z263,Z263⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z4912 u78 78),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u104 Z2079 104),Z5629,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2776,(R Z7315 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1443 92),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2234 107),Z6054,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2959⟩,⟨⟨(R u109 Z663 109),(R (R Z4184 u78 78) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,(R Z5168 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2339 45),Z6724,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1038 84),Z4608,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z1892 45),(R (R Z5542 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2636,(R Z7066 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R Z299 u78 78),Z3710,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1286,(R (R Z4973 u23 23) u87 87),Z1286,Z1286⟩,⟨(R u104 Z2095 104),Z5657,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2821,(R Z7349 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z495,Z3884,Z495,Z495⟩,⟨(R u92 Z1462 92),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u92 Z1462 92),(R u92 Z1462 92)⟩,⟨(R u107 Z2269 107),(R Z6234 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z2997 u126 126)⟩,⟨⟨Z764,(R (R Z4316 u23 23) u87 87),Z764,Z764⟩,⟨(R Z1623 u87 87),(R (R Z5222 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6771 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3547,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1100 30),(R Z4733 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z1966 u40 40),(R (R (R Z5579 u23 23) u87 87) u126 126),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2681,(R Z7176 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z349 u87 87),Z3762,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1325 30),Z4992,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2175,(R Z5715 u126 126),Z2175,Z2175⟩,⟨(R (R Z2866 u40 40) u64 64),Z7427,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4076,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1518,(R Z5121 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R Z6285 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z826 u78 78),(R (R Z4400 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1731,Z5269,Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6886,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4414 u23 23) u87 87) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z5276,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z6917 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3559,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,(R Z4756 u78 78),Z1107,Z1107⟩,⟨(R u104 Z1972 104),Z5589,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u113 Z2708 113),(R Z7185 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3769,Z354,Z354⟩,⟨Z1341,Z5003,Z1341,Z1341⟩,⟨Z2192,Z5762,Z2192,Z2192⟩,⟨(R u128 (R u104 Z2874 104) 128),Z7439,(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4100,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1524 30),(R Z5126 u78 78),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2311 45),Z6334,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4467,Z926,Z926⟩,⟨(R u43 Z1789 43),(R (R Z5428 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z6942,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,Z4835,Z1137,Z1137⟩,⟨(R Z2021 u40 40),Z5608,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2748,(R Z7294 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u104 Z389 104),Z3826,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u92 Z1388 92),(R Z5027 u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2221 43),(R Z5966 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),Z7728,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4144 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u30 Z1540 30),(R Z5152 u78 78),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2328 109),Z6486,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3439,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z4552,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R Z1860 u40 40),(R (R Z5518 u23 23) u87 87),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u49 Z2591 49),(R Z7037 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,Z3674,Z276,Z276⟩,⟨(R u84 Z1239 84),(R Z4917 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u104 Z2084 104),Z5637,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R Z2784 u126 126),(R Z7324 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R u92 (R u84 Z1448 84) 92),(R Z5067 u78 78),(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨Z2242,(R Z6106 u16 16),Z2242,Z2242⟩,Z2968⟩,⟨⟨(R Z693 u16 16),Z4206,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1601,(R Z5178 u78 78),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6736,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,(R Z4644 u126 126),Z1076,Z1076⟩,⟨(R u109 Z1918 109),(R (R Z5547 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2650 u20 20),Z7110,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z309,Z3718,Z309,Z309⟩,⟨Z1302,Z4980,Z1302,Z1302⟩,⟨(R u104 Z2100 104),Z5668,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R Z2836 u87 87),(R Z7379 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z507 u78 78),Z3976,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1477,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R Z6244 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z776,(R (R Z4372 u23 23) u87 87),Z776,Z776⟩,⟨Z1659,Z5235,Z1659,Z1659⟩,⟨(R u128 (R u104 Z2478 104) 128),(R Z6777 u16 16),(R u128 (R u104 Z2478 104) 128),(R u128 (R u104 Z2478 104) 128)⟩,(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4421,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,Z5304,Z1771,Z1771⟩,⟨Z2522,(R Z6921 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z183 84),Z3578,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1111,(R Z4767 u78 78),Z1111,Z1111⟩,⟨(R u104 Z1981 104),Z5594,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u113 Z2718 113),Z7197,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3794,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u92 Z1348 92),Z5009,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2199,(R Z5784 u126 126),Z2199,Z2199⟩,⟨(R u104 Z2878 104),Z7479,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4121 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1528 30),(R Z5132 u78 78),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2315 109),Z6394,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z957 u20 20) u23 23),Z4480,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1819 107),Z5434,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),Z6952,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,Z4864,Z1144,Z1144⟩,⟨(R u104 Z2032 104),(R Z5615 u126 126),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2757,(R Z7300 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u104 Z395 104),Z3831,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u92 Z1394 92),(R Z5040 u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2225 43),Z6014,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2946⟩,⟨⟨(R u45 Z627 45),(R Z4151 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1573,(R Z5156 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2332 45),Z6682,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4567,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u104 Z1870 104),(R (R Z5522 u23 23) u87 87),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2614 113),(R Z7055 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,Z3682,Z286,Z286⟩,⟨(R u84 Z1244 84),Z4927,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u104 Z2088 104),(R Z5645 u126 126),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2795,(R Z7335 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u43 Z2246 43),Z6154,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2987⟩,⟨⟨(R Z748 u16 16),Z4220,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,(R Z5184 u78 78),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨(R Z1090 u87 87),Z4692,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1931 109),(R (R (R Z5557 u23 23) u87 87) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2664 84),Z7145,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z328,Z3733,Z328,Z328⟩,⟨Z1307,Z4985,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5691 u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R Z7389 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z511 u78 78),Z4012,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1509,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1509,Z1509⟩,⟨Z2294,(R Z6261 u16 16),Z2294,Z2294⟩,(R u107 Z3028 107)⟩,⟨⟨Z811,(R (R Z4381 u23 23) u87 87),Z811,Z811⟩,⟨Z1678,Z5243,Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z6786,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z905 u20 20),Z4432,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1776,(R (R Z5420 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u49 Z2526 49),(R Z6928 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3606,Z194,Z194⟩,⟨(R u30 Z1115 30),(R (R Z4813 u23 23) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u104 Z1985 104),Z5598,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u113 Z2726 113),Z7236,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z380,Z3810,Z380,Z380⟩,⟨Z1360,Z5014,Z1360,Z1360⟩,⟨Z2204,(R Z5812 u126 126),Z2204,Z2204⟩,⟨(R u128 (R u104 Z2883 104) 128),Z7574,(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u30 Z1532 30),(R Z5137 u78 78),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2320 109),Z6422,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3090 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),Z4500,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1833,(R (R Z5509 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2575,Z6974,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨Z1201,(R Z4909 u78 78),Z1201,Z1201⟩,⟨(R u104 Z2076 104),(R Z5623 u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2764,(R Z7305 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z411 1),Z3854,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 Z1440 92),Z5051,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2230 107),Z6042,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2952⟩,⟨⟨(R u109 Z657 109),(R Z4168 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,(R (R Z5163 u78 78) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2336 45),Z6716,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 (R u84 Z1033 84) 92),Z4588,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u104 Z1881 104),(R (R Z5532 u23 23) u87 87),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2628,(R Z7063 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z295 u78 78),Z3688,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1275,(R (R Z4966 u23 23) u87 87),Z1275,Z1275⟩,⟨(R u104 Z2092 104),(R Z5650 u126 126),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2810 u23 23),(R Z7340 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨(R u92 (R u84 Z1457 84) 92),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u92 (R u84 Z1457 84) 92),(R u92 (R u84 Z1457 84) 92)⟩,⟨(R u43 Z2250 43),Z6190,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z2994 u126 126)⟩,⟨⟨Z753,Z4252,Z753,Z753⟩,⟨(R Z1619 u87 87),(R (R Z5190 u78 78) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2435,(R Z6766 u16 16),Z2435,Z2435⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z152,Z3521,Z152,Z152⟩,⟨Z1095,(R Z4716 u126 126),Z1095,Z1095⟩,⟨Z1962,(R (R (R Z5575 u23 23) u87 87) u126 126),Z1962,Z1962⟩,⟨(R u84 Z2672 84),Z7165,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z344,Z3759,Z344,Z344⟩,⟨Z1316,(R Z4989 u126 126),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5707 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7395 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4048,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1515 u94 94),(R Z5118 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6278 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z822,(R (R Z4388 u23 23) u87 87),Z822,Z822⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5252,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6826,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z920 84),Z4458,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1780,(R (R Z5424 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u49 Z2531 49),Z6933,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1128,Z4826,Z1128,Z1128⟩,⟨Z1996,Z5604,Z1996,Z1996⟩,⟨Z2737,Z7275,Z2737,Z2737⟩⟩,⟨⟨Z385,Z3817,Z385,Z385⟩,⟨(R Z1383 u28 28),(R Z5019 u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2212 43),(R Z5866 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2893,Z7669,Z2893,Z2893⟩⟩,⟨⟨Z602,(R Z4139 u78 78),Z602,Z602⟩,⟨(R u30 Z1536 30),(R Z5148 u78 78),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2324 109),Z6442,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u92 Z3097 92) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3433,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),Z4532,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1847,(R (R Z5514 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z7019,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3656,Z267,Z267⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z4913 u78 78),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u104 Z2080 104),(R Z5630 u126 126),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2779,(R Z7316 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u84 Z1444 84) 92),(R Z5060 u78 78),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u107 Z2237 107),Z6056,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2960⟩,⟨⟨(R u109 Z664 109),(R Z4188 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,(R (R Z5170 u78 78) u126 126),Z1588,Z1588⟩,⟨(R u109 Z2356 109),Z6728,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u30 Z3178 30)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1063 u23 23),(R Z4616 u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u45 Z1898 45),(R (R Z5543 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2639,Z7068,Z2639,Z2639⟩⟩,⟨⟨Z300,Z3712,Z300,Z300⟩,⟨Z1287,(R (R Z4974 u23 23) u87 87),Z1287,Z1287⟩,⟨(R u104 Z2096 104),Z5660,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2827,(R Z7351 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1466,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z6236 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z2998 u126 126)⟩,⟨⟨Z772,Z4324,Z772,Z772⟩,⟨Z1625,(R (R Z5223 u23 23) u87 87),Z1625,Z1625⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6772 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3550,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1101,Z4738,Z1101,Z1101⟩,⟨(R Z1967 u40 40),(R (R (R Z5582 u23 23) u87 87) u126 126),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u49 Z2682 49),(R Z7177 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3763,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1326 30),Z4997,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2176,Z5719,Z2176,Z2176⟩,⟨(R u128 Z2868 128),Z7429,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4080,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1520 30),(R Z5122 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2307 45),Z6298,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z827 u78 78),(R (R Z4404 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1742,Z5270,Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6887,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25714 ok25714)
