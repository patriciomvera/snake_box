import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s39605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 7674701309857208188966) (lf 57349)) (node (lf 1062946280693907620) (lf 1008889885857480728) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285601153092) (lf 16643981358) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 950357389721616432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 109961364447366) (lf 112163272884240) (lf 7674701319752812838968) (lf 109961364447366)) (node (lf 133603213631667) (lf 10603528222) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322191048) (lf 9298276011418640646208) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107241) (lf 1098994320709419076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 927853686511222860) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 116553870065704) (lf 34638710399027) (lf 34638710399027)) (node (lf 9150593986187708924056) (lf 122604673466376) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136904835801273) (lf 8781478916191355863048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811120682653817520134) (lf 131948911902736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 9150422824656682041388) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 122609505796116) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 1062946276330831892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3391829) (lf 882798990016872490) (lf 1335435)) (node (lf 61026049810447) (lf 1134990677302951960) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 136351656640566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 1099000916437008432) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1679533) (lf 918841536971112478) (lf 1098992666072973372) (lf 1679533)) (node (lf 93696104730989123407855638) (lf 9150404802561591132190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 9298239987019668127816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 639585917903945736) (lf 1990771) (lf 1990771))) (node (node (lf 14563877001) (lf 15033983072) (lf 14563877001) (lf 14563877001)) (node (lf 68723839311917) (lf 1080966172666970152) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 950367282642059272) (lf 1826911) (lf 1826911)) (node (lf 8389615725) (lf 8560226073697495678984) (lf 8389615725) (lf 8389615725))) (node (node (lf 57728185999399) (lf 1008911876090232848) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 123156845821996) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 1004407181514620964) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 765702100633337892) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3260777) (lf 8560118009296671146032) (lf 13221798021)) (node (lf 26941055115281) (lf 105563317338136) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843434573) (lf 9150593969139103825978) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 950367285863284792) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 113259295359110) (lf 13087637548) (lf 8781713142954398154832) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 8265042151815214858270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 9298276018015710412876) (lf 1777815) (lf 1777815)) (node (lf 16712114419) (lf 8707601867903835865096) (lf 16712114419) (lf 16712114419))) (node (node (lf 999903581552427150) (lf 1134990677302771728) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638307647519) (lf 1117002666804314152) (lf 34638307647519) (lf 34638307647519)) (node (lf 942187) (lf 1004399483456716814) (lf 942187) (lf 942187)) (node (lf 8389533793) (lf 6494019603950962294798) (lf 8389533793) (lf 8389533793))) (node (node (lf 90067113590792198824411146) (lf 1008919572671741968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147973) (lf 1008911876090232878) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205353373736) (lf 1004407181648838694) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260715) (lf 855774093315112996) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3277173) (lf 8781587024572645507120) (lf 1122313)) (node (lf 12886352044) (lf 123155503644696) (lf 12886352044) (lf 12886352044)) (node (lf 62127843385361) (lf 9298077853035035983936) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211049) (lf 127558314950716) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 954870336271843392) (lf 3422724115) (lf 3422724115)) (node (lf 11511056563710617518104) (lf 9298167906335885885470) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288969) (lf 9298276022413756923988) (lf 6510288969) (lf 6510288969)) (node (lf 16712130791) (lf 7010555456314998652936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1400995) (lf 116553870016528) (lf 1400995) (lf 1400995)) (node (lf 4362592305) (lf 1135030259721961512) (lf 4362592305) (lf 4362592305)) (node (lf 8929278100447367282850) (lf 1071972719321268238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 855761998687207438) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964965) (lf 711652306692849688) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 13690830894) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 116009885728810) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 792724797909237798) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 7010555475006696325162) (lf 155659)) (node (lf 61026184060971) (lf 10200875032) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906480331) (lf 102266795671606) (lf 15906480331) (lf 15906480331)) (node (lf 110016382146554406048989228) (lf 116010288382000) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885902347) (lf 1335312) (lf 936853181466918972) (lf 2885902347)) (node (lf 16443138213) (lf 9150359766565317345310) (lf 16443138213) (lf 16443138213)) (node (lf 1080987069898653896) (lf 8265060189303468556360) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074417) (lf 1062977069569114216) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282224791) (lf 1117004870861127756) (lf 12282224791) (lf 12282224791)) (node (lf 67624059232299) (lf 138546786975784) (lf 67624059232299) (lf 67624059232299)) (node (lf 104576584825608356753915930) (lf 1004393985495842824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9187586568371679461560) (lf 936823494652952584) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 126456052375714) (lf 1135007169977434128) (lf 126456052375714) (lf 126456052375714)) (node (lf 117111747322053) (lf 7822320301741961707564) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 129757338238996) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 114354578489364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1071950177185005610) (lf 1089541)) (node (lf 61027123585039) (lf 100065759117336) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967695) (lf 7822284280641524072506) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 1004407182454145074) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17043571204103) (lf 1135014319085289502) (lf 1071986461069115452) (lf 17043571204103)) (node (lf 105015777091751) (lf 8264979101420431556638) (lf 105015777091751) (lf 105015777091751)) (node (lf 134154714497220) (lf 138551887888456) (lf 134154714497220) (lf 134154714497220)) (node (lf 16443662515) (lf 8781289765007005958152) (lf 16443662515) (lf 16443662515))) (node (node (lf 3959676955) (lf 16107724912) (lf 3959676955) (lf 3959676955)) (node (lf 1423205656064114732) (lf 927847081589604392) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1843423) (lf 1004417075240370184) (lf 1843423) (lf 1843423)) (node (lf 8389500989) (lf 9003074032256896827400) (lf 8389500989) (lf 8389500989))) (node (node (lf 57727649128485) (lf 918844280247222288) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 138550008840236) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1062965521542905892) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 8707628904894762926116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 882802288551755824) (lf 2617368583)) (node (lf 62125695672337) (lf 8265060162915189489688) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523123217) (lf 131953878499386) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192058063) (lf 1044957721445335096) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854089) (lf 12215148598) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653868811560468630) (lf 7600977379558972555294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 8855446074954330406990) (lf 1827015) (lf 1827015)) (node (lf 139104933028053) (lf 7674593206973476683784) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12953313433) (lf 864777994168942608) (lf 12953313433) (lf 12953313433)) (node (lf 864796144299327646) (lf 1080976068271767592) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990885) (lf 1004403881503293454) (lf 1990885) (lf 1990885)) (node (lf 8121098305) (lf 8707628892800135020558) (lf 8121098305) (lf 8121098305))) (node (node (lf 102815948431499) (lf 13825064976) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 12885426222) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 1044951123167608870) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178801) (lf 1062939679261163556) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 9003074054247129382960) (lf 40134926082057)) (node (lf 16107700401) (lf 9298275989428408090648) (lf 16107700401) (lf 16107700401)) (node (lf 101553901350691461164236816) (lf 8855365002464456196160) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210993) (lf 130856849883196) (lf 7584210993) (lf 7584210993))) (node (node (lf 46730922074117) (lf 12885426211) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526455) (lf 131951999451166) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 9298240000213807661152) (lf 5973286937) (lf 5973286937)) (node (lf 1117028513516142774) (lf 8707655911099364409352) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10773348923201055662114) (lf 138546786926608) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362543153) (lf 16107044904) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 116009617113108) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 1062927584633257998) (lf 3178761) (lf 3178761))) (node (node (lf 59927477755949) (lf 7379409281792660979736) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 13825065006) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 950367284923760682) (lf 16846266603) (lf 16846266603)) (node (lf 3326269) (lf 801731997163995174) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 8781442906086034505770) (lf 1204357)) (node (lf 34637904994319) (lf 8264916047727113371672) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480325) (lf 109963377180726) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091627) (lf 950373882396278832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1663115) (lf 1008913529116033048) (lf 1098982770468175932) (lf 1663115)) (node (lf 16376070322) (lf 918821190502826014) (lf 16376070322) (lf 16376070322)) (node (lf 1728707) (lf 112163608428616) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 1071986468652433516) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 31337759285257) (lf 13826023502) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 1008906378532012072) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 1004399483054063624) (lf 2056403) (lf 2056403)) (node (lf 8389615675) (lf 1098953083654209544) (lf 8389615675) (lf 8389615675))) (node (node (lf 26940786663461) (lf 918836583665713168) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 9150512896649229615148) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 1004396186398179364) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 6789149506826970382372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 8707718980185845383210) (lf 2483200005)) (node (lf 26941189365777) (lf 9150422813661565763608) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125297862) (lf 109963645616186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855504637150434525356) (lf 1062965522482430002) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863553039) (lf 123158389325864) (lf 8707746012778725933118) (lf 43433863553039)) (node (lf 135802102669479) (lf 7379562407478526738462) (lf 135802102669479) (lf 135802102669479)) (node (lf 679959) (lf 113263388508236) (lf 679959) (lf 679959)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 16912769148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244527) (lf 1116998268757737512) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321745) (lf 1071979315988381704) (lf 6510321745) (lf 6510321745)) (node (lf 139105000128748) (lf 738668408241160206) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 31339370061833) (lf 1080973869248479248) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 927843783054671918) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1004396186532397094) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211559) (lf 7674638258362913259556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3342701) (lf 1071953475719888944) (lf 11208302727)) (node (lf 62126769446929) (lf 113259898847256) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436268750) (lf 1098994319904112696) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1225005488064806920) (lf 954870335869190202) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 66524816023607) (lf 7822347315643144585246) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 9298276019115222040654) (lf 1630359) (lf 1630359)) (node (lf 16712114389) (lf 6789167505832317108232) (lf 16712114389) (lf 16712114389))) (node (node (lf 15101075609) (lf 1134993975837704208) (lf 15101075609) (lf 15101075609)) (node (lf 105565935550622) (lf 1135020364117164072) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990887) (lf 950367283044712462) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 7231916388498450808846) (lf 3162371) (lf 3162371))) (node (node (lf 1053936882281627786) (lf 1135030259721961488) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119310502109321) (lf 1008916274136809518) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063176) (lf 1071979318001647654) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162419) (lf 8707718976887310499876) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869319544422404) (lf 3211649) (lf 8560145031993947045938) (lf 79791760605869319544422404)) (node (lf 11289920815357227327522) (lf 837756396002148382) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573321) (lf 8855392024062220468288) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 950373883335802942) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678253408260) (lf 918844286085726280) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 136902151184567) (lf 94561087356968) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 138553498501216) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077753) (lf 7231925392399170682888) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11611185285) (lf 1080958476085461008) (lf 11611185285) (lf 11611185285)) (node (lf 12953575601) (lf 819749693805674540) (lf 12953575601) (lf 12953575601)) (node (lf 7315693605) (lf 116010288283668) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 8781505941087655018510) (lf 3326217) (lf 3326217))) (node (node (lf 130304007577771) (lf 86871619387416) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772278987) (lf 1080987063388209198) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1044951123436044330) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 8707691956389057855526) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 8560118005998136262698) (lf 1204359)) (node (lf 25841409253391) (lf 864774695634190360) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 113261912113206) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 1062972119417978928) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1417355) (lf 107212987236382) (lf 1071964470836232252) (lf 1417355)) (node (lf 31339772796967) (lf 1134993975837835294) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 116561655005256) (lf 64327672045589) (lf 64327672045589)) (node (lf 8892402629997261095088) (lf 6051171642093026263048) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10330573028832560988168) (lf 14228676692) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 137451504287914) (lf 864793387331960872) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510321741) (lf 1004403881100640264) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 8707718961494147710984) (lf 16846315707) (lf 16846315707))) (node (node (lf 31339370061863) (lf 12482723856) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 9298113870836938735660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1004403882979688484) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 8560036937906308562980) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 9003074050948594499626) (lf 11074084997)) (node (lf 35737416622097) (lf 7822284261949826400280) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092016033906830) (lf 113262180548666) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 116010825252920) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590043146) (lf 1597480) (lf 8781695118660283990078) (lf 81605370723245044590043146)) (node (lf 100617327796375) (lf 8855301933377975222302) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777875) (lf 123158993305676) (lf 1777875) (lf 1777875)) (node (lf 13724936101522781798484) (lf 738665109706276872) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86441664369572064459407374) (lf 918817891967762448) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356146207) (lf 927851479636181032) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 1004393985898496014) (lf 843877) (lf 843877)) (node (lf 16980541676) (lf 6272640660667535507470) (lf 16980541676) (lf 16980541676))) (node (node (lf 89462576903014139050622984) (lf 1008918473160097808) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874249) (lf 1135009369000722478) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820840) (lf 950360687585460262) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457321) (lf 828752495416639524) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 8781505959779352690736) (lf 13355835527)) (node (lf 91882494649641645491191824) (lf 116558433779736) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750395921) (lf 109964048269376) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 122608700391484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023082331250696) (lf 12482797626) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 35737953443865) (lf 8265096195010743402526) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 9298167936022699835476) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 8707628889501600137224) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 105557411561488) (lf 352291) (lf 352291)) (node (lf 35738356260913) (lf 1135023662652096552) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925315) (lf 1044951121556996110) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 801718803024461838) (lf 3252619) (lf 3252619))) (node (node (lf 26941055131685) (lf 16107044880) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 927853678659469358) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465800) (lf 1004399485335765034) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408183) (lf 6494019617145101828134) (lf 3408183) (lf 3408183)))) (node (node (node (lf 83572078723204) (lf 10939121680) (lf 1044936275599523896) (lf 83572078723204)) (node (lf 12282388627) (lf 1008893184392364062) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 123158187999296) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161873) (lf 1071979319612260414) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691192343) (lf 1117002671837872200) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 105557411610664) (lf 16711622809) (lf 16711622809)) (node (lf 15101272217) (lf 138555109113976) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456441) (lf 7231952413996934955016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 30239724216359) (lf 105557411610640) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 11543101484) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 14160461844) (lf 15906709733) (lf 15906709733)) (node (lf 3326223) (lf 8781713106670514438158) (lf 3326223) (lf 3326223))) (node (node (lf 11879686309) (lf 864774695634141208) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162629) (lf 1117024657037197358) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1071972721200316458) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 1044926379994873894) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 8560226090190170095654) (lf 90117)) (node (lf 26941189349415) (lf 1080947480969150488) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504260) (lf 16912449582) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68726792233005) (lf 1004400585250062384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 109961364447364) (lf 123158389325840) (lf 8707908139066776682552) (lf 109961364447364)) (node (lf 8929061901273685835922) (lf 774706000413687838) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080978823360118984) (lf 136352327729216) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 1062972121565462608) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 1008918477656555596) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 123151745138728) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 950349690455752712) (lf 761931) (lf 761931)) (node (lf 1121531563521933528) (lf 9002839845076273135624) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88859811120685952352403462) (lf 136347495284752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 102266124582956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 127557509644308) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 101159096746004) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3473749) (lf 936842186350624810) (lf 1597579)) (node (lf 34637770711055) (lf 10200924184) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 138550679928886) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 950360688390766642) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112161729888388) (lf 954870333990141982) (lf 1062977062656868412) (lf 112161729888388)) (node (lf 93696104730989123407757334) (lf 9297978755151535980574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109380) (lf 131954818023496) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852679219) (lf 7010402333927667777544) (lf 7852679219) (lf 7852679219))) (node (node (lf 14564139161) (lf 1117024662070427760) (lf 14564139161) (lf 14564139161)) (node (lf 1423172670715281452) (lf 12482723880) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 794719) (lf 936823494854443016) (lf 794719) (lf 794719)) (node (lf 8389566573) (lf 8707800026287440527368) (lf 8389566573) (lf 8389566573))) (node (node (lf 57727112241161) (lf 1080969471201902608) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181895) (lf 9298239971626505338924) (lf 5302181895) (lf 5302181895)) (node (lf 16577847527) (lf 950373881590972452) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 7010528450110397169700) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3309929) (lf 8707691961886615994416) (lf 1105927)) (node (lf 62125695672361) (lf 7822320290746845429784) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523155985) (lf 9298167921729048674362) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503521126143666798638) (lf 950373882933149752) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 113260302033034) (lf 112161125400622) (lf 8781713156148537688168) (lf 113260302033034)) (node (lf 9076653869361651925142) (lf 8855337962174994251806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 136353133035596) (lf 1728711) (lf 1728711)) (node (lf 16980549875) (lf 6494001586253917896712) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302681) (lf 10200743952) (lf 1302681) (lf 1302681)) (node (lf 106115691405495) (lf 13422362664) (lf 106115691405495) (lf 106115691405495)) (node (lf 942147) (lf 950357387439915022) (lf 942147) (lf 942147)) (node (lf 8389533761) (lf 6789167509130851991566) (lf 8389533761) (lf 8389533761))) (node (node (lf 90068884532267570048622626) (lf 1080977167783411728) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 110514274869385) (lf 1080969471201902638) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803303) (lf 950367284655325222) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 882795691481989156) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 8707908134668730171440) (lf 22541666230281)) (node (lf 131954281685164) (lf 9150666008041444212760) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192721) (lf 112163071557696) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 129756532932668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404392) (lf 123155906297886) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120967257) (lf 136353669906516) (lf 8120967257) (lf 8120967257)) (node (lf 16712130743) (lf 7231916385199915925512) (lf 16712130743) (lf 16712130743))) (node (node (lf 1466531) (lf 123151745089552) (lf 1466531) (lf 1466531)) (node (lf 35738222010417) (lf 15033172008) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 1071979316391034894) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 882783596854083598) (lf 3416479) (lf 3416479))) (node (node (lf 59927477723179) (lf 711652307095502872) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 1080977167783411758) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 122606955495466) (lf 7449960491) (lf 7449960491)) (node (lf 3195197) (lf 7010555472807673069606) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 7674638261661448142890) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 774702701878804504) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 8265006136212335362102) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630434348) (lf 122607358148656) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5033517067) (lf 548880) (lf 1044939574134423612) (lf 5033517067)) (node (lf 16443187365) (lf 94568603549726) (lf 16443187365) (lf 16443187365)) (node (lf 1728595) (lf 8855355999663247949896) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 1062977070374420584) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282159239) (lf 13691543628) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 376872) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827019) (lf 950352988990685192) (lf 1827019) (lf 1827019)) (node (lf 1121531562716496056) (lf 1044909887320457224) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 126455045701766) (lf 12214255632) (lf 126455045701766) (lf 126455045701766)) (node (lf 125907840344261) (lf 8265042159511796252716) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 134154579509268) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 129749620326420) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1098971775351881770) (lf 1409359877)) (node (lf 91277957943850287122169870) (lf 7084387477402337886232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532717255) (lf 8855301948771138011194) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 950367285460631602) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43431850270727) (lf 10940039198) (lf 1099008059235991612) (lf 43431850270727)) (node (lf 105015777091735) (lf 9150422816960100646942) (lf 105015777091735) (lf 105015777091735)) (node (lf 729159) (lf 8265069198701746569292) (lf 729159) (lf 729159)) (node (lf 16846348531) (lf 828737101985120264) (lf 16846348531) (lf 16846348531))) (node (node (lf 3959644171) (lf 1135043458626453624) (lf 3959644171) (lf 3959644171)) (node (lf 1423205656265465900) (lf 954868679756480552) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1827023) (lf 1044957718224109576) (lf 1827023) (lf 1827023)) (node (lf 8389369917) (lf 792711602964168718) (lf 8389369917) (lf 8389369917))) (node (node (lf 31338833158153) (lf 927851479636181008) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 864791188308672558) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 1062972118612672548) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 6789194542823244169252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 936845484885508144) (lf 2617434119)) (node (lf 35737416572945) (lf 8855355973274968883224) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192783) (lf 136351925076026) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 1062965522885083192) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898505) (lf 13087719478) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 8265060166213724373022) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 9298167932724164952142) (lf 2023647) (lf 2023647)) (node (lf 16980582645) (lf 8560036922513145774088) (lf 16980582645) (lf 16980582645))) (node (node (lf 1581209) (lf 900806791724777488) (lf 1581209) (lf 1581209)) (node (lf 105565935583414) (lf 1117004865827602472) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876163) (lf 116008006680590) (lf 1876163) (lf 1876163)) (node (lf 8120967233) (lf 6789194530728616263694) (lf 8120967233) (lf 8120967233))) (node (node (lf 129205167038635) (lf 14227767312) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 918844280247222318) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 1044957720237375526) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211569) (lf 1071946878650122276) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 882803388063383602) (lf 79790579942186610048679940)) (node (lf 131954281685164) (lf 136349643374616) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912858317001) (lf 9298086860234290741312) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 134154579509308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1243006692703223812) (lf 12886237248) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416639129) (lf 9298275992726942973982) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 131956428636256) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 8781442887394336833544) (lf 2039929) (lf 2039929))) (node (node (lf 88255274378863047984037892) (lf 327696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 1135043453861691432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 122606686879764) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 1071934784022216718) (lf 3211529) (lf 3211529))) (node (node (lf 59927477723173) (lf 7600770210677578252312) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 1080980466318344238) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1004410480452206634) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 828753594928267302) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 9002803834970951778346) (lf 1335429)) (node (lf 61027123601455) (lf 8855211858086892765208) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062963875027697860) (lf 8265060179407863906358) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873101) (lf 1004417077924724784) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476787339) (lf 1080971123154092056) (lf 936856480001851452) (lf 11476787339)) (node (lf 16376021156) (lf 1008893184392413214) (lf 16376021156) (lf 16376021156)) (node (lf 1990867) (lf 8265069196502723313736) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 1099008065611399276) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573011789929414664) (lf 1080980471888609364) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 104466155454634) (lf 1116992771199516712) (lf 104466155454634) (lf 104466155454634)) (node (lf 2056395) (lf 950357387037261832) (lf 2056395) (lf 2056395)) (node (lf 16980599027) (lf 7231979435594699227144) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338833174565) (lf 1008908577555300368) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 113261241024556) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 950356289404665892) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 747687702123823140) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 8707800044979138199594) (lf 4630683653)) (node (lf 62125695688749) (lf 102264782405656) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191291231262545068174) (lf 9150503897146556252218) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368015970476) (lf 1071979318806954034) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43433863667727) (lf 131952334995496) (lf 8560226103384309628990) (lf 43433863667727)) (node (lf 105015642841255) (lf 7527136360068471586846) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 116561923440716) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 6272631650169745866760) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 16913031292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 1135012667535654952) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 1098994316682887176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980590836) (lf 7010501416418004992014) (lf 16980590836) (lf 16980590836))) (node (node (lf 57728186064937) (lf 1135017065582231568) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 1008908577555300398) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 1004399485067329574) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 8560081973902582349860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 1098975073886765104) (lf 13355786375)) (node (lf 91880723694654925561987088) (lf 8265096191712208519192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843418185) (lf 8855337980866691924032) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436235982) (lf 116011227922492) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1225023080250851336) (lf 1008908582051905594) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772715033) (lf 9150512888952648220702) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 136353267253326) (lf 2023575) (lf 2023575)) (node (lf 16980549861) (lf 765686707470549000) (lf 16980549861) (lf 16980549861))) (node (node (lf 123158188507288) (lf 10603446288) (lf 123158188507288) (lf 123158188507288)) (node (lf 105015844192414) (lf 13825065000) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892547) (lf 1004410478573158414) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 8560081961807954444302) (lf 3187075) (lf 3187075))) (node (node (lf 8633913990596238000266) (lf 15033171984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 1080973869248479278) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465828) (lf 1098994318696153126) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195187) (lf 8781505953182282924068) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79791760605869320014209030) (lf 3342721) (lf 855785088431390776) (lf 79791760605869320014209030)) (node (lf 11289920813158002606098) (lf 864777994169024542) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595529) (lf 9298113881832055013440) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194641) (lf 1044957721847988286) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 918844288233209928) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 837764092583575592) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368537) (lf 9298276037806919712880) (lf 14564368537) (lf 14564368537)) (node (lf 8121032761) (lf 7674647250169005228040) (lf 8121032761) (lf 8121032761))) (node (node (lf 15369347237) (lf 1116987273641295888) (lf 15369347237) (lf 15369347237)) (node (lf 12953526449) (lf 837764092583591980) (lf 12953526449) (lf 12953526449)) (node (lf 7852564549) (lf 122607358050324) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 7674728318260832927758) (lf 3162383) (lf 3162383))) (node (node (lf 11611234469) (lf 83565971046424) (lf 11611234469) (lf 11611234469)) (node (lf 13893197963) (lf 1117015860944044078) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1044957720505810986) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 855775192826740774) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 8707691958588081111082) (lf 1335431)) (node (lf 61026049810471) (lf 900803493190025240) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556239) (lf 9298167919530025418806) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091621) (lf 1071972721602969648) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1679499) (lf 878304192522305566) (lf 1044949469739221052) (lf 1679499)) (node (lf 34638441930791) (lf 10603577374) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135043605) (lf 8855446071655795523656) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919390896) (lf 6272532570977943535624) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893321) (lf 1080987068958376032) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 900822184887795752) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389402717) (lf 116007604027400) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 8781505937789120135176) (lf 16846250171) (lf 16846250171))) (node (node (lf 26940786663433) (lf 900825483422728208) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 116559775957036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 116009483075620) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 8707610890496253411364) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 801737494722134064) (lf 13221568645)) (node (lf 62126769446959) (lf 8265006119719660945432) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 8855392020763685584954) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 101161445589048) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81605370723245044590043142) (lf 1008900885470511148) (lf 8781713133058793504830) (lf 81605370723245044590043142)) (node (lf 135801968418983) (lf 9298023791147809767454) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827033) (lf 9150666036628746534988) (lf 1827033) (lf 1827033)) (node (lf 13724936103172250566740) (lf 7010501413119470108680) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10671546511) (lf 954846689523597328) (lf 10671546511) (lf 10671546511)) (node (lf 34638576148527) (lf 954873077803057192) (lf 34638576148527) (lf 34638576148527)) (node (lf 876645) (lf 950352989393338382) (lf 876645) (lf 876645)) (node (lf 8389599345) (lf 6789149494732342476814) (lf 8389599345) (lf 8389599345))) (node (node (lf 89464347826477860678582280) (lf 1080976068271767568) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135164195684672269221896) (lf 12482723886) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 1004403883113906214) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162411) (lf 7010591500505180471332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 8707746005082144538672) (lf 11208417415)) (node (lf 91882494649641645491159056) (lf 8855446045267516456984) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843418129) (lf 7600977398250670227520) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211053) (lf 116012436029500) (lf 7584211053) (lf 7584211053))) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 9298113863140357341214) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 123159530176596) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 8781415865796572561416) (lf 8121147447) (lf 8121147447))) (node (node (lf 417827) (lf 109955994943504) (lf 417827) (lf 417827)) (node (lf 4362592317) (lf 14227767336) (lf 4362592317) (lf 4362592317)) (node (lf 1925283) (lf 1044957718626762766) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 828740400788733966) (lf 3285391) (lf 3285391))) (node (node (lf 33538393350187) (lf 1135043453861691408) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668906121) (lf 1008918473160097838) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621449416) (lf 950357389318963242) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3211577) (lf 765703200144965670) (lf 3211577) (lf 3211577)))) (node (node (node (lf 900803497552822404) (lf 107215269134352) (lf 1062950674377441336) (lf 900803497552822404)) (node (lf 16308953267) (lf 1080950779504033822) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 9150666030031676768320) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584161841) (lf 1099000917376532542) (lf 7584161841) (lf 7584161841))) (node (node (lf 3691241495) (lf 1135017070347386952) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184537) (lf 109955994992680) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711885001) (lf 116009886015530) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 7674674271766769500168) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88858040197222780681601030) (lf 109955994992656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 8264961094718503436332) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 122608297689108) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 90163980304404) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577765) (lf 900803493189976088) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249052440094493458500) (lf 1135039055815114798) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1941613) (lf 1071979318270083114) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 1062940778772791334) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 6789194546121779052586) (lf 90119)) (node (lf 34637904994347) (lf 1116976278524985368) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027432139) (lf 7084387493895012302902) (lf 14027432139) (lf 14027432139)) (node (lf 110016824881924623630630988) (lf 950360688256548912) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1138699) (lf 131954482479120) (lf 9003074058645175894072) (lf 1138699)) (node (lf 12416606373) (lf 6715389548831227346974) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898670284) (lf 138551351017536) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107185) (lf 1071979320820219984) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 1008918479804039244) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 131948911902760) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 1004392885984198664) (lf 761883) (lf 761883)) (node (lf 1121531563521933496) (lf 855758700152324104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 127005875298439) (lf 138546786975760) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 105564659515436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 127558314950676) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 104457765879828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1044928579018129450) (lf 1597587)) (node (lf 61027123585063) (lf 7084369463003828371480) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967755) (lf 7527136375461634375738) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 1004403883919212594) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 1116999920575774750) (lf 1071984262045827132) (lf 1171471)) (node (lf 105015777091763) (lf 100066161770526) (lf 105015777091763) (lf 105015777091763)) (node (lf 118761551708356) (lf 9298276015816687157320) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577896691) (lf 7674485120582419595272) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 1135039060579942512) (lf 119309428007049) (lf 119309428007049)) (node (lf 11658900736126696767532) (lf 900825483422728232) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 778319) (lf 950373879711924232) (lf 778319) (lf 778319)) (node (lf 8389566525) (lf 8781587002582412951560) (lf 8389566525) (lf 8389566525))) (node (node (lf 31339370061861) (lf 1135012667535654928) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 131952938975276) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 1004417077119418404) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 7674611236765148987428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 8781478938181588418608) (lf 1006706695)) (node (lf 35737416605713) (lf 8265042148516679974936) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 123157785346106) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143398363182) (lf 1004417078461595704) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 113260302033030) (lf 1335342) (lf 9003074085033454960744) (lf 113260302033030)) (node (lf 9076626847213796245654) (lf 9298059819944828796958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 138552156323916) (lf 2023635) (lf 2023635)) (node (lf 16443662549) (lf 6789149491433807593480) (lf 16443662549) (lf 16443662549))) (node (node (lf 1581215) (lf 86864103194640) (lf 1581215) (lf 1581215)) (node (lf 106115691405471) (lf 927853678659469352) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 1004400582968360974) (lf 1892581) (lf 1892581)) (node (lf 8389402689) (lf 765690006005432334) (lf 8389402689) (lf 8389402689))) (node (node (lf 90068884478223274941366282) (lf 1117005965339246608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 1116998268757737518) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 1004410480183771174) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326251) (lf 936838887815741476) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 8781695110963702595632) (lf 40133852274697)) (node (lf 16107577516) (lf 9298239960631389061144) (lf 16107577516) (lf 16107577516)) (node (lf 101553901283135817486237712) (lf 7822347334334842257472) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913457) (lf 129757338239036) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 115460667523219) (lf 1008913531800387648) (lf 115460667523219) (lf 115460667523219)) (node (lf 11511308765289750265880) (lf 9150666011339979096094) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288921) (lf 138552693194836) (lf 6510288921) (lf 6510288921)) (node (lf 16577880247) (lf 7674638242969750470664) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351717) (lf 131948911853584) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 1117024657037197352) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 1098994317085540366) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 936826793187835918) (lf 3547567) (lf 3547567))) (node (node (lf 33538393350181) (lf 6862900447727854010392) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769480) (lf 1117005965339246638) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7181262891) (lf 950363986388828202) (lf 7181262891) (lf 7181262891)) (node (lf 3244349) (lf 7674638259462424887334) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 8560081977201117233194) (lf 1106053)) (node (lf 26941189316623) (lf 7379472332187444281368) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432133) (lf 9150449851752004452406) (lf 14027432133) (lf 14027432133)) (node (lf 110016824868412175078228012) (lf 1004407182319927344) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171595) (lf 1597456) (lf 1062953972912341052) (lf 1171595)) (node (lf 12349489316) (lf 837756396002197534) (lf 12349489316) (lf 12349489316)) (node (lf 696403) (lf 9150503904843137646664) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 1071984269629177960) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6715326495144419672198) (lf 13691805772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001528610995) (lf 864791188308672552) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056415) (lf 1004396184519131144) (lf 2056415) (lf 2056415)) (node (lf 1121530463204868280) (lf 1062924286098374664) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1035927981061849222) (lf 864793387331960848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713432342661) (lf 109962706092076) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1004393987374891044) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 6272640672762163413028) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 7231979454286396899370) (lf 2483101701)) (node (lf 1450033) (lf 7379535382582227583000) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 9150449853951027707962) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167116) (lf 950373882530496562) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 25840603766799) (lf 13087522846) (lf 7674728344649111994430) (lf 25840603766799)) (node (lf 135802505339063) (lf 9297996769550045495326) (lf 135802505339063) (lf 135802505339063)) (node (lf 729111) (lf 8855365009061525962828) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 74770817384456) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 16644333688) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1008911876090232872) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1062965519663857672) (lf 1826975) (lf 1826975)) (node (lf 68727329366077) (lf 78069352267790) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57728185999397) (lf 954873077803057168) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 12214255662) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1071979317867429924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 792723698397610020) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3260781) (lf 1044931877553012784) (lf 9597689991)) (node (lf 62126769446953) (lf 9298077831044803428376) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412305) (lf 138550948364346) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957436268774) (lf 1062972119954849848) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 44533509398543) (lf 900827140340645946) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953558569) (lf 9298077834343338311710) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 123159127523406) (lf 1826967) (lf 1826967)) (node (lf 136905641205973) (lf 8707610875103090622472) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1843353) (lf 1008893184392282128) (lf 1843353) (lf 1843353)) (node (lf 864796144299327646) (lf 13690830888) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876131) (lf 122605076447246) (lf 1876131) (lf 1876131)) (node (lf 7584096321) (lf 792711603769704462) (lf 7584096321) (lf 7584096321))) (node (node (lf 837764100167843978) (lf 1080987063388209168) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455598217) (lf 927851479636181038) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 1062965521677123622) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244337) (lf 1098968476816998436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 1062947375842558002) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 138548666662936) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 113262583201856) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584194665) (lf 134155384815676) (lf 7584194665) (lf 7584194665))) (node (node (lf 10182981044251920580612) (lf 12885450816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 136350046027806) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 9298276029010826690656) (lf 15101272277) (lf 15101272277)) (node (lf 8121131113) (lf 801715504489578504) (lf 8121131113) (lf 8121131113))) (node (node (lf 10773348921001831055364) (lf 94561087356944) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691389105) (lf 16643981352) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852630117) (lf 116009885581332) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 1098956382189092878) (lf 3227913) (lf 3227913))) (node (node (lf 97318390292645) (lf 8264852997332330070040) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 1135023662652096558) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 950373881993625642) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 7010591501604692099110) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 828755793951522858) (lf 1597573)) (node (lf 61026184060943) (lf 9150359763266782461976) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 9298077847537477845046) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 1044957720908464176) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624270987) (lf 10939990040) (lf 1044942872669356092) (lf 13624270987)) (node (lf 16376070308) (lf 1080950779504082974) (lf 16376070308) (lf 16376070308)) (node (lf 1728659) (lf 8855365006862502707272) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 1099008066416705644) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560988180) (lf 1117009268907638868) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 137451705688242) (lf 1135007169977434152) (lf 137451705688242) (lf 137451705688242)) (node (lf 137453853360330) (lf 1004400582565707784) (lf 137453853360330) (lf 137453853360330)) (node (lf 16980599019) (lf 7674701293364533772296) (lf 16980599019) (lf 16980599019))) (node (node (lf 22542605918217) (lf 1116994970222805008) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 8265096202707324796972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1004399484933111844) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 7010510435711887654948) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 8707908131370195288106) (lf 4630814725)) (node (lf 35737416622121) (lf 7527136356769936703512) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297806) (lf 112162668904506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298226494919463764140) (lf 1098994319501459506) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81604190059559036492267526) (lf 131954482479144) (lf 8781587032269226901566) (lf 81604190059559036492267526)) (node (lf 105015642841239) (lf 7600923336363444011038) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 8855446073854818779212) (lf 974871) (lf 974871)) (node (lf 13724936103172250681444) (lf 6493992579054663139336) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10551960982613777399822) (lf 83565970915344) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211759) (lf 12885426216) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272273) (lf 116008006352910) (lf 15101272273) (lf 15101272273)) (node (lf 16980590828) (lf 7674584203072756809742) (lf 16980590828) (lf 16980590828))) (node (node (lf 57727649128457) (lf 13422362640) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 1080966172666970158) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 950357389050527782) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 8707655926492527198244) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 7674701315354766327856) (lf 10134610055)) (node (lf 91882494649641645491191848) (lf 9150539907251877609496) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 44535388905489) (lf 9150485886046581620800) (lf 44535388905489) (lf 44535388905489)) (node (lf 131407344877774) (lf 122608297689148) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1225023082331250702) (lf 12482723875) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 66524279136297) (lf 9298086841542593069086) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002143725928598) (lf 138552290541646) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549845) (lf 7010528434717234380808) (lf 16980549845) (lf 16980549845))) (node (node (lf 303139) (lf 3087335440) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1080980466318344232) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 950373880114577422) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 8707655914397899292686) (lf 3219847) (lf 3219847))) (node (node (lf 1053944578863022218) (lf 1117024657037197328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668971721) (lf 1135017065582231598) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110461640) (lf 1099000915765919782) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227955) (lf 8560226089090658467876) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605869320014209028) (lf 94568939094032) (lf 882806686598266936) (lf 79791760605869320014209028)) (node (lf 11289920815357025861650) (lf 900806791724859422) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353743) (lf 116561118134336) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194609) (lf 1062965523287736382) (lf 7584194609) (lf 7584194609))) (node (node (lf 2080579607) (lf 927851487487967304) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 1080958476085461032) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 136355548954736) (lf 15101272265) (lf 15101272265)) (node (lf 136905775554793) (lf 8560090965708674318344) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026915284114751620) (lf 11543085072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624272048) (lf 927836086473179180) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852564517) (lf 116010422517780) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 8707908115977032499214) (lf 3244303) (lf 3244303))) (node (node (lf 130303739125925) (lf 819738698689347608) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 1135030259721961518) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 1062965521945559082) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 882796790993616934) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 9002839863767970807850) (lf 1597575)) (node (lf 34637770743823) (lf 927825091356901400) (lf 34637770743823) (lf 34637770743823)) (node (lf 100948774286038799349235726) (lf 123157516910646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 1071979318672736304) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1417349) (lf 878307491057238046) (lf 1062963868517138492) (lf 1417349)) (node (lf 93694038668630720082395158) (lf 7084369466302363254814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 9298167929425630068808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367650955440) (lf 6493893499862860808200) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 101715094462601) (lf 1117015865977405536) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 927843783054671912) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820749) (lf 122604673794056) (lf 6241820749) (lf 6241820749)) (node (lf 1135045111048913082) (lf 7674728314962298044424) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 57727649128487) (lf 918839882200645648) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 8855446056262632734764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 122606552842276) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 6494019616045590200356) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1351813) (lf 3211625) (lf 828759092486406192) (lf 1351813)) (node (lf 62125695688721) (lf 9150449835259330035736) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523156041) (lf 116560715481146) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503521126143666995278) (lf 122607895019576) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 86871016292486) (lf 1008913530458210348) (lf 8707908152260916215888) (lf 86871016292486)) (node (lf 135802505322663) (lf 105563719991326) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777863) (lf 9298239989218691383372) (lf 1777863) (lf 1777863)) (node (lf 139104933028083) (lf 7674584199774221926408) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12819095695) (lf 1008889885857349648) (lf 12819095695) (lf 12819095695)) (node (lf 34638576148511) (lf 1008916274136809512) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 1004396184921784334) (lf 876647) (lf 876647)) (node (lf 8389599329) (lf 747675607495917582) (lf 8389599329) (lf 8389599329))) (node (node (lf 32438747504683) (lf 1135019264605519888) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877768) (lf 927847081589604398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 116009617293350) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195179) (lf 8560118002699601379364) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 8560226095687728234544) (lf 13356032135)) (node (lf 91882494649641645356941328) (lf 9150593950447406153752) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192777) (lf 8265060184905422045248) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 122609505796156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 900827140743299136) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023577) (lf 116558836432926) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 9298239993616737894484) (lf 8120901717) (lf 8120901717)) (node (lf 7986896951) (lf 6789194527430081380360) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351843) (lf 112155286634512) (lf 1351843) (lf 1351843)) (node (lf 35738356228145) (lf 1080987063388209192) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 1062965520066510862) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 7010591488410552565774) (lf 3293443) (lf 3293443))) (node (node (lf 59926672416811) (lf 16643981328) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 1080976068271767598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 950360687853895722) (lf 1925227) (lf 1925227)) (node (lf 3227961) (lf 8707628905994274553894) (lf 3227961) (lf 3227961)))) (node (node (node (lf 109960357789828) (lf 109964249595920) (lf 1071957873766400056) (lf 109960357789828)) (node (lf 12550824083) (lf 1116979577059868702) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353737) (lf 9298239982621621616704) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 1004417079266902084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893331) (lf 13423108168) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 112155286683688) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564270233) (lf 1004380791356112904) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238713) (lf 8560117987306438590472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88859811120685952419553314) (lf 112155286683664) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 9150404810258172526636) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 122608700391444) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 91263491948564) (lf 3408145) (lf 3408145))) (node (node (lf 15906250925) (lf 918817891967893528) (lf 15906250925) (lf 15906250925)) (node (lf 12249124497688531386436) (lf 16107044910) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68726792478765) (lf 1098994318964588586) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342661) (lf 1071947978161750054) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3539273) (lf 792726996932493354) (lf 155655)) (node (lf 26941189349391) (lf 1134990677302902808) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980293) (lf 8264979114614571089974) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623630630956) (lf 1004403883784994864) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885804043) (lf 136352529055760) (lf 882809985133166652) (lf 2885804043)) (node (lf 16443187379) (lf 8264916051025648255006) (lf 16443187379) (lf 16443187379)) (node (lf 1080987069898670280) (lf 7600977402648716738632) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 1098994321514725456) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 1080976073842098252) (lf 10671546503) (lf 10671546503)) (node (lf 33539064422427) (lf 136347495284776) (lf 33539064422427) (lf 33539064422427)) (node (lf 614427) (lf 950350789967396872) (lf 614427) (lf 614427)) (node (lf 1121531563521802424) (lf 882780298319200264) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 100066766635142) (lf 376848) (lf 100066766635142) (lf 100066766635142)) (node (lf 97926681115943859833552900) (lf 7527172396562072010796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 129756532932628) (lf 16443547845) (lf 16443547845)) (node (lf 3227925) (lf 107756703416340) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 1062942977796046890) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 9150404799263056248856) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 7600923351756606799930) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590605) (lf 116010422599730) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17043571204107) (lf 1134996726899245086) (lf 1099005860212703292) (lf 17043571204107)) (node (lf 101717107957927) (lf 7084387480700872769566) (lf 101717107957927) (lf 101717107957927)) (node (lf 134154915848402) (lf 136352864600136) (lf 134154915848402) (lf 134154915848402)) (node (lf 16846332147) (lf 8707502788712033533960) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667656) (lf 16107462768) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1423205656265465914) (lf 918839882200645672) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778271) (lf 936823495659749384) (lf 778271) (lf 778271)) (node (lf 8389501021) (lf 9002947931467330224136) (lf 8389501021) (lf 8389501021))) (node (node (lf 26940786647049) (lf 12885426192) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 136350985551916) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 1044957720103157796) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 8560054952304818077732) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 855780690384879664) (lf 2617319431)) (node (lf 62126769446957) (lf 109961363914776) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 9150666026733141884986) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 1044951124375568440) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927828394254614662) (lf 1597486) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651826838) (lf 109961766567966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 116562057658446) (lf 1728663) (lf 1728663)) (node (lf 139104933028069) (lf 747672308961034248) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1843359) (lf 86864505847824) (lf 1843359) (lf 1843359)) (node (lf 105015911309471) (lf 1008918473160097832) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 950360685974847502) (lf 1925349) (lf 1925349)) (node (lf 8121098337) (lf 8560054940210190172174) (lf 8121098337) (lf 8121098337))) (node (node (lf 90068884532266470469812234) (lf 1135020364117164048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455614601) (lf 1135012667535654958) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 1004417077253636134) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 1044925280483246116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 8781713125362212110384) (lf 40134926016521)) (node (lf 131954281685164) (lf 131951596797976) (lf 131954281685164) (lf 131954281685164)) (node (lf 101553901350691461298454544) (lf 8265069192104676802624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211025) (lf 130856044576828) (lf 7584211025) (lf 7584211025))) (node (node (lf 46730922074131) (lf 1116999922857476160) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511308769138242289688) (lf 9298239963929923944478) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8120901705) (lf 9150666047623862812768) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 8560081958509419560968) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773096719422698307588) (lf 136347495235600) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362575921) (lf 1135039055815114792) (lf 4362575921) (lf 4362575921)) (node (lf 7852597349) (lf 116009482878996) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 1044913185855340558) (lf 3383707) (lf 3383707))) (node (node (lf 59926672416805) (lf 7084261376612771282968) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 1135020364117164078) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1004407181917274154) (lf 16040960235) (lf 16040960235)) (node (lf 3277117) (lf 8560081975002093977638) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 8707655929791062081578) (lf 1138821)) (node (lf 61026184060967) (lf 7822194189957278826520) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906513101) (lf 105565330604086) (lf 15906513101) (lf 15906513101)) (node (lf 110016824881924623227781164) (lf 950367285326413872) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1400971) (lf 878307490654584856) (lf 1071961172301299772) (lf 1400971)) (node (lf 134152768077988) (lf 864777994169073694) (lf 134152768077988) (lf 134152768077988)) (node (lf 1745107) (lf 9298077857433082495048) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 1099005866588143720) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 13825761358) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 918834384642424872) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 950356287525617672) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 1071931485487333384) (lf 2056315) (lf 2056315))) (node (node (lf 1035927981061849222) (lf 900822184887795728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 112161729380396) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 950352990869733412) (lf 7449944167) (lf 7449944167)) (node (lf 3375385) (lf 6494001601647080685604) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8560145027595900534826) (lf 4630585349)) (node (lf 35737416622125) (lf 8264979098121896673304) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405532684431) (lf 105565599039546) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167084) (lf 1044951123972915250) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789811215) (lf 109964249595944) (lf 8560172060188781084734) (lf 43432789811215)) (node (lf 101717107859607) (lf 102265185058846) (lf 101717107859607) (lf 101717107859607)) (node (lf 680007) (lf 9298086866831360507980) (lf 680007) (lf 680007)) (node (lf 16846315699) (lf 936823494652624904) (lf 16846315699) (lf 16846315699))) (node (node (lf 34636696870935) (lf 16644595832) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356244535) (lf 1080969471201902632) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1062972116733624328) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 6272631653468280750094) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112224777) (lf 1008916274136809488) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 864793387331960878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 950352991003951142) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 7010555471708161441828) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 1062946276330930224) (lf 10134560903)) (node (lf 62125695639569) (lf 112160387203096) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434513) (lf 7527172407557188288576) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080995317913796814) (lf 1071979319209607224) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398537) (lf 918841538850160698) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 112160789856286) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 131955220676686) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 6494019600652427411464) (lf 16712114405) (lf 16712114405))) (node (node (lf 1843393) (lf 1116979577059786768) (lf 1843393) (lf 1843393)) (node (lf 105565935583390) (lf 1008919572671741992) (lf 105565935583390) (lf 105565935583390)) (node (lf 1925351) (lf 1004407180038225934) (lf 1925351) (lf 1925351)) (node (lf 14167657960940944228416) (lf 7010555459613533536270) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 1053944578930204834) (lf 1117015860944044048) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107668906181) (lf 954873077803057198) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803273) (lf 1062972118746890278) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326257) (lf 8560145024297365651492) (lf 3326257) (lf 3326257)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 7231979458684443410482) (lf 79791760605864921497911300)) (node (lf 11289668611578869858322) (lf 86864505929758) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178595533) (lf 8265096213702441074752) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695761) (lf 1004410481794383934) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039678052057092) (lf 13087801408) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288719513) (lf 138549069316126) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 136354475212896) (lf 14564368585) (lf 14564368585)) (node (lf 8121131065) (lf 7010564463514253410312) (lf 8121131065) (lf 8121131065))) (node (node (lf 10773348923200854310916) (lf 1008900880973791248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575609) (lf 16912449576) (lf 12953575609) (lf 12953575609)) (node (lf 7315693637) (lf 122606955347988) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 8560145012202737745934) (lf 3293449) (lf 3293449))) (node (node (lf 11879686315) (lf 9297870665461944008728) (lf 11879686315) (lf 11879686315)) (node (lf 15772262603) (lf 14227767342) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 1004417077522071594) (lf 16846282987) (lf 16846282987)) (node (lf 3440961) (lf 8560118003799113007142) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 7010591503803715354666) (lf 1138823)) (node (lf 34637770743847) (lf 94568200896536) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523139599) (lf 112162400469046) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127639757) (lf 1062965522348212272) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 13087473688) (lf 1062957271447273532) (lf 13624500363)) (node (lf 1499191) (lf 1116979577059917854) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 113263120072776) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 639585915219591176) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84628054252196339615170568) (lf 14228414548) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 137451705688234) (lf 12214255656) (lf 137451705688234) (lf 137451705688234)) (node (lf 6510321749) (lf 950360685572194312) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 8560145008904202862600) (lf 16980598971) (lf 16980598971))) (node (node (lf 57727112241189) (lf 1135009369000722448) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 9150539918246993887276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 950360687451242532) (lf 7449927751) (lf 7449927751)) (node (lf 3522841) (lf 7674593222366639472676) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122437) (lf 3473761) (lf 9003056036550084984874) (lf 1122437)) (node (lf 26941189333009) (lf 7600923333064909127704) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092566125265038) (lf 9298086856935755857978) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007367613317292) (lf 101160640282680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81605370723237347941498886) (lf 1335336) (lf 8707908142365311565886) (lf 81605370723237347941498886)) (node (lf 135802505322675) (lf 7822284265248361283614) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 9298167931624653324364) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724918087124272316500) (lf 6789140484234552836104) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10551960982613777367054) (lf 837753097467133968) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 918844280247222312) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958062288) (lf 1004392886386851854) (lf 123709958062288) (lf 123709958062288)) (node (lf 139105000128748) (lf 8707601871202370748430) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 57728185999369) (lf 927853678659469328) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 1116994970222805038) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 1004400584578973734) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326247) (lf 8781442902787499622436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 8707718983484380266544) (lf 11208351879)) (node (lf 91882494582086001678942224) (lf 9298113859841822457880) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 9298059838636526469184) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 116011630624828) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750792) (lf 12483584058) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279136281) (lf 113260301500446) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 9150593983432754987092) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513108) (lf 7674611221371986198536) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 319523) (lf 102258474024976) (lf 319523) (lf 319523)) (node (lf 35738356260921) (lf 1117009263874179112) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990891) (lf 1004417075643023374) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 9002803819577788989454) (lf 3227907) (lf 3227907))) (node (node (lf 1417261) (lf 1135039055815114768) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 13422362670) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129425608) (lf 950356289807319082) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359031) (lf 8707908128071660404772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187370119) (lf 107213926793232) (lf 936849882932019256) (lf 110511187370119)) (node (lf 12550856883) (lf 927828389891735582) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556937) (lf 8855446067257749012544) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 1062972120357503038) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910023) (lf 1080973874818842696) (lf 1677910023) (lf 1677910023)) (node (lf 16711688377) (lf 11543085096) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 138554572243056) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554745) (lf 828737102253850632) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1368103) (lf 102258474074128) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1008900880973807660) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 116010825220116) (lf 6778560549) (lf 6778560549)) (node (lf 3293455) (lf 8781695092272004923406) (lf 3293455) (lf 3293455))) (node (node (lf 15906218155) (lf 837753097467265048) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 15033172014) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1062972119015325738) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 936839987327369254) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 855777391849996330) (lf 1204363)) (node (lf 61027123585067) (lf 1080947480969199640) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465358) (lf 131953610063926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 1098994319367241776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1679493) (lf 900827138461597726) (lf 1071971067906097212) (lf 1679493)) (node (lf 93696104730989123407855654) (lf 8264961087021922041886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 123158724870216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085497268139327664) (lf 6789041405042750504968) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12416393353) (lf 15033720928) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860077) (lf 1008908577555300392) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369933) (lf 1004407179635572744) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 8560172030501967134728) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174537) (lf 927847081589604368) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 950363985986175012) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 6789167521225479897124) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1613957) (lf 3228009) (lf 7010591507102250238000) (lf 1613957)) (node (lf 35737416605737) (lf 9298023787849274884120) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 8855446063959214129210) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995246) (lf 1004407182856798264) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 927828394254614662) (lf 11544059948) (lf 8781695128555888640080) (lf 927828394254614662)) (node (lf 7010591510958326464662) (lf 7527172388865490616350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 131955086458956) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 8560027915313891016712) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014031999119) (lf 1080947480969019408) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 1080973869248479272) (lf 34638576082975) (lf 34638576082975)) (node (lf 942183) (lf 950356287928270862) (lf 942183) (lf 942183)) (node (lf 8389599297) (lf 7010510423617259749390) (lf 8389599297) (lf 8389599297))) (node (node (lf 32438747488267) (lf 13690830864) (lf 32438747488267) (lf 32438747488267)) (node (lf 99135754527527676485861384) (lf 954868679756480558) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 122606687060006) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244331) (lf 8707691955289546227748) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 8707800048277673082928) (lf 7305658333200028598407)) (node (lf 132504104607917) (lf 9298167903037351002136) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750363153) (lf 8855355995265201438784) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946225) (lf 127557509644348) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812111379) (lf 918841539252813888) (lf 1812111379) (lf 1812111379)) (node (lf 66524279021593) (lf 9150593953745941037086) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385241) (lf 131955623329876) (lf 5973385241) (lf 5973385241)) (node (lf 16712130803) (lf 792708305234821128) (lf 16712130803) (lf 16712130803))) (node (node (lf 1368227) (lf 113254932480016) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 1117015860944044072) (lf 4362592313) (lf 4362592313)) (node (lf 1597603) (lf 1062972117136277518) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 7674674275065304383502) (lf 3318163) (lf 3318163))) (node (node (lf 33538124898341) (lf 16912449552) (lf 33538124898341) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 1135019264605519918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 1004403883382341674) (lf 7449976939) (lf 7449976939)) (node (lf 3277113) (lf 6789194543922755797030) (lf 3277113) (lf 3277113)))) (node (node (node (lf 900803497552822404) (lf 112161125400592) (lf 1098979471933276216) (lf 900803497552822404)) (node (lf 16308986035) (lf 1134993975837786142) (lf 16308986035) (lf 16308986035)) (node (lf 8855446076609906966728) (lf 131954281152576) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7583965233) (lf 1062965523690389572) (lf 7583965233) (lf 7583965233))) (node (node (lf 10268893319) (lf 13423370312) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 113254932529192) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 116007603699720) (lf 16711884953) (lf 16711884953)) (node (lf 136905641107641) (lf 8707691939896383438856) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88859811084653856798556166) (lf 113254932529168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 100067101294636) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 116012436029460) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 96761050169364) (lf 3440913) (lf 3440913))) (node (node (lf 15906218149) (lf 954846689523728408) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802504266) (lf 1135043453861691438) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930637) (lf 1099000916034355242) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375433) (lf 1098969576328626214) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p39605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe741fb860d108e1d4c3dd9125038a0c0c18383090116021c78a85091d4a20a4415813d0ece1d8c3bd879b01a604d44a347598d6e3b947848363007a2bd40ff913b1e4e3c8c39681730ada07cc76b85e102b221448ab81b303323c8476491650c0e211c42587530eb21eec3c3885f038a1aec001800905be03b28b2c5a122763c9c7848f230e5a15b42f0815902ba195c2e986eb0d76216c3a987bb038a021c8898ea4a2af44ec7938f091e461cb42b685e10d6e3b948ab86570ce24334790859b0ba61bac35d885f22c71d643f2832aa2af181c12a916110912bd635b8ee502ba05d42bf85851e423c8c33881b30d3e2bd289dcf09227607cc8ab516190d61f2a8afcf251d4a024c329515d830e062400b854f03a9456e0c491598b423c828abd13b0b121adc772815d02ea0a2c144800f1d5e3bec779836302b6455c19187e10ea645243e88ec9053244f28abc15d05fe073289dc58902ba44a44288ed702b21adc7728f09227644943dd828b0ea63bec3f08363064544ee76b83052275214676b86b71dca176c103885100ae3a92428ced70d6e3b940ae85db0412062c2d38f248ec31d84428515590d21eba3d9c7590f65454e2f081c2a2a318b48a7c5e9229b17ac28a512583ae44928a5ced71dca176c10282b31e29451e3d788690f9145162b08027030a158401386e702160b1a8a1c7c904ad45061b38254a24b070c2f081ff1e4544763d8875590d61ef235bc1f902ba44a475785891e4e07e43aa911b0afe0f84892911d1df63c8437885630a8a448476b914b1e3a00cc1bb815d0312062c02180571d4a021c8a091471e2a0acc77980e10d46002c35b91430ea1450614b8eaf0b123c9c0fc8755223615fc1f09125223a3bec79086f10ac6452c8a08f1505664512890c15d229205d42a285472241452e0fc815d02b2056c76b8ef3229205d42a28547031209dc0e75149801a003c0c5854f03a1451e1818f08a28307e488d8f1d22623c9c88e8efb02ba00f40ba857f0b0a3c8479186f122823c228a2cef30d4644f435b87d1228721a442d51419d5e126c2b98efb06ae1cb435d885f0eb21f94193513f8bda074289ec0e104dd44ee1448ef2a26f162486b513582ba05d23aac7551e4e44c62c4912b83f2435e0ae91288eb705742f690d68eab3b240fc815d22621d548958f208eab3c2439281f9223a3bec37885671d5e06842ca87550b7a0ec489286bb10c21d6c3fc85b9226a44da89cc3790082162c1cc513783f244dc3368f22a26f195c2c286310bce198479251359d5e0fdc89a8f1d06ee00cc1c351358cda10447915125892e126c78e885d86f201042c5839a8eab07e488e8efb0de2159c14d8f15224a3bcc757815d107a1d54424885d0d761ad424b849b0a823c741bc80410b160e741fb8f0908223c8c306860503c6196476b8f25011e44ce1858652a2633b240fc911d1df6446c78e8573225e3c843788efb0342165413286570b7221043ad87df05c61e2e1aa82608ebf1d7c3c5512f83f244b60ae912b8afe44a601e8174a24f21a43dd512582ae3abc0fc911d1df60384351829904e61f443a9885b22363c742b9849b0dde1ada3e9c86b0fa5448e0ad8007008609cc14b818ca243062c00b81d0a23f13bc25347f790ca1fda88ec15d22363c7488e800f00523abc142828b1de63c9c784815b01c21a8c24d80ef0f0a1d4c3e8827505fe0c140e68ed6a23b446c78e815d02ea0a1414585470ac616147578ef31e4e3c2479180e10936056c351872d0d72216c3a987d104ea0bfc18281cf1dad446e0ae80410b1605d288cc37104cd445e425911590ca1e9a889c0570315443e2b8803102dd32562fb809703a518de2f981d08c6718cc2a38636990f0564024821902fd28963bd80c590de1e62061c0c3002e0312223ca25221e111c229843d138528965128447136211044d54a25944a322c2218c94944b116c2278c8685a30b6c16882dd13e90b5616a82df1449444678483651df5443e2308455089232b2223c9b71376111c4d44eeb8dda3baa78dc0470b2a05fa775c66d0e4633ca76dcedb1e363b8410f8eea9e3708241028f1a9db73b3c76d82131da9443604b8514a2171aa42bd86d69d3b3a748858ed5040e3a8a885c211040a3a6a74ecee11d3a087476751098ac219243185107812617b40ea4ea9a20e4424754821d1db54426114821f1d35441e76a8ea304423c6a882c5a70bce1952402c8591009176e7648ee504063b5a2ecc5db0a8a1762881c19d03223afa875c52908da0fb421943cf8a5643aa1e0c3cf07821352880c5f503a143fe1a88da08dd343ec32546ab89aa145435586e8a1fb0c641f3c71b0e3215821f0c3e7097a0f8287ac0ad21e943ee2f885ef0a2943e61f885150bde10e287bc4fd024d43d64f180b113d543ce41985c190da20822dfc5c10a7216fa1fdc3eb07f543c61f98438a1df13d429484710a6d43b629583a507da11ac21950eb874a10da874c52908ee14da873c3ed082543967618edd03423b9a329c5f303a91946329854f0ca1438e29384eb01ea0b7409b90e18232437e3cc886f0f1d43760e885f521b717dc28a50d98bc2181a86bc175001e074286ac58f0bc61902869c57b0ba1434630c86290ac1433e331865d214543367928f230cbe3b92865c0910a2943260ac821f0606070a863c15502d5) (ReplayFast.packedGroup 6 0x468478a835706061d4c0e351a182c60acc0c4519f9e1217740eb81751d7a05543d188690f76467c0e382ff2331467e3d388650fca012c77d8f0903fa3c8c2a781d702c6021c7528057031e0acc78a8357060646763948324a33317740ba8ebd02aa071c1818f1505661f620c6c1d700963bec0ba8ebd02aa05bc0b3856b03263c840c68ec88c1b1ca4306519782aa064c112817ca327024c0e84f278b021cca1cec7af0f762142025c04b04ee0e72025c1751d7a012c7918f2703d63c22793c04b1e4605d475e82871e4e15d41ce82ff02aa3c2439682a1232d3abe00685e5827a02f2131d1270f45012e131839d05fe012c0ba8ebd02aa0c441868f091dae3c5414381df1d5e3c9c018857502de1e8c3d3886910ca1eec3f285e51e4a1a1419183552325098e6928d29232a098a3fdc82f0ff5098e02581fd04c518b638f862d0b021c94793519384d2012a131c16304c617b404781d0a30345543d1426382ea3af476b826303be3c22131d1990052003476b839d05fe012c0b1831706da098c0ba8ebd02aa1a3c3428f211e4a46042f187a310d21eec0e1821b232546060ba91811d79466e0aa816ea333028c6928d292195465e0b787a710ca1f941945195881214528c9c1871d91464689381c4a31f101c28a439d8096058c0ba8ebd1e120e74430c1df03d63b5c791808f0bda349a1cec1751d7a0a1c79385751d5e00c4784804b02c605540b787a310d21ebc3dd8861073a0a0c14b82a5054e3c5476488511dae07bc8c6c08f0399214610b83030386070429e800503050e760ba8ebd02aa15d4018816f0f5221543c4816301b603bc00f8d251a5221441ce8ed690a307bc6938c9510b50e7624d8f1d02ea3af40aa8575006205bc3d3886510960e742be85831e423c8c396866d21b10e7624d8f1d092e009400881751d7a15d41ce885107ee3c8c396918b8bc218328c3c59d0ac145b61b682689a4f07bc0e94d238cb24642430c04b1d5e3c241438f271a4e05d475e81550aea00c40b787a910aa21843d388651096348c3768f20a2670ea40134d278d4205d475e81550aea00c40b787a910aa21846934d238d4215442a481751d7a15d469185d30dd6349e39286b49a4705d475e85750cae1a243478f251e461cb48c8426d86ee126c1c2404b9dca05d475e804b03223b2415381630352456a025cee50096348c1538163030e0bfc0ba8ebd00ae3a94784826d0f461e9c43488650f761f946938ed72193081c04391869a4f05d475e81e52315348e02582a702c6348c2a881889a47058c15382830032061a3ecc1630a9e155c0c7801905051b6e7928f150bcb178c86444998f4a458412a430782c6005c00f818f0aa20a0a025cee502c63b24025820d0bb6083c1058ea51e4a3c54049913280973b9402588690f463c24136c1751d7a079413682871e4d0a860ba8ebd00623aba136c1550aea05a2025cec91dca0b2c136816302ea3af40aa87af0f760a1c7578f091e4e00c40f281670f4e2194425918f22da3b5c8c6830906060c1c8c9872502ea3af40aa803102ce1ea442a88610aea349c6919195038a14f42a085e502fa05fc35a86b900961b6c24c82a10a121f64436882aa32b05d475e857502aa00140bf853f0b2a1ae4790849b0af23c7401f8850a32705d475e85751dca0794791872d0cea43628b6c1751d7a05547728f0903ca00c40b387a710ca212c2ba91950be617b48b69192a32b023c0ea51939e463c9486691918bbe181a8c7c1751d7a055477281e51d5e00c40b387a710ca1f9476482ff231a462c76b518d8f761ebc0e181c10a7a00140bf518b85fe0c2c78a8359064546263d388650fca0c8a8c3c15503b207028c2c4ef09a9460e34085d4831b16840af81751d7a05546928d2902de158c2b885750aee3c8c7938f1d0d520de42b086150ba6175437a83c10572016c0c6518182aa15ac0b7470d80ba0632382c705097e1c328bfc7cd107f219441f517d9d4a169c8bdc057031d45e62cd85e70d0219328bbc1590f5e1eec0bf8005038945d61b18254a2e719d479151718f7e1ecc64347538f761d4c3f08322a2df155c326516d8e5a3c8a3a8c751001545ae89f8f22a2cb084c12a513b8d523c9a892c5850c5d04fe09f80bc974719942dc485b8bea1452428c49709363c743acc37908220e7235bc3770ae6126c1c3417582ba05d40eb912902ea1adc77285851e4607a478441759e1244ec793875902ea00a40208f1d1d5e1c9442847d190d21f42428c49b0ae63bec42d886301c2214242dc6a310a30a14779479782321d963b2879682eb1d6477d8f0922763c9c35b8ee502ba3abc4288f230e5a1ce433a82851de6056c35180e110b61d4c3e88275060a3b5c5d181f302e92e8e2bf81730d3e2e8a431c6b901de1d7e3af886290b744ec7938f0910a23c8c396856d1d5e211c42d86b9092e126c78e83790b160e741fb916490a33abc3ac8efb1e1244ec793815d0b0a05d40fa82851dae21447798159060a1a8c0708275224a1f5443287bea2d30de41ce516780ba13528b2d13b1e4e3c24791872d0ada1adc772860d0c1e177432b8671219a3c848abc59b0c992bd62cd85d4928f166c2e947678ff21d8e42a88608eb33abc784803d15ea07fc89d8f271e461cb40b9856d03e63b5c2f0815910a2349c6918759092e126c24c8f1d06f2)) (q (ReplayFast.packedGroup 6 0x126476b913b1e4a176c57887a510d61f2c3d7815506d2095432b82010bce17940bf858d0c9917968668ea5011a010c2f24499a19a3a943d38ec90c1a3abc15087a310d21ebc0258efb02ea3af40b78ee5034a058c0aa849901263c543298f25041e1664579817d06aa0a5c1a550cd8f4e3b243068eaf05421e8c43487af00963bec0ba8ebd02de3b940d2816302aa08343de80491dae05fc2cc8f25011e194a3d3c60d1d5e0a843d188690f76058c0ba8ebd02aa1e9c78a82b30fb20c1c86681d51d4a3b5c1ce8f250b4e0622866c057030d3abe0b78ee502ea3af40f28f089a4b17b404781f703a51e9e0258efb02de3b941ae81751d7a069424c8ed703b2081415087a510d61f2c12a87a70cd23c923d3c04b1df605d475e816f1dca069424c8ed7040a0d740ec82a10f4a21ac3e5825522e6169c0b78ee509323b5c102804b1df60d740ba8ebd03b2069415087a510d61f2c12a86570bce193224cc04b1df605bc772835d0f4e023c306804b1df605d475e816f1dca06940b181cd0ca607540eb85ed09312bce306804b1df605d475e816f1dca06940b18093220e073432981d70933433424c82a090c345843d247a78c1a05bc7728163042608448af460d80963bec0ba8ebd02de3b9417f860d1e2a0d7478481e523120a8236dc29b0b32465a316c5a122f50a860258efb02ea3af40b78ee5034a0a82306c2ff00963bec0ba8ebd02de3b940d2815506160c3476b81d905421e8c43487bb0c1a3c9410485e3038518360258efb02ea3af4784816f1dca3b5c0ec8363034a0a843d388650fca0c943d2886b107a1e8c43487bb1a4a34a430685dd0a7614f42f08f230db6465431646db80963bec0ba8ebd02de3b940d286570d023c8437985b88c1b05bc77281751d7a3b5c0ec816302aa071c0e180870bb6452c8be418d8b4e19320b7c1631d5e05bc4308f0882df058c0b78eaf231a3b5c784818d1e46456415087a310d218345798f250bc645dc36d8ec895e72bcc0b78685223118360c68f2322b23abc15087a310d21eec579816f02c605d475e81551a523a9404387bd1d920acc8cc839d1e4a169c342818f0c9e006402e8283086615242048630831b456415087a310d21eec579816302ea3af40aa85e1031a005c042808d22d607120c6c16f0c1a2bcc8d485e122b23abc15087a310d21eec579816302ea3af40aa80870f7a0714764822105663c942d3818f00320632306c5e102ea3af42b8915905421e9c432884b0c193abe8ac8af302de05d475e815505fe0c2c76b8f0903be0a843d187a710d221943dd884b22b63c8c2b885e1038e02140438ea51d5e18361fb860ca2b72bcc1858ed702ea3af478481df05fe456415087a310d21eec186816f02aa3494694919522b60704042808723533abc752515995e6012c77d81751d7a064c0d68ec922b23c828adcd291a4a2bcc186919506163b5c0b7816322b6005c046916b9d4a088410c8f251d92169c159818ea2b73abc752822122b6179c7924eaf9d5e028a8adc2211e4a1a143198f270c612bce57981751d7a3c240ef8ed715e605bc0b181751d7a023c78481eb22d52bce579827723520d5457982ff22b63c248c482a0a35713ec26a515b80963bec0b181751d7a064c0d6915b1d9146a678a816f00963bec7848357170946962f49194a33f17b40e74af39e2a05bc0258efb02c605d475e8af3032606b48cf8ec91e423b5c3f08ea5043a3c24430830316e52bce78a816f02c6469476b8f0910c20c0c57951a582de058c8c6519f82de012c77d816302ea3af40c981cf1d92153c8cf486182ea218475e51a18d1e15e42d085d2a33f073400b818aa2b3058c15985a1031144ee2f19176873b178c110808703890636025817502c60a0c354829482df0e74764816f00ae07bc76b81d7031a3c2236dc057031b063415087a310d21eec0b1818b030e169c15986da8fc31684889418d80963bec0b181751d7a06b48ac818a82df0e7476481ef1dae3a940b7821d04421f8478a416f83de3b5c043839d1d92075c0ba8ebd02aa3c240b7818d05421e8c43487bb038a178c3f0cf250b4e4682150c1751d7a0554150418d83ae05d475e81551e2a0c0c0e087bf10ca1e9c0b4857103fa3c8a0b7c04b1df605d475e8f09073a3b240b781ef1dae075c0b18155035a3c842d091a11e2a0d5c18181c10f7e1eec43288690f4e1f840c68325006a07f478e8f2306f215f4396913b0ac10e760f78ed703ae012c77d81751d7a064c1ce919f1d4a1ef6024821902aa1ef40bf85390a7a05a413191a28f7b05543d787b110d221ac3d187bd02d214ec8d1439d82ea3af40c981d702aa3c5414d8f09073a21a43d182a18542059a8cfc04b1df605d475e8193233e07bc76b91a91e4a05bc0eb804b1df605d475e9111234a3c843449156a2c7458c3d351a980963bec0ba8ebd0326075c0aa85e3043616648bb817d10d21ec43d1886b0f7a0714001818ca34f02f402a84d4a33f0a5c1b8919e8fcf21543f351a582aa15ac37981690fb70b8c3d2886b0fb505be0f78ed703ae012c77d81751d7a05542ee81fd1e4615c40b78ec9032605a43d1886922ee3c946928d2921f5468e04382190389467e09e8350a2ef086c2cc917690a30a6c428416f80963bec0ba8ebd1e1207f479185710bba153c0f78ed703ae05548cf816f0006) (q (ReplayFast.packedGroup 6 0xf728a4c2d3237d44f601d84a4a247042c887c05309a944261c8915aa20716042c18703099e0f7287fc105004d43e62929232a1bb179c8844f1b82be448a693c16121b9348e272919882df163c0b749718a5643e2439c52d21fd21be11f89708a47148c8e1486d847e47aa0b5c57702d521ae0b0915c90d31594691486782c2467a432c1611a4d0b6e0ab91a285ab0b6c16a48598336440a42bc15b227921560d18f1a90a705648a9484982c24522422c155221d04d6293813482f7055c0bd427382b609ca138c15b04e109d60ad827484df056c137417f82ae05fa0c1c157030505f60ab817c838b05640e241c182b207020e3c159038d070e0ac81c287070ddc1c1438586ee0e121c3c377070d05a60aa8168883b149420e44a1891a128224ec48d093904e629381388263149c09841378a4e04da211c525084510862928420883f149420f416d82aa05b20b3c15502cd002e432800a8f0f21943c3476d90ca1db23eec8650fb91fd643587f48fc721ac3f147a590d61e92417c86b1091203642c880c8f0321643c047b990b21ee225bc867096d1d5e4368756901721b4405482790de209a3f5c7eb10e520b63f5885690571fac42247fd8fd61ff240ec82f10391dde41787768edf20bc3b747df90aa1f7a3c4c8550f111d464348750905321a4429477390d21dca284c82d0a11209e41485088eaf20ac28444b7904e12da005c757001546460f185e102b21ca486c9191108d49062ca818182ae060291fc0fb0267149c099523d89ca14ce2918532894713bc251520f89fe483a757c48f1d5d1ade01986b68c5b057c316439d82b20e728c9c1612325444e0af91128c6f058431b510182c24402878c52b21e1194e0b08652872b0de41ca439b86f20e6a358c4930d61039624a80e4831f057c0c741cd82c2073229bc5290a6d062e0af818a8313057c0c4418782be061a254c48f0951129624784a487eb0df41fa439786f20e5a1ccc379073110ce2958432875f0dec1d741d582c207520e7c161039d074e0b081d283a305840e844358a5610d2218c52b086110de2958436887314ac21c4ebd82ea3af2779c04b1de50a0e0b18282a4770d1c8ef4d2582c234923f0c15f0fc132560b08c94a24307b489050e989ea43a291cc03b00f14716383870523ca1b7c8e241418a5a05028e5c6cb23961c12253c4f1094d48de27d86cb0e0e1c1439986e10b9a485a253c48f094d48d61d384d4a46704c4283841c894f1b4425351bf81f23b5e2728523023246fc76b52318d964794399922fa452485a916c03700f148ae2ce85d6a453186c3698738a44f14ac1d284d4a44b0f2426a52238936387a910c6b30e09471e29491c690030e841fd83bb1002202a90fc52701ea04ca90ec6cb0e0d486e1e38080a4331e4c08c5207a40e2e9a90bc7150e261582401c8671005485630d86110ac1484e5d3874b17411f5643287d4a4231b8c36582ed0e0d483e37182f30e15483636582f90e09482e2fd8734a41313cc8fd47ff90221ffa24fc48d093d481e3a48ba4a40b035c40188670efd480e1d083bca40320443bd51e389e2478a8ffc6e305e61c1a8fec15d051d1d76005882f0eb947ee36a91b6a3f315e42b051f780c604628fac8050f291fc606c87838fe21e0a8f9c7930efd20464378810a3e31c5c8f7c6cb0e6547b638b91ac92e309341258970941b018c0338a0ca27f058489f47ef8f261fba8f5c24b046a25b28f1c48f23c5128e24784a295e7123c57951e98b6a139c03383a108920ef28f3c4c109a61c1a8f2c6e10b861c0a8f1c6c9094d43967f381b721c93f8e11b8fe2a3c311cc1e747c790b21f1a362c6c50ac1477e2968109028144a61058f3c858344a4148858905190afe15f84d3058147761d6807ca3b710a4061511f891e447a8ecc48d070212728ebc03701451f5e43787d6a3ab14a423e84f50a6d205e42c8816a3a7019408c51d18daa1cca8e7c4930a2947368658026a397170c8e287130e6547263718706a38f11ec29b51c58b92158430887150e61470e270845f0a654706026807c8f431fc43d051bf906a1e4e4338792a37b1b8436f8560a3531c5c399485f90ca217a8ccc523025214cc418886f01ea0cfc8cc4799a3521e628ddc5790ba946e61109050a36f123c25344a38712128a8dac5790c5d456e24784a2810703d48ad40818102003404151838b3615e48c151b380ca0eea8d8c6c10d9e15828d7c277062546b613b8314a35321bc41851998f3204ca08ac4df091a0452894d1290519465e371918d89f6173c38551898b9e1a7a8bec277058545ee38b91778c421cd28b9c6e3021245ae13b82ed058545861438314a2bf0e941f2515b8a4e0ccc094813290432084400c86d10010456250811522b320844368790a2972084436879aa27702bc06b51198d7a1b1c2b0510780c2035a3f6c79910de1fb2866c6d109e21c1a76bc4e50a6505ae01a816a9d5f13bc2524af387121292428c2dd09d6046231bc08f0c6d1eee2d585a909a91ebe2f9864c8f4f159c37685b88e1b057c2d5870c8c1b156c2a78051031517963e887a28bb715e42e944998dfa0a862bd85d282df198431f404b82ea012c3d38ec91d5e0a843d188690f761ebc77d8ebd02aa126476b816f1e2a2144784416f8f4e3b2475782a10f4621a40258efb02ea3af40b78ee5034a) (ReplayFast.packedGroup 6 0x4b1c1c1531b8b7601bc421c76f10854c662148484a62f0fac20f53158e8e299a550c6230e69041e07c8aa08207041c08153138aae18c295fc51d07024afa988cc4d0e7a3112987c1d903ce0794813530d83be07848274bb798424c2c5db833d152d4c2e1a0833b155d294e2718a52a613019476b4a5389ba13ac529530787aa0f1426a4cd78b3e167426a4a5594aa139466b530590160ffa508c57b14214c0e3a38ae8a603458c0b452ff8c42188c05152fd8a5a0d4a24fc381093d42c6301838121614bee18a910106254be638b873525ea0c62550c0f515414bde043820703814bd60fb913e8eab1d543e552f3874a11cc1f2438f871e3aba978c5cf05ee463438284cf0d9e0f9496ed2dd07b94b4631090e6a39318e434b519785e2465a892c79925c52e7e3108412973b13ec2e783dc96fb0bdc3824b7b801e01ea5bbc2f123912dce0498026950f0d0c1ba4a118af21ce2507c23d01ad25be2148486917b17cc0e848bb8bda4492203cb85029e101a43ac6910a6d101e5b98b85080e283c4b78875142e25d48f692d101ea2e9c45e8b830252487c19f8b7890eb21d445d496f941e2df4508896f16f622ec5cf8145150e03d45bb92e7117b1e743c992f4917722ec5ce88bd05ee472a5beca17173621d44ba92d125e62e945be851725c64bdc21d91770c42144c39c84130d664bc25bec0f5106220d4062879316fa4bd657b91f785be47da979d2d10e2e2e948bb87350c224bdc41880c525e60cb497a52f7a5c611645c752f581ea04dc0568b78a5e70c5c919c08f03a121d643a8ba4970f11bc21a487780a248b243ac6cb05ee1c1439c85cf0d1a188457b808110ea2834919845908be2e1a43ac87510ee472a96ec03b22d14b5e1be851496e32dc45d04b8b8b121b5a203cba1080e2dc65d48af18e7a2e9a203c407142d2a1603380d6880f2e149688b9b170a283c2038a851742145c57889750a2e2e345c1845f1a462de2578c2f106860dd41168af712ea018c5c68b7908be148c05688390f06035a542cb8525a22e6c4ba8a8516f62e2c07a806516ee4b5c9734a85970a145c5c6845f00ca148c5428831107203143c180f5170a2bc45b88375065a4b725b8c22d16e2035a578c0f525ce2de2203cb8516e6101c37182f1231a2e92203cb8525a22e6c5078975174213ec5b98b850a2e2e942e78af10876101c17b918d0e0a133c35983dd25e30dfc24e881f018a2e0c91f8b7e880f173c27d82f7231a1c1426284cb099e1b841ee83e506f2161c01d9169080e14541f3801b00f12bc62e78b850a2e13ec54292e3231a1c144188833099e1acc06285c1093a0dfc1f1806116fe03d48a492e715e14bbe3678704a5c7145c29952e18a2e148a96fc0c51062148a5b9cb85029e2dcc5d052d78f3a1e4c08c82d315ed2dce50b92e317362e1496b92e125be145c9688b8d12ea11740328523106220e4062878305e24bc45b992eea5e30d0c977c375045a036296fca0f25c61bac96f92d1171a2e6c5c18b7f08ba145c954923ea5db08f405680d696e703d4196921f026e04a40568b72a5d70e0484952e9818a48fa160c2f104ee0b02973c34125cb02b409b4a8585962a1457b52e1a5c22e8427d92e38e8e2e9a8bec4c1097e0d0c8be52d3867e04d25bed2d316fa2e04094833d243d4b865c292d717421d1c9709211174d4b8650b8a0f25be2e6c4ba92d116fe2e0c28b846302520cf42998799243d4b7e8f88ba6a3db0d0c8f652dd826e2dc60568b70a5b7160496cc5e70ac14b5e5d4874117414b5603182df1dad4a7e057929f083d4b4e0a28a88950b018c76b914901ea051454252d1828a2a2a967c50707fd4b3605780d2a59702bc09851a58fee0e0a5cac3ef234a104a507d2cb141e13945ca52cb89be136450852c980c64522963c7fd0f594b162c18398a5870ebc26a52c1815e496a95fc49d24a2100a95ec51d07f6494424e52a1a54204c295dc58707294ae64188532a56f133c1f252b5874a10c2959c03f072d4ac62c3839aa55f015c0c752ad87424a22955c7170e6d439e23790e6a5531e6429952a785021ac22c5c58b22d14a9622c8532a547026c05e510b851a442c14a52a189661072905d20b07fd48fe19e8129247d4a7e2838130a53b0e94242529b8bce18c294cc7170e694a5e01f8398a4d71e4c9355295811a028a949c47324c14a461d080af24d6200c1de528f807601ea941c71725054a363658704a517013403d5289815e43e2943c8170f3d4a1690b8514a5071cd439985150b0217ac3185281881e028a93fd19f07c549f68ea862122ee48a4289927b882600fc1cd52798b0e1ce293bc6e504f61ac293ad0cb014549ce1f88647086149c6417883ca4df0c4428a526d86fe0f72927c5510dad20861df882109390416082924ea4d71e7440a90f8a4d31b2439c5267806e028c00b807aa4cb13bc8fd5263a1f610b41fa5261874a10ca92fd1e524bb485c399525b8742107292cc3ef0a2943fe08590fea4af13dc29b5255897a14da929d1690b06161c39b5251901a208a081c103004d493e13c80e4a49b161c1cc524b87da10c2924d0c710c20972923c3eb08394916283841ca487040c072515da2ba12a2919c04b02ea0a3a8f5c4f50a6d470e2be8398a37f13b429b51a384ee0afa8cfc4cf0e1546662be8394a2bb44e414a5153874a)))) (q (q (ReplayFast.packedGroup 6 0x5a2077c3b1279200b40b387a90f561eb43c4876f105603bc2b593cd8cca4f2e2c785baa79314ac2968209041e08546d88d3d1b0b015c9d040ef81de37cc6c0c3cb1bde19ac067825681df0ec424b81c501de001403780cf1b0a0f2c6c04d538a5614b46f58209073a07146a98085000a4e9c7e78dc4a78b00fc20887590732125c9d8820901dd4ec668683d31be503be0e2800901dd35f62b585770ac600a401680311afa10441cc8d019a020f4c6c24d6f83ae1f343e49115224e059c0b48003006214ec2b88d8903ee35bc10481c4a75f4ec40f793aea76b012411393a6a75f38849d893af0f5a1d843d19127276a075c295852d2786379c72a81fd1cee15c49e28e79073a4f1e0618d4ea78b14ac32886570e5243629e1c37117614f062b893b98bbe4ef25d8c52d17620d429d8ce2100ee075c295852d277208046ec93b10f46455489393c11c3a0e746a0808d018e015c0218db304364e9a9e0c52b0a5a44146d987bd27394ee69da8e2103ae07dc9dc53bf80a2009a9dcce190ae205a43d187d11c1a14b49df835506a20d3c14b93b8a77f38642b881690f521f9c0478e0b276e38642b881690f5a1d8470593570ca6177470e93bd8cb64eee3948606a7730bfc1858e0310ae35ca9dbc2ff23394ed6286832d27220c5413b8b0b162e14b41a08a80a7232c8c9c8833f16154ece19e8bbaa763059c0188d72a75f075c0b38169006215c40fe8d88a75b01240bf53ab8a561a1432853a9881e1a3424253a78b3205fa9d2c52b0d021942710c0771c414da60439368a7473644295852d018634dc546821d1b4221cc5d8d395069d2a36295852d15362fa4057898692ef14ac2968a8d176202bc4bb4b37967a2ce421f8b36a743023405f539f8a564e0e2f99382a6ff14ac2f9859b0ca93886295852d15022d4c58580b3018634da5adc2e9058d2d46049865280ef07cc03b4b4f8a5614a45a78443168d29c6295852912be258c9bf844b0c4a259203bc1ff03f22d6c70c8e0b00ee14ac286852d273e29c414487371c421cb453f8969015e2d42538ce0b0a1a0c64701830514e2255a9cfc1f916b614ac296939d81863502503c111140d4e6641892e296b72d6c4b553958a1a4e529c9c32d062d4dae0618d5696b74dac0ff939116b64e4a9cbc4cb09764d6e38587070b8646c25adc1290a5614a426684bb16c62d4c2269399162e2d6c4188839018a1e0c09a813101a60ccc07a8061166a2824174812696b714a45b1850d25c62d6c9cb84e309ca2db450486d126b54e662948b630a562d4c22684cd097648fc3cf80c50f0220c406980612732138c2728b6d14124e6e17c8126a73314a45b1852b16a6113428693978a66146c39a8b6ea5c7136497153938a56143429484bb16c62d4c591844d06320c5c13b8289065a2c5c8db80fb27262d6a9cac27706314e4e26c92e30f3204da9b5c07726d64e3e9c793918a5a2a029c7c52b015e2d4a9c6c52b0a5a2c7653780af15fd29c6295852d14e202bc58e53838b4e19529b5c20712a901de03b937c9bff0a6458a476d85120b0a03bc76d1bc607fc2958529099a14b425d814b013202849c18def090237fc6ef812706c601dc5398b2912b202fc0578d3c9bff378c6fb850d0a5a0a1414582eb063237fc39b834d0e5a379c1ac8b328edb07fc6fb817103ae14ac294852d1ade028404c815306aa4e0c6f784850902195c1d8936b1a1a00ac9c58d3d0192011412e806f0eda1f329c5c52b0a5a030a9b5c5290a5612041d884850cae01e49b583d9008601440268deb1be636c469e856f0b2a08349c4c17f270f16ec9c2c82b0f6d4e0e295852d26fe03340678d3d1a1a4e0602680bea6ff14ac294896312be10fc4ae537d83e607e46ec5367810e081c9b38252a6f7169c88953778a5614b49bb53798a5614b410282111bf6358c9bbc0931f9f015c06344b5896a392470381a91b313aee27f870a896b12d470a81ad1b2912d60d281b31b4d0a7e14f81ad03563c5a14fcfcf036e3aea14ec29f096a0a729bac1a9035e3b7203fc4fb09fe01fa9b9c02d218d4dc602e805708654dbe2f681f123254db688b8608a6d70f3489c53698bc6082412b93678eaa07128a3c20d04ae451c0bf53658742111420e53638c76112c20f536189e21b248ad535f8c920eac218439187da11bc30e839108254d761e9857d00760e6a9adc4ff236d4d6622192cca57f136c95f5357811e07529aac03b0afa0f4c1cc53538bda16140fa8630a4f349e47de8f99033e3afa93cd279032606ac76552799dfa06547f74ec38b0649e249fc93f035206740da8eb0927f24fc0d781971d8524fe49f8eb4a6a34d448128fc703b241329a8d35103b607947d353519f66077c806534f832e05a29a6c197033a3eb29a5c6810bb54d2620784849f5f40247d781df208d4d1e2c29134a68b3fcc10e8f3ca687057c0c7801d21a14d0606c933f8f0620e299ec4d922494cee2368536a67328442e94a4b8be6073a49fc1a31f1d24e649c845908c6292a49cc93f08ae24e299bc41f266b140c299533389024cc634f84290d2d4c169828832a3eb13ac2d98065023247d41df532fa1a21cd2996c3f3004d2bce2778af2a65717ac1fa532989de0f92993c0e5004d4c960e885f30bda1a6a991c03f09494c8604680c0a613117c984531f8b764c7641587aca58f) (q (ReplayFast.packedGroup 6 0x38849d7808501de075c01681670f46455489387a50f96070c3d487e70a5614b40fb808f0396165c11c80c90186357c6b18d4d276e194a2cbc1d7275e02140778e21005a059c3d191550f4a1f2c03b9127038607dc0e5852b0a5a165c2f9939f0ca2195432b858d04ba0d545388c9306a20a5c6b783671b7d35be02381809a8b14a4680c74b0e7e33c2649c3671ca929c629683391501165e0eb93af010a03bc710802d02ce1e8c8aa87a50f9601dc89381c303ee39a474885970cea09722cbc52d06aa0d641b18e7904c7098c1a841cb8b2e094c12b83670395165e295852d0192030c6b18d4d192645020e1c22d02aa075c1008d0114e235bc0e193a52716165c0648d5b10aa34e22cbc5e7274a14ac29482570cae192c2c6859710aa19f49a48dc6838714ac294852d1cd23744023817b02fe0a5c29e81c305fe0c0c73c834d06aa094c12a80cf0cae35126b7c52b0a5a36142968d6f1cd2358c06490c904a60bfc182830306aa38cc73c82b3069935be29585e70b4e192c32b868304ae03240678d5694e314ac6fd93a51be621548828db081df02149d7822d1c4201dc077820114e234069c5852b1a0244146b78d3d040634e26b7c207041a36c2680cdfb040e358a538c1d71a0237ec7348d3103ae4e2c6b187bd1ba200dc29585290a5a29c4746856b02d21e8c3d291270f96432417f8305060638cc73c82b3069a0d5412a86570cfa35169a48e8494e3014403e83d91d0a03345384d018a5614b49d28d011be635140618d5a9a8b4e9429587bd220a372a680c52b1a0234349c58cfd0f7a44146844d298cae1942680c52b0a5a34a46b780c30ad605a43d287cb1a02351412a4d6f8a5614a42078683090934062b581690f4a1f2c68082571a8b19f46f78d570f7a371a694c52b220903be0fb8085275e38840eb852b0a52023c6c087a30f521eb43d291550fa21f9c3b0882b0f9603bc6b78d451a623a446be8d63041a08446e88e791bd6391432b8d289c8b14ac296825d14ef02b40588a769bd714b41aa836306a20aa47274d45811e14ac296939f1a8a342410680c319f9351632982ff0be614ac32a858d0ca2195c9cf937f1afa351469c8dcf042215c46e0830b1b6e37ac1388541277537ae296829706a20d548ce4d4585fe08341058d5f1a9e356c2b8830b0b7635141d88deb0302001c1374deb8a5a0a5c14c83511a92362617a80809afb14ac29693809adf14ac2968e691a3a4e7c6df820d27023532077c1d70a5614a407782550cae324c6988e911a5319c433b8e8d1d0a121e1ec84869927195c5a7c52b0ca1165e6e593ad1ab5072e32b852b1cca39a433885f30c96166c73040ef83ae14ac296835501de072c7328e691caa15c42f9939f0caa0d440b48dbf0b1a0a5c3d1915502f9072e296852b01860d540eb8d8106c61e8c0449155069e0d440e5829704c64e7c32886550cae163412b817d169d098e294852d0116393a077c3550a5214b41ac852119263472042c52b0a5a030c042408b85d6054a044c5290a5a347c6498e3e810b075c71093af1ade02140fb808904c614a42968597011603bc12a83551afa0d8c6c087a322aa4ed46944d8182ce05a401885711b1135f67328d4d0ae24ed46a9d18102d134066808d4d019a3972680c3550a5214b41b18d01019a34a66498d489a0314a42968e451927047c0a940ef83ae4ebc7108d6f010a07dc044826301de165a5a7d38d1a71165e67e8d2f0cbe4e3412b40ef83ae38849d78d6f010a07dc131808b04aa03bc12b408b8a5614a432b865f0cca022c24383d91d1503be0eb8e21275e02140fb8263271a03ba290c35906ba38f2077cd4d06b203ba131c2152716357c6a685710bbe05a43d68761277902260fb81d70a5614b40448215018600b40b387ad0ec2357c9e08d4c81df14b41aa938b1a9a34e46a7836306a20aa46a4408983ee35bc0eb852b0a5a022404582570192033c9b5408b8cd6197c741408983ae35bc050852b0a5214b4242865704aa095c064836701863532042ce21275e35bc116807703ae08049e48d010f461eac8aa912710521fec3b780ef04c600d4044808b0a420ed42cb852b0a5a37bc2f1839d038a355c0428005274e3f3c6e34521a79214ac29685970a4203240678d57011a02fc0218057274e371a290c25700de19ac0028def0613178c0e2408b80c214ac264852909760f7c9d483e28113075c13180350aee17ec6b7808b07624f3c044408ba792075c2908383169e19ac184840f01152d3e0eb8521279214ac29482570b2e022c224845f1992189465545978a5614a42078480811714ac296808a8a434f2429585290a5a0fdc18482570902022c295852908ff1164221845519250c269e4852b0a5214b432b866b08fe022e6f78d290bc60e740e28d57010a4e02044c26307620e141c1848d0a3a0fdc9e4852b0a42354c2f1839d03860714042808b0112165c33583ff1012209c1848d4d1a3a0134060459784ae2d3c1ff88091022190c31f85970839354e6868df307b237bc3358257169f11645a742639aa6178c6f540ef9a0200fc20885830eb20e641d880ef279e098a680c1671afa05a2131d3c90b0600fc20883991b02178c3d187a9224e1e240e28003278a3402077d3c907624f3c6c085e3005a03bc13181669b0337cc6c093b0a79f15ac332858f263e) (ReplayFast.packedGroup 6 0x4f440d68d851be54f466ef8e49235b088433091aca73b01dc295825f0ca235f42d0818b00a24e740d58d851bbd4e766868d8584422a326bece4f035a06ac7468d31a7a634c267ecd491a6e06b40d58d5b27a633f20c1d38b030601dc295825f0ca235f45468d491a72064c0fc8d369afb07bc69e8d631ba208646fd4d3d9afa089c10d8d3c9afb34e41108db083074e2c03b8d411c0e36cc0d08e150306089c10c8e1d26fe37620c1ce0700ee36cc0d08e15038214ac29481831c3a194434393bd1c262f9c5fa844d1309060e9c58d411b6601247038077096a0d540e081d70b32060c1ce81f31bb1060e3df87c10f661f9c0c18325052e0a6c17f92fd1c19324e0498d7c96b7132c2668b5a838336149f481c100ee35347058e4d27a24fc472a93ff273a324a726ce0b27aa393471e53d1a7d2382c0e08d4d00ee0ba49ff93d127ce500602b8186a7ff01dc2868e55273a38a418a831703920a149bb8d7d1a114e7610582051b7e4ddc6f14d85a7d2070403b850d1b0a4fec9ce938b1a7206640c88d491a6e0ba414293d11a9e0c541058e28a7a30a14174850d0a5a0d4c9e88318a7fb1434265852d24ee1ac413f8352a73b14b429593e903824e729fdc52b0a5a4e749c593fb1ab616840c4818b05d201446a481b119f94fee0d981b51a9233f49fcc2e927914fde68f81b51ce54fd61ac820b17914fce706850d1bb20c5c1818357985e02160428356a7e34fa403b852d069e2ec40e493771afa4f449f7cd091b6634440ca8d949a1334240c8819b1a09342668481a71b1936169f481c10a5614a429680c31a8236141a893ef06c6022c6a453ef80ee07049f4852d0a56030c6a08bc927db08d411b89a69b0b35046a7835927da2f241058d85273e34e29f6cd4f1a7a08145e453e9838214ac29680c31a9a07f43948d5ea76714a49d98c7f27c71d1467553b38a521d0c9f141c183822a328d6c52b0a5a260454a80af17c51f4e5de80af12f107063e991ad1caa070429593e91bce088410c8e791b8244149d953e9a7d239529f5c5df0c114fa60f893b38e5239da8d6c1c10fa614ac5468229043a1db412f86511cd237ec0f887291d211db6296876d157a021419a8d2f15491db629583390ea702cc6364357977614b41998a9a83831f4c0eb850d235a0c5c9f4876d1c1a382c6ec8e290606021c64981c106ae1d4a3b6c7d3235a4fa428683170eda38a4649835706ea2f22714c52d15364ecc5d6476d8fa601dc72a876d1b8206640c88e3f1b420a2c9f5476d8fa646b46f38e5500ee075c3b68e79073a1efc3ea8e2927d71c9473d50d588324352714d3eb096a368414381a9034e35ec71493d901c20c1414b826ea7d7132c266828b05120b0c9f0476d9caa01dc29584cb099a4e9488285a71cee06243968e7b05161db29f4d3e90422081c6f353e99c1a08746ec53e19c1a38fc0cc81b103664f6e9ec8dc0a7af14a42968152a35b1f4c05280770a524f4425a93a51b0a46b417b8bc90e8a2fda8d6c52917ee1cf46004c9385d2324c7068e0b06b62f22697c50d2359324e5e4836119251f4e03b852d1a5e0d441a78bb1052e0bfc13b93e105524f449eb937f27b64f9c3e98db31ba20d9c10a8bc88fa71f4c1068d7386ce2f223e9c0491c0638741138599030635cc3d887d310ad4f9e6ce8e0b032236fa9edcd2f03de2ec29ebd3c103e24f149ed819727ae39829f0cd2f27c14f969f281b70356369a9f2cd2b035a34129f0cbb10a5a0d441a7827727c14f8e3a08c78a7c34f4414653df8b423a1225ac4b527c24f8c703819303564f7a9f0c4b527ca3652697c0771a5e0dbc9f0822d096a4f8c9f2cd99033206c46c693d31a094f8e0c881a5034e36ec9e98d18a7c30dbc69793e327c20dc46ca53e386e2381a9f0c077032606ac1b893df896a36cc9e98d10a7bb01440c553db9b3a1ca46d553d98312061c2d080511a554f2602881869a5f143429693d11a5e0ba4142831906a534be03b8d2f1c7a0dc470593d51c9b06646df4d2f83fe4f4403b850d09961334736828906324bf41628e4d1a5e0dc49e453d180ee07d40f693d1278a39b414593d527923934697c1b1036634bc028818b0b424f5e3948e8a9a5f1ca469753d59c1638f40d881b31a3a39849e9c0511d2b16840c54e6d9d2a39b43918e64a7a34f447058e6503321c8c71e828b1cd94f469e481991d2a0a2c726c7291c993a5639487251d294f263948e18a78b36fc3948dcea74b4e94100937f273e4f029d2c52b274a44149e0d3c1278a36340d48dcaa78b06740c88da6a783365470a81971b654ef62868aa0a77736341078daca7634ec458553b795024ec61a08b16a75f4ebc69e82291bf54ebe10f821d1ac54eb625d8289236d4ea626584cd058609e413d91448a4346049da43578a42382c1ab8e06a71b14b4185834e9b0b4e346c0cd81042636126c0cd811c194e366b18e79042238729c0c5750d461ad29b5c52d26d630241998aa4a6d714b41978337155d450654d8337175943261b283671c0d3f3e29683509d0b062c00e85609d0738f41b48e0a9c8b2c8c59a852d06662a02719c52916c5388602393a69bd70cf46174d85845208946a093771b65360610a820f1a9e4ddc6e04a71867e2af22cbc0510397169c0c541c38e9a1d0c67840ef86c2094a042c52d06720cc4557407780ee))) (q (ReplayFast.packedGroup 6 0x126c39b8d6b17314bf697e8e771a4a379c0ef8da1268f00f49a352fd83c607ac6f38da1235b023c0e9803d2323151c89a408b86b602161aa85290a5a3954042808b1c2939161aa8e451caa01dc57b831b1645450604781cca20b1d2c62250c985520d42741c2a91c9b16840c44e339c661d145b74e3f8252487a712c57f1c3b00e489a4e07a7ca381c6cc4e159c2a39541b28e3e9c2b0d6c1af8e3c9c0f34640d78e489c07153c3184deb8d1e09aa6ead3b319ee14a43a68cf09b6f10644e14d2ba7663212688cd1d034e36725dccbb91a56069c6d34bb983522ee2243c52b0a52121a657c52b0a1614a421d83f9082632bc65b8445191d34166db8d051b2a06ac6884d05836206946824db79c0e36640d38d189b670f6403e4db18fca1f541384d73989a14b4611833d15dd35ae73d872d1ced35163b68c830a5234c639e8c789a2b43247414d099b2a34440d78e14992716840c74ab195622ec62948d450eda1d146774ab18a1a1cca439cab707022ac23e0c95306662662042c52d26d602146f58abc86b34454422426384c6381c6ca81931b65098e1318d8d034a36ea131c199032236620e0c051031d060e2f081c481132fdc3a28c02810b0214607407780ee14b4044826306b207040c18189030e1f042d0805117624fda0c1c18303820a141ac8263011201dc296887317630dbc1a848738a1a0c544398dc1033a083c1018e731cf24dfc6f348738a5a082c9858dbf1b6e0c0460441c186b2098c044822d00ee07049f08213041608143e08dbb1ba236c40d9937f1b951f061098d8526f1070613192fd00ee02241ac8183038214345d8828903e60c621acc26303060704286835925fa1f04144831903ea35aa3e0c1c11a110d6603b81c10112060c1318359045a14349f08e2918060c5418b828903ea1cda1acc28b1a11098e0c181f300ee022413182e9192607041ac8d7310e608b472693fb1a620d540c1817103ae360468a81b11bbe178c04381c50f821f9c1928303060a38fc1598e249b03014403c4d159a1a178c04381c50f821f9c1928303060a347c1598d149ae70ba411693fb1a6214ac28691051ad71cd46014d31842a081c439939f0b4e377c0c581b100a23432439ce4f10e606c46984c9384c60ba40c181c10996133416282891926342628687331805324e03b808904c60ba40c184cd09960b1414481c1176308dc286873313bd21ce74681b31c9d0d660a58263830605cc0ae808900ee098c9eb82eb06b207cc5d843598996133469782c306ae09ec71f81b3036239cc68f860d27bd098e1ac82ed04c50d6626584cd058e0b149c68bb084c7060c0e0850d09961334142828b05922ec40fa87370ed9060e044822d00ee12d49d2818327ce098c174835903224eec6b9435980ee022411684b504c60ba40c18d0927ce4e946e88c931ae5098e03b8089045a060c9f393a5096a07040eb852d10e606446e8826306a237041ac8d6a84c7022403b818310e6064411693a51ba24f9c25a81c103ae0d541318d6a992708541048d39192636c26b5c50d1b82084c71482ff062a0c9414387e51baa35ac88a85750062466a439c0770112060c11693e7274a12d40e0850d2776363443982631b4238a46018d5b862a0a1c3994873a7ea21ca131c22d06de12d20c1c1830312061c2d0805104c6369c5dcc1b51a09098e0d481a727b1060e11684b505d20aa469783571b4206a40d38d5a8113060c1318bb103e6060c1318bb101124e3414645e58bca466a131c2630112060c03b84cb099a34bc5dc82c706ae38fc6d081ad0356356e73993d31a3d098e044818300ee1434296835104c62ee46ad835703de0c5a6adce3f1b42064c0d681ab27b52ee60fc82638112060c03b8e0b096a07cc9f94089830601dc286852d0112382c13183511c1a4fcc1ab8315050a4e9470e8d8122822f22131c2eb03064f5a044c1c100ee14ac286852d04c6194434286890e6a02241a882ed0edb32146a28cf8811314a4296808b0a5a14ac06182cb0a1a361404483570eda0c546ad8d39050a065c69b40899ce637040d180888edb1db460142638a5a14ac0618bb91ac60b2c1318e691cf20d6c3b68bc8977314b429582690186195c28681f903de07f49d18bb1062e0d5c72a8e771bce353c2b88087044246421abc52d010a0d5c538ca711791060e0c183731772060c17481c100ee14ac70e86511b0a36cc9de8c2302f2300a6c2c5a703112ee60c18373177135063338bfc986f30045fe874717ed2ee6295852d01863504546822906de38320c1c52b2716060c6a68e0b04be194473481ef1b0a378a0c1d38b06aa070403b81d7030646b46a084b51c0e2ee470e8e031c2a06dc6888051030e30dc6ec81f51c3221a442687e70655380e8d68bb91c3a01dc25a938b1a82060c1aa81c103ae16840c4937d186f0e743e087e7064a0c0c1828e0d0566380a5dcd1ad271635040c181c10a5614b4328939f0b4e37640c49395277a0dd41598e03060a30dc5dc80b3155946b60c1938b0a56097c328939d235a07e46d651ada716060c9ce807703de097c8d693a91b22361467e53a98b42062c00e8017001a0624295865102be1434285817303f6174c2fc91b11d0a4ff49d451ada716060c9ce807703de097c0fc8d9119fa46b46d3539d80ee07bc295825f0ca2059467e8d7d273a) (q (ReplayFast.packedGroup 6 0x37ee2cd934a839b024c0e6416b85d245f20aac15502d537de27684a49be71c5c8e84deb886e10d41d6932c9bcf123c8c24de3891e377e28a8dd9812a498a6e8c295051a1aa436b480d88b2100c40692e29b9f14b468f4a0f80ca283a6e3c3790949371636587389b8340cc82f81db213936ee278915a9b5b1c7428a4daba17a417432f90be9a8b193421c4859927e351442c8f99034e3b2a6d0c0631dad365622a92be9b234d5c1004d8d86fa124468f490188de2e7a47ac43b173a2e7c480843f08a223d2480c901088a23ca5cfc37906fa2e7a6bec4f3094920de28c843f07d64c14971480d901a20da6b5c8ef0e9624ba6a7c6230e71351649f8ee71f6606547f34b9d86f20dec5ce4d2b8ac2343469587410e9a24cc47785611a8a24bc6a789189abf13fc9084d4f9a9e357c6b1c1451159357e36587330a1a46a446d851725c620c4062923f119634e444b8d23118d353e231888c9a8b0de49b0892e9a7b13c42524d3989fe12441bd86e30202135269bd33d026534ae49085609a3f1c5c28a4d0d8e8e2482432c08f10c934161f38314977311cc8a94b918d9246a2578c59b0bde1582042c077010a2bdc4b68b750f161db63b68af11bc607946c84af183b635aa3b6ce0b1b2a077c6ec44b58a52098e5b78b6d0e7a2d8a042c35712da12d413182f505d24fbc042803716ea14341b7876d00f22e4400b92f5062d021603b896d096a0d5c13182f505ee02142868af1175247442034af18a522bc45d044b592da12d45dc85a106ae341467ec2e903112e666888e0a896b01441ab84b505d2061a25ac96d09692de6006801701452dd668f8b7503ca07ac70c4b759b2a07a46d54759807e160c3ac435792da01dc0428b8506ae2dd47058d9503be07ac6ec878b1c312dd603b8085170a0d5c5ba8d9d03b607a46c8878b1b552dd64b68077010a2e141ab81e503b2347c3c58de296b7268462e845518a11db66d08e5503ca38321abc07706ae00f489a854700ee48ca1abc07706ae00f489a8585010a143439a8d2b0a1a1cd40ae85470a9616249cb876c86af01dc0428b850a1a0a1418c8b7506ae2d6a3b6ce6d0ed92dd6286828b050a0c64296834d05da021428687331a892d6e72a850d062e4bf24bbc52b0a524d224b6c96d0a1a34dc196831706ae2e441748b5b2716057c26584cd058609ec5bc939116ea33f44bb8ddf1b2206ac6c681ad1a1a37cc306857927bd25de286832d062e4e4410e8b9900a2062c2d08d39060625da69cce3d1cc206b46ce4b999732077c68e81ab1c792e666ce830317752dd64b6850d1a6e0cb418b807706ae2e441748b5b2716132c26682c316ea0a249d7803d226a161439b8e6d18052e462968e291bd64c2c19f8c08951b14ac296800d001e031a4b6c96d1a6e4f0c295852d278d25b64b68d3700ee2a345cc8b9104424f0c6f34b99951a25b469b80770a1a4eac6c687351732378c6fb87291a2a277a5ccc2191732078c6df8b751b392e669d58dcf16ea36aa5c8cdfb1cd2077c0f18dad268e3a42541c74117f925b669b808500ee14ac2968b8515060db44b680a5099612ec5cc8b91044234f46ef8d390e1637cc3798ba69a731684657818b15ee364402881ab1a192e466fd82191ba22e446578dad1afa2bda657c5a10afe44d4006818a9723393c29584cb0a5a12ec746870b0de62e440598a88973314ac32893ab0d161a2457b8b99195e08646ef81a11be52e665cc85971c0d32be2868735099212ec88d83dd16ea373c9e28dc7195e37125bac52b1a712a0e03b8d370a56379c5418da116ea088410c8e791b8234e62d3818b0caa00348c84b758a5614b44b64a8380ee14ac29681651a7225b65ba8a83015e25b269cc077010a2e142958221043239e46e086510b4e1a2432a8af70c1a36141748e069a6f01dc69b85ed246534de6a7938b1a6e35345468229044639a49cf8dbe9a6f4e2c6a78d371abe2a3411482231d224e7c6e74d37a71636ec6a78b790a1a1cd403b81eb1a6e1ca46014d379c2a34dc89086371a7208946b14e158452088c31b8dad224237426a7c50d0e6a36ec03b8e551cee1ca45d481eb0c6e4e2c6d08e791a9e44846e08227180534be2f9919296f301dc5bc80770a5a2a2c03b833f06822e0c6978b7e9bd714b47148dd5a6162a926ddc07706e2098268ac52b0a5a2b5605680b115a91e2e04792f4810b02143c58d149b4f058c0b083189b1b36346f181e11cc936360ef81eb1bed34262fc856090ab01248a3415782ae21525d8cd1d1b3a06546df4085810a1e2e03b878a956309dc1a84085810a36345d88da7010a0bb49e48e4d177102165d8808506aa36ec143835515612ee65dc8d089b97153c0e84dbb8a1a14b486483149b4f021403b850d007a0a1489a83190a8e48ca5d8c08506aa01dc5d88d8d23e2369c89693ef1baa0be42e780809b4f132c25d870305164f026ccd31d0b71363604291f11c652ec604283550a1a2ec439982871af70c6404792f89ad707646ce40858a5a0d541a780849a3f399470581e71b392e665cc8d1f1b4e064c6e54d1f834206b46c64b999b7639240cb8d98810b021470a408b8b1244d2042c0851c8a0d5403b808b25fa4f5c17c811f1a3e35ec5cc8da1034e06bc7068e7306aa14346f5873517612e6603b850d097600f488d828b226a456c7378e7b0b0a) (ReplayFast.packedGroup 6 0x14caa0cc0af0722052c094941928d251ae09880f525f951a6310844d09c61e743cf80c5266e1e4c40b8781106218e406a8533045a140c34d841d26ca11e42598a471c662d0aa0cc4e302524a84057844d149e03d409880c510624b8c952d39719654a8622685190a6620c4062881125410e463a3873d072233da1dfc51925490e463a5873d077e277c642814b14da03d4a348cd50722331428c845928dd0e46295873d126624c41f6846f26be51c4654845f28d61e4c41a92e319ca123c1c89418a8e311bc1f6935f0a560e94939946d0c3a0e2c873546d8ac20f9c8e75469889a03d439e946d0a0a51baa33c5050a654a861f586c5815e4a821dfc3bf0a32519c0a5873d0a5e277c536931108b2348c60143bfa8ce052c39e84e30a5e277c5369311198a03d4094946928e251b466a83ed08de0e449af8af3195201941df879d1c7e0cfc60143bf926624c4401879302321bcc1de83bf073e0dfc93986c5095151b607a873d015e51b4098547188be2bcc654546982961cf453680f513be339428b946928df4b545b754698e7a29b407a844d08be335465490ed014a51b4a34422b846206f4115546d8f3a1e4ca35ce3316dd51a6094813502620cfc07a8a20a66f1e7c062881710624cda969c0ad25a5519e39e874b1909519616f8b34a72f1b549cb8738a8c717141f04b0f85be0b5c58751cd898e03fc8e6546187561352a2fccd70ba5287e05292d2942715c40b44a0b9416287c1178a12a8bb20b43db545b86662c8aa2cc5a71c91515e3cc8e3ea8ab1e940b65453866630c2a28c1e51c7938860cd8e20a89f0ce4511544d814a43b2a25c16302c20c4a1ddc3a1087a0eeaa24c8190f4204c2a23c33f1791511619f81bd202d510e07a90e1026151060268026a87f00b40b64bd597aa0e045f6543d881a4acaa1dc03d011e07cc8c881d0a2b7289406b4be797ce02bc4c245e58ad61792864c86f22b643244b25439a1960fd2a1bc057017950d61c48d7ca867130c28a528787424a1aa18c381285d505e1f59416a85f137428e849c9a8f390c70280cd1a8d50b66be803f1d2150ae3739234a50f02bc1f59286a85307cc9ca542783ae49d2a12c5830729508e89983e2943b02b450e54218da61b0c2b04a1d815e2872a0fc3eb015e505aa03c475237d203e22d880f280d4a1e09b9287282d50762fb83f4a83708e406a541987ce1452258c0af07d6147c293812906661c4409a84af0f3612c43ab541788861072960c45507d64b02a0ac4f5074a11c41ef513386f644caa09c4751725504622a80d8901f03543c1880ea81f1dec06b52518ef60352200d251080150361bf8df6a64713b499191b6a5bb11c41d284f525ba45f2a05d2e716cd502604c90fea80f116c30083fe895f149c1f580af0886451c09884af280b1d5c3cd4233846625e2886d10d1a4d500e2bc85d0a7ff0fac03a53fd8ede01ba558c31915620c5a9fdd3070bad4fde3fd83848a13205c28453f5a786143c21c53f38f76063a9f8c54b0aa6174a6d6c55d0ab20df46d64d458aa60dec2ac837d1a894fbe2a685550ba54fa600680a2a7cb0e047a853e1811a24ea9efcc1d06822fda9edc101058d4f6607e80269277013405e458b93fe019c49d40418082162a9ebcec30729356e38b836f1ab54f568f980d6a7a30f642ec53cf811a02f29e3c5470a921c729cbc4a9223e4e5c94b53c58a9a156c31853c3830e062402d87baa36f13b48db924d1bed4c4e04b81d487530ea46f344038a924c4a1fec3fd0a06100a9e0cc45067a3072277c6d509dd470e1e591c2a77b02b411e80d4a7771a9c38e53b3815e10729d7c04d00f14eae52c8381148d4ea62a385570dad4e960f79394a747161c9cfc03f22d14b2e07a92ca856b0adc15a84d4a62f0a2c98b539d897614529cbc5810b0612a2517c31f145d4e5604780a2a723311419f8bf6a62f447c98b538d818a381a9bec3ad08714de6100871526ad2b461f58ad0a6eb43fc913536b84be0dd29a7c6150ac14bf651992fd067e288a819d03320694bf64a18a3325fa288a9a5c0ad04620352967c277062607cc146521fa59e487a972c0f525c94a761f1929d07c14d26932875907c14cf6028807c8fe320e422c87f0a65b10d421c83a5091145764b28065167d13be8db84ef22b94c5e89c84a8a61b057414649b188a226c2985c4f3236d4bf609492f9815a04d297ac11101a54b9e126825112d1282e11d82471415498e19b833318110cbe1978aaea3ef18ec98b5185801a003c05e517d89ea11c48af515b90de091457b514787d602bc09892870839440e8f980d8a19309341238af6a17f0ccc07a8e3f21be214285eca8b172602bc4ba508789da47ea807cfb51c1a403a79bcf691e6e077c7a45033a0361bc481c4ed78bb615e47014e919afa13cc92691b684fb09f47424e8d8a8e153c2eb4e8581fa039273dc16302be0b1273ccf85210e126c8484e77a11a421c1fc9088865f0ccc1974e7387ca0f7c2be91689cdf013401b807c9a9335246a384d49383116c22b8441138101d6246851d0ead01ce039800100e922a614a828d0d520a0a453c8a71152009a727c4ed236d127e28e849e865f0cbc5524e4982be3a12722c15f27bd38f60d493ce9c6713ac8fb4e298af2440a70cc1ad26e938562b5934e9c1b07649864a5594a62952703c0fb25cd))))) (q (q (q (ReplayFast.packedGroup 6 0x58c986533587da10d23fcc7890ff1127628b849ca61709141258af6a59f0d0c17492ce970f0fb45c352cf84ee4b3c1468291013e022a982c52b07da11bc9af90e70c3a184ca3652cd889a4b324e3c0b3138d47ee9828c4c98771c5c36a91fb097630ea982c41718054bd636a84a925ab104439c52d38fea20f294fc44d253d209e0578826a54b03247ad4c3b891e463c2544827a53e12cc2104113a5ea044a20bc12925a50ff603383bc87230fb423592b484571d1c3a583fd18fe0ff41c887470296105c2958929124e2764115871723521cd42c088270876116422f8cbf19460fb430b83a515e64ad428a946d0b3612e43ac83dc904f1c5c39a8a6701ea30ec65f8519104d30ee38b8a670a560fb428a8d5b23da307c16b840f1c8508ae1fe814b0e8e299c07a89d9082e3124094822b0876116422f8cbf19460fb405090ed256a2e94052863902621e7c3e3936517f908ae3a383fd1892052c533822b197e14646918bfc84570ff43a3814b13b2105c3a580a1189204a453380f517fa02b419f81311a6e1e7c3c087c717fa299c5d2822b0462328c50fc06501ad08ae1f6846b15e64ad461d8beb080e18e411544178722052c1fe874714ce276466780f5089a105c2828827a5aa2da220bc0af089a03d427192a1026232fc062853110620e849718ca319be1b5425143fd87221d2c27186eb0a5e04b420b81531ad623ac4d388270e2e45dc39a8c630bf6186c308851908b214cc419880b07fe0ff41f483eb06fe31b46be938d254a31d2413c74b082e269c47586eb1ad60e444138c6d245e318c22c8a1ea45f18841f6846f21ce4d7c8bb8ec3242d287e3a58417104e31b461789a70dd635ac096852f02a60e442718c630a3214cc4188833018a17049178513260a287c62c8c630e721acca16943118e9287e0949293143e2f22982c5130a3223ac2fd872f0c364c2c90b8c7526be2034952c38108e63162917c4e30a3214cc419880b0dd6146439a87330bf61acc1ff83fd07d20dfc6be8c75257e316427e8473074a4ad46fd83dc904f1d2c20b8c2f0252269c271844d015e4a846318827288e04d2413c0c50a6220c41d092e318b22bcc63a45318f3e031440b8831266a107220bc3910296105c38b91a922ee1cd46d385fb0c46186c3088531111a26fc3618561104e272486e83ab245e10ec2288437136a171434e837126de0c5a917c71722ee1cd42fd8943104e27244df851901ea138c9174827937e146427183eb087e4c12298c391082e1c5c39a86110c3617ec6d391770296138c298852b1b1a209c527851908b214cc419880b07fe0ff41f48515271a123c23993aa904f14ac6c687170e6a184430d86231b4e45dc07a8827087611649c6850f169a38cc3c780c525494e36295935f28d9209e07a87170e6a17ec27188270a3248be299883110660314405922f07d20ffa917c52b1b1a1c5c39a86110c36369c28a946d098619249af8d5b08721a441ba80a5065a04da413c0f50a561c5c39a862322ee48bc2878827254b2f84056910d272604da413c71722ee138c06288310a661414a3c8826a45f14ac6c687170e6a184430d8da722ee1454a36848f26be356c6598691150e4b8c60b8be1122f4e3441845318722105c38b87350bf645dc0a584e30a62293c528851908b251ba298c391082e1c5c8bb80f50a6232c428c845925aa2d4a298c391082e14c42268391082e1c5c39a85fb09c651ca298c71722ee02bc22680f528d604c428292d51699105e1c884170a62223444489c90a564a940a585311286105c4e48999111222341c889bf0a32245c289946908764d7c91749178a6226fc28c814b1286105c4e48999111222341c887350e66188c30d861112ea245c21d8451136a1b0c86e8561256a171464a869d06e20dcc4b5898705be511248bd469133114c620b8391029614c451988d711b630e42958917254b18848bb83ed08de439c288947e922f03d461a851908b251d240fce07177514c620b83910296138c09492a50a22143428994190c421ce4359809f0142520407a947d087614c422f841306fe3b0c48b8497093a0e6c40f80c502620294056929317d1245e5cf947726be4a1447e8af3122d52063108a51112e225423790e728ff4d7c7619284a8fb144c2868511025251f40568be90c42240423790e726be3b0c4629284a8fb03d4310871302621e7c06287811062035406992e3045a0194a3b890108de439c34d869f1d862bc445f8231118951de64b8af3198d5066a3b947d015a5064511547d8252138c4138a4f0a3214cca3dc831018a4bf2413c4e301ea209c09852a5a2ee4a94a3bc459149e51dca3cc0ad17c151de07a8129026251ae3ce87931c662d329b2c33f04554a969b280ad254a4bf48bb941981ea2f8428c92d516154d96094946b254b45dc2718827818a20c429992e30a324a9220bc3910296138c29394191332250c09480f528f21c3c2899477137e188439c86b326ca10ec2988445082626d41bf8af31396123424e881f018a209c20b8130a6cb03d44cc812909c64d940598986a6cb04c43cf80c5102e20c429992e30a06272c9b28af3136951e68bb89bf28ef146421f94699a46261aa0cc391029611340579419146603d4a3b946902621414a3a547781ea113461a851928eb4b5459154738a3251be1f59305a60a) (ReplayFast.packedGroup 6 0x3142e088312926113493683ed26be43b45c392f31772013449d838b003e00842b0810d09261b7c913526d8b9e13ec66382f724da4632a3fc417247e2eb240fcaf3022604b4297815306aa08ac934879f018a1f1c4189493089a334c8768391014a18e440f8c00a4d3105c6004c1189ca03d4115812d28fe49a41f6846f26be2e1ca41879d018a1e4c418949308be23fc47e82f723620a4438285c916861584031827b02320b4c6085493a5c614cc28d8ce4a9074d7c07a8129082e48fc09880a5086612f41bd88c5175a46c45bb526989ca526c06294a31062146ca41923c95e708ac57984a714d52bce089822b09ca2bcca529269125a24bc653922f292614c466954a58456129ca3f54a3995214c466a547f99f2329c28d845f28fb348c60052a38b8e1c0a883c70b0d661b0436785c7093a15841bf85e708252e1e237864724e62e1c1d692a291af1384298481fa6ca0284203453188be02bc2984113825a14bc0a98c3b045628cc46d88d71896044c618881f189a2cec6248463094630f428b92e328fa30e487680a528fd2cee27d847922ee1884288850d0a261ce459d86c72509207e27d812d0a5e054c3a08c490b9e2bcc8cb8c3d1812207c971844d071a30e240fc831018a207a089cc3b146608ac625812d0a5e054c1aa845f00ca044c6248741189a478c61e92e310721e0c050840704920362089c0f5187608ac62588d711b6044c934922f187a441c61c411380ca117c2728c3b189a146c2918113015a2eea1c6d0ed17724bcc1c693aea94318846e244a38d92128aa4fc46308be328aa4ec4f1293951fea3f8b22a8fb20c407a947d17752c6e0318b1aa93b1b245bb549b882e04a407a813128df02bc5f4519f897a467a934c62124d15136a49944d28dd524ea498cd2a92b4eec38e86af0521524e057946f825204c407a8a6aa893269c3a689d897cb02bc0568be4a20f145c87c4c3ba20e1c5c61d814b045645dc8f89494a53f51242318c6d253e31d2a24cc6918e24e66226929fa9324e62902cce3286a329a901c74d13ad107e0579449083d441e61d814b220e524c8838c3b02961d1497051079876052c1159107126224cc4ef8c8519f24a7c66a80af089a480c61186e305e6483c8c685af16de32a4125806709c20e8490283bca40711340578c8501f60cdc09b949910624b8c672943519521384298c3a10a61441e61d814b0456146c3a28c8311de269c475929f18da113488384ad01f614cc60788350dc60bcc9078803231a16bc59a8c5900ce480a94fc3ed08de51bc9c685c90c3a1a7c944c0a104c1441e27f80af089a43e462c8479286a173c63a92e3106220e406288110f064a7c9448639073e1a741f2822d220d52662269244a92f0cdc19c8baca92b320c3a68cf4a9274b843a68cf6a91b187434f50f9889a02bc2708523074220c4298881121f1521e2268ccea907148c2268c969677170c370870b06e61a7a4b0c96100ca2ceaa40c5c70e1551f640880c5016604c42839362a8e30d540a953b199021d0463d52e1990a1d0463f4cdd93aa1d044ed4c3b84564b8466e92e1025a14bc0a98c3b05ee129c8f8948d28fa4ec43a084631806308c6728917922e4b8a9d8c4e501ea521c3ce87932921449687d864c98771394970812d0a5e054c11589dd291630ec8f68c2119ea30046718e0708c64492970c12d0a5e054c115917b25c229ac17b84a7128629b45118a59112a146c26c948114a211342998831018a4914703832d28e228a2970c12d0a5e054c8bd92e105ee4ec4a3ec34328e305ac13b8b77062a0afc360871b28f94ec6096852f02a645ec97084a728e2277c6728517276151c625382f709ca03d4096851b276222244e5898b130e52041a089c9016604dc3cd80c50b8220c4299843b088a26d42e7918d09f649b638284cf0d6649b29d8c2f709ca03d4096947127620cb41b88137018a20c4299852308761134a41930d2901520e64b85cf231a1a7c34e86e10c2619529d8c2f728e21394096944b2762520429980c3089a2fa460c8b5306820b4c7ae5471825a02b405788c529022fa29d8c831018a0bdc096944b29024ec45f48e0718314ec6418844d29064ec492252e189ca04b429781530456277467c92cf125a146c4978c211802381c06288310a66148c2268ca728e2334a66eca6b23e2299c3a08a6c994332843a0846325c63392650d49319ba4b8465054938a36148c651549196d2521460f548f999e1d0466a548d93b21d044ef548b99f21d0467a537d87da4df2a42c063290952260349148a90f2ff47038c1ea90b0b4c08c411381ea20e43c188350f26044c08c5483815e113441880c501ea51fc2828130a90314ac1f6846f26be51bca3c946d0b9218743828587082551fe27280f510721e0c41a879300c6044c6d0547d85d21b8c5bb870b0d9e3912a37c71b0c8e51baa3cc01d00460dec05e8432a8ef17243825245902203140578137026a12cc922547581ea04daa39c2f706e951be29583ed08de50cc925546b89a20b1aa0dc0ad2835494e01f9252a88f172ca235469807a50a290fc0c51016487a164c4c10591301619f8c04a88f17142b054458c060ffa96bc49125ad50b612280d497172e2c1465419a832266c2318c52a05742ac81581dd20a5506622f845d13454e4e3108479082549b6936849ca61b)) (q (ReplayFast.packedGroup 6 0x1cfc5e04bc58e8a1cf45e254a597fe2fd43a58bc6a9472c1c581873d16111486290816ca93f033420c897ea93707844225493802e003c03e549194d61cf4536548f93a61cf44ef5487802e003c03c54838cbe4faa7c3c49b00660e1a7bdc65d27d51ab63568031006a3e1a356cf7b00663f0a352c6a50d5a0a4aa3fc12507b60202a3ec70107aa1762a3dc087073a02dc3bb87c2a8ef15ac0b65467832605b2a2ac7b70f8a07160bf8005038951362be85d6a3a713a48e954358a32116491e5251809a4c823afc0af104e494235cc0e109361a8c076875f0d710e1e07687f9070d03ae07080eaa53b4a7424453ab874e0f8a9b2c023002a028a9b1c0210026028a9a5c587252d4cfe27d84f709114cde1f8843892f325e4125824f178525e64c0824d12f14c4e00c801f01814bd66418cf50e9a33ba979cc7f25e31d243a58ceaa5af4b345968b5f0e922d72966d2cd0e8e1cf45b352cd96ca1d045b552c394f21cf453f52ad81260752953cb6d253f2d8c3a38b68a4db4cfc06a52698e7a1cec67552638aca16541dc866f0b7548fe2b4815707061fd43d8522f823e01e2910c57728a948162fa81d2a3f714b496b51f78dc21b7c2b0911928ed47d62f685e9062d47762188435075a02f28a9c4ff0e0d38a6024820d02fd32867d58fbd033a3e4260cc7bb258530462fa81ce9717204406286c4970f11ac8a94a83a756293a507c461141d287e22f8a1e921f11649548e068bef15e42eb455b876e0e0a256c30b0ca51276a0c8c5108c231da1c9c2fb1d750dfe2fb81d0826b2e2c148413182520ccc09a4113895a04c4115812d0226052c487837f23c60e4c63a92e308c631fa1c9c3ed08de2cec310935f0a9a004c2ad90e707362a0c39c437f822608ac09884ad121e13fc0a5852b25c20dfc08086e305e64634883845f25c644242478d7d09aa0e4c8ee812686ff04c4089814b25c230ec617822b095a243c27f8c0f247e1e6c2e08b87220e50d42e7910917724bcc1bf811f244212725c3c45f25c6129c884490f8296320a256c113029620c4062890f09592cee480922e8957040437184aa921f105c5e444ad9876044c0a58c2e82632cec0898131089a12b43a28463089a13fc4878911199e48c466a44ad829631b2255c2f31cf50ff617c870a8263044c59d84ab07fa4b8c66391e3286a33540988c9687fb30ec089814b0956235c59d8831106a03144018b87025248fc09984ad096631b460c874d241e333c2d785cf16a60ff464b4b87987612ac61c48d798720ccc63644ab8226052c59d8c3b015e32848f18b8725c630f47148c1111ae12ac31c8c9923ea4a7c3a68cdea3eb11e42e786210d293286057811302962cec5c392e3194238a460888d7220e50d4884cc750e8a3392883cca90e8a3162714c333094e31d2650cb8725c62cec61d84a71879304609b8135095a519a5c3c113029620c40629245170e105c1998bc8970f20c492288390f062cec08984ff029630ec5c3810105e6049c03092cc904f20440628826970f498c61744ab8f3e4cdc40b84ab08412cee0898c3b0456312c5c3844d16752e1e1158cd2967708ac0a58b87167620c497188d724092f3e641874519f12cee0578129167604d25c3d24516770ccc6414af3821e044a541c3ed21da11aca3c91191193006c01080bc8d9b1b342789108904311048fb432fa4c60cba40fc4fb1c51127626c849c90031b94953449f89b6127a3ecc5f726250c1e159830b060e1f640ea47c788c247d2298c4fb25e1140e22492ac8947136c410438d887a20021c5c74117fd04c628d8522822730ec115838b022629ac533846325fa031441892e3094e2962089c38b022604b4297815306aa0e34298881f094604c43cf80c50f8e20c428190ed072202840528639080e4d94464846317f923269718bee8a07140c23194868a070314418879f102e4b8c91e8cdf198e140c057936317dd04c627d80f5025248fc09880a5015e43b49088c18903f14c41c6838b022608ac67a8463289a031441892e324ca338a298c12d0a5e054c1c6838b02260d54a4f8531094e207c3cf80c50f0220c49718c9919be019405084070492035c0568bee903f03d40948417247e38fc098832d014a02bc5f483ed05ee371436586170c4e1ccc3828713103e1b8c90884bd098210e4163859b1c91207e46588c90ac22bc41d584388a630e2ca4f8113045614c4671851728f914c697a838d89ca03d41c58113025204b429781530456522c1c68531103e04c43cd879d018a17043c98831292610ec231844d124e24a466f948f07da0e44a4882f709f61b8c8838b76903f029405790ed291d14c611584a729150e36115838b2916044c61d84a7194220c40628417150647ea1c5c12d0a5e054c61d822b15e60e2c5358897112a296426c838d245e2cec5288a470a624bf21c6caf30716296428b84d9045629ac40f94930a4611345238a5109f6173c1c6481f987651ea1c5caf3022604b4297815306aa08ac272838b22ee188428987390d660284203881f27260dfc6e28ce324d2452c24e481f8c4245dc39c809f0a26139407a881f0d8e0e6c8738413293610ec3cf80c50f0220c49a592e3179e14c4663481f845624b44978ce3194e48bc28b90f919a50e2e2728af3022604b42978153182211e440f84fb0b9e465c5ce947f0f36) (q (ReplayFast.packedGroup 6 0x22fc460921310de472a512c3552a19283e5128a0eaa1b4b5420354c1a22e0552487c519121d156e017855aa91b172ca46436b859e0dac8e950bd9fde06a47ef4b8fa98a3b1a57bcfe11e9a08648034a1587020e32506c2a91b0921bea86835510de28545c784f70a522bdc1658b8d2982495c21d8147029a25d40408a8b142e4c2c506950901ea09ac8e993d51a1e1e3c85e80c52676020c9418b82a9830d544378a15171e13dc1658ba90e862e940a38a8b029a5422437cb8f142a5304a868b8315ee495c8ea843b08e225d4437814d028e285c54590bd0106018c8ad550d97022e3aa60cb8f17022854a608ba50e8647c45d454c1a3aa2e3e50a8b8f05f2285a5c7cba129822e14a818a150e9a2e945c782ed16fd2e3e57b86cb094e1ce45cd89750c42145c5cb8b8ea9830bdc50a548589ca497e07c9484a40f4d843648ec324bd456623992b4a1c315ec36b85510bad2e060a78b84942b28545c08b8505fa05349094b819702052c50b4d7b82962e125c0ca15021e0bf41aa8b81080d2e5e22c92c89703053c96a8b7095131474a604a1585d228545c2915905d6484c9038d7b170a2bdc8ea8a1717062e340a38069217e2a2a50aca8905d62852544d15905d22e1457b82cb25aa2e5ca868a8901ea35ec5c0833321c225ca6bdc2770e2e35eaa86c2e9170a051c9095159aa0e0ba45c24117a2b2045aa21c0630252510aa85c47b237d542650b80f5170a2e3409691c70a6e10ec23a8975250e42f41b093d4aa0f2e9c39f8ba8a50f25d45c68b8f250e2e4aa82c749174d4f5603293d523a5540e5d487451741540628c8532a9ff15e4340862ea9fb179c3428630a9f7477406154f996122be43a28b02a9ef10348e154f588661952a79c57d252d53c641585bea9df16540d080490432533a9c2c4d505624fca643c595190d463e2ca81a3190f16ec9c28c868ea300fc8c7927480db0114017856f076a2114065806c8d73056404380450ea10e1e24d856f01c21ae43018386a70f0bfc141523f834616541db802f0ade48fc0ab8601270d53b6087808084db00cc13647f983ae446a35bc6b70066126c3fc411d809e047403c5389832e16540249388a87f0f3435ace9100f515d62ba83b7035e50fc3d487ad0ec620ac35a853f0b79447e01f8399223e45a2a75c14d09114886910883ca9d31654a6754e7899e1c0aa72c83d0f4a51daa71d2d30b7d1fe63fc80f0a9c30ec403d483f907e1efa485c49b00661a8a3f7c7ef29c226fc39f8cc529c62b3c486890b0a5247540a68c91149e019407a94e510a230d43c792992352031440886110b02140c65884750a6e4e3425c83f30e7e331438b94e729c60d546938ab0a9cf26fca738c350e961d2465c8cbf029a539452754e78fde1cfca668cc4a9cb538c567874b217e32e403291d51921538e3a58147197153863a58cb88fdf1d2465f436b8fde0daa748ce91072d49fe27d927ea9bf019422480d2a72f040c26a44218742112421041b982f206e293bc71324ed4b5636a84a925aa4e5aa6ec62b2531536e12580d6a83743446e2539b89fe4e6a97cd2f9144a506a954c41708b24aa297cc33925f11fb61b587ed010545368a69298a9b301948e9836901ad0fd62f883f4a9af03d416c90e0a9ab13ec1f254d388521942a2fcb23067e2a027a3c57f28bd0afe0b1815f057d156e2b4855a9e7314fc0c044d1832606b40d58f391e8e4f4c74d41c58b32178c10d81c4899345548938c870a7a0b6a1e4c4c9097a13442618cd707921752a68d0251ff208647b354cf82fe4e142dc43fd899e12f41fe54cd8c464a621c4c38908254ec622892e2a1934ec439e874718f9008600d802101811ff639f89228ee326741278c5e848743245c28243165e09244ac42438482090c4d1406d8ffa1dc403654cb81fe443aa1cd4390a2953260c7811d0f750ebe1e38053075d50fe2ba943e97572ebc547833d1755473607e91cca2e743ec21283f4868f0d1c8b951ab8baa174c37191aaa19f5324867909b0cb24272a64d09f214a19bc8544e0da9924c3c7069006a9933eb47e481dd1f41438603184df21c238faa63c73b17e9429e37990a6a98b06ac0cf8f92a9873fdc0c98fc4a14f1bbc85354c188aa128e1c084a2a97f191c95a4827889e209aa5ec42f018552ee09e80c2a97300b46b79181218d52de1078640a96b0bc437182c29a0b0724013416b86860bdc8d186e304ee05ac5bb870b0d9e168468254b38c463712a58c47524ad496692c8560a2d71b8c8b554af85da472aa4dc7330e0a1c1c2ce9216a7ef18ac6e2527d88f649f29cfc75d0f854bd623790e724e64d7c30e8560a27b44f48db52e18d9e15e4382517184aa1f343d993b49a1345c416d49ad8922124c28785111a11150e2b9854292c34b8463c458b8b16258403480631359162e2c58a4290c715f41cd484587f20ed41c1439587960e523b3c57100624fdc42246bb83ae18c22a1c49b04da1d9c35d446580ba062a139c5470c9906fe32e846482b703840ad949b0f461f441378273037e150c3a8446588321192351c6a301c2218a157c4c1055e52a2979c57d273d4bc697a92f125e61d1c63c54ad83d62112a53c571294d52ae2f081c6a9531c340c7805b09a933f62d08cfca7ef1eac24d93f6a94f07ac9dc94a5a22e466a5e2c3d328992f06a528bc517e6) (ReplayFast.packedGroup 6 0x23367c88f8f03663e62465c191032e285a456c43f1385228e49c893d14b6116c52448a18ae24dca43ed29f16c904be26794d480eb21f403a88a1025e2492450c14f124121f6477812f1afa01d2097cd3710fa04bc44fd4cd069904be44f887d1a6e04bc03a88a122f608ac48248a1802a008c0eb83f7014521f6494887d113f49ac69b487d9a1a01d2097c12f1242051c456412f9f4a22b2063c289095101d644f88ad00ea031c47740fb81f601a443e40c7829e04ba03ac07511b624bc09780c7122222849358906914314a469c8897125223cc47f88b905b2230444640c79196231c48880b3066e0d5400e8553031e008c44f80c706a23cfc0bc88b8825f04bc490489f825e23ea44dc1b3035a3ad2097cd63125e24444468fa5228e226c49988ad0a3624344638b9f025e526441894350296225a097c3411196465c47f84e121f204bc950489ba28e007401180bf111a14bc03a891106f20dec44f848109f6173c1f18061114247c444d48a186f24d848f8844d119e234497188390f064d6244fc37926c211345ce889f015e3dcc6ab8d8d119e23441c088cc913f1c7c1bc88a11136228c44f83811cfa36328a3c52f067b15642ae855f0aa6152c19e4fa5828a34dc2968d8d173d373e27d83e29b5b097ca394d639a6e0df42488d631b9e05145cf4d639a6e30ec4564d3780ea236a5cfc8ef0e8a24ca440c06329b501d64408075125d221e1748374910322040a789210456221a492c73d1265221e44388ac91eb459c49948afa046402c0f28fa4910f0514440c887110222bc47a814d124123d64908379002a0dec00e84f508fa34da452c749124922064408887925201d4497874911dd22064778d6311fe14a417f849111022e7c6d6488191ea01d44888147110e0b74440843d1149220644088c11141229644683a1113a22b2443c3a11212221c452843d1139371e311834c9afb1cfc4994d6391de01d46b1874b1241358e6b5891c9a6f01e41ef491989d60b7ca2148af80ea35aa453c4ed1b8d227609480f5228d03ee0328063115d01d644680fb282601d448888ef112e248422682ff0ab21574253891925c620c4062889d0e3a47ec45681292595227625389191b8a1b2c399870f113a24349488d62913b15642ae855f0aa6152c310833d9a5624a207dc14b114e504c03a891110f603ec0a1889c81f723942268379025203ec19e8d371afa2382453c07511de229c46582fb09fe005400e8101232e01f409348a7a8260bec27f8553003a229c0808d390dc62ddc0c582c505120212453c5590aba157c2a9854b1a56307a451c379002a0094011801d11464d84453541380ea4d3e0a788eea52304a428e888d095f03d425748f5829a225a03ac075112e053447a8920a4ef52cc1a649078e8624ca47ac907115a4a443a2833302521d3447a92771a6e03ec4658d5f126523d6488844d11ea2212948c075112d241e03a8143112d01d62ac855d0abe154c2a58075028e34ac4838745126624a400a80230d964bfc39c490780ea23ee0a3892091eb2444222843b11ea2e7447d48f388fa2e7203ac8ad269e244403a810f28e101d6041879f0f021e743c9879b02521c443a1852524ae10ec47983eb00ea504a479d4312522536448391d511e5536694390e911ed50c644092871109504e25884a713954fa621f9500a69f22b493b8333111a535c45c529181ea02bca6c528789ee471a93bc37912324d84499526d86f20df42094b9f88f62e7a935c5291b19481e00e818aa38b144428684d4a36b177c2b88607222e4dca8d9c5ed23253dd63308f749ebf276457480af199d3cd693685329a0331b431d8bc88c8b523c4ee46438c8614f43224bcf9a022f3c6774d3186663122680cd011a623212752cf5f1e6a06ac752486f81ea21ba8b3c73d124135ee30f934e975320b43e24ba7a29e46d25d2c13d12752e062068e90893f2e045f8411789b6045c24f4b9b85161c0a5c9c08d27d24c8250dc3a107020fac1dd87ff083927ce50d89f300ca2bea50dc06300ce286a5c6cb7f17ed2e0e5c1837926c12e0e278920697031d1c5fe4b7f98021cf46014a8b9d72066c7c94a2589ee484250bc1932081283e28a840524e921463619276880f0e048d9434d944a101c1a68b8d23aa2e943a48b80880f2e9c1a688511726289450b810f0dd6541c20391bf08ea2dfa428ca17174e0d343758a25141e54145d28b93280e2e6c0a389751516019407a90bf10a22e0c3c8917b235217043f786b32861285e5d38a17069a1bac51284f902a214dc5c2950528262e925d3ca25029a2ea45d38a16975311244ba4ba792ea0d3451284e7028e2a2a273c06509ce03d494886f311812dfe5d2873b17510d361a68ba6941f2e0451248c1815e11241d080f524d6474a45fd0df23a504e607a80ad141e04e2437c4e900ca4a421a6cd7b170a289427b9257029a051c50b8a8b01ea0d345d48743174a471c23e8475250e0d7ca84434d944a13dc0a38a8b029a285c6bd8b8512ea22fc460886f0d9646a438391c517061b8c5d2833316fe0d3412882cf04d640fa60cd167183135ee0a78a25944a052c6bd550388b234da8e5c3d9091135ee5d091cb144a540c6bd550da99601f2909c6e10b861c2a5b8c6e10dbe1a7c96d869c944b2894a818b71094e101a512cba1144a472e5c2874d174a)))) (q (q (ReplayFast.packedGroup 6 0x37840038daf02be124c24883e51bf2169c2cb8d0b05c6179c2b085790b02160c6f88dfd1bd21bc4392857485c731541aa80071b5e0f946fc85971a1606ac0168de1230e059c3d487df05c6467472642e3800e36bc1f28df90b2e342c01681ab18aa37848c381670f521d8c3f387df1bea0d549208493092a37c44828de923f637f4378872d27020b8c6ed51fb891e12e49d1803f081a457c9584905800e36bc1f28df90b2e342c01681ab1bc2461c0b387ab0ede1fec6fa83b7108a37b475d8d3b008a241262acde106ca001c6d783e51bf2165c68585a702be0b2c24984910986131425c91fb0bce15842bc85810b0637c46fe87091bd20f8c37883b718a947ee0038daf07ca37e42cb8d0b035647ea920c0071b5e0f946fc85971a1606ac2d38de106ca49048c3834d23f6097c32852418d0a179c32751fb9bc214446fa87350e522cca8cec29705c204446b643e58c72001c6d782cb0a1e130c26284b907ca10e43f0919c87cb001c6d782cb098a12e41f293dd0b4246766f8870b035a1bcc5b643e59bc2130c25c8d0b005a06aca538b53161637d431d8b690d221a3c4b58ded0a6e0f94224844d16793ce61d883b7077237a4a1e8dec9c7b00b40d281670f561dbc0038daf1c7a0c046fc937b1a750c0602280c900dd06061db8b4082f71bcc1b482e682ef123c01f886329ee0ec46f680cf00e5001e247818102ee05ec14c8ddb09260a5c24a82831bc20bfc3d487e7000e375c1b181e50645001e0bb800702f60a646ed8493052e12541418de105fe1ea43f3837104c2075c0fe919d1be905ee6f08177060237a401a87a90fbe1e8c8aa800703260d941708d6d23f60444685926b1a760124290924102f637e46f8820d1bae0dc42dec68904d10c063d6882b0f561dbc0c9848f007e16f46f683011be24d744318d0b076200b40238905920a35b22dec03f091e53dc2068df127460e5c2ca8dfd07621bc42de4301891e1d646fa803f0b2a19bc2dd85b907621bc49588dfc82ef05dc2478180800f123c00381818aee15c46f487591be9001e00387b10f4a05dea3380311ad9001e6f2829b0326123c00387d10f4605dc92081811be214e4a338035005a37a4163d35d1a1505de0c9848f0002011ca3394771a1615dc6f8935d1bd1001e6f08de50536131416584c702ee0b1c0c985110926125418b82831bb60c041378271000e3ce2935c037092212540469440a33b0d948ce44478906111c6f651fb85964c328ecd1871b52078c6c7518783d6077c6fa51679af2044468d51659ae20444687516389724e728a2c195227906fe06583f9037d44f62cc93b528ba1902483c58f005a06bc1dc8906a23b1fbc63142738a8a09ca645c45f08c6322a87cc48f0a29439600e802301793f9e26c890e9fab136c8ec4f9999ea1d0c67c4123827a0dc41a8834f2976048c7ea8f9908ea1a440a992991fcd42f60499436824704f41b88123157a04f41b890bd02a614dc27a8123045a0cb40528a41134e316407a8065026e1e7c3c080d0a17b04f41b88123157a05340918371027a3f541a8920f190608ac63c5003a006116c22b89aea00726a42318c88824704f41b894bb069e0d44091900302a614dc25e84bf098209dc1629437012a4dec2185003827a0dc41a8834f04ee04f41b8834f06a2400c0a68fd51fcf483c5e747ef8fde330a091c13d06e20d441a782a505560ab47f38153024609840509185011a4e9405e831900b247127f3c13d06e20d44152834f0a6e400c27a8fe6a0071c5c94c936f06313f9e1b8813d029a495c8df9185065a029413093af01420e5c8018fe70e7e29b45b78aef00d2438a801c9dd14d6330c6538b6d19c601a41c08fef88aa3c727f3c73f19513f5609e94bb06e23e6434986891fce46147ea8513069e4e945584fd5827a3e6434986891faa52ea7f3c3ed1fab02348ee4fa598ae0e046394f9986e209a27cbc27b05893e460aa88db212d214e0bd911d10a5206e1878514837f21141da87f7103606fa372c6e5230d3dce11c825117e11ef67b290231fee1ef47e243af874e0f0c1d7841297cf2f9c832866d20cd2f9e32d866120c5271e5f380ad138d3cfe0328f1e870b0edc1c24ecba2c6466a171c2e3064a0a5c9c34ebb811a10a402b80c09cfb15942c7886924e216ea6ecc68b2631150e0198542855f134c1574d8d844251ea5d5c32f175535f610a949e91ff00d447f4ba581262e92485c57312152e5e28c8b969ac713b489e48458ade21120c1c1dd030522ee0fa88ba9aaf179ca7f43f187e252fa136c57304d9285e1be8a169a8b351403a4d378a1e3762686c1ff268d025e04b941c86ff025c1bf4901920201d25c2c23904622e12650d1130a9e464a5cec2bf2289203e124880e901b14644064a498a3e511250bd47900e924e637085a11d75249623c918890031c64400491186c24592486c56b0062241e98f8166920b044403848ff8aee4b1c0aa48fb88aa118430448f3807e1d6420893292589236e2b890c68307081c043818291a33ef40d18f90919f233c4688fb1033a3f52468c19703224172467d0031fca06a47cb48cd919a233c87281b303623b2a467c8cd1d8a3f7c0da8fee919b2334467819b033a3bf2467c8cd1dba068c82048cd833206840cf8ee6919723344658ca1033206847d948cd919a42f40d281ad1fcd) (q (ReplayFast.packedGroup 6 0x3be6b68073000e37740778ded02f70f640b2c11f010103be0778073091e4d746f480071bba05ec0b2850f0926130c21d82531bae08042058d3b086603344e5849b1bfa1bf46fd86d71bf2188c3358db6881701cc01b83e5800e377408f93ae84a705ec0eb8073091e4d746f480350aee466c3d687610f561fec0038ddd04a60b8e0268037245d094e21d8de903ae143c261843303fa37d420983f907063dec1d88df90d12111a0bbc3b1010103be039848f26ba37a42bc857b1bea37f40038ddd02f6075c08f80811ada0ec43b340738a1e130c25c8d0b01de0b8c6f683e51a76032c03985790afa37d42098de907be0fe41da89a880e703bc6858177032a36bc2d0815f00e6375c0038ddd0972102c12985d30dfa2ddc726440b8d1e1a244d6417785c637b468583e51a76032c02284c30a1e10cc0bb802d120a257c4b187ab088a4ff21f2cd0b01de01cc6eb87e11b5e06541f2802d120a1eb43b087ab0ff60b8c6f6817b03ae144428784930922123c26182690d1e1a246fa8df9086217e42b888451ef60084a238de907ee46621f2c0731bae001c1b98ddc85c701cc6eb80071bba0dcc07780731bae1a4c134425380e609a46eb40ef9a1637c41f28df11a1600b40d789050f5a20ac2b580ef1bda0b8c1298df881df03bc685802d035e24143d6882b0ad601cc6eb817b019634ec0fe8df50cde498c2dd8daf0b1a444a171cdf11a1600b40d789050f561dbc0398dd702ee001c6ee84c70d160b8c69d804500e2043c1b9815322da0502171c0731bae1a2c6f88d0b035e05dc2c8931881df342c01681af120a1eac3b780ef1bf20b8c0378045008e34ec9bd8dae85c70f9468540ef9a1600b42b581af120a1eac3b787ad105603bc6f6858f04a6102c6fa86591e71094e2c786610b7503be1dc806f008a011c69d8daf22264dec2c68df90cc616ea039cd0b005a05ec0eb80071bba069c48287a30f5a1e948aa882b0f9603bc6f680cf00e637e4335842304ae36bc1098de51d0637c42b583b9279901ce68580ef1bda033c01681a7120a1e943e587ad10561eac40e876f02f6075c67d848b04a637c433e83b900e616fc3a5825c84a7342c0778ded019e00b40d389050f561dbc247859b04a647ec0af80131b5e011c03783b1076a218c6f442539a1603bc6f6802d034e24143d587fb02f6123c26184b91bea21146f4857d007e0e6c0508e7281df342c01681a7120a1e943e587a90ec60b8c1d883e51be212dc34385931a76032412980ef1b5d094e0bd81d7041a094c12b84691be2166c0038ddd280647ec37586fd02c61d0c6fe93811bb5164e68582e307ca37c425b8687076205dc4b744b79a160b8c1f28df1076200b40d389050f4645546fc84231b5e168423384b70cbe37d2171cd0b034e00b448287ab0ede0c0469d817705c637c42c88593096e1a1c98c44b79be2342c25b8df88b27195c98c91868b2305ec0eb859285c7069c01689050f561dbc1808d3b0f5a20ac3d191550ad64f346fc8ebb1b5e011c2ca815700de08f42dd41779a160b8c0bb8df107ca342c17181771be215ac6eb80f7005a069c48287ad10561eac3b783011a7619ec2dd85950b1e36bc75d8df882ef375c01681a7120a1eac3b787a322aa05dc1808d3b0b2237e421187e11b5d164607b859b0d0e16446b6459387ee103447f8de88b2300b40d389050f561fec0038ddd0b220f2c6f4826d093237f22c8c1a7005a24143d5876f060234ec2c88b3f08d319d46fa41778762375c07b802d034e24143d687610f561dbc0bd81d708d203240328d3b02ee37a42bb85911bea19d425b8df90b3610a4343844707ee18242ee864e896f00b40d389050f4a1f2c3d1915502f6075c0038ddd084612da2c8c02d034e24143d287cb0f4645540bd81d7000e3774346840f090610a46fc84230cd212de4888daf1d063792234cdd701ee11a46fc859b08ce05ec0b2820081df05ec0eb80071bba3aec5068d3b1bca08440774469805a069c48287a50f961e8c8aa817b03ae108c6d785a108ce37d432f8257042a444c69d44678af21a342ea4423841e388207bc4b90a6d01ce06781a7005a15ac33e83b9060216ec2df846700de01cc234858f0b26164427583eb01ee12dc40a842285c7342c0038ddd05c60dcc134440b891e0ec41db8de90816509279cc5110926123c2dd85b90f4e0ec41db86eb1bfa37a42c392bb0dae102c39a42e3805a3ce46f881af120a1eb43b082e31bea15c40bd81d7097214dc3458df92772378279cc4b90d2614da482c17b03ae059a43ac59b23f50f962478f3882f705ec0038ddd06e609840bd42e3897221d20bdcdd71bc207941a6400782ca001c6d7815f1bc20b8c6eb836303ca06940bd85a107ca1e943e5919d04a61f8469d82151bf224148fdc493092215e496c519d9bae38f43f08d3aa30f19a46fc4e3d819203346858ded18ab00dc0288db287cb0b8c6eb81a51bc207940b3816907ca15c46fa417b85c6375c6f081e502ca05ec482c20106990f96247803507c905ee2478759120a342c6f88de9000e36bc02882e31bae06946f081e50ad605a43d487df006e35b462a83b100f6043c0bd4c5585c6375c0d28de103ca15ac0b487ab0ff6001c6d7815f09261244a28826d1bf237f42d392da920b37c41718dd71bc207942478e3d076e0f963ac8de885c7) (ReplayFast.packedGroup 6 0x129231dccd50c76300a946c1b50ea949ee88c8738a4e32cd45b7874516c5498e8848c6e9e773cec7a582191fbd3cee10182071e753ed67da8b6ca4bb2fdc3a58c00925b247c3a5892c9f6b1d2c5b14fb19fb206440ca9240915f22bc7d881df1f693ec67d88fc4a49f011c2ca931aa4833b7c0ef8ece8acf159c376896ea43b12f425f85aca3ff40a410a8f44a01f1c5c18c40e381c604323bcc71305051dd63ba8779222a20b40b685398a7214ec3204fb1915e076c7d84fb5a04607648254f9d86f60df421880749c1b0d345bbce0d16ee3e740ed81e91f513e767da81e31f392dde706930f03d6403a54fd3c1153e2ddc55451fba3ee10c28fcc4bd29cd47de697837f0865467617b928ca3371bf42eb4fd58a3a3f528c3c86718221cd28b7c03522bb15dc2905041a0823ee480a81d920794106820900503ca3e7a820c1df03b63eaa80ec69b0b361a7a7c7cf8d1f1e076c7c94fd99fb23f6c0ec8fe09fb307940ef8fd8a0334e445714fbd8a4a4ffa7d9c51326be485a79cc20d1fb53aee27f9213223247dc8a94e3da37a1c1a714d30315d9388666b85d691971eec66b88ca8587131c26282c2917f03d445f4e03807e218a6ffc545249d37f60328a749bf31eec9ee4df58aa245ba4b4c96512ba17fc4b44df1969a2da42ff8b6e9bdb37b44b2845712b937b62318459169137a6a2f8b0a9bcb0cec5854b178e822c2219dcb2306762c5a6f0d15d140537763a08b6e980b4edc58549ff93fa0e044ff46b184fe1ac25d5cbab035606c47d94baba082069c7de478d8ec21e32097d18d0b9e04ba54ec4f72675289e1978bab144e0cec1a08aa6944f301454e42d1961a0b445134ddba03a1bb480c4a2785b20b345134dd79bbe05026dbd42124b936be26290fb2379363e27f82f9243910a602684291627024c0604b0d961a27e41688a04961b2c4c58682d716612c4e16782d1162535b65eb8339158d34ee4da8c97015e2b1a685c429090533ee2b581af218d2fb62a28e02971313c426a413f80aa04fa52ec14b275d29562bf85d28eab0774064820703061d5412b4a5394aa294c26c84df14b92dde19d8a9296af3c443918f0c967f1d0460f47638ec63b1a503c01100f925be0248595041a533a482c5a105891d8e3b18ff8909b08641108ffc903b0804706834c8fcf3b7c0d1904c8ec706bc7c9464f88da0fb493d45f989fe47fa2c9c571294a18221cac57d0729164610a82568923124474444b79b0e3a4c24d8e7e89233a4c3788e4a891707d41a644698e46181a1f2c161092612441f244479b3606a472f44458e5a3a3a1f2c5ed23f10c960ce84448613460471442e185525002163c173069904d60b8834c824f08241844073a5a616ea003c469024e37840398dd70a2204d41638ddd06c61cd40398dd7000e363c0ae8b33036606640d88df11b5e342c9358d3b1c7a2692163cd6d026a37d40398dd71bc207a40038d8f050a376c1458dfd069a001c1f28d8e826b001c6868d8e824f001c6c78d0d1ada001c6c78135051237f41aa84471bba122c25b82c71bd2126c0ae8511091e131c25c873714ae049c0a4926b15b6272c69d80ad17d90b1e0038d8f051237f46f080731bae124c247849500821d641fb840d1bea37b40f4856d0cee183c425884d0fba1f9c19282ff05060a5c17081b303620b1c6f844b79bfa37740398dd7000e363c0ae8511091e131425c81111a1649ac69d84b71bd221743ac935d079a1cdc6f887091bda1bc406689da896f0444685810f1bfa001c6c7803d00e6375c288848f093612dc39b807916b201440cc8dae896f01cc6eb80071b1e05740888d0b24d634ec247849b139603346f6810f03fe103c71292671be20ec43788542891737f43928de0826b04d4234cde1000e363c68687291be904d60038d8f0a22343439a8d6d088e37740398dd70926123c26284c7097204d4385846927a6342c09381b1140d11a66ed8ddd00e6375c26284c71b5e0b140cc8dfe888f001c6c782850516376c6fe80731bae37840038d8f1a1a37d40f4872d069a0f96247890b1bd2028402040ef898e12e40934073800e363c0fc80071b1e44c46fe80071b1e01cc8968df080e735b40038d8f01de377488d8de9093601cc685802b091e130c25c85af076e0f8c5c483e5021e34346fa8285070e376a1f2c4c3097201cc2d783e31a16123c2c540ef80e635b426384b90596049c0398d0b0222001c6c7848f223637a424d89ff033e06dc6d78caf1be101ce0038d8f03f235b40398ddd000e363c24784c509723874712911b0a8a16246f88de91bfa1c2424d86f116ae06849ee8dae80e7001c6c7828b1bfa35b40398e1d223616141428de91bea37846ed872d121501ce00381f91b1d001e6b683e5006203bc6f8856b00e6001c6ee811f088e0dcc04083b108d236bc0cb8595120a1eb441585bb0cae09a2234c073000e377408f808106e603bc26184c70972360401d83dd04d211f49e4815305520502223c0071bba01cc08f83e51a7600c40778df11bae06a401b89050f4645542228d811b5d11162ca8e2887cb00c40778df100e6001c6ee83e5023e11146eb81a9120a1eb4415803724d64a2c0af83b11b5e19ec1294445800e3774039811f009a03bc25c8373290e02040608bb904d10f96039803b07c9102e028922e84a715ac0cb85950b75))) (q (ReplayFast.packedGroup 6 0x54ac0649049209e41442bb93eaaa573d8c7a68f6b1ed215dca4155279fc23e4c7fd8ffd1e7a22844308590a71f032412b519b9ec63d347b58f6102aa2184488430186023eb47e58f31019208544aa430183ae195c01683011d06466c2b1857b26e62e243d687a50ec21f2ca938468a337393415885a10316016c02e81d70cae466c4b580c9271e382498384d50e02175a8cdcd4d1a962e24983919a86034bd4a94857702aa1eb43b083010af62e24a988469a09e414482985df08d12e267b4952f0e463db2180c5a10316010c97a952902aa1e943e5805b00ba393440e953702aa1ea43ef829700e20ec41c085d70dc60c04a9589cb1c1638245c443018dd6032403282e5207901c60aa87ab0ede00b4180952d00e154de2d0818b00b639346a68d4b1e9a3dac7b4952f12221c8c7b08f6d060e0af4a1e93070df6175aa9ac1d7103a1f847f08f931ff636f46df8ffd11421e943e589112a673fcc100d4bb084e206c1005531819254aaa97cf6b236a3da2a94c02d212e41d48248f630ae20da4a94552da07a04447bf552b82aa1e943e58577005a1644924836920f954a60649248aa4f1644064908f06c24922a92c0370239547ea3f951eaa4717cc919407380e6156aa90c045019602da919c1ef2465547e1ec8db327a2020437c94ca8feb20ec41e91550fea05fc0008382aa3b4744020551b879644e2a8cc56b0b2a094c41d883d22aa1e940bf8001218d545e341929a908700bc2b4830110864f32a8ac7ad105626c28e5c69323954e1608e807d078e0f5c9c24db3806e36ca47fc3f911fd117622e8c8b88b2322aa2ed299230d22b645689baa8ab080c2ca85bb10565152999d333091118b60ae80570c5a4f2e0828026a2e7108ca2e91728b2303242c849b18cb24f2a1e0c6f9078126a62c281fb1c39117622e8457136111764dd845d1351544e2c19296a92f1be4a5440f1822203c29b7c23512d208e41288b04846b0d5411a8978866b525c19a4f73a6de3dcc63b824f16594dbe4e6936f1341450e8aa9142aa23075c051545380c6514aa87c037275d09ae0eb826aa55b17d4956550988a626e2a83d33f244d263e4c7806912ad37f63e989e900ce27824a4c97b00d225523e9c0631bf91d4e4a487530fa525264a48ab501622a3aa2dca0128a7019459e4a4580d226ba49ec93d00ce2912562cac507022b6a3b8c771164d149e1f585269337514c4cd8a8112a6018c569499b9336279aa29cd3128b6514c0348ad29a63266c520487395d234c463f485b98c60ccc61a4201840236443ec885a8eaf27444dc85ff13991b164398ab28a4f149c3ab879b10261b12a82c23d046e2d72a37c217200d2c96056946e93372c944ac806913352c960328063164910ae21584d4aa030ee48254dd78a5a375aa7fc289201d53de76f904b076a4122a73c5e3008e166410d817f29b7517431f438780660e1aa6cc6f12099535e11c8b04a97315dc0b6443d887a1e7aa5bc06500ce28229c4c06500ce27da73ec6591cf90ebe1d283ae970300fc5c052a98a324aa28b9c599296d43560ca94b89bd7143c8b94cfb9f3a37aa168c35505a106fe01781be870b15a41c249618cc64352157c4c7055d070e0e189608e3300b467d46b18e321ac2422c02f10894bd601f94f687e311cc1f84d378a1634da910c3ed25e947360189220899b13348e6415b8062056a8b8c20d22e12276221889ca29b15ac9c450d58442435238dc71b22992f9619994d690df11244374ad394660ccc4f84ac98832089c89e443d902e10f2548ca9101622b2254bcbe5152e02c456954618a561b9ca30443d87d610f2a67c37b06fa4b6aa5fd07d202a08847ad525ba42e2a8219ac335153524c63a28930887b10f492d5467a8ce2b8aa53d12300f1529603182d90231480e3a292028d9b123c366925987ce4962a4fc5a509a944268848cda98272f6c6098179168d2e862198074837b31145fb81bd1741433637182ed219952668a7862ea91b18941a64a1b89b610f450d49ff889a27faa3dc47307e24d7ca10547986d241ca9add1bd26b551c637086df1af51c1e37184f70e0d519e3a28aee92eb4c2c4ba822f130d517e65c94518e8a3312a22cc1d16c605e45fb44d38982134c381544398461d1460e544194da1d14530433586720cd4552543d88ca0b12a18c74d17ed504e99b8482a81f11b41f6937103160eac2d3924aa7ff11b4925446589aa1eec23253fd80c2503a9f1c19316c509f6080827704fa0b1401393dd039216ac8e283188387070c9f18cf6a48f0e8421e8811248d25ce123825112e54fa63a289cea7734ee411c824b160d4ee64c1823512cd4ede41993e8a3733d348dc9006a73b101428a4e0d8402383260cd30718314e1e9ab881ca6df09441268962a6bb019422480d6a58b4b1466d480783223f123cbc797100d4d1e1d3865481a71e7c3c080d2a6534cb4242531f8a260c52401c5130e650ef623084e900ca02bc1de886e884311bc9688ec31f650ef633084610742108440a881910061e0c1de867b01ad4c6e2cd870a9c071a7c7018412a6331894492530f8c4a4622981c57f0b121c2296dc43900e92dc65b88704a5b311e4a4652c7a37a1352962cc750e96338a958c1fd04c9139e22484e6825f11e409749ff816210724fdc9ff13f54a860cb8ec4a53f025c40d5291a272) (q (ReplayFast.packedGroup 6 0x18fc8db8ff51d8e0f347bdce91251518fe2b885df103a075c04781550f461eb441487610c0e18fc7638f7b1275480e02691cda9d601ea3dac08f26ee1ed28dac757018145ce9358d1a9ef705149f54843aa6e011c34b830110852e262ef8f7b0f45210e97a809d103a023c4218f0712760f640a1928a9087177c0eb81550f4620a4421863f8b32083c31f48439d8e0f6473743018fc21a5a038c0a10699011e023807107ee3eb482790510bbe196c421830091430dec96d48618af6414c39189de9087075c8b943018ae24db4450407180e20c046cd8843069914862908ffa90872dd424c4301869a2dd412dc81d011e079c7318d2680e30284023406f8ae2520a023c04700de20740388fad20a2413c2b8802d209a4e5401f9049076e53944d84071869a2074a6d80711f8e0c04798820104b63f0a3b7c3b107310c067e48fc70aca4e5401f8fc3076e4f3441d9155084632840784071869a20740f380712145096e01f939484030edc42140718ad6079c9ca803f1f16425c1db91cd279901be0238697103a075c5c4953700e20804854909f214a3f2c2b888a1019e0ee401687ab0f5a4924927876f10560d841b48ffd00de16ec847907d00861634154818e840354dc0eb952710c2096c7e48fc71f263f142b283b9279a39f441587cf1222080212dd53703ae096c84e90a3077215ac38c931d2799096e0eb8571236a22843d687a510561f2c488825b0403075c0478201286d096e7fc8ff7077226c2100c301019e04f48444071808e075c5c495370d2e207403889650192480c8548e691ed63f2c73388a104021e9484787cb04b5480ea9b91b7841e2c125c4cfad209e41448268be70ae246d445087230f5a414c41589b107620edc9a5904880e3075c023869700e221848528f6b1f961c6402280c9005a1eac3b7806f07620edc04e8489213246dc9594861aa6e2e247e48f69214616444308718971354dc2ef8b891f8e3cc42c782150b221f247bdc8290c7d2e26a9b857111421eb43d2882b0f9616447b38b8913620ec41db934b1ec501c60238697103a023c0388e691ffa399c3dac057162602f43abc4270a2a051c0a292ad2532070a038d53703ae011c34b875700e2428c2b5858f0e321eb441593cd0f4e0ec41db90ab2696425a3abc0470d2e366c6ce9537103a08047e0821317f901c60eb881d11421e943e5891100e236f46df953280e3075c8da871f103a023c02b807101790c0638f825d2406051c3ab4071a6de05145974047903a023c03883011ef60d345ba80471c12349a023c07106023dec1a680472a6e536c21187b50ede54a40f385df271e3f14564841517263cc2a94d09d1f92033c016806f07620ed4a7990969ef7011c0eb952920963eb482790510cba00b445085df0ae216643d187ab0f5a20a43fd876f0ec221147bd904929e60ec403784430c7954a602395372a4e42a484f8fcb019e00b445087ab0ff61dbc422806f21320ec4a7955278846083c3d891550f4a1f2412b80cf1f8a228484e430180e22074180904b1f5a382c82790511fc21684a9481d719423d34a9381bf209154c61fc9048aa5300b482588a10f561fec3b78845209253cc1d887e11e9a0114065806eaa4f3e74047857d007e53cc8b4915d079e123c04b8514860354dc038869b060225944aec0cf01923d92180c0710d362074a9b83011fee033c4ec43019f3a023c0b085a100ae02f40a281472a5e070a038c071060225748b9ce091c161266a95881c860301c497a83012a6e45cc24c54dba152079c7e55173aa6e4bd4180881d011e536c9ca800d048645cc20a8145017d536e40e808f0cae45cc20a8b92a2bb05841f39204893312647b490a91f92425c016915c89330d340f38498a2e70d3440e938f215245cc2ee81d0a71f079c7e585df22e5466e2408147017d257602392f5103a075c1808fad1c163824828802d1f221e8c8aa93b5274e3d341128201208d0c060eb895d0cea075c4ae830123363dac7e5820d271e00b44308f90a337108c3d891550f4a1f2445085911e6125768548fc9084600b48c08f9086030c0424ccfcb0bbe1664211820f29b50c060eb881d005a3e443d187a522aa1f2c2118e691cce096c100908e84b70d84105825480e320741808071069a096c82790510cb62d24301945d16cd096ea9b8071069a03c4180881d1692096ca2e8fc90c062d9a078c95d1f2501c618081d72a4e03c40eb92f5103a16848cd8fad209e4144038865b236a1c8c24c9052a33754dc2d081d7103a25940648f31171212648cd55278fc254d47f086751ff503c67f08ffb1ffa197ca934071a5ea00b47c887a90f5a1e243b0919b20923d3482790510aee196c2ef8609008a40f497a9049005a01c41c080f11efd466ea9b802d1f221ea43c495292a623d6c8cd83071eb23cb4a9cc11101d554de33a8669215154be508952da42e1cd29f5c71f028e070a180c81d06020d349f58fad1f923f2c7c98ca11e62085457e860328ba2c229f5c301069a2dd432b881d12ba54b412dc34d103a32849f592f504b6023c8808e4d1d0645041538314aa5b3824a95c08f1a4d096e016834d0192079c83d90a9212e0da410a857704b61f3488a816ca7d73d340f38f6892bb3f840f38ffa8603195c97a81d72a6a549c180895d27d63eb40648f30a7d700b47c887ad0ec2) (ReplayFast.packedGroup 6 0x6fe00081bf1f96069c78741bf8002011c12e85a10fc23444a9b825b0d360c1c6cd8fc91f8a3ae479881b1037e3ee47e182af0afa53cc1e085d2860f1f840d381a51d423c2477b8215019a10647418f0506c2190c31e825884bb097475c81b51f8d09760d481a71e15096e00080471a2254dc12d830704ba366c7e48eb91e62177c0da81b1019208547e38fb925ea1684157947d1d063f0c7e0856f06c209643e487cb105220bc3218607082a1c8c60c8fcd0df20a8212ec25b0002011c0d481a7034a0974785430784b6000402395370d2e4bd42d083071f923ae47e18f310bbe06c42b780c9042a3ee47418fc106c209643e5882f0c0e1c7c3918fcd0af61bf42eb847d0c890c1e34b825b0002011c0d381a504bb3bdc7418ea1042a3c141b08e4d05d22f2212dc001008e344440e808f286e015c3f080c10d2e111c3ab40479516069c0c88ec68003207404780011c163824023825783ae349a05bc037272a2072023c001008e3b7c1a680b70d36412c050904f20a2196c7d68257209a4d5482483f91691095e82790510cb615c42c78d632092095c41e87a71362414c1d8934a84af413c3d288db041b00c47bf40b7808e000476f8037209e414432d85df1f5a083405b8f4d04ae1a5c826825b00a23f84113913d2a3210541d8848284b715c4a1f91cd20920ec4a8a815484af4bd462a904926da3f82106c57107ee103430494c1209102de02380011dbe013401b904f20a23eb42b8943f209205543d6882b016e480c1d883d91362413205bc001008e493c76f4001903a000405b8d9b00dd02de12d800080df2dd4001c1d72a5500060388047103a00040eb863e8003083434d9537008e20740008fc91d7200dc7e585df1f8a023c0018f31019a106456489bb13863e4c1fc83cf00a21ad47e140039f8a16fc1098ba51f810006106869b2a6e000c05b8001213e3dac06689648003083400180b72a6e0974000909d1ff63da42cc80cd10a9000696d85df11f601bc9aa922f1712236c00080311f0a095c3e687c90f6620a49d3864108323cf2037c5df00de0c1c7fa8ac91ec523ee96d8ff70b32244212ec0b70d3654dc12e909d1ed208545e9425d8ae223fc9aa8f7b22e208547b381690b1e177c3d687a50ec220ac3e5886913622e8c39f88fb04b945c65e98f7a9f0b03347964bd397ba2604221845517c60f3c5e94f7ba1363d942c7821512232e2446d80311f1123fe9e988ff160a08547b38d631ec523fe84d90931eca163c0aa8215171102de01b869b2a6e207404780b72152427c4888ffd11fe42649aa90a51ef60ec4a8c820b174a423a7bdc0371ef523fe1fc88ff13760ec422f928b029a32d2488d09f22e250da05bc037103a1a6ca9b808f016e24449aa91b51f0a428c7fd951907623dea8dac20f04262e947f94f85a6aa48bc0478b8911b600c47c485bf927616fc5ee49119f0a425c0aa87a50f9624448bfcba521193e1603783071fea424c107893b0b7f051c8b9430782aa0fe48db8ff6816f1a6c7ce9537160a084c40e808f286e058401b87e1009a009c05b858f060e00dc0a1807b1f0a0ec448640b7974a422a001c20d2a6e011c7848f0d1e1e16fc7508215019a106412b87cd0f9244543b988db0002000c05b45bf808e54dc1068f0d1e1e16fc763869b103a023ca1b8f0922e3051c8b84307860e490a8b9c98108b22fc28b8cded12ca54145824d63876623fa2dfc5710b32083c5c48168841b2074047820d03ae2dd412d8d9b1a4d096e5ba81d704b5102e2bb803507064b4c129420d80e20832037c06f108e212c8aa911502aa236c7fa80010603083c9d3420daa6e011c20590a91f96536c7878571006e0c047b5820d0d2e42942df8ffd064a1ec43d28d628b7f0144a1f909902aa1eb44158b050422423c8e683b10b7616fc2c686f3031e0aa483e420da5ea31541ec90991ffa055410687a50f9609541b4816520f90c06023840b1e1e207401b94db1cce3f2ca9b83011ffa45c490183b107b20f3485290992492094a8b8c0470816493c78747b5a5322f3a180c3010f69102e023881d081618fe1a69395006e159e75c81e71e19102ea9b804703ae02742b38fc91d72177c31f8f31042a45cc7e3856522fe3ee42058f93276a45c44b787b10e7e20bc4345173842a31541ec8f93227a105424087cf829a020231fc567008e3ae46cd8d9d103a46d40238567249e3ae231ec82d0f9d159e0eb9537008e18fc8b986970c7a4b6c98e8f691ff6428c9da8567229a1ec485583b10f4a4d2c3568f90a63b4b6c9178b891ac54b6e10782151e79358e46d80311d5a1ab41e692b31ac61222917c58f0b323fe231ec1d722e6027431e8f0d1ed2428c02882150ad645fc917907aa2ff163c3798369174645fc12a463d8ae2075c31e88db00622c1410a8f2c8c7b177c3d187ad105220ac58282151ece163c9e683b10906105431e5173a5ea45cc96d931d1ed2425c9b6d3b52302055298ec20f0b324bd45c486ad11b54b6e7638ff51e7a0f640aa82150f4a1f2c12a836902ca3faa8b9d2f518aa3c1c7508155042a1e943e5891104aa3c141b48e831ded18fe023881d02c245cc31f8e651e1a4b6c8dac04d011e46d449d52db808e3c34927c04d108736cc34b463f808e210c31f5249a63a05528dbc599041e2e2231fc81d2a6e05848b987b5013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37423a847d029a466c2c5805900aa096c29a84d50df2388206ec0dd0b9e0be418340dd85ce2d7c3a28b6a818f00f405294292a6e031c34b8b4912ca03745978375028a053c0a5832d0835031e01e808d0146075c05294292a6e037406f8375028a053c0a5832d04aa031c5a48965083729ec5ae8a03055f51d4079c7992869031e01e808d014601dc1ba832d0296053c0a2857f014a057434d843b25ea031c39c8dc50e6a1c4c36a87150a220d6407982ae86b311cc03a944681e7175c280858b1bfa335c0798137018a20c4971945a818f052c06385cf060f25ac170ca0900ca2d0a063c14b029e05142bf80e3018e0abe4a289630456259a071c07701c611cc06140e38bae48ac280848121c2162c2cf84270522038c28a825b9cd6395c24d8d7881c714448e282b500aa038a063c57f018e3abc252922b1bfa130426b82c513e6096ca29806504562d0212dc9fd13ea243c50042559da63c3c763820304aa1f343e487b304b3449c0e240df807a50a459a80ddaa6e0da477b907d1fd6539c80a40ab84b6000401e94292a6e0b8407280ab05161ce406e869701be2604072953701922d5c5fd40df9d4206d47b340dd800200f412d80ab05160b84a14815d0b4215fc89689ad223e01dc98b8cfd0e72164c1258361139639e4154830705fa053406e89db0e96274206ec73f27d102d67b48f631e5a3db47ac8723121502ae01e942905c20394a9b8499225a02d40eb835501ba449c3e482590c1202ac75091c3055d03761ac81b120fa40541ce8f5a8157126489681d70b420394a9b86091da63c347878ead1d420d6478381590bc2021c3df87c506ee15bc01987d50ec220b43038b5705123bb4070800b01563c6c29f8640816b00f4a1482e101ca54dc89681d70c7a092c1b083691dee41f483d8e3b202a38dc7ad85df073a056402280871b1a3e0c3e187c50832106c01587770ec241dc05a92f520ea0ddc2b7875d0c0e037406f87270e425014099463d807a50a417085928c1306c4952459381ca2f222b3cf6101923c12170c03d285254dc052859305160b8439c87e10d2e159c3048145029e052c14282f7062633d49349311291e299448c8ae68acf092c1b0856713ad1826a9b87e10d2e16fe4d1823712f1164e3f0849989323c2c0d89078893306d40d98ef684b7000401e94292a6e096c34b849901ca2c1224cc08d0931159e8488723211912664b283c50907535c59743c580ae05ea12dc03d2a6e44b404c825b1f3a1a6c316896512ba3a84157c0cd02e9096e896803d00ee15fca14815d0b4226b412d82af1c990c1e2d08701292d0b9e39f874b16c10abe2d082af05620bb49fd425b807a50a4a9b825b0fc203c212dd12d03ae00f42bf94290b4254dc1b487e101ca09543e687c90fba449c1ac825b12ca174c375830705cd096e1b481d72a6e09543e687dd25ea2be41ba8145065a096c37582e7060e25aa1acced31e1a060c750430781920444796425b829e16842eb91e11d5e06fe537895516062bfc9cc8b0082f7051405e40f19dee3d6c83d8755202903968ff8209040e3daa05bd0251e16428c3aa8f668003207407280011c12382c04780a11a4d0006072817b209603c405b81d7209e414432d85df1f5a00040df8fe1269a41349aa9049006a0fe42c941bf81e200dc40e808f02f63e740728e091c163eb4000816100a24f4c03c807d004e413427e8e8501fa06b49f982a7207905ee07880e51f5a00040df8fe1269a064c826817b207906fe07280f11c12382c7d6800127a60f0482681ad207903c600080e51f5a096c0eb80f107ee414440e8edf032a3f840d7904d0b421f84827865b0ae206fc206840520922284704904f1c16023ca2e85151efe4814188915d207615ec43080e120a6018c7c3425b80e203c60729051103a3eb40008edf032a3f840d7904d035640f4827865b01e2075c70585a1055e1f84704904f272a096c0df800d00ce018c64982b1260e0bac52340f181ca20747d68001032a3f840d7904d035640f482790510cb61f8407881bf9e9a1a6c82580cb13b103c67bf90510b42413c32d92f5209203c40df86fd0e72414c3918cf6837f176415083b10ece414a078d04f20a2196c2b88e091c163dfc078846906b2212a078c5a1055e1f842bd86fd0bae0f541e2930723c20ac404b86aa81cb00040df81d716ea039407881911b361262072c1bf060e120c5ba881d00a200dc047816100f201f427e839100ea009c24a80fd01ca09e49f9448380c2075c31f881c860f0c1c0df881d0002011c12e8567034e06c47dc8e8316ea168415781d719420904a9b8d9b0282276434d847b080a023c28a920512a630ec4e94307837e20740008567034e3f24120825b83ae51744df860313bd06fe1a680a12a6e00040df83071f92096c7c9934d03323f1c7dc93551f860b8c798817b0d3618247e2425b837e0c1c7e58d9b1b3a00dca9b8001103a01449e986971f8e06cc7dc83c11f8a096c2418f3084b7014401b808f04b601e2183d537000220740d481a503220c1c2df8f3d1ff23fac7fd93551fea05ec34d8ff70c1303341fc89ba8b7f20740009537060e06940d4803700a24f4c34b90a51ece111c73090790782426c241c419019a01f41e789c28783014401b9384860f06440d28037011e013403c825b023e3faa12dc143286d) (ReplayFast.packedGroup 6 0x5140a58861142e511c13f829290c353cc254864501021e349bd80470102191417080de895b023c1ba84ad05191e364ae8f09019a3a82055cbcf029a02ac17e91d5264620742f9878d21c237fc34f84750ca91e36047829304ee194a055cbcf23aa4c8c40e85f301561a7c23a8295061337fc32a41519b36397c6de8d4b1f22165418440e382aa284c84b40ab8d0e46fc8854001800202ac0718151029a43a482790510cb6020476f8de106b3299c03189d88003054407180ab00020d6429f9051209e196c17b8b69207a052c3908767209914fe6e281c286b3054407180ab00020d6439c8589007a028489a43598a7e413a0a8c3591b8a000405580e306b205440a7814d209e414432d886120a2196c67b87230f1921866f8903d18fe0b645334151a09e3714828865b0386054417b904d207a052c5b48721836e068476f8fe10c8700e46c0415183860bdc0e1903d0296414432d8e091c162da44ec86430e46414c37d86f502a2296c1698063183e3b7c01e94a682a315fc828865b1c16057465f8a6708b2018c8258edf007a0542321ccbd19d2299422c943500c64d021acc0e30156413c828865b00020d648268721029a182426b903d029e1bcc4308b648c1305347759053029e182432188618de631ec16c8a628e43413c828865b25e214fc94c84d70c59190e145903c8c5b40f41ba86f313aa052c0a2832d1976339c623845914c62b9428c9457247914fe828865b05cd0d6607180ab209e382470580010afe14fc0a685d927e2174c0a784f50b4214dc7a38fe127a23b7c0ae803d225a0d6404c903d21fe067c58645df83e6461a29fc0ab01c600042bf90510ba616847f0912d03e6401c10d853e88d311a4145911f209114fe82790510cb6127a20ad0ff0589038e00086970ece1a5c07180010d3602ac82783590d2e173c35a869b2a3641242e1903d0a7e10540a586b501023b7c2c5903d1c12382c0ae803d225a02647bf8111093627ec829819f0df61bd41448fe1078a52a4a6790ff287914fe81e86970b9e05340408edf1efe044454144a5a8be318a20ac6970d36413c01e912d1b8a075c04c81f3200e173c240841502ba15fc3908edf0d6a546c82485c320a212940cf853f1fc1129659a84a528a22d1a29fce0b0a7e3d34957862d1a7203ec5cf88908a7f196c110839d0f8a20b432144a5a2120e048838b3c86b34bd425240e380021a5c3b38359029e000434b869b0156413c07185df0a7d1e3614590528a7f44e4252d04908d314fc7bf40e3800202ac828869b0d2e0d642bf904f0cb6382c0ae903d01c61c7c39c8289007a44b497a8f7f207650a40a881d7209200cc8038edf0ade54e43c690d881c702ac34b869b000241441ac903d0296051443083d91dbe0f2c824802f209e15bc1ea83750afe196c01e912d285212940eb80e31efe401c7a6839d0f7e1f143c387612a7211a4144903a90c31a5c2bf85d70102168476f8fe10c8a067c17043598d2e00043b380010d3602ac1ac8f7f09ae2f3c23e814d227202048248df705163b7c2c5849b20a5177e7bf83cb209214fe2b7803305160a14829853f20750d6634b857f0d36413c81e835908fa05342eb80810b423b7c7f0819f20a23f8432d803d2852539c80343598d2e15fc34d904f20a2177c32d815d179e1c7c39a912d25ea1c4c38a81d703e641241ac8481200e15bc2eb841521b216342d088471fc220a410d864090ab2f3ca9687dd9ad624823e1d3ff097a4cea055c0ab2a6e1e9e4ec8b69046e2ff23ccc4a710b91dde36592f0815702ac00086970ecf0284896475d869a19141188b8c8eaf31fc7cc873f19ed05461ec91c1299e01f40408053009e04840a88481266e10e428794cb237a38823aac14b01011c9e8838c508e434704a67807d0102014c0a684ff05f2120499b935a8d6b13c4948463f83622cba063c36128f102ae06380ab000200f4a1486972a6e1c846e286b5029e052c9d7863e8d6b1ad40a692f08e4300f4a148721029e0b9c17b814f007a057438285890296129c03c93af0102010400e805309f60f743858485266e46f2390c6b5029a070a35ad3af01ca25e4582463f81ca127e24f8bf8818f02ac0008e2500ee07cc2bf803d2a6e057431f869b018e371439a85d90a220f6c7a386ab8236013c03c40c7818e1ad417b814f094e0dd40a58145065a4ebc04080e5079e1aac4c046b5829e0b9a355cbe317d62a549cc8bf0818f031c92b81c28d4701f404084ff2995031e2ec83db0a6e4b5c12a824b018d18fe6d983d9003a014c026804f010203940a6848108724cdc28785130e6a052c09092c7178118265b38b2f0e7e2d92063d0c918ed02ae0558001018e182431e8f0b033a3b1a31ec1b503363fe2304c0010156031c01e95370b2601048e192d5094e1a6c8df82e68b27164c7638f0703323bdc145828516ae3c44756890b1dd9164e0cd81b11ff63fd47f5802f0ade0a2c1428fff1efa3fa429fc49b0e461a8a063c03d2852031c0728b0a89af0a2c39c40c7aa6e031c34b8b68883708ac57442e799ea49a467b425593ae273439e89d481bb0edc73e40c7818e00f404680a32a6e15fc1458077262e1ce488f80df01ba052c17b8255259a053c5ae42558d3605140618473060d0376a9b8b690e72037c34d80dd1669037e7568b571e223c1c24d8b5881bb)) (q (ReplayFast.packedGroup 6 0xf439c858902ba1cd438985ef2532135c89a828906ea02640a28353018e1a7c8ed864f0aa6169c2d184148c9f1cd4389952d1c920d8446340c78d0e285c57840b78e6a17bc94c938728d2195c39c80c723aa05341458147010212b405b91db0d3d031e39c87350bde4a649c3858928d20574389864f2a5a2bc480e85a70c92135c0638361110749745e440c7a3b6494409e8499018e2cd2327cd6b118e239411c88828b7f168c4b74247a25a44d417b92ee846709241238232890743a4328827308da46fc3274235890608d42df4483890625924c0cff707f23fd20e7c1d7039d25e669b94bd23b6378c8b18e7292bb166c3d7407780ee25740004975811e05840e9936528d925be5cd870a92bb2d3c3d386750b26398c488c59b2249242e2bf894691ff053c3ab45938cea19ec85140778002164c03b48fba6162e141208af88b27028404f842b869a18dc5bb830fa26a446c13dc5450a8e439c32a417392ea269c5c28bc8815713ec2154077815600040b9830f0b261a7c80e91890afe53cca3982f700db052c0a28081007a44d403b815d142e36bc13d864721f6030c7318e5b1a9638e472b8d1b22ce01b213dc15d1172158414886b104f60d4a2c9c001015605cc18786870b2621b623984fb00ea10ac4368b7d117305748d8486d807a151c89a807710d9164e0a78687061e12043248647029602040ae82f70e0a126445c91b0861f0c3c34f85c92312407440e85f3011e05849ab932526fe051404e8a170ac20f9c24985671c9a052c0408ddf0f1a011c4b54567868643fc14094b4861f2074187847309f617cc32a82f724250c3e343881d0be6053c24093330a5610949ab8145040a0bc417d808104ba25ac602836f0acd0816187837482e702ac000820502e61a7c80e85cf24ae12942bf929711de0d5c00090fb0b251c9e4d392630e4e115497548ef9cc6396c1fc8e568b2715fc94b9257085212940ae8001237a15848d884930d6223bc1ab870105f20bb4a5480810696164c6f28e7691df1ac4249915323ce0a440a986af04f60d2c6eb4173800202ac102817308fa10a427d84730d0e10ac32a854706ae21b246dc6e305da4632450c03d02ba4c4c928942290db13ec0ae8daf17364632215c42b242512d6296939682e700040558205042205cc294814d08ea13dc0a380c30d0e195c04084b521f6398c0038e5f1a964a3468d44b581be1954215c28b23c905ce00080ab040a0844343803d2666120429584250c92191c0b980a3002e10ac0c5836129f110ae1a6886d0482269a0b9c09908520814108803d02ba05cc215834b2362111e1768704885722440a9920f1b0a289c1b0908b1fe60674a7c4173885205740b9946c88532e7c490421183e618da102c81d0be605849ab8637013a081492b869f203a4dfc2e485cf0caa084421484ff0286285c6d783e70ac24e342668493085510a604081530f1a48ec4b58d85008d084669b91131cde51b402384b4840b207431b809d0be64d5c04786570d0e0814108847d08e617cc32a809700ea13ec0b086eb08522284223852d1f9e483c0a948a191220be40a9489182060502214c5a30a8a476c58984290a5a04ec9d5875d875245a2108c2050d0e2074375865704224e0c240814d028e0bb404080c306a209746028fc11ec2422c846875d1fe50846343881d0c6e02742f99357011e058437586570a564cc421284750422111e506881b088e366c7318e5f1a9636f43aec57112dd08463ae920f0286047c12e94f912d630141088f608ebb02040a9825d0282040c25acb9f1161081640e85f3040a463423985a30ca9081640e85f301be1094295868726ae0814187c30f1036458c262870a840b20742f980df0c921a1c3828161018e23bc8d840df8caa120427b9212815702ac00080df029e02843ae40df979e11ec874901d237e380c1f683ef0ca902d600b81d0815702d405580df000103c63fb826c81bf037c34f886128d203c40a78b8d0b2e0d82078c14f28d219145c68231046e0d84078834d096a361406480991a963d141028f6121f637ac5068343056614549dd829090c305148ed40df8b361a1c0a78645171a08dc06f878d27ba51a41b0c3611e8a080c79e40dfa6f634dc2bf868702ba00f432982f5275e037a329c6530fb3051406140df85164c5c174911f01be033c0a2836f180a4222329c647011a1a1c2cd8375028a04fc50b938d0ac20d4c3728f9686c3081c79c42ad9cda34546a640f19d42081c76940b5979e000405591d5095a1a7c23a8657000212b45e7814d010244e4a3480f1055a02dc1458285016a051c1a7875306c24ee484586ed21210ab60a391da81e32f3c0a685290ca6030c05b82fd156246bc28885ef055a0aac29a949f0ca902de24c80f1016e0da43798b308ca7051c5e744ad8b3615fc2eb415196a217cc3ec94f481570004055814f103a17cc0558645171a08dc25a8637013a075c0a286530d3e476c256814b06de218408e921b00f202040288473079a0f5c32a86ad02a2168c26a48618c8a2e3411b869f112221842399382912319145c691db042244a47b048618d3e19149998b8d04220b847504211819208447824653903a02ac25688611122023c32948918af61a1c2cd85f302c2051450b856107ce1aa41b7831490c3207404786530d0e20742f980ab02c2) (q (ReplayFast.packedGroup 6 0x191412f834d171a08145bc818b011608d421a80ab08fe02da11acb79042302340bd4205869a4d7c2d08b93011602ac05b84590c06115464e40b78836117c2248caa8157427c1138f6481173e4c0f08fda80ef17d49194001800201dc03680ab01160814108904d016e413c336814d09ae020481e8edf0e423782108ce0b1c1243ec39c859b0c9643bc36590d2811702ac0368077011600020c0c3b72299022e39a823504221a7c23d82350e6a084434f847500ea475438b87390116162490b85a70d9644e4824904d029a135c040903d1dbe2334379818084231c4c3438a1115e208360a38a1681bf43eca1c40ab80da02ac03b8e091c16000406f84f7041a0844184933b0b7e1ba2184c0df209e084410684f71c12382c87d83090b7e192a184d04d0cda495c0a68471010237c41ac8ede8423037c92b820d0afe166c7048e0b0dd211c457a420d81be413c40e895d0906207492b814d0ca21ebc23885a7010221646f840dfa09e037c106904d0cda1822106c59b0afe1744102d0ef0ca1037e827881d01be257482640df8cda23fa055c06d040a13dc0a3814f01561a7c23d847508fa01dc00091db1e9a1d4c06f820d0dc625ba106c3510419037e7048e0b103a022c2f9929f01be0bb4106c335208d081603680ab0d3e01dc8268001029a11ec23a847d209e081489c904901023b7c1db8211041a0b6e3768723194908462769290841b414c9d48308840b413c40e8fad0be64c8c9598655029e41246ff80c720a61bb4391857d0aea33046528ce114363342055c06d000201dc05540c7934e277439f89de81574754343814724ae05348df904b0b36413c11a8a17095a4384746944d0102022c829865520923b7c982872307f20ed4647406d818e02ac036800100ee0814106904d209e19b40a582f716d21c8481e420d80ee38247058911000102ae036853f018d01b606380ab00da01dc0008205007a08340508246841b1a7c4368211200e413c82685650d3e195c3758481266619243238f4d041a40f438294ef1172481c7f0420d8dd60bc417d8d8501023f843da820c815701b40008077018e3714102803d0d3e413c05580a1085502ae10890070bc200f482685650cae1bac21683b109f602ac23986550a8e44d40eb809911b6129c6c280411fc222842ca8f4d0b6e20fc16d442d894a10a43cc84810d6a412432486471172442482983810e46441c64e420d9e9a3f8457b804929d101b60008077018e081410685cf0f32000434385c90b3601dc827846900da51ca106c07700021a1c825904f018e08142e7879920920fe46e2876709490816102881d209e1ebc2cd85a7209a3f84336934d16d1081640e863701420274045808f0be6413c7058235041a0514216904d0d3e37ac10282f11b0a3f849a68c0506de411a216c59b0b921a1c2e7842d2096285c2b085671b0a3f846098c9108be26fa106c657103a18dc050809d03ae022c94c904f1f5a15c437584a5085a413434f86530d4a3f849a685950b7220f43d2820d218d1a961768d848ca7413432b863703ae1bac81e8705035a25aca7c86531fc216542dc883d0f4a055438c90491dbe0f349a546538b4e4dec6c293dd27063d34907923b1dbe11cc316c0ad1bf910b62e486870b9e412c1cc9530818f01dc00080c7085a4bc4704904f1c16194c39c92990b1243ec326859b209a19b401e862c8ca7194c827462d851644d4050862c8ca709cc173866d128e41322c9c1951dbd10b640e904f01164a643d782e70b3619b4826412181c2002a063c00100ee0484063842c8afb1bb43918bff01623342216d04f209a159421686571c12382c2be90070b263d3432987390e6a1c4c26b858921f640f437994ef28b23f82329cf4d200e2e343228af7043a02b42d393dd208e051476f8a0d207a1bcc0db8a7c8b27218434f457d842210b2063c00100ee048421682350afe15f439a8713028a031a2bec07700021a1c8258121085a15fc8278235171a1914108876708d215f47a68af701964f4c76f457da6f634dc32944698ece15fc234442da09e08d440e808b1f5a17cc31b9299028a075c04e80a1171a1914216904d0d3e21847a680ad0b26414c2be8473270629dc9a68fe08afb051492690490afa1d5476f457d835e0edc53a442d828a1a1c50b904b0b363eb47048e0b0caa19142168f4d01963b7c0a586ab0102511c1d283db0d4a1352216c59b0ae2382c9bd93e1085a3f8476f819526e61eac3fd884528da15f4824412180ee048400047b583463b7a090c82f0d3e41343da8e091c1608d43ee8bcf0e72135c87d8589007a40f4a1091350b1a169c32480a11fc20684090482f8f6a08d42cd857f10a91ed63da808a8bbf032c7a64593828a1bb43918aea88373224646873d191d048682785652532022c32b8481076216ec41e882f0242075c5259007190e2e4c7a64121a5321c7c82790d90bbe401a08dc1210236135211ac15d02c22072045c81d0be64e1a03bc00100ee1ce43658739016e16240ae808b2532135c485803d0512164c89a8099046a053c1ba8145083654b42d385a3082a0d4a11ac0b70116242c2c982348837248c20d891a816f1cd42f79299270d022e39c80b70142027ca2e808b103902de39c86cb016d193e3278191033a3f1a327cf9303523fe205bc7350bde4a649c39469016e) (ReplayFast.packedGroup 6 0x3f040f0908c82f705ec93d47638342065c7dc475d9f6a2cd23a9d193230a4642393d113230a151489a47218dd22e32386c189030e151400691348dd30dc410846b5865e133e09182108027004c00081f9007a4e945bc80a3011a133c89a82470a8a062c1978b8c899f004c000912f0d2a2f3c01e81f901460244046912f2262446c38282f9290e0c2425e84cf12dd1a9646d80808ca718240d78f0f1d4208a478246099f963cc41148fc080ef01dc3b1453f830e062400b8dca8117022c7fd43599f8e078481240778a7e065c0d18eb8802701dc00083590c122de40098603806e0b060a580788303271c54c4013802608d41a6864b0ca6195c160832f03020dcc382927f094e4e8a0c0c3730e0a4d2c69e860321463f247868ffb0302425a160cb79028a0d343259363030e062c90782f1232e1514909929709e20a3416082b30d4a159c316894312d601a44da46a58d4a180c8518fc9035e3c32301c4690c062f545ef46038c062f82352cb011bd22bf458490b115f5194e0098695069a08d43258b790c8a2e34197818b028a16ac05680b10ca611cc56b4653890243c405180370ace052c6fe464b8a5a3da2304c00106b209822dfd107193d14b679881e11e8910ae2b581af1b321c621acc00104be01dc009869506b210ac296832f011115d6769839d1d4114b604c809d04be14b49e4920f10ed14b604485670aea16fc27d852d241e062417c92128a5b533c29681528b7f120429585bf241e13fc748870d2786143c18445bf8b7e250c0349107135d16fe0338063220e24f22bac089299e25ac2ba847309f614b40a98a77241e35346a593c28a5b13ec0af852d1122040c2be870d0312061c1f185450dc21d722bec6e305521c2a2bac4810a560b8490784ff0e1a4fd22b3ced31e1e0884750454d84363b1a215c099013a097c214842b0907048c241453f9f8e3c2c0ca8ff889af425478381a31fe9120e108808981122f22108c48304223ff410b90288907407c847821b1fe510ae0af838fa802015c9e543598002097c5e743359cde11cc92842279ff23e4c0d68fea8423089410f8fda80ef00040098695011e07bc9d28037007e01dc1bf914104222de40a293cf061212f426782270e160db497d43098872373c2404227897a133c38582870e05084600081ef00ee48cc047910106fe004c34a823500024e942a3821109020e3c1b98dd0842314aca198438840b0e04884417ba37a16b41d383ab090101661bf809302f6016421887d880271a4c32b8013215242747e48205204e178c108825f16f23a547fd821b044e3da420c8ac9228a064c786907b006e0bd403c422784be08d2108d02704c21a4c84e8e651cc6075c04e82111ff6086c5e094f90b9e06540c98f0d061241ea108c7e10b424f747b48f0d008a10640658d8c840b004c7e48693213a42a432b808f03de4e945bc80371e1a01dc42492331ff617740bd819515923da2009c6930026081412f834d085a2de41a682270b9e17145c6818b04220cba113d4f308d20fe411385c3031605149e7832f17962f6c22f897c844f191420d845f197108161308013013a02643498bcf094a170c2e794f311de08144c0822707f23f0c84c8e592042086ca7c819503263c1c83a8309810201f437c87012995089e72e83590df21c0437e83352a1a0202102cbcf1f3a057c8898e4d27ba062c37190ff0032017467d820507f242648108f071ec6088420c80cb12fd08165e78e5d016e13545e487010df60812009c0130d26195c04781ef274a2de401b803f00ee2124919837f0bba05ec18485cf0c8a2e341f380ab044e3dac0658f0e87cf3fdc76380cb1e790c2621a830907ce10ac1fc847f044e3f2c7b58f0f032a032c4b54227844a089c1b88f6088573f0c84c8f071ec6065456443e79cba396c28a43099fee3b1c7fa8981076a324203bc1ef04c1004e34985130026173c95a85cb0b8a01dc184815f26c6097c5e08021065f0f9c7fe8fdb04423cf2184c07710aa097c1a68b79046a2e340c584d7011501de289850d0bea07bc4ba40138d2653cc03b801b02c615342aa815f002605849b181d704be175c03e83091186240c43f88f108be02da184c98108561bf41ac83f91f86426483a8f0720d615c42cc829921a902de84f90230442086c7b287e11fed01dea7985130d2601dc05b85c306121bec37e86f5065e097c1a68b79046a10b4234818b086a0fe4045847f07cf120c426821b1ed50cbe7ce8261094a027404c832f06b226041fc8fc32132408483a821b032653e21acd09f204641dc7fb94c306b10cbe28685111c9a43fc23243098d263e7403b80b70b8617241f394f30a260c24197825f069a08d421a842d08d20fe423f84d78906086c0f08fca890740a41138f4488ff2f644be844d17b511a67e181e1204110b681181e11f890cbe6dd84a50e4e10ac04081430bf20d3c1978e7688570cd41fc8fc321324084783819506b3086ca7c4335a13e408c7848fc52142086c0ca872316110c263498077016e170c32b830904be0d345bc818b01150c26a798dbb0a1a14447ce8261094a027404c87271302444c72693dd03161b8c87f805d09aa1c0410283f91f8642648108f631e0e41d420c8221010e00b4a9081ab0ee9081684f911120463d947e290a120ee088439181ab161102de2898693179e)))) (q (q (ReplayFast.packedGroup 6 0x1b434483910b9e171423c80a1069a05ec93684d7004254bc39040218042192c19780cb10f1004e03684d70002026c04f80a100e64cf4009912d2242091c898911b226a051487385450a8e052ca1b86550e7219145c685670c5a3d8c7b38f6d05b63da2009c00100da135c03980a101fe004c8a092cf0a7d004e050809b069a027c99e84f30612004c34585a726f605ec0c581450c960ee4065816f12f626ac059894a82df0fb49b8401386120cec1fb86570d2a11bc20680dd0026192c2ad83b70fe61fec414884f068a1eac0d7836d1f923f2c304830f0bfa05ba1a2cafb167202c44ad430f9f923e842f0860481ff0004050809b069a027c03684d700e64cf4279815f0d261a242d087e11d2a3934936937d01fe07441bf91410aae3a34209834310c6052c36682191cd235341148e5481ff05140bd864b019625ac69d80690296250a039c001013e0284039830f00da01cca91868b0d12135c00080a1069a026c0bd83090eaa0d3403b84f307722d0a039c06d09ae000404f80a101fe01cc8968247223644d434a8b8d21ce151c2a4896d080a48cc197821101860d1438e85151b7a001c10d8e6680e701b400084d701420d3404d865709aa1a54206875507ee13cc039854d1a4e36fc6ce8e590a7a39822a6cdbd1b36395c72f853d876e102a26ac6570d261d54050834d0136027c27984d503a20dfc88080590bba104c43190f91b7e2ec47348e5d1592353226ac14b09a903fe050834d0136195ca2e8739226203fc34a840d0eaa01ce1fb807700e613ca07fc73922620284a2e834d01361a4c07f808109e613563748218884345dc38a84210ca910ae21584d4844f3b4c2a68f0e80e70c240458013067616541db8072843f089c10f907903263f1a279cd1d1a36349c0ad44d780024a2403644699f8a06547fb40ffa4da026c04f8a1122ee1ce4289841310c613cc8f18469289a03fc07e8555004d11a624786c922ee1434710441b8a8a062a055c0ab1fed0d6632990a51ece08a4845421993e6252449a41698aea3c3a06ec0572641004e23490968003195c00080130d161a2406e816906b2097c10c43c3885614f210cd11b069a548c01e8b790146091c89a808d0a8a158c0c582c10786426c0ba909d1fee408c7b29093043248fa1e1c3e1078640847fa84d71ec60864a5143c38856106c1e183f9204e3da47fd918f1e1914f684a84d587723c1a10ec21d0b4910b659b842b87660ed478542db876e0b6a1e1d0a307f242521acc1690002072e0fc826082d30004009816904be2de40e5825f0d16548c3448359069a05ec4b58b4d08b22d8a1acc34d2a460c241b9821e82d300040b48012867715942b58fc886130d6485142a5a1363f140d78f0882d303743448bcf24e205a42cb8d8504470bb43d5416981ba49c45e786eb2a461a243458657011201dc01b826103ae05a4382833b29a20c2410e856b032e16947ed8ffb1e7a3ffc043872321b2211c425912710be52ac9c082ff1fd20a941a54169a4e201dc01b8657067609840eb8089179e1bac25294d10612088c1e1896b0ad605a43de87ad08aa53c21e1c21f032e1bfc37b95251b7e3fec6de898109aa0f0c9a542238612534403b896b07ce16542158ea104323b4a06ec7392262037210ec21d1e7a085c7a2421d844608747ed40dda532037412f8b790396097c1a68a4b0d1605ec344834d046a192c5bc860300ee25ac065815b9d723c340f08ed281bb1cd42f785130d160374130809d0e721a240ad86cb0eba01dc19dd3e102864eba0adc261013a075ca9192990e721a2432b815b0d924e8c216853d1616169419d91df1bd116967b08ff30432407a29ed5230d1201dc29e94d10612065c9a28fda8a7b1ce436387350bde143428888c7118a36bc93d85a50a7a1bfca9284d48a7b463475d8080885b1bac39a92990e3e0d2c90786ad085a01dc58594d106123e442b587ad0ec220ac2dc853d0b2a181c7fd442d8dc614342888079010213ec891415b8eba220c03b94d1043e0c240cb8fdb1e7a08747f9834b069e0a5c152814300f2010c0ad43099f423e4c10c8f3082b7065c7ed8ffb1fd2056c7be421f8ec6089a06ec5a70caa4dc40c540138002004c39c913100261cd494c800101ba097c1a68c1116f2087c0a28309030e0dc43ba8de905d21eac1c7c14b10ed0c2612f87352532304412f8b79028a0dc43ba8de90c0601da10fc25f069a1cd494c8c1126c62de49b28a110d263a547d986b5028a05ec23f83710eea406421f845912fd05ee216909c81bb004c00087990d2a09840eb87350e261c54289851125321ce438f865710ca027404c838f0dd61b1c36493a302f6057c3da8e490aa6163437085ab061250dc25a86ff0f562c2c06e81230d5a3e443d687610f5e10ac8529025043e422a3d7cf0d1e1e21a478540dd9f923f2c7e38eb901ba3f0a3d5c7ab1f8e3ae40db8fb88f5720740d581ad1e1505ee94c873504c21a5438a8865013a02641c7817b066a01dc2678b0a82f71ce436394cf065e23140bd438f8fba1d7444187ab02be1ed41c787ae903b41e40d78ef68f5f220c3d786530fb3429481282211ecd1ed6286851110ee4f249ee805100fa04041eb942a8f5f0d2c15482b305191eae03b8335065d1e6600080130e6a1c4c38a92990e72284472288650d961ad44414775a03e) (q (ReplayFast.packedGroup 6 0x2da43a68b6287a30f6404040e381c639321e3c5a12671039607291b8878b1e9c8dc8bfc8753015c09e93ce872b1264826903d036e3b7a12ec25d1f5a3b7c0d7904c871741241db904c861f1e341878ede86b30f6401c933c81c7168474a805d01c50aa63d582a906b102d62a28547016a062a150c2a10bf105a60b48f0886db483c49c818e82d33a847698f0b02d23c3c5d4896086c3182c29d860e868b3da40ee8f44861f177c82542e7876e538c2ad42db842e048c846404f809e443a15dd47f023a335a158c36115ed0a8637a86fb05410ab637c8701023a0a8691286a2851f1f9c0ce819b1e1508a64d2806718ad087e0c981912079087602385931f5902de05b8b6880430084173417b89f653548af934681c7016c8d540b79bba2d8a045c93900db1c2c27d808080430084a458cee80431d1c39d8cf0800301b401080a10002099202cc08b00b101ce8b38e3880b3428c32d90a480430004036802103f20992010c00100e601642d3806d0b2e0084242852b091208a41aa82651b0a062c0eb829700b602dc375933f05e21b8c23283a90e16366c68d8e39072a06ac3ed80e2816f169c000838b0b2e169c6c282730842174c17487aa8117198433690a880b301640368021000212142958489045201cc0af8265013202741e29329299e143c2898735016e022c99f93c321fe1b8c232408b81160c3a05bc15f10ee4f249ee83d7099a5182045c42101161eac8b683588117168474a8e4d07aa0a8402d846505620aec1474059800201cc02c85a70716165c0108485091208a46c2818b00b605ec99f82f10dc6489c5b48d9b1a3606ac71c405980da008400084850a561224114807302be099404c809d078a4ca4a67850f01164cfc9e186e326e900860008073016e008402c87e108d102de0008073045202dc2cb821d26f6361423482f10f562da210ec00100e602dc2d3838b05cd02de036800100e608a4132809903de0f141c7806d000202dc5fe821d16d102de5fe8b6913b2159c05b80630296228a045c00100da099404c83c5071e0004173800100da127c045887d043b0d641b687aa8117057c2d0952e80e70004036822900e60b6c04e81ef01160ab41a2933f091212141ec83c706e20bdc10f870b098a1b840a593af1a8a48b44b8821d003649ec25a434580da07bc04e8001004201642cd82f7068a052c1b893af0716087425a4345875e19cc7e48ffb032641ea156c08b045201b416d81ef013a01cc00083d1055a12241ec834487a32c140a58371275e0872156c08b045201b416d81ef013a0264000837107a20ab410e43d187a20dcc1d743d1a2e62f721d7d4c320ed022e114806d05b607bc04583af06e20f446ec84d5843a2c2a1e8c6e916150ebe1d78228811708a403682db03de027400083d1004201642cd808b06e205141c584b5043a166c5a7864d04e617bc4bc8af4896b2c5c581438b8e6a17bc326408b871619cc04544698b36194432682730be2498457a43d1845201b400083af16ba052c1b98ded14063e24784811120ed0ebe1d7806c85b70004132806c84f7405483d81e11f7101ce114800100da01cc13d83d1061e09940f786e91bb20b6a210d2cd16c50f4613d802100b200041398946875f0dcc055438b88d23c221c4c3890e8e1cec4e8438999ba273a187c30f07162fca187c747298d09ee039817b80020b9a039c06d000208a439a871504f60c3c39c929910ca144c286851102f62c2c039833b86e6087a039c00100da472c508894700e50c3e010915700b105ee2428489074a09941878099013a0f5450893ef05424fc44a3859d02f64ca213dc06d25321cd438a88650452000424f827b061f099404c809d06e24a9c10e8077055b013403c8143127509ee50889470dd108a6000826900d905fe7fb90230436427a0bdc4b5234d05be2309002815702ac5c78fea815702ac0ca94c51f7102ae75c81931ded01ce039865b01173f247fd81951e1901ce7fe8fcb032a3c3a02cc059213a19b484d40598ce619e485140218042427c32d909c8043199c33990a88027015c5894001800202840098479004201cc02c912d22361a542cb83e080e70084000801308f2135c04d80a10c6e51740e8837f228214fc65085470aae0e241a191970dae2e3432282ad1a4e399c6a582291ca50166010815f0002004c23c926d09ae02841a6809b02f601cc34a85a70b2e36149bd842109e6465c02c864a80e70004009847901420d340bd802102be49b404d85cb0b8a173c3f0952d27ba192c279805981961912010c001002611e4050809f004244b488d913504f61a52010c001002611e426b80a1069a026c01088bd28ba07441bf80590d2a151c2ab83890826173c36b83d3171a191415684f30156032c6a58d26804301b4000809f013602841a684d7002611e4010807314ba1a540b783b10cae192c18782db0612022c2ca833b0dd616dc41d9155009205fc1a2c2f7043d0c3e5c682db86e208720b7c47924da45dc2899393075e0f4407f842100360b0207fc5550b46471402793d900f101ce00080a1069a022c01083090b2a0cec00983b10136195c27980770b7620ec8aa8d6f052e0004050834d00da135c1b88145180a1dd2010c001002611e4050834d00da026c2e786890722008427983d324a2104c19785130e6a2e32010c0010026) (ReplayFast.packedGroup 6 0x11c000800d0c42188c08d868f0d0a0984348878b1a1a2de40c58187028a16ac21b88f307c207d415282a9072629dc2168f64854b1a3c34883e116160a941e1843f08fd07d64b582a9130d046e000800d0c461884023878b1a1a2de474a818b04ba169c0728b0a801b00049588001001a011c1e384f1254d0036023815f0002003430d86210c4618443c58d0d16f24d9474a818b030e46f42d385ab0236098434882f1086e1c14385872f097212eca1c411b81ca0974585400d808e000400682691a8a1264197805d8f160392006c047000246742d085791d2a39342ea800d003a0174a4e82f109f607d48bc86170c32046c739438986e61eaa147d2e1237a4632045c15f25c20a3c8de808a870b0e249a883b7070913c6686825c89ab08142df44b5915a27321c4c3891dbd127e17887ab016d10fe5e8843f1799121e2a786348907120c7e541f582be16842ea84fb03e9120e79882211f4110ae657919c8853014427f94c885cf0fdc20882e7072742647b182212041063602380010bce06321c4ced303b23ae21c2cfc3096a4122017c02f07090cbe0af85e70b4e09cc6fa8560851f446438242278c4249d210ec1f7078905fe0bf89d883eb446471e407fa1363c241db9092808f01fc02383d503ea089c2414047844e011c1c4821c808f011c03f80010bce0a3c32685a30ca20eaca69822703ea09a4197839307ce01dc24143e781024ebc19dc4fb00760f72147c001008e179c03f81f5044e0a3c197833b07ce07c41b884d487cf01fc132432f8b0a07ec8ce862e851f01fc1344227800245e402341f58002011c6fd807f254e0cbc10e8585051e00e489a81f525e2297403f8226865f4a9c9788dfb04ca07ec19d420b8406082c80f407f80020cbc31180470d021a14686821d116e1894131849f1a6e187c03f86830bce36b417b8705297604f4360935f142e1582197c001065e14341f3440ba14e40521f3c001008e179c34286810d0601fc197821d07ce102c20882630296020491684fb00a60f72205c6350b022df413143e7865e00dc02380010d021a1410e862125fe0f140468486865f0e2402380010d021a14147834d0d060cbc20883e10852000420883f7008e1a04342828f0d06195c4b5878d07ce3eb482694f708164122214cd2f26a210ac457432f80fe011c00086810d0a0a3c1a68683046a1e2c15888af16062bf422c895480ff00040238681093e13c43118bcf08520cbc026807f0002011c27886230d021a1410e9270865f188c3408685065d13c624f8001008e1a0c34086851a5e13c4279850d8b0a3872279c34d0cae4d44457808d006e028c0b983f708223f847d690490766102a278c04700020d3424f8d2f1a1a1a14340828f0d06179c9a888af24e21d74310817b2a2610ae2158b4289af3c1c84a83b92125127e0008d0d093d133e27886bf0e0512d60ec902086fb0dec1be8ba0893f00043c58001008e1a04342821d090f0ac458543af875e219a241d19d016d119ea2489d287b707d42c2875a87a3005c5bd4097884e025a1e4c9a713ba1d2c4e943c5811e475a1d7c7172219011e000878b008d0e2e0ff808d250101fe01c858502ba44d403f947112dd0cbe938828f851e0cbc7f043899a1a0002197c28f065d09561c48254865f18f476342e187163b7a023c0011a1a011a117c1fb04c1089e1588c368423120c4e9417f93be1d044e9413f97fa2fdc3a08c0282374ca408d85131e4d046e31885eb2651011e08d80470002089c58582b1042212d4046813f05c208bc05b896b0462541411e834d116a22cc31586190c5237b48de817f090a541c24442e1961625ac11e887c845f36f41078e66844f046c023822f065e00041d78b0b12d60ac4108836f027a43949f088c9044e51c40a5918d05c10cbe023811b16160cbc1a643af80020ebc1a6862304c50ebe585832f92d608c425a421f872202fa08dc0470d6a2c2a023c11b008e00dc10e93e7065e000435583c5075e087c1568dbd0322366a1d7c21d008e4f9c9f785db27a20ebc2cf849f24d6352c7048e67086e35f21e2c22f0236011c10e80370d564f9c197800109ae13cc1d7821f028a19a49f083c4875f176c2ec83db19ad046e117833b099e08bc17b832f045e000405584d709e60dc408d82111a820eba08dc57907920f6424383d108ce167408d44f39ffa3f2c0c9907c89af36f46cd81931c71133e19786b5186d133698a8a6a890727643a389dc865f0cbc10e8047045e120c2e78754890708bc1978001090619145c6823709690cbe000832f045d120e31086110c46186c19793e7008e08749b1936516f200dc03e92ff0b8a511c0489217239d0cbe347833a845f08bc1ea832f045e011c26681c30002120c97844cd809a0ac424c4483843a011c01b8db3093e087c7b982430cfe512422c862b197d087e10e804727ce38247f08fad055a087a117c32f090649c40008623069a2c2c25a8b85045e2562241c32f090602249f684b59fc2401c10d905089070004197821d008e18843118483056200dc5bc807d0b9e220a24fd04b100e3fda10ec64f1fc24d348264047843a011c7f044838c42188c1a6808d23ae08747d88f92865f0cbc24184cf0931120e000832f04c2188c241446988b632e2197c32f08d212665fe9431179111a600080890843188c13043d5966a))) (q (ReplayFast.packedGroup 6 0x10a41778ae3171a274c9ef859f00c608dc9e48ee08b3f2fdc4e9944527be3f8a214c2ef05ea298217dc9f1045629aa178c0f50ae90bbe0a282fb05e213bc21482ef05f60bc41658c3b01ea1914131857504563302214c2fb05e213bc17782fb05e20b2c61d80f50e7a1914131857519850bbe17d82f105de524217dc2cb08520bec2cf8aa3162a03d461d8c15131215d628c85748b3f0bec2148aef05ee19145c6856304c50bee214859f05f629b22cfc14b292116765f08b97130d164e3a08a6688530bdc214457588b23682214c5750e7a13bc61d84288aeb0bd4a48456784be00822b1c4e50ab7381c86f925e8a9b43946a2453d961e2d2a29dcdd5153514c69548cc28033006450340259abe1b2c6c786df052a1b848f3849f05224e6c1418e25004a506a279c47309e5143698785308a0b13c457744f3a31a173c5b844f18e822ba2277caed0e7a2bba26bd3b121e63f5226ad209094e2f3a267c44d016208dc79a44af81623cd2007c463001d128e2268c68893f058c8fe44878a5e12169888c4a8907308c39e8c2088ff196483044418dc248d221fcc1f0e8e30821c7c38f189110b623983e088570bf4148442993ba2db4210cc21172e330a1b5c45906d50f9628e84a2866b110419a42a588860a920a4c1d70291091e01e8246847f0c6c11f409585b202521edc4950a290f0e0eb88fa840306d410043bb8822544a1cad3ad01090e4e7ec8f8e871f1d1c6254389957a08ac64143858b4e1a721bec741189108fe199823f05b21fb21b6cf8120b6126c834436b8a323cd219dc45f08b2313a19bc6ef0f8d0cd612480af07d60354407877b0a0a2e2a197d14b1fa90b9e923880885ab4aec8cc8704858b4664a12869e8583195434a426785b201a413342a9805654e203cc4db00f10a9605792450ef650b2150c811276507d60fa89a684cf13a43cb83ba84bb16bc3598a8883f71d240fd422f8966474a111c06528210816371810105e60b120fdc73b190907d64ec874313bd07563a18a6c82f729ac39f8a6c82e703d419b836a80a7014c87541699cf64efc20a414992e609144ea4109889e44ea060c51f025212ba04ac10f05aa0b4c606408b88c201941338ee480f3147450a406d85aa2c3202dc33921c5011e65384551985003e22b899c801b0ec42eb40018002011c006805700b61f8400793dd279216ac036826104d21a44311816880db011c02d800f001a4f742d580010b2e01b4348807880db011c006800f27ba16ac2cb806d00f305140619437012a10c2036c047001a016c007806d00420004132862b254e015c9e4807927ba26a43f0848509120f5ca3082e9011501e60848101230a01e2045ce5f1b3606b471c400f811603045e78047001a022ca0080c1001e1f8411192708183022c000805b0842022c134805a81170034000805b008e022c06086850d22097c88985450a9e16ac31a924b01b90306045800f008e00343f09401093e0082045c00d00020304310808a8183003c006805b008e1f840608389254d0306023800d0fc24672007c047001a016c000822f222616ac2a7858503f644d4007937b00ae052431786350d22492c060414983f61c3417491130b52161489a8a8d001e446c3f080570856099434886210e4e03041f084ef021205249af85010a1e119202dc047001a05cc02b8e9526f6016c19a869c80b7011c006817300b605ec978405ba7f2016a0bdd50f02be49ac01b938b02f60404150920e82f7543c0af926b27164abc214893882e7011c006817b00ae3a54a008173179e49c4176839482f7011c00680571d2a05cc9bd815f000234343c5825d0eba0f543118b830d3a0d343ac8385264211cc5a14173808e0034a0082e900b5022e311823480ff1354252405d878601fa02dc3a906e900360238001001a014402e805b27ba4f2474a85ab011609a43488169979e483c040833b00f1022e006804700b600044d4805d00a201b40108b8d04c6097c04580511d2a165c24187d927f206b4a5f406da7ba16a40288e9527920bc41b6806c82370264993405d808e0034000805b00ba188c1c7826081172124160405d808e003402d8597299e014474a93c90c1a00044d4826904ca07c402e92a7186e120c3ec81ad06e652fa02ec2f10115016e023800d0002016c9ee85a7071e0174441405b808e003402893c91d2a483c916400d808e0004006805b023646841318bcf1a1a0e2208dc001001a046c02d805d1719016e08d800d008e000402d81730d1e1a4432b86eb02d205ec3c58d0d03fa09841c48b0b0ace0b9c5bc818b031b151424341698d1e1a444b58987031a09840eb81f103f605a43ec81af09050636347825f031a159c3ec81af1a1a120a0c6c3db055214fa0b9c05b2562000202dc11b008e00040b9805b061e1e2c34680e509e22c2a02dd4cf02be25ac4c380e50bda0f6c5cc825d0b4215e474a8e4d1c8a0f94372801700b611940ea86fb100105ce08d800d0002017409f411b801a011c00085a7023605cc34292b08237011c2d380010bce07d40238d85000206343408683061e046c178839512d507d6342864c82f73d9c78580cb213505ce2f3864d0c8a1a0c187411b80021a0c1be8681008e169c2f3800d02f616fc08d81731dbe5404826411b8b7e011c0af80010c4a51c46bd84a5099e0814a1284d6801b) (q (ReplayFast.packedGroup 6 0xe9c34b88cd290e0f5c07f44f18a262a8220bc0b71a9e1b0c914862304be0bbc0c481070c921b9c14489050d2d04ce0a78133026f05142664133829e035c115814b0b3e08449c88133254d041e06b80b726f21cd206bc0b7299a035c05b91ed29ba1c5c1779299028a105c0a5814f06ea167c1088c37099a0cb408380ad026e108606288310841035e05b94cd016e53742788145029e084461b84cd0456035a278c14b029e167a099c13302523112210ccef286a330a20bc1f105e30dc418b40d7815a03d417892a700c638cc3ca878101ad0d86a85927c8313485c997417f85de4daca66835282df24e40c4413f991605ba05bc14f016d042e8ad9474816f0d840a282ef0baa02dc0858aeb12a2052c54c89ef094e04fc12f919701422b3416a8a7f01021f4c56285de827f02dc08581450a0a2b82085c0b70baa0d840a282ef0216097c09f8adf129a465c0a58ac113da019454980a11596129c56c82d514f202041c085de827f0d8408580b7028a00042778725232e02845638acf09ae129c56e410b816e051457184f1016f17541b081d706aa000409f80b70cae097c2ed814b0216465c050817f0b521d3a0bfc14514da13942ce84e50be226cc4de80c508a2146495c410b99da276c5ff8a6b090e044c27292a9198102de09f853102fe27445fa8ce90296297c0858c43082e1e7c3c080a1016e32dc031845b25d905fe298813f08421394085817f15e61672210c13f029629b2157caf3198104fe1778361000205143928531055e13cc07a813f04be465c9b585db065a10843cd80a1094e1704234ccdb19723f5464f413f89e603d41578531028a05fc09f80ad02164e44210879f0f02028405b950500c6035e06b846919d513ce27982af8a62000439582ef06c2148c2b1825f232e4dac2ed832d0ace2bcc1578e3f018a20c4253850d24790abe5dd8c35015a0aba2b3c987136a26646918451014226fa2b1c52301ea1d04298817f094e042c2b38bfd0b720cfc2b145678a462bcc0bf45238a6200043958361028a164c12f91970bb6052c4a1852325be291a298c5d519de0d840a585670baa0d54a4884e50c8a2e3424381130a6105be0b78c9b08aa32d215fc09d2811042e1b082ef06860afc1b08105028a0bbc1a1936b22d646bc2a6810b013a34122eac1450dd617f42ea83610dd6052c2fe85670456274452f8c4317ea02b448c8b608bfb051439e8ae30e7a0d8437585670c8a4c445c6814b015a298448c82628b3b331460192a91899148e97e89f086c3053c0a2836118460d842918c1c8aeb03a4073800a8a470d84552898b175a02b40a58a29167e03d4177835526d60cb4089813701e6305a1b0c14506c1146e031910324bd0d862fe851b06c2129c57189d317ee336c70384df0f3a1e4c92f8b628a370d84279c14b14c10d860a285230a3613cc2fe81d706aa2544282800106561fa43b08361159a2e5c53f4361894e2b6c28b825f0cae254408782ef03ae0fdc3128361124a15d453f4523828a146c279814b13dd146e0a285fd09e6254c0a589f10a3613c412f859d286a148c5679319158d16764f88953106a1e4ca428a8089e30514278450d8876116422f850d1921158e3a0837d19be32fc094950289e704b42fe84f30c0613942ce856306a636b4305459d8c0613cc09685fd0ac60d4c6d687410c0a02da2b1c60309e630ec2b1859d1615158e27285630c11180e2fe812d0296129c301812d0bfa18341a98dad0b25183627985fd094e30ec0a58a23149e3f9c52c45938296164a279c9df0bfa04b427983531b5a05fa279c4a71396222444682ef187626fc000817f0e521c9412f84d7136a13cc41b89c88c172bcc09f890f198918265a6890f161515d607c82d30aea018c0409309157e3bfc3128ac28c0b139492f85630f1e4ba45da46038142180a2f8c9510be238fc4cb460394ae29344f789411fce28822fec5fd19de17f40a5864514d6139430145fd828a052c2fe864514c23074304879d0c0a2b8a304c0f90f2638cc13146059c0e2e32301c14506aa120c27781131986243c5bf45fd845613ba210ce3f084204da2fcc98b12a60d044c345f1932e0cfc4c245df846e3b8a2b3c5670bb70bbc543444189f611022e9c6e109f65202210cbb3132602b455442ef828a0bba178c237254d0bbe17884211542188c39c871504be0bbc1458d9085e30bdc17845cb8c3243448de92a2899b38a457142f1829e0bc45718e2905e3053c95382f50bb60bc467782f50bb60bbc2e982f10252172c2cf42f181420b2c95384cd14d60bc466144cd8e8e13341788cbe8bb7053c10845d3871e3112210c14505ee10840a7826288430bdc16584210296053c2e98aeb13b629a467680f515e615d466045d3829e10842e985d589de2b822e9c14f045633c22d4c8710fc60caa210c2ef0b52052c0a786450ba62bb40a7864519de052c1aa811305d210822e9c73d14c22b8c09485cb85d24f04099442188425242099c0f51c66437c09945a985de0b2c17a814f0b52172c518822b13c9172e39e8aab132a03d45798575186516e61be8c3e8b6f019c1f245ab8e523ca22d4d31118811696804905904423d3a177c36f0b4a0bbc38b91608b4b46a4177459f899a2982177c14f05dd128627a8e7285df0514177442989be1282177c36f05d20bbc5b182f706e6) (ReplayFast.packedGroup 6 0x1d1e0eb8d568e83075ca7e473d83ae387239dc1d70ea11c9e0eb8c10839b075c0e6437f83ae0dfa391c1d726c51c860eb8a0a8e1b2a841a6470183ae443237fc1d710cd1bee0eb93c48def075c9ca46f583ae3892378c1d722591ba60eb91ac8dcb4d0c1a646df83ae292a36bc1d71a5d1b360eb92668d93075c94146bf83ae464a31bc1d70c6d1ad60eb8c948a63075c29846ad83ae440230cc619069907fe0ff834c83e707cc1a641f983f20d320fec1fd069907de0fb834c813b02741a641ed83da0d320f8c1f1069907be0f7834c813302641a646ab83ae44d2130c1d704c109960eb82648c2b18541a6463383ae18ca31ac1d70c69074e0eb81d283a3075c0e846298c520d3230fc61f069918be0eb862e839307241a645cb8e261cbc2e54015802a0d32341c3e90a26482a339c1e3208519be0a78cea8cc70d0c8d74403a30e4a648d48bed080617b42c084f28cbb15743994659814209922e5c6290b95194e24985570e2650e2327c77723510766003864f03b607646cd464f9c12077c6c9464b94620c7c534463d99da0c7c620453d8a7a27f221fc43f18390b5e5008b1105ae2d7a318c14f000118ae05091370c550bee17d90188c5b24dc4fb80671459086611082188bb317648748ed68c57343439c4625a0f61bc4851462383c64022307c6230c1e418a311c1db03d240d2106c20d0c46078c81594d92079188e80990050de24032307c1e32019028ea4380a284b3455412c4189a922298200ac0150311172e00a85ca8237005408d428f802a0a3a306c01522b9105600a84148c1700549ad4609802a4962302c01524b509f600a827c8c070054a3d45fd802a3eca2f8c0151b6d177e00a91bc8bb700546bd45d5802a48522e8c0152841040e00a81028b730054a5745a9802a48820b5c01502d5167e00a94468b3b00549824593802a51b22b3c0152719158e00a90fe8ac30054578455f802a4a122aec015242d156600a92308aa7005491b454d802a46c22a5c015223114c600a90dc8a4700545ce450d802a43f2279c0150ac1009e00a802689e3076c819420da0c6083482144cd9d663e340cf8f9e835707ac0d58eff03263b320d5c1ab032a3fc225ac4b51fae077c81a44b583d6078c7d3449d83b63aca241cb8d02f212062418c1c88ff15142a381d3002e063a05bc0a1016e0d3222ed419093a2682210ce0f244635c21becc4506fa3132203cd6d18b10dee5178a5e86f3368c6d28514867b0de419e837b0886113465a437b896a0de64e083790896113c4dc4379938226dc2318caa867b3324456845919590cc638b8da681a702bc06992ca845f03d4a3a810b0f3a0da490c4075802a05845b940238e2e304200ec0150e724b8427b949a802b0cc400e8023002a24aa011c02311ea005696a8014803b1c7c00e88f50047229c00a401d866224ba00ac331045e007400a87430ff9005600e822f002a0cc4452892a803b00740118074845f4d3c00e420d8de241a200ec331002a007410688f512550836198873d125d007600a833111ea247200ac01d00ea0054011c4750419005600a83310fb9005600e8901002a008c05080a2803b007449485530abe15742a585591a5601d41bd814f045e43ac0a390e4845f0cc4484874911bd007619880750ab215742af85530a9608bc69590ef0ba2053419e814f00390cf61988749125d007600a801d00f60cc41bc88e711c22374447887b0b660e0479f422fa28e01d448d891321de23dc1c0854b0aa60cc42e8892309ba0de400a801d029a221403d889308aa019478f86ed0de650bc4118825100a1d94117840686630cc4490833d296201d2198c33108421c7c5cf442192660cf42108015004652cc051442180ea0de49688932882f02b4085433d867a051c2a6440b87663c5a198c0a1002a008c051814506610f5e1b38000871f41cc7dd81df202d0cc603a854d08de285a177cbbb155e0ce461742bf86660cc454d425f8d9e4c0c14a413f845a04fc0b4418b83d2077420541858cb6198485b417f96ea1db41858d2482e305c482e90630cba41920b8c1710cde198c833417188fe417a0b4cdab0cd619dc861413f8cca19f486041338cd219d4861410783c63cba05bd14116ed028617780b701421b2c07dc0fb052903fe09f845d135e54244e640fb83fe1ce206bc6e1263502860a78145016e04cc6a786c30daa1acc17784f12452188c12f8657000203ec38f81d706aa4c3419587e901421fac3a780d7020e0a2407f817107ae23e448484d71229035e09982ef26d6035c1a94133828a035c0b48c370296167c266821101f602840994169986e133480c833f071d04ce056842128e903ee0a78133016e353c05082ef028a097c98684f10d8648a4311817f020e0a2407d80ff02e20f5c44c822b116103fe04c8105013a353c3619229226603fc94990e528f503fe04c80750186062415f811b0dce05a40c2805e81f702dc099862304be041c6a781f305de05140bf80a102964c34361922901fe02040b883d7003a154c463889701f643940c582df1e763b421ebc2ef261a0afc20b41718c4601d4240901d031103fe0a280b709e203fc03a90e5252503fe05b86231a9e097c0838289013a0bbc0a5930d0d8648a40c480ff057e061408d40ff816e353c36192290c46097c1778aa1020e06240b8901d0b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x365c1bc8d9f006e0c0c51981111a05007e05087230fb2052c0a785810e8212ec39786110d1e1a44919922d0002132ca88801f26920ae2265d233002200fc1f082b986e2157c31581450296053c05085f10d964744042828d11521b9c28084cb0572119400381df1ace365c6cf8d0302220bea265c6e728d616b21bcc7db0a5a4ca46d1433d8a56142c294833d12ee39741bc81df1bdd12ee2c080a10c6a12ec9d485e90bd6343424780850a2912ee2f485eb0bda0284319814f103a145425d84cb010a1bc4385481d8972131400080070e16076c0ef868f1a1a364a10dc1b71135082e6028b0b1f5e082c0f2821a9037023404d932c8eeb2bbc18f8aae8a47214429145578fb6509c29693291ce114b621d833d079e03fa266d07b03423fea1b0c4c7098612541b0419f8aae1dd2083cf370a5a07ac08340ab84f602ac0d5880f099a067c0f18f9a901f3acc0f18ec0820f041c79b4809a78e509a403c25b03c612da184c78d061120165928ad701622a6a401c6330bd6200c2c086ba90030dfc40d87e886131bcc25a83088a4f04a429347fd8bda161431a47eda2c614da3f5d0a720f21bb483f47e986fe1c9c28a47e7803e0044a8847e389fe484a3eed46f208d17560f28fa284373e8c7e9822104363ccca008f948aaf155c0f181df1fa1155e7d181eb2061008e011873489a33d0c2688f2e8a9f153c2ab85d48fa31dec90f877c8f330d9400047678fb248b21f7c54707dd1d4e3a981ec846b08d4050471ba6ae3832123c24701410fd60af83f4871700f41c542eb82c61aa4279427d85d609f2293c4430a4d089e1138dc687f70674a2a411b813a046a173c443070201e406482e707f510f621e94748bab1754311c55d0e6917de29b84b9058a14a438b871b287102ce54b89c5129e02cc4c142d180ca3c7204ad2411d6901b603682d1012a2c322d5c0070b5316a40ed81e31c2d16a670481dd1cc5089678a8ec9044a3c9204ac095147911ee4f5844913d1060656a8180858b11ec29b84f9058913b687a8a1d13c50d8602f8026858b01c40a78261028e471c27684f5098212f4943847b06c2026c04f82c50b52188c70685ab0c2617dca0786550d39188e68687670d3d16ae1b0847b250e053c8e384bd098213d427681470136027c13082c50b5202047068613077610242fb869d10b253d406188c90b3a031c1a78de907863eba2d4c261010215142a885551bfe1aac1cd85a901860e1402f80270a820a521c2c5a1070909ee13d85ab1f3e07ac80d45ab83be078c7df444583ce364c215cda903d2366a0f3c1e703ca07ac70b41e79cc6079c70441e1a3b2001c73181e11b35105e35a851487a337346e9872d1b790b26288850f07a2111472f42c58a52023c12b84b9238d09c65ab87250b5508a6631845518b105ee630845518ad03de62b8c611f4a269459982291fdd00661e7801919f5011e023809308ea14a40bd807101ee34dc138878b0d3509c623a8529008e024c0bd81ee81ef14a423a8047012605ec0f780f70a5211d4023809302f652c40a6814706aa1e2c85e91dd16a2227c40d8515062246fc877853726620b24870842a81ef11d407b417b86fe095c2618798808f11d4023837f02a349542194047884a11d429b84f909da13d423a925721d605440a387ab06aa031c0bd81ef058a188c11c804704e2105a311c2390e7e188c3f747ab98021cfc601441784721fbc311873f194e2bb40238065082d188e5778ca919ca02b49f242d985b22db20a8c4750a6e071c25e864902a21eac44f45f39d3e033476e4541820a0bf2281ceb703ca3b72251c5030a82128c75a454183ce07a475c45039dd23b040f28f0c894707ac76f4425897a11d429b427186b6412a137c2830525071e92a84368013449c3e8826f04e200242a081c687eb023402b802687db196c70d43d19d163a2428a42c9897e0b220e9c27705d60a32045c42507e9014e12483b1021e11b40458053006e01ea029c04d00a5052603280f50292128c6698461076214a408783ed08da1f0c99d808b097212f41e88d1f21d6074c135928b007222ba251c1090ef60314408850288c71abc38e41a5834a3b9a22bca7105dd113e5d5844f035e3eaa227c1b51755003e225800f08b9112e22589a108b633aa225c45908ae268a007c44f08960e440078c5e8897112c25189a2889f33ac62e83910897112c633844f1341112e231844b133d172e26c8fbd276d157e38b831683a717cc0e944038806157c82b81db2061157e0f486228807423480f81dd208d05c682a8fe5042e402a0b4c56f231504fe0b8813f0ce205a21f7c54f07de157a0e4d1af0392158a012d1f1241a0be4012434d8b960d320ebc1d7080517660eb85d88147075c051402383ae008a23fc1d708fd03ee07d834c814302841a6418d83ae06323edc1d72529022e0eb808a8237046c1a640b583ae02d23a9c1d70ea51f660eb8b78844f075c11343af83ae0eba1e2c1d707891f4e0eb90d68a7f075c29f423583ae08d2123c1d7048d1f1e0eb95168c1b075c30646058c0a0d320dec1d7037909f613e834c8f7b075ca4c47b5a7ee0d323d7c1d7227d1eae0eb91f68f4f075c8c3479983ae47ea3cbc1d717d91e360eb91408487075c121476583ae2e9a2edc5db06991d8e0eb8b928eb7075c8d9475183ae283a3a7c1d72535) (ReplayFast.packedGroup 6 0xf6408f8d791cae352c7318e5b006615bc0c183f9234a1efa08fc007045a16a4050828b0512082c08f83051c5638c46a18e2d1c460fe406683631339047e003822d0b520284288828906320a2c105811f06c639047218d471c960fe44c8411f9632263411b8bae81d708b468685a90142057493580eb02d2360c6bb8d75060a047a0b4c15d24d605a41018e2b1c5e38c46da85690bc219c41fd42038142130c26284c709720c141018d59023e3522101c30501424bdc3df87d50f66215c101811f064a36e2101ce47053237220b4c15d0072125402881358132009a08fc36303662c62075c22d0b5235e472b8e5f1c4e352c73180330ce215940c185e107f61efc6de87870c86043c07540e58586028c14584c721ee12e426183df07c608b4105815d023e01cc09a85ab002221d4346838b01ca1c8450c41359a360a2c71c81b100e6131c87b80a106d227e208fc00703b604d4050851101460a2418c828b098e43dc25c84c307be0f8c2c4820b02ba125426281ff056a047c04683f5004e10540218169040e06c41b1820313f204446c3420783b602846dc8e2303360c1411a8956840706c41b1806d165e1dc436585ff049d05a60ed8d131a5a345c68383050406066414c8852823f028c25c84c307c60f7c145800703b605742c481ff056a04d4050820b092602641b085a109e629542ee86cb02d2047c696416983b602840b48d5d1c9603240d8836326cd05a60b480c90e5209320b4c4c3098a131c25c8d4906ca19d431f411f9a2e0d9433a872918f9028e05181690586001c70f8e6b03b607fc74985110e6e0b1c0508e8106ee362c019803d0416057426184c70972047c1f183df1a660ad4103828521ee39440d8811106c627e2103c0071cd6076c0508511092a0c6471a830501c2081c6b283f51ba6066c4b4823596320944590420782b2021c0c18045273d047e05181691d020b0c0038e1f1cd6076c0ff8e930ade362c01983b102ba49ac6b2820703061efc89387f70f920e0c1fc8e8707b23a3c33882b30c8608d408f8e50846b06cc8ba40a38586001c01e820b0762130c25c912f03f20f8c4d480a3029a047c00081e3046905a61618007076205a42108e0f056e028413642b79a1a16aa136cd7104da1fec42785731c12144424781ff0e6e385c39685e118e6150c3a4860682d30b0c003803d0416057428884c3097205a472b81db014207fc16387371cfe15b4396824f21b2211c89381831aa249ac15b83de849f195c973824d049e2cca15bc495098612e493583f507c634846e182b5059105a61d881691af2096c13687f3224e057424784c30972272c15b83df1cb649ac0668d4a856f123c4e582c304160adc2d58245046200445df42b7800e057424784c3097202840ff82c71cc60adc0c182b51a9649ac1f141698ae60b0c003803d0416057428881db014207fc16382b90e6e12dc24d872d0bc20b5c9358d3503061f143b081690c0e0fe43388d7f07b2360a16bc495098612e41f183df19fe0ad412680c91a6a0fd46b482c98336502c599424d92d2269412689d68587082ca3442b98a22123c05081ff0e6e272c15b82b908fa144439b80a1091e442215cc4c309720f742e78537179d0ade15b824b049e31c215bcb2b04a22d5215ac6870b8a26b2159ce811d2615bc74986711aca17840c187c50ec2181c1e882c9033a321a105c0710de2082c207807108ee11e4159943b0b550ace28884c5097244c439b896f004108d673f8e930922361c39285428417143c26184b908260f7c1ee86f503fd07964b38a0516be2bcc53e41d785fe0d4a0c6c6ab0141007e457867926a1004600f83730021037e04a81e501bd00463c58010830f2d8418f8b1e80230044086c0370142052c051401181421f9c0508d0d03b202140088581021a453c31a410d8022160405087230fb2007c68681d905ea021417b82e90e5e051436a86c3219604343ac814f06de14548a781d72656061c2f84011803e0ba46868011052606346ad87790e65063617a82f7029e0622008c0a10fce1f640a7801f0eda07648a780110416063431a857905d20bdc0c7885904c5082e8d487330e260ba41374011814207643b6914f0e461f640a7801f06de051408785810c6a1aec39782270e7650e400886cb05d21b0c36a85d1021a061e29883ab030e1a3411a8436830f07643b6842d0a021eec1c988590415037e24e8eb4803f007c686829480531bbc81b401f8142007c3c582b9058600a4050858109761cbc39180df0d8614c2014c4bb01421604397801f029e05143c581d70c221c8c2e884bb003e0dd43c580a1028a1c8c2c0872f029e075c15c82c3284e00f482080010052004430894390fb2052c38f835507560acc17f8343279e04340c391e1086e1b2c8e883930a021a341938a5311964d443f28b0b0a7a0b5c4b591150f6608c41b59477276a3eda159c5510d96474414688a9056e0acc15a85ad0b3e1402161cd0d0ed90ae668681d883af1f643a786bb1006075c9d087db0a5600f40ec851483af200c994852d0002075c8a78e1303b637ba0ebc00703b6384200fc4bb0e5e16040508741029e0dc40a581450e46007c35d880303ae47d48b182b9007a0a24a8e912f135225b42ab95110fb6509c161929d0bf2206c29688051aa90ae6401833d0a2a000400381df1ace)) (q (ReplayFast.packedGroup 6 0xef42228b7500060ef470643e586e609ea1dec373052906860d083e5077a1a7a1f2c3d1076b0ed438241a187ca0f440d043e5877a383431b869687bf383404780b8877b0ed41de83d185ee09821dec6f11c1a11145ba87e90de238342e185c9011e18342228b7505520ed437c86b121b613ca1dac6f10529060e0c183b4856b113c15a43b5a4f20ed49508eb6876b06bc4684389a22e4362070c037011a03821c3d4411481022e202808a870713bc5714379a886303a1bbc4bf256d0d96206803f0ded0d8e0478515273a50721b0c47d0bad0cf6292941707d6142219dc57b0ac10cde310814f048502ee05d83371e2905d605d8175066f42b41db90b2817702ec78983b9215d02ee1da840a81732dd42228256800b02e400280ba864b402c0f1904a860f0c94183418b9c1a1f4c378858903150c9e0ed8ed8841b413c85186652151062e1068325031613c43124307a0560c1c8344325a05607a40ed9038860f078c809430380ae4f3a179c41b0fa50b667ab8f5109363caa16bcbb7045614ea166c93d00c62912164cdfd18762cf2161c9631876251215cc2b900c601a44d78c3b12950ae64a1893d022611ea0c1d279035a060a15bc239200a41141108f4a856b3bf470c8eb680df08b403741e7862a105a037c1e700de38320f3c1e7085507ee6488a4f00ca26fa0fbc739069a1cca0a4c5e90e39014e32b92f100a605240a68a6a8293014c64181f70cae4bc402987ef0292051c576414980a6195c97889dd21d2329c7cc814900e107de32b92f100a60fdc0fd8f9913ba094415a8ca721de051c6698aed066a0adc67181f718962f945b641f7a1de4a648d482d90c3214a438b943903fa07dc7028287201d0ade029865725e2421c7cc42b580a6195c9788f99056a421c67142b580a6195c978865713ba094403283f71f320ec424b93d7028e2bb407a838108b60ad4783836527aa02b460042b5876253b20fdcc8300a7195c375874925e2014c33d86610cf216cc62c90ef18da269c0a3875f1579014e02980710e92269c37587490cae4bc415b86eb223a1d240fd8c750cae4bc40a68a4108b603d415a90ef18b201941c0833707c90ad60a68a4128ca13ac15a8063166907ee32b86eb25e2421c0fd42b598da03d408c878f1a02209a029c6570dd64bc40fd8749056a1acc029911d0c02051c55e89a708b60cd463690ef18b24afc8438c7480a71bac3a4865725e243a462c814d028e290455e89a700a60ef463642b7828e2af215ac65703f61ccc39c87150e2e349415a86bb142216141359350856b1d2432b86eb25e2053452090e9028e31644d38abd10de014c63642b3a05a3b541db902e855305740b08e0c85330c1c12d89b500c6291a148c7d3007a2022144d1310e7109f601e87da84db1f044d34205a23a08141e4415b82b6097e40781eb03be3b6212dc307296e01a44a1424f8be218d2126cc5b015e2aca11ac35b0001082e37184f70e15081e7fd90271ed253bc85142058886116466642038fa609ea0e9c4ff0b9e0ff41ee41cd858a00020d0c6930e09063619d8b5a830706840db8eb082d30e2463c4135807a0632014c7eb023e078c0148dda82671ca43368cf2823f047c84286ed2105047e37986ef218903be5f3867b026503ae316898f27122c6a072c2c514cd03860268026814713fc17986e304be04049cd84ab04ee074c10280390e7a014413e4073863649da019c51d0bfa4d7c399873507d21acc2fd84011fa900be94c917b0021001e017814b005e14441b88145029e0004019815d007a001c18b9121011e1d4c1b04007805e00cc24780e101420024051800703c634342c58d2c806700bc0048754805f00bc0048511098a12e4072803d225e07e40199131292609ac39b8709023e5442019c02f01de038424781f9225e039403980eb03c6001ca34826b004600ca075d12f01ca0384017848f0012217473f8e4b1d1234b46c383b70222290a039c0e1005e123c004885d1cae346c0398e5f076e290a070c0e101cb161489540e1891e002442e80e10512096c288873701ca07e40f1800701d61f4a08fc2c5179d03ae0479121098a12e4017912f0e1207e401e800902ba151c35f8361010205340a58bce81cb0384247800910ba0a2425b40e1805e44c414840a383f200f40ae9121011e21940e685470e7a0d82017c48f0012217401e8d0d03f244c435582850a8e028c0e78007100e07e41b9826b007a343428891310e6e123c01787db00670b14884402f801207e40b2803d0d56151c14280a3039e001c8978d0d091e21740198e7f1b0e38c47448d5d1a5a0384017403383f200f43558547050a028c0e78007226244bc247800910ba078c12d8e6b1c4e35e472f8d4b01c2395c1c3802f021e020468d402f86ee00cc01786b90fe5028e28892330631002e3fc848f00e20102004c48f0012010403887f90013028c2c487d301ca03ac05080a30516131c00590f701ca0a2428882c32262001c18c8e051ae238046879165060a28ac4fb82cd00120aa2005c00b03fe028c2c4873c8017028c2c4873d00160b0c003400b8146039407580390512057424a8159226249ac6b88e0f1c02385c69f80e100660ddc182808729561efc005804302690026004878481d707e470440e581460a2c14483b102ba144407282c3000e0c649358d0d01d6) (q (ReplayFast.packedGroup 6 0x3fec01d804d0056413c02190270412178c0028039003218e48e08db307620f34851820d212e15a41f483fb07ee09f2022c00502ba00ec07080391cc63994321933d09fa011201dc02b0086409c0028039209e00647318e651ed2021c01d8ffb0c864cf41ac83c1021e0ec41e690a320f6425c2b493cd1076210489387df024e07040c5829705c900ee7b4904f204e08242f180190b3200ec6844043800a010c0f9404581fa37e2021c02b209e090c00286f5239100ee1e18954806b0734135402b8026001200cc005002600d47b48005209e010c83d80191e1a01140648377111607cc81382851f160564043839d20da00ac01d4019800a00f482780351ed2057431c806f0c8602047fd819d21460f6484e80191af901be002804320f60a2c855810f1f1601bc0f994690ff20fdc35b909680df010c83d8125000a00f408e904f1cc63994813806f214606746fc8ffa80df010c83d8f8b024a001401e811d051642ac01a8f691cc639942bf86f105760ab41ce8bc51c421efc84b83b101e1010e82781b3036206648518f0d27a63fea01ac005005a00d4786403b82421efa01ac0350026413a01ac03d036a066c8518ffb00ae324c08283f4805b001401c93af029a0002009c631039500167e48005005a004c01a8f0d009a398c7328db32146065c0d6806f1ff500d60d781950825004e0098ffb006a38340028e631cca010c9f08f0d000600ea021c0131ff6001401a808d1c1a0aa40168e631cca04ec12b80710076025c786804d0085004e0028035011a3834154802d1cc6399402b8303002604ec21380438a2a1ab49568311023500ee01a904f005a3f242119181008500d601d8f0d005a00147e480750142010c0f787a3204e09647fd80dd006a09a203ac63104d6000416284750ec501ae2068049807e1f6a01dc005009a00b420b9321006b11d4000402d800a00b478682e3000a3f2483d8035035a064c2094035800a00b4786907b009a3f247c58031006a0124035816d0aee425c1e9803b00f901ae0168f0d000a1f847fd8fc90f46455436d917e809300d47e48f8b006200140168f0d009a427431c90a3219e15ac2c794770f521eb414a8789105616ec1d883b3212e00ec2c3839b251e01d424b810f01b603b201acfc91f1600c49868005005a3c3484e8639006e038406d80352146433c2b5858f28ee1ea43d682950f1220ac2dd83b107664a2c84b810f0b0e0e6c24b80ec806b383431880490f46098401a4049a24e455400290271c1a18c43f08ffb04c2071201ac1671f9100b67e48049005a427431c90a3219e15ac483402d809200d482780051f921f847fd802d03de409a016c195005a09643d1816680a3051c0004049806a106c8274035806a0014116808d1c1a398c7328256806b3f240d3909d0cd6033c0028415213a033c4aa821307524232002cfc91ed208648278e0d042a00d4786802d034e012484e84190cd600142c887cd0f924454414853926e50016827909d0cd63da40478005022241ec0288ffb159217740e84051a09e42747b48419019218e47318e6512be10dc21a83ad0a2620040f3873b054e425c64982012145001684e84190192011410a863900d61da43b98005025a35f41bf91dc80933da410c904f006a3c340648fc9034e00b40228e0d0092043c035876b0f4a010c1b294b9212d01267b48219209e00d478680c91f92069c0168e0d128601241b290970aee044483d80510a4104460888f8a80a308648278f69006a3c347068365212e080485185a101923f240d3866912ca0ef42bd86fd06c20002024d04f034e010c3d287cb0cd21642021c71902aa428c97a9096806b08648278fc9006a01240d4804300a23fec0c883010f621e941108155212e4bd470a90a2844300dc706808f039a54420d4c049006a086431c884280df0f0483d4049843218e434d8035806e08648278f690c7200d484e80cd083219ac4e183cf086e4cd407f83ad029a01ea01ac219209e3da47e480351ff601240c883010f621e940378155212e0f345c0808080df3f2410c904f1ff606447b48e0d06ca45bc84b4035806e08648278fc918aa4cf485183b1079a15ac0d493cd212e20f401a87a500de431a10ccf691f92398c73282191e1a00dc20d81ef204e0e743df91150f66088484e842108563fec62a933d0782428c1e6907b0ad6425c0d68035218d10ae7318e65276a064c0cb907b2a3e428a210c00108fa1f3a110c41b1ed207bc813839d0f8a20b411085e304323c3420c89612146108432b864127a616647fd442184323c3420d86671ed210640f79027073a1f1441682210bc618e432085991ff601c443b814d0a59106e3188260843318c47b48001029a098413481ef23aa086481344178c6209a21bbc1b5034e428c3788fc8808344e402083771bcd10567fd820f2286108a209cffb0fc2428a0e0c03903821514355425b8102096c786440b8ffa0b1445d440580a61d5a200cfaf03b617521c5c78b15610d161a28617002218642f6861112ee453c1c5826b03b10e2e26185e707160024a0943458bd617a43f686170c2217a400887770e65047e1a28f4c805300a408f86f303c6376a1b5cb07045a259c5af81450296079453e8a05169602b4272836a87fb1a2c13443e98b2a1fd42dd43bd87be0ef413041a1877a068439c8bce877b) (ReplayFast.packedGroup 6 0xa5414686a9029213bc282881d2329003e050807500fa003c0668371028a00a40cf80010166021c05b8aac810f028400080b302960d544ef81130ece29b40ad8063010d02ce0a2814b01420d5418f899916462abc519806302261d9c0ad4029801e033403e8075000244bc0a2814b06e608b40509131048e00a41b5864b01660c7c24340b393b62bac03180c7055d025604a83271dd102560f181e91d9d003e050878d001e0dd403e80751c1a091c0a2814b065a0d54059400f85ee01f403a80a1001e0334706828b012903363c680a0812b38341838001259a095437887f90e4a183c12084a90dda04cc1b68ce0801f0ba403e800f05160252007c2f7010a003c706409586de02841de86e9026a00f437880950b560c1c2a385490d3e0004392871d1ae61d42063c7f1286902de18f8c03067e1dd2059c4ef090a1914a48822b022638fc0798cc2810f2c8c18f8b6e80fb02cc03e8086816737140598045028a18ac0a5837306e202cc050819f05f602840cf827b021a056c05b80631bd102de4b582df13b902ce01180a080fb1e9c0504075814201d403e800106fa025e18f8cf080fb01f46e28cee810f18ac706407d8dd601d467580a100fa021405b8087012e00e439c86d3197218041f281bd1f52078418480e327c63f7204bc0750dd60082043c0a10046008203ec0750142099405086e903160ba41b7809680eb000403a80a1016601f4374912f22620dcc014407580fa02cc05086e9051201d400080870c7a061c17b83b50d9e080c0a582d306f502ce0a2807500fa0d4c04bc145153e02560508403039e151c09a400f8142008c00781a080fb01d4050878d00f9021e60d831f180d01f670680a106e2051454f819e801f1ad4393800f039d01d603e807506e202da03ac0a1010e1bc4174814501421a5c34f86df23b600042d5860f012a091c03a4095807a057429586490c8e1d44a4a85d10e71021e1b8807d910e25b403e80a10ff2001c144803d0fa61bc42a2854705224f1c8738751058101f60a280a10f1a40640cf407ba9fe46a203ac07503b607a480d8f490de602ca03ac04f01661bcc3399004809f3d540f18f40808b18ac01cc039010a01c404d809f009e01d40a28295261a0a3436580451c1a078494c837107de00d40cf810505ae2a7a022c04f051a0a5404f809b00720214038861708121cbc8ca83db03b201141b8803480eb053c01c404f8072053c03a803905ee0bd4038804f00f600ec00f8ceb14ce0844579813680f70dcc01c407580721884037c3731c19013e01c82f705d201c41e3837307264a9c21f8179186d011638b82f0807301bc02786270c2e0114038840f0136027c92b86cb010a00948f887330a2201d41e88243115e00040a980390be2177c08184410d46117404a831b01d501d6365829480df01bc02292f080df013c02280710bb2051c027840f08121fb438b804500e209ac1a7801f066e21cc7d740518e261cbc137404f80e23834022826a8087299c8748c7b18d2314c2738042808b01c431082611c19010e0a38ab88077103c706403982c60a4a01ac6a905061b4c1438522806736c41914019829e05344a18147058a475401989a7136a26fc4a980f5018e00d4a5889cb0032272201ac033094e031a019d1d5029a250c0a382c500661ce494c86b304da26d44df8953133238fc3cd85c11faa4c8c4e54033a3aa05344a182c50c22186c4d389b5137e222401a8475280e17f44e58733070200cc2e84035828e254c07a91d5136a0b144df89c925aa272c00cc38104ce25aa009c7dd1fc1003e87c93a8800b003c002801300010016002800f13b218c402940058002003c0a789a700a2001484689530672261a002c0052152398c732800121f601440a784f70ca219341a894610556035a009c14d23aa096c4da400f800200148548e631cca003c82780191ed243ec009853501923c3401b814d006a11d4877807b009e168c326403580323da4016c147100900660a38013000a476c8544013801e413c84e80cd019e3da47868001028e4f82007c631000a42a42de80131e1a072c7e480052152548c813800f1ff6428c01680350032195c135402d83461c643d191550992055c16d8f688033003c7fd80131e1a068c00290a92a46409c00c909d0d1600b438c87a30f5a13244158f6904a60ec4685402d800a42a40098f0d00324274345826a805705345334019800a42a4a919027001e3fec06583b91ed2048c846821702ae1edc41582531f9209f40fc4013801e001485482690cae1a2400082c5002647540b240138026428c83d86f32146133483d8ffb0b2a00dc00290a92a46409c7e4856b040e048c3ed908d20f63f2410b829b1aa605f2007c631001e00141fe90a8801f001485485971e1a169c84e80cb22263da2002c0190086106c8278019005642740028639019a033c122803d1ed23c34046827d009a1bd401d8699001e05340a3821f25150066015909d003200140fc81f3209e409c335802d1ed203349b4402d807200b47864039800a07e482781f3204e0824015909d0032033c4aa402b8056413c01c8f0d008a3fec10780430c6200640028af928760944a739026808b001401c8f0d0056413c021803d01923da41fa81052801010e00c896a807318c401c403b81420574070827d1cde0e449894039808a)))) (q (q (ReplayFast.packedGroup 6 0x32a439f80c6819f033c0a68a4681a3034406340df86724b92042c0c7010a1d2465391f101c102164da80c7010a327c0a68a4701d630c406f87491952329c8f18c9917ca2d0a075c08501cb327c071c147158d021632b8085018d03863a18ca881bf1d0c06340dd839245aa06dc6cb003b127c00e40d7818e14bc03940d1828e01ca067c073018d033629486c8818f003c62c40978bce160435d87c70ace19241bf809680e7003c64f874b002200040639107194e01cc61840c7993e1d2c653800f23e216fa059c6af0d4e0a4a055c8af26a20ee406f805c813f073c706409785d61432043c00f24e100be0078378804b00040398010804705340728a4c803f03d48e94011801e4bc400781c300221ed40088dc523e2189c04f86ab0f4e00e2008c001003e0094008831b00463112008c087004a00bc00884fb123e025a043c00f004a014c6754025804a003c00f874d005e0044000871725e2249c62484fb0636025a012c02523de0042012c00f25e1007e0078087002200bc978802109f6028405580251b8a1b2c90885530f2e1ccc1ea8c0f003e15748fc8ec3103e373c21d8061001e14648a48a408157003c050802f25e213ec04b80108143003c4754087801e004401792f10142003c0438143147631742258467005e4bc427d8ceb002208cc96a921118de0f5460584df0a35021e007808702a5028600784fb11c6025e36581f6810f003c9788025002100be007801125e247c401740858e9a328a03ac3d70f3240fa017c00f005e4bc40088dc5008a03fc24480752376168400792f10d963714012808505da03ea042c00f08ce0f54040918309320d2c11b822520aa08d46984075801e122407f8467008a004497886cb0e661c4c6e28025005e111c26983d500ea12641a5823702e2003c1a580810dca169ca008e9d0282266c2d24075a6a621ac467406f82e2400410790b4808b003c134402f801e4bc40088023004a371436586fb0f2e1ccc2ae91bb07aa161422382650aba0204017885908fe4d42017c93f0fb2063a014c0172a21008e007864f002100860078c62803f284437e85c70cb9006e00783488023070c007c01b029e003c010802f00220bdc32240118042007c0a7800f012e006c017814b06e602840118011078a0bdc05084a30312018c13140238042053c007801b005e052c0a280a105ee098c12080748043006c17b814f0036003c6ad8020803f025c011802900360dcc00880a10eda076401d8039029e05140078765003e021c3374029812e008c008803900360284309861d058a003c0a2837306de00ec3b6944b000210242c98401070a0e4c17482f709063012011c01b012e01ba00dc045029e003c94c8045012e008c0a780a1003605143228383171a098c056810727c20c0c0554023829e02840428023011e1ab40144023812e01141b88022810b053c0079299008b053c3c58097002200e40078045028a006c04b828d061a0dd40a5822d00eb098c1c18645171a062461d80ad00c603d4068877f0f2638cc6774045801e025c014837101420a340bf830b03b246547064029801e0c5418b809706ea006c050829524660dfc9d4839521f1008e04780b90141006e04b80a100ea006c022878b0045006e03a801b012e02841ba8029088a2dd44008e0c80530284008878b081e104401481d90eda2e5203ac01b0cb100a6970862e8037006c0078375012e00a4185828c80530dd404b80a103b238343b68011232a0c34146401b8296021400886130d221a3c00d812f01420ed4368800f018e05ac970860b0d0a1b04279921d280214fc000919f24960514014800f012e02841aa837100ea17e440284d11d4a077c15c8e988053003c60281bf06e20b0c01480b31d51031e04280110c261a44347801b012e057c0c188b68037467c04084fb051e0f7400d9238810b0004007814b01420ed436086cf012e02140a280c703c2198c06780cd180a0dc40cf40cf81021d9c91685d300361822066c27b0156097c72681b70969031e007814b012e02140a280a102c20dfc919816b0bea14fc04b80a106e21454262918d0102031c0f581ab180a39d2063c0810532340a05bc7050e161b842a640b59e321ca478240b380ca0b2204bc247029e18ac0108097029e003c0a5814501421fe4315815d095202dc0598373050a0c4c686803d0fa61bc437b86970b3a4b6436b8d89016a00a416181e5258630ec5b0945304e102d61c18c3b059a09c44e88cd91996090405782d8816702840a7800f016e025c01e86ab016a052c3fc84a914a6051431580b2816b028433180b5234502de0a5814f01421fe404b84a914a60514007862b068602ce1318645171a12041c1855b0311025e05085890fa5013e0278f4c8127024ca7d40879876141203ecf710cc23dba022ce0d00720042014c3551402250c08989e0801f003c686800f010a00a4022807d01420044204841103b200ec01c8b950a2a118c149407d8142004420481d90072160428a87bd0c264eea022c0a10dfe003a014c00f01421bfc000800f00220114050837106e6052c0a28029012e004405088d30002061c1be84850c261a3c1479019010201d614f838e80530514000800f00220114050835500520c7c3ba8113133100a60078011008a0d54014811313bd00a60a28373001e004402280a1010a) (q (ReplayFast.packedGroup 6 0x12e27a8072808f47ac039404182da01940a04007800e00ce8ea8072800f0ec43e7803308ea0b14020804700b601cc0a694b10032001c07985b5026601cc2d885b500ca070475e8f231e1207ac3949300800f0064003814d00b601040238475058a01cc09a806503823c82003d4b1029a016c039804b0c8e501c0208047000e00cc23a82c50d12466438d80190c6e227c049813500ca4384138409380e6052c0bd813703620b42040c2bd01c9016ea038475058a0e9427a9415007e39ca025d4b1029a501c0208047006611d416281470126144c39a90ef0d2a53cc14c90e104e203da020c475237e11d41628041256600fc1d284a080835054039800708ea0b1492b801900aa0104149804b00af11540cb4041800e00cc706941508ea051c02a925700e6010438f90e1016602ec040830302460c4c8d782870306033a02ac14d0531010623a8537097a051c92b941500e6001c0198e0d008202cc34490e1012e10c2020c0070066056c23a814724ae0534a0a82c5113e03dc05d8cf90102300c5778a6d014a016a003c15d006611d4162852900ae001c0c681f90d32051c3238d37085e4f3c9f0805522fa010403980b3058e159a0c6c007058a09f2003c05708ea00cc003869e801f003c0c64043801e010a0e8c00f0809072e007838a8393003c10241c7801e09320e2c00f134d014e007805282d3003c0b441c3801e4b120bdc00f02f50706007822880db003c03640f7801e03da0dfc00f0a8106f600793ec836f003c53841b5801e0bba0d9c00f09a906c60078fa4835f003c680407f801e01fa0d6c00f079106ae00783c28353003c0fa41a7801e220a0d1c00f10b5068600786c4833f003c884419d801e0e1a0cdc00f0eb906660078a26832f003c88e4195801e235a0c9c00f06ad06460078b2c831f003c476418b801e23a20c4c00f11c5061e0078c0e82ff003c593417d801e316a0bac00f156505c60078c5e82db003c4ce416b801e31920b3c00f18d105960078c6c82c7003c5de4161801e28da0afc00f165105660078c2682af003c55a4155801e28e20a9c00f18d505460078c7c829f003c640414b801e31820a4c00f14e505160078b348283003c51a413b801e28f209bc00f147d04d60078a408267003c4fc412f801e30b2093c00f184904960078c848243003c1a7411d801e2f1a089c00f178504460078ab8821f003c55b410d801e2a9a083c00f151d04160078aba8207003c55e40ff801e279a07ec00f05f903ee007835081e7003c64140f1801e2f22076c00f18fd02f60078c788157003c617406f801e30aa003c06f08ea020400381ed001e051c5584007801e11d40378081000e14a40a3870115610206289815080df475402b82c5227201cc23a814d028e02040594057a3aa11d492b84ad08ea00cc897869a8067003c23a80330d02071c02b813d069e01bc6e387170eb62ac2037c00f2962015c23a80330d02071c09e8351069e43bc8df857904ee109493984310a1e144c18c80fb21c20a4a02bc47521de14dc27c808100661a0423a8537097a10c425c81c70a52051c8c2806f0f16015a037c513044d015e00780330d0211d429b84bd0862144c18b8019028e13e492b90ef00e61a3c055806500ae2b4c520405788ea00cc34081c7028e14dc25e843107e602f402b801909f2495c8778073058a1a3c07881fb08aa01ba055cedb01e100ce055851308ea14dc25c8147058a03b48be91bf284a01cc29480b31b4e00cc18b931f0e0207c434e864904fe176a019c00f058a11d4076917d00e646fca12814701660bfc05585130a6e12e40a6805d0a520d4414b80fd0d4203cc14080470e0200cc6988ef11dea0ecc77940fd8156144c162847501da45f403991bf284a051c0598da70a6e12e429480bb0e02176c0f88649070a487205dc00f156102ce007805d069e02cc05d40f3801e0c6418b828106a102ae23a8537097a49cc25c8147058a03b48be91bf284a01cc9af843108661a1446480f3015616142b3800f00ba0d3c0ba80b386b6115a055c5290156145405985da81e71b5c5a8861f0acd024e049843481db03cc30f90ef01d903ee162848b0c6a14a41d78dc681e7053423a91bf058a4b7404040f1801e1eac5e440ed858a053436640eb8daa1ce2072c15f2786158c23240e18ff20382071c00f179d038620883df01af003c1304089801e0222068c00f0949033e0078351180a02ea055c0ab07c201ca063d2650daa12a404e8398812f144c39a4085801e269c042800f0e721acc27084d7177e2adc95492991851021600780a50e721acc4d384510a32138426b8533177e20e40a187831472287c11b8b2a80f7152c399407380e6031c61880d7193e0534523807b010a329c14c90be810b01ec0428ca301ae327c1628c9100e630c447e80c709ee52c42ac8c97136a12c4654407b81ae0392039c0c700e601ec0428ca280f7003c06780c7058a324403d94b1028e325c56389b5080e0a9203dc2c5029a291c47e80cf018e329c16e873f19521c5c399929901a2011c23a8097201e157c03d81c7050e048c82040d1858a324406780e3136a031c122873f19524a6438b8529192e17dc1528691065a0d6c18b8e0906c5033e0638073010a328c06880cf01c2329c92b94b108762f5c69d8ac70032043c063833904720a6408540e1913e) (ReplayFast.packedGroup 6 0x1cc2e281930c22494c0078473287212e400493ab043a1a440ec400f8b8a0e9ca3183dd006e12e41134001800202f4015800100224b540e192290142153c2f8800f005e0592007c019089a00ac00792d50386136428b81a7046212ba017cb3b032e0eac32484d90a2e006422c83bf1066202c3419159087201cc04283810bf62032000c00f00020c6c02e400f805600446e38739012e00bc21d800f125a48a436180710a9e13cc9af81c8801f00bc21d802b0022371c04b80410a8a151c5088ec30d2a00640388655001e4a4c2168bb9009a13f49164041887600ac0088dc70e6a01c40cb8019039211640c485fc805f00ac0088dc70e721acc04b87350e1e01c40cb802f014a03ac0e1851d003249740cd892d008201cc301804309b21d2c2678cd2808714742468cef09ba333405880430966012453081430a4e2b8a024d4a523e62202021c3eb067a1074094881915c61e0c0a1888114c1010626b85b70b6a33ba017c01901e602ac05e8011005605a40a181352452138c0158071032e146429988330b8220c440880c7002200ac0c5818f1b8e1ce439a8071032e1464050870f0d66025c38f8001038610a426b832b00e61f94301816507d6172c0d389ff02560e8c2ba402b8022038c020802f0dc60bb4024802b02021f8c0a1939b27ba04849ed402b800200ac034804900d601c400880e3008200bc03486a511b601cc00c819d00ca0bb4021879900fe0b5477c406b86360c846214049808200bc00880e300d2236c039879900020d6c00c808901460d1c0ce8049015a22fca3a4069805602f2020c041045a0064015808901c6000404380d702f201ac16580bd19e20d6c3958725063a010c17c8069033d01ae043801900d606740448043033e137c16980f902f2010406b802b01c6000400880bd19e20d6ca5287250f1e1e443eb85c100e20a8c23486d9231901ae044808702f20a5c01580e3000205bc05e835b0f32050c07d8fec808300640448041046e021a020c087005602f40008cf1063a1c9439583210e521e641ad8043033e0a5c00c808901c605e402082f900d3067426f80f900c60454a5280e901ce1e3c3ca87d70f720a8c14e81b903761b742f2827480831e64000835b00ea410c7ef80fb027a39349e48d85056e122c012402b808201cc07180110116034423c802b033a024c0e9402b808201cc00880e300d6129c0cf851711b600bc3a28019005601a466a408b81c6129c0cf84d9008201cc00888db005e0064044890f077e012441a81430f260674a42808680d7006400880e3008201cc25388db033e00bc28b806b0092050c0ce802b02ca01a622692c9010d00ae02080730022038c46d802f003200ac239806921da021c5cb80d080d7038c253819f09b20104039801111b600bc2e784fb0112245c487844d01a205940498b8680d3173c27d83f122be0e9405b82f907cd0106020845f00310106020819d036601040ce806902860122034c19f010e4b8c41c8783011200640de80ad15090126a338102808301040434043894e038a020c041005e01a4021923d10721e0c0448019037a0362021c0e30a2e43340cf404181c6522428b84a7033d00ae49880a0804b0ad410d8bab034a3afa005c00b036e06d2005c2bf03690016048808a8007106c00180050822160c00580e50775004e1f18072800b001401280030af2006400980010a52053492b8537097213d48a7807328061aec08880490b361f0c1228042802700641878001011a0b1400381470fb202fa002c0190006004c01582e1209201cc0028003081e18cc1a286bb0b02414c38f8013209a1bb42a18f7e8027103c2bc868d00171aec1a28632800b11f400040038016004c1ef86f105c201cc070811307be064c00280030fb20bca009c7f907bd002e1ef86f101c20064015806b081a0d9408f80c9008100161ef80191c12002c08c400380060f7c09181510ff241347f0800501ee0f7c070904905c248fc03982b1002609f423594ba82a31bc41ef4123800a03dc1ef80e10032032408f806b02331bc4015411388ee0002070c019061e0234070844516ea095c70640e18de21fe4012404980320c3ca7b80e1009104461248461209503de76f81dd1da503968ea800080df075409a402b849208c4122802b0225010600284a303ba51a4769402b848a009401580011e0e0b14003847d028e1f6403993a11d424c8c0e381a1070202bc0b5402b84920104000806f01ca43a40398065005503963ec814d14ce051c03293a1019b43bc039406f808200040648249048a009421d8d4b1ec63d9c29a83b700e643a48be83e302e2059c1cf941707d605340a3881314ce0444405889d149201bc0668150808303241228025039a1f64000800708fa05340a3807326464e8403280411ec60e040aa40cf83ba15941fd40b38816122a02ad1d500a9029600880e31b8e4a6402ed105189500961f0805d00e5006601280a5003247c44ee40198dd602cc00c805313b102ce37581ac804b02cc4cc81c5014a00940d640b381662664067898b029a250c0e282cf01061e743c9888901ea00644ec80a500a613dc8f189cb09be04643658dc50e6625ac14c823f0699033e00c89d9014a289402940b3828e254a052c1c513be1d140d4801913a5024e070807080b700f468686ab0a8e1b4c95581cf060d))) (q (ReplayFast.packedGroup 6 0x1741248039011e18dc35681930e020fb470b4039801202ca001c40f0072000c004805b0092010c190805d00ce078c000846d0ca218ec808406780b6010c02e8009000211b4328863b20cd016e00c82490151012601c8095003200040a6804900ca019c099403981a2103c04d805900e6016c01c80bb0bde1f4c2a2827308de1952039c40f0136016437a807e80b7026c02c86f5081e18dc03f4059817200ea022d29900c500de0448001016e01640448001005e00640a380c300b601740248529006e20140458d61015500de0448001005e00640a380c300b6017403980370cd2198440280451ea500de0008089028e00bc00c80c300b60174039809f0cf608f412880371eee02bc083409f80b20224000814700b60174029809f17221d6204fc00b024207f482c4059800202240a3805b00ba00640178073018e016494c80b10016061404f405980b2030c06788051eea3de2067c0c30cb619b439481811eed031e0448001016f016c017865081634a6409040ab8b064542053ca91015a02bc5ec409fa17219b485d4089800201ee03d85870111022e31d8743035d022601f80dc80f7393c01f80710111015e36a808a804b1dbc04485871c9d0016002802501260112012c009000a07e402b8ed11d6e009477e8eff0aca002438f8ef70cda43644259115295a3aaa02bc00903de0012012c001000f001c02e80db00a5001e00280190d2600cc1628efb24ae015a002c0191dee3b7401285af000a3c0403d8efb013e0aa477f865f00ba029c00083670e5202ac50886230b86001c1628147029a05941d080b10266050409d80ff23d21ffca0f40b190de040a055c00701cd027e03d8efb004a00147808edd0d1a038203dc025000a3c0476e8ef70cd601740008367058a001c00c802108860592012cedd0032027c77d85f30156090401288cd03fe4dec03d40ab813e3b7400c8efb0be63bf468c8ef71a2e02c477f807b03d2033c0558e0d00e22d4469b926f051902ae77b81e903e63b44055937b1d8902c676e8efd013e3bec33e805d1a1a3adc063948d0c2a187c04e8eab052a0a34175858d121a0ecc3b78ef8813f02c4686809e8163027c0ae8efd1dba006477b8eff0ce20174058823704962334000805b0b6a03a42c487290d2e169c05b811c81d33bdc78180a50e5a1c140a740e782a605340a3813711820412058cedd1dfa3bfc338805d00323bdc000805b000e05340a3836702be04cc4608148813f009476e8ef706ce0512002c0e7013e001468c8d170a2a4c340588294813f3b74073868700ba027c33a8efe81cf3b7477d80e71df63b742cd8ef70d020aa477f80010e520d9c8df82c525e63be41fc814b142202da04fc09f03fd039e33f805c81cb47c4031401b80da03f40cc801b2101038e003805c806f094411e8162805300dc01494e080ff03bc03f40e18cd20172059c0b30001033e33b845508be112402e80cf048a01c45a380071689033e0bf82c5032102ae2f080ce8153010c02e40a780b6000203fc69700b901ee09f869900b901ae2ae807a80c70064071806b00c62c8a035c00100fe017407280ab00d630245128743189901fe07284a700d60b146048c35187a01fc019406b81a2029c086829703320004053806b01c60b1400380190066049c0ac80af0879029e03580e300020b3c0a38007003200cc55788c1187101ae03580d1155d01ae0008019025a0a5c072819900ba038c92b843b0156039c1288c4d11b22354004806b23c630d461e80a7005e30e492280af0ef6220459140a7859e03e403293d502e6045c05380a901c20ca2073c74300b9039600080e5025e039c029805c81cf038c0a38007006604340ac84e700310396071800100a601740a382c5000e2abc0cb8c390066004400c40e3809a28ca070c5750fc9022e2c3808a81bb01c43b7405d80ba03460a3800081831c4406040b98f5e02e2067c671019d0326a2580dc818f140c0014095812a000a05fc51d05cd02de004860481631a9c19d40a581261ce2051c0090c65027e0048746812f002493b40938012371a048c0090c51022e1d8839a81130ec41cb4073879601ca042c5c700e501d62e68072802b002400a405d810a03b4000814d14ce01d426f89d900ba2ba40e88a9d21d2495c7af8ccf00e610ec03288c106be08ba043c321000502165b48cbf15d203b400089d9029a299c03a84df01ea52943ca87810496088c03984f521de14dc21d8f5f110101fe176820b04ba1c1a03accdf00ba129c0e8406b801201c202ec0ed00ba31245748001029a299c4ec92d519be2f945b4405d80020174574406980c6042a02ec019029a299c5fe91f1067202b467a90e300c62da202dc47d00e50146004870c809311dc039400981ae002402440398016048420140098f1600246868038809b0534000400980121f64000814d2459002606b800900931cd439c87150e2e1acc02d809e801300046868003028e002438b81ca8013035c692800880870b140004041864a3702017c47100e500ae2978000802302bc96088c1087a20641ae878326b9003e8378eef076e41c2004c00b02421002000c0010056004491492771b8a528436580090e461f9c3e985b900a21cca004c02b23e200060158011000245ec38b819723520cc494c889f0d6616042fd86111be6093c0e180191b2a) (q (ReplayFast.packedGroup 6 0x340258537006e003c9b08019019a331c02c8b52801b000c0058001001e0064006801100be1e6c3ce85c10f260072008c003008a010c2fd86b30029003600280010006002c0079257006e4d84014801900ca00445f7400b81a201344f88001000605340968057002e012c00c80cd018600fc50e800f001601c401d8045000e01041a2801b00ba00b42ef80308017005c00c80390252001400180190016012c006814d14d6225492b802f006e29440098049015e2e2c9fe4017800600140a6812d001200d4843800f24ae289400c803703ae05dc52c94b700a63c4a004c03d000500160048003805603440008019002e00a400280650005004600880ad0041000e00180510049000e3bd80c500060092010c0330215005e0008019009e051c4028021004a00ac001879f102e011c00b400381be000a00acd950029017e041800280b32f940014057a89e000a023c0470029014e1c0801480930fac00a40398072000a01ac333000500a60148014802f005c66a40338672000a008c011000500ae00b8c02804b005c577400d801a000a00bc0250007013400c8003001e000409a80f10056495c0a38165005e005c081402b802a003c000814d026a051c08180f5000604a4050801924ae10ec27b83eb0182015c20f8b8b024a00dc01a877b003e0152013c015004e01a2001c033005602f402c80d700060f7a019c015005602f40a381030032009c04e814d026a00f4092851f0066003c07880490fa20cb41a08063030d013e0668000808302443638730807b039400740318b5a15f407d4021800200160a68004803f01840328012803b005400f8fd505961acc00e4015804200c400a801880630094010401782520cfc02940038032002c01e8147029a016400181ab002e0234047804f0082017ca70803080bf00640d58059001600f4001808f008202340278009029a02540028065006300bc402402d868a01aa009c013000f001c03a80850cb9004e00d801280471b2c6e287330e061c5404885de80371b2c8fc4015800200540a38030802b053400780150046478c01680e517ca006a002c06f0009000e001951080bb01f40024059800601fc0024057866a001202ac1090009014e09c800480a34bb40024049a77a0012023c821000900fe69480048073094400240358cd20012019c5ff000900c60018ace8043000c010402d800632ca014c4530009009e22d8004804b1d0c00240238006331200dc003169900560018a4e802308ec002400f80a60012006c7490009002e000800508c210ec023400794221af40428014800b00040a380e30016001c0028ad6800f000c005800101c632c2002c00b000200140718cd5000200cc00c84550016001c6fb814d01c601cc04480450d660124006816102d60cbc71f400d80e60114094800b0002038c00c92f917d1002e0008033000e37dc002814d0032112400780af001a002c960806510321e843c180d5017e295c0aa807302620112006c003001e0014000803300320044011800d029500460018019001e02bc000803308920534039804500ce49143bd94df149d003e0018005000200cc0a68147001e2b3c26d801908920e0403c92bd00ca1acc04489ee801f000401980071bee051c56e4007800600fc012400580060004019814701c60064003806509d20014007815702ea01e428f810f281a0e32007c003000a00040198019000e01940a380e3001e071c0be94df0892034c1d0877b0a0e0a82007c019000200cc00380650016000400280e302c900160018001006600640038065000a05340a380e3001e006c0068cb102ee0042006c0650019004600c806501c6004403d8df7198e0e04771824b16a5006e00180e3159e2b5c03c8add00f637da006c44901a60e84006850727650036032881510321e4c3c1801f06d20362003c001006605340a380e30032001c006400f8052021a006c003149e27c4528800ba58248049ac4007803200040068032800b00040198019001a000c00280010066053400c80d702ee038c0a380c303fa07e404c809d03de08b42948007065a002c02e8181014e13b413880250a3e115411186b31bee1df42e08fd5001e1ca468d8f090a6a00e403b80812785003e3be880b0fa22b441ff400b9d423a6474d8e971d4e15c4a5687290711001e00280010066053400c80d702ee038c0a380c303fa07e4003800b1d423a6474b8ea706b615c401887291d95002e00c800101c600b2003c0c31d4602d40c0400580b2006406b800101c6051c0618033029a05dc0fe80b1008a002c0068ea300ba0274044805700aa014438a81f9013207bc00382b3060a003c01a81bf053e0012006c001029a52da003c003000200cc06b809d0112014438a814703fa011400580b101c614a4329814d003205dc06180990072284429b800d1c8a12f4260855500be046c013828704f201b400d800701963d7202ac0551e0900a6001802880bb29dc58e40038152000c000925700a5006e17f801a806700cc02e405580aa0172031c0c900c500d617f80348113029402e407f8cae028a039c09300b90146028805c80170bfc00540718662018a033c2ff0345016e17f819880b3025c02e404985fe0652021d1a900c500ee38b806280731a4c02e400380e2000c02182648007000c01d808f00b1000e00180190086) (ReplayFast.packedGroup 2 0xd10006002400788ab000a001c000800309ee008a002c0050016000c000804d001e13dc00488ab0032495c01b801f23c62b7402980e5144a05dc02d81d71e2500260048001000a002c001800d009614dc01b8019007200d402f879f0f02003c00880af00aa009c45b801e8023000400280030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39605 : (runProg 6 (evenMask 217) (s39605,get4 s39605 0) p39605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,Z7540,(R u1 Z3 1)⟩,⟨(R Z1143 u94 94),(R Z4947 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1968 u6 6),(R (R (R Z5585 u63 63) u87 87) u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2750,Z6450,Z2750,Z2750⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4020 u72 72),Z7742,(R (R Z192 u72 72) u84 84)⟩,⟨Z1293,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1293,Z1293⟩,⟨(R Z2097 u72 72),Z5786,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2867,Z6646,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z548 107),Z4624,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,(R (R Z5334 u84 84) u87 87),Z1467,Z1467⟩,⟨Z2294,(R Z5964 u74 74),Z2294,Z2294⟩,⟨Z3098,Z6845,Z3098,Z3098⟩⟩,⟨⟨Z960,(R (R Z4822 u72 72) u87 87),Z960,Z960⟩,⟨Z1742,Z5461,Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R Z6212 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3395,(R Z7234 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7598 u94 94),(R u65 Z29 65)⟩,⟨Z1164,(R Z4977 u87 87),Z1164,Z1164⟩,⟨Z2021,(R (R Z5706 u63 63) u127 127),Z2021,Z2021⟩,⟨Z2774,Z6488,Z2774,Z2774⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4224,(R Z7785 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1383,Z5255,Z1383,Z1383⟩,⟨Z2178,Z5812,Z2178,Z2178⟩,⟨Z2893,(R Z6739 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4708 u63 63) u127 127),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1534,(R Z5369 u84 84),Z1534,Z1534⟩,⟨Z2382,Z6002,Z2382,Z2382⟩,⟨(R u64 Z3160 64),Z6869,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z998,(R Z4863 u72 72),Z998,Z998⟩,⟨(R u43 Z1789 43),(R (R Z5502 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),Z6320,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,(R Z7414 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,Z7647,(R u65 Z71 65)⟩,⟨Z1213,(R (R Z5020 u63 63) u127 127),Z1213,Z1213⟩,⟨Z2052,Z5744,Z2052,Z2052⟩,⟨Z2810,Z6542,Z2810,Z2810⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4368 u63 63) u127 127),Z7837,(R (R Z349 u72 72) u87 87)⟩,⟨Z1408,Z5280,Z1408,Z1408⟩,⟨(R u107 Z2230 107),Z5835,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2976 90),Z6789,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4749 u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1589,(R Z5387 u84 84),Z1589,Z1589⟩,⟨(R u49 Z2499 49),Z6124,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3278 64),Z7095,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1063,(R Z4884 u72 72),Z1063,Z1063⟩,⟨Z1866,(R Z5546 u87 87),Z1866,Z1866⟩,⟨Z2654,Z6372,Z2654,Z2654⟩,⟨Z3522,(R Z7453 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3847,Z7675,Z141⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z5050 u63 63) u127 127),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2068,Z5766,Z2068,Z2068⟩,⟨(R u64 Z2845 64),(R Z6584 u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4568,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1434 u26 26),Z5305,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2247 43),Z5860,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3033 107),Z6821,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4793 u72 72) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1634 64),(R Z5410 u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2521 113),Z6158,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3328,(R Z7137 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1102,(R Z4921 u84 84),Z1102,Z1102⟩,⟨Z1886,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1886,Z1886⟩,⟨(R u49 Z2688 49),(R Z6414 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3598,(R Z7503 u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z7570,(R u1 Z12 1)⟩,⟨Z1152,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1152,Z1152⟩,⟨(R u70 Z1979 70),(R (R Z5662 u63 63) u127 127),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2757,(R Z6458 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4046 u63 63) u72 72) u127 127),(R Z7770 u94 94),(R u1 Z211 1)⟩,⟨(R u90 Z1342 90),Z5219,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2101 u72 72),Z5791,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2873,Z6674,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z557 107),Z4640,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1475,(R (R Z5338 u84 84) u87 87),Z1475,Z1475⟩,⟨(R u45 Z2312 45),Z5976,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3102,(R Z6850 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4847 u72 72),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1768,Z5475,Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R Z6220 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,(R (R Z7259 u74 74) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7602 u94 94),Z35⟩,⟨Z1168,(R (R Z5001 u63 63) u127 127),Z1168,Z1168⟩,⟨Z2032,Z5711,Z2032,Z2032⟩,⟨Z2778,Z6504,Z2778,Z2778⟩⟩,⟨⟨Z305,Z4248,(R Z7791 u94 94),Z305⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5816 u63 63) u127 127),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u113 Z2928 113),Z6745,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4720 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5375 u84 84),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6008,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u64 Z3173 64),Z6879,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z1002,(R Z4868 u72 72),Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R (R Z5508 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),Z6334,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,Z7419,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R Z7653 u94 94),(R u1 Z100 1)⟩,⟨Z1217,Z5031,Z1217,Z1217⟩,⟨Z2056,(R (R Z5749 u63 63) u127 127),Z2056,Z2056⟩,⟨Z2819,Z6552,Z2819,Z2819⟩⟩,⟨⟨Z359,(R (R Z4510 u63 63) u127 127),Z359,Z359⟩,⟨Z1412,Z5285,Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z5843,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2984,Z6800,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z809 80),(R Z4774 u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1619 u87 87),(R Z5393 u84 84),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2508 113),Z6132,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3282 64),Z7103,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z1076,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1076,Z1076⟩,⟨Z1873,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1873,Z1873⟩,⟨Z2665,Z6382,Z2665,Z2665⟩,⟨Z3545,(R Z7457 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3866,Z7683,Z161⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z5054,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2075,Z5770,Z2075,Z2075⟩,⟨(R u64 Z2849 64),(R Z6592 u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z474,(R (R Z4585 u63 63) u127 127),Z474,Z474⟩,⟨(R u90 Z1440 90),(R (R Z5309 u63 63) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2251 43),Z5864,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3047 u127 127),Z6825,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4797 u72 72) u84 84),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u64 Z1643 64),(R (R (R Z5414 u63 63) u84 84) u127 127),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2525 49),(R Z6178 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,(R Z7141 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z1110,Z4928,Z1110,Z1110⟩,⟨Z1890,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1890,Z1890⟩,⟨(R u113 Z2712 113),Z6422,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3604,(R Z7513 u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7575,(R u65 Z21 65)⟩,⟨Z1156,Z4961,Z1156,Z1156⟩,⟨(R u70 Z1988 70),(R (R Z5679 u63 63) u127 127),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2762,Z6470,Z2762,Z2762⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4104,(R Z7774 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z5227 u87 87),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5795 u63 63) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,Z6692,Z2882,Z2882⟩⟩,⟨⟨Z579,(R (R Z4672 u63 63) u127 127),Z579,Z579⟩,⟨Z1510,(R Z5358 u84 84),Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z5984,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3115 45),(R Z6854 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z990,(R Z4851 u72 72),Z990,Z990⟩,⟨Z1774,Z5491,Z1774,Z1774⟩,⟨(R u49 Z2577 49),Z6300,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3433,Z7401,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z7608,(R u1 Z43 1)⟩,⟨Z1204,Z5009,Z1204,Z1204⟩,⟨Z2043,(R (R Z5724 u63 63) u127 127),Z2043,Z2043⟩,⟨Z2783,Z6518,Z2783,Z2783⟩⟩,⟨⟨Z310,(R Z4296 u84 84),Z7799,Z310⟩,⟨Z1395,Z5268,Z1395,Z1395⟩,⟨(R u43 Z2218 43),(R (R Z5822 u63 63) u127 127),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2942,Z6779,Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4730 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1574,(R Z5379 u84 84),Z1574,Z1574⟩,⟨(R u64 Z2449 64),Z6020,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7073 u94 94),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z1006,(R Z4872 u72 72),Z1006,Z1006⟩,⟨Z1837,(R Z5535 u87 87),Z1837,Z1837⟩,⟨Z2642,Z6352,Z2642,Z2642⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R Z7657 u94 94),(R u65 Z117 65)⟩,⟨Z1221,(R (R Z5041 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2060,Z5756,Z2060,Z2060⟩,⟨(R (R Z2837 u87 87) u127 127),Z6562,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4532,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1420,Z5292,Z1420,Z1420⟩,⟨(R u107 Z2239 107),Z5850,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2988 90),Z6808,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u80 Z822 80),(R Z4782 u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5401 u84 84),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),Z6142,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,Z7111,Z3317,Z3317⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4896 u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1878,(R Z5554 u87 87),Z1878,Z1878⟩,⟨Z2675,Z6392,Z2675,Z2675⟩,⟨Z3553,Z7464,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z165,Z3888,Z7707,Z165⟩,⟨(R Z1276 u26 26),(R Z5197 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2080,Z5775,Z2080,Z2080⟩,⟨Z2853,Z6606,Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4590,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1446,(R (R Z5313 u84 84) u87 87),Z1446,Z1446⟩,⟨(R u107 Z2271 107),(R (R Z5868 u63 63) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3067,Z6832,Z3067,Z3067⟩⟩,⟨⟨(R u90 Z926 90),(R Z4809 u72 72),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u80 Z1659 80),(R Z5419 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2529 49),(R Z6186 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3359,Z7149,Z3359,Z3359⟩⟩,⟨⟨Z1125,(R (R Z4936 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u109 Z1930 109),(R Z5577 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6430,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3620,Z7527,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,Z7592,(R u65 Z25 65)⟩,⟨Z1160,(R Z4969 u87 87),Z1160,Z1160⟩,⟨Z2006,(R (R Z5692 u63 63) u127 127),Z2006,Z2006⟩,⟨Z2769,Z6480,Z2769,Z2769⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4192 u84 84),(R Z7779 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1362,(R Z5233 u87 87),Z1362,Z1362⟩,⟨Z2174,(R (R Z5806 u63 63) u127 127),Z2174,Z2174⟩,⟨Z2889,Z6733,Z2889,Z2889⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4692 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z5363 u84 84),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2331 45),Z5992,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),Z6859,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z994,(R (R (R Z4858 u63 63) u72 72) u127 127),Z994,Z994⟩,⟨Z1780,Z5497,Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z6312,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3460,Z7406,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,Z7628,(R u65 Z64 65)⟩,⟨Z1209,Z5015,Z1209,Z1209⟩,⟨Z2048,(R (R Z5737 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2787,(R Z6534 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z324,(R (R (R Z4312 u63 63) u84 84) u127 127),Z7809,Z324⟩,⟨Z1400,Z5273,Z1400,Z1400⟩,⟨(R u107 Z2226 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2971 u26 26),(R Z6784 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z750,(R Z4743 u72 72),Z750,Z750⟩,⟨Z1580,(R Z5383 u84 84),Z1580,Z1580⟩,⟨(R u49 Z2490 49),Z6116,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),Z7082,(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z1010,(R Z4878 u72 72),Z1010,Z1010⟩,⟨Z1856,(R Z5540 u87 87),Z1856,Z1856⟩,⟨Z2650,Z6362,Z2650,Z2650⟩,⟨Z3512,(R Z7444 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,Z7664,(R u65 Z127 65)⟩,⟨Z1225,(R (R Z5046 u63 63) u127 127),Z1225,Z1225⟩,⟨Z2064,(R (R Z5760 u63 63) u127 127),Z2064,Z2064⟩,⟨Z2841,(R Z6576 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4551 u63 63) u127 127),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1430,Z5298,Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z5855,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z6814,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4789 u72 72) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1627,(R Z5406 u84 84),Z1627,Z1627⟩,⟨(R u113 Z2516 113),Z6150,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,(R Z7119 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1096,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1096,Z1096⟩,⟨Z1882,(R Z5559 u87 87),Z1882,Z1882⟩,⟨(R Z2679 u84 84),Z6404,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3574,Z7489,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3994 u72 72) u87 87),(R Z7736 u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1283 90),(R Z5203 u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2087,(R (R Z5782 u63 63) u127 127),Z2087,Z2087⟩,⟨(R u64 Z2857 64),Z6620,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4612,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1455 90),(R (R Z5330 u84 84) u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2275 107),(R (R Z5872 u63 63) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3087,Z6841,Z3087,Z3087⟩⟩,⟨⟨Z941,(R (R Z4816 u72 72) u87 87),Z941,Z941⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5430 u63 63) u87 87) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6198 u74 74) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3390,Z7167,Z3390,Z3390⟩⟩,⟨⟨(R u70 Z1133 70),(R Z4942 u84 84),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,(R Z5581 u87 87),Z1955,Z1955⟩,⟨Z2731,Z6438,Z2731,Z2731⟩,⟨Z3637,(R Z7534 u94 94),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z7552,(R u1 Z4 1)⟩,⟨Z1149,(R Z4948 u84 84),Z1149,Z1149⟩,⟨(R Z1969 u6 6),(R (R (R Z5586 u63 63) u87 87) u127 127),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2754,Z6452,Z2754,Z2754⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4032 u72 72),Z7759,(R (R Z193 u72 72) u84 84)⟩,⟨Z1306,(R Z5208 u87 87),Z1306,Z1306⟩,⟨(R Z2098 u72 72),(R (R Z5787 u63 63) u127 127),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2869,Z6660,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z551 107),Z4630,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,(R (R Z5335 u84 84) u87 87),Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z5970,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3099 u128 128),Z6846,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z962,(R (R Z4823 u72 72) u87 87),Z962,Z962⟩,⟨Z1754,(R (R Z5463 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z6214 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3399,(R (R Z7248 u74 74) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7599 u94 94),(R u65 Z30 65)⟩,⟨Z1165,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1165,Z1165⟩,⟨Z2022,(R (R Z5707 u63 63) u127 127),Z2022,Z2022⟩,⟨Z2775,Z6494,Z2775,Z2775⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4232,(R Z7787 u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨Z1385,Z5256,Z1385,Z1385⟩,⟨(R Z2202 u110 110),(R (R Z5813 u63 63) u127 127),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u49 Z2902 49),Z6740,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z610 80),Z4712,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (R Z5372 u63 63) u84 84) u127 127),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6005,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u64 Z3169 64),Z6870,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z999,(R Z4864 u72 72),Z999,Z999⟩,⟨(R u43 Z1802 43),Z5504,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2612 113),Z6326,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,Z7415,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z7648,Z88⟩,⟨Z1214,Z5023,Z1214,Z1214⟩,⟨Z2053,Z5745,Z2053,Z2053⟩,⟨(R Z2811 u63 63),Z6546,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4390 u87 87),Z7843,(R (R Z350 u72 72) u87 87)⟩,⟨Z1409,Z5281,Z1409,Z1409⟩,⟨(R u107 Z2232 107),(R (R Z5836 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2979 90),Z6794,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R (R Z4750 u63 63) u72 72) u127 127),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1599,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1599,Z1599⟩,⟨(R u49 Z2502 49),Z6126,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3279 64),Z7097,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z1064,(R Z4885 u72 72),Z1064,Z1064⟩,⟨Z1867,(R Z5547 u87 87),Z1867,Z1867⟩,⟨Z2659,Z6374,Z2659,Z2659⟩,⟨Z3524,(R Z7454 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3848,Z7678,Z158⟩,⟨(R (R Z1249 u84 84) u87 87),Z5051,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2069,(R (R Z5767 u63 63) u127 127),Z2069,Z2069⟩,⟨Z2846,(R Z6586 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4570,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1435 u26 26),(R (R Z5306 u63 63) u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2248 43),(R (R Z5861 u63 63) u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3035 107),Z6822,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4794 u72 72) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1636,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1636,Z1636⟩,⟨Z2522,Z6160,Z2522,Z2522⟩,⟨Z3331,(R Z7138 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z1104,(R Z4923 u87 87),Z1104,Z1104⟩,⟨Z1887,(R Z5568 u87 87),Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z6416 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3599,Z7504,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7572,(R u1 Z18 1)⟩,⟨Z1153,(R Z4952 u87 87),Z1153,Z1153⟩,⟨Z1981,Z5667,Z1981,Z1981⟩,⟨Z2758,(R Z6460 u94 94),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4047 u63 63) u72 72) u127 127),(R Z7771 u94 94),(R u1 Z213 1)⟩,⟨(R u90 Z1348 90),(R (R Z5221 u63 63) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2102,Z5792,Z2102,Z2102⟩,⟨Z2876,Z6676,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4646 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,(R (R (R (R Z5339 u63 63) u84 84) u87 87) u127 127),Z1503,Z1503⟩,⟨(R u109 Z2319 109),Z5978,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3103 u128 128),(R Z6851 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R Z4848 u63 63) u72 72) u127 127),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1769,Z5476,Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R Z6226 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,(R (R Z7261 u74 74) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7603 u94 94),(R u1 Z37 1)⟩,⟨Z1172,Z5002,Z1172,Z1172⟩,⟨Z2034,Z5713,Z2034,Z2034⟩,⟨Z2780,Z6506,Z2780,Z2780⟩⟩,⟨⟨Z307,(R (R Z4250 u63 63) u127 127),(R Z7792 u94 94),Z307⟩,⟨Z1392,Z5265,Z1392,Z1392⟩,⟨(R u43 Z2212 43),Z5818,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2930 113),(R Z6754 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u45 Z638 45),Z4724,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5376 u84 84),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6012,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u64 Z3174 64),(R Z7041 u74 74),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z1003,(R Z4869 u72 72),Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R Z5522 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z6336,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,Z7424,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R Z7654 u94 94),(R u1 Z102 1)⟩,⟨Z1218,Z5032,Z1218,Z1218⟩,⟨Z2057,(R (R Z5751 u63 63) u127 127),Z2057,Z2057⟩,⟨(R Z2834 u127 127),Z6554,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z360,(R (R Z4512 u63 63) u127 127),Z360,Z360⟩,⟨Z1413,Z5287,Z1413,Z1413⟩,⟨(R u107 Z2236 107),Z5845,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2985 90),Z6801,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4775 u72 72),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5394 u84 84),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2509 113),(R Z6134 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3283 64),Z7108,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z1077,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1077,Z1077⟩,⟨Z1875,(R Z5551 u87 87),Z1875,Z1875⟩,⟨Z2666,Z6384,Z2666,Z2666⟩,⟨Z3546,(R Z7458 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z162,Z3868,(R Z7698 u94 94),Z162⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5055 u63 63) u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2076,Z5772,Z2076,Z2076⟩,⟨Z2850,(R Z6594 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4586 u63 63) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5310,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2252 43),(R (R Z5865 u63 63) u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3052,Z6826,Z3052,Z3052⟩⟩,⟨⟨Z906,(R (R (R (R Z4798 u63 63) u72 72) u84 84) u127 127),Z906,Z906⟩,⟨(R Z1646 u16 16),(R Z5415 u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2526 49),(R Z6180 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,(R Z7142 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z1113,Z4930,Z1113,Z1113⟩,⟨(R u45 Z1892 45),(R Z5573 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z6424,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3613,(R Z7522 u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,Z7576,(R u65 Z22 65)⟩,⟨Z1157,Z4962,Z1157,Z1157⟩,⟨(R Z1990 u110 110),Z5682,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2763,Z6472,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z232 65),Z4108,(R Z7776 u94 94),(R u65 Z232 65)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R Z5230 u87 87),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5797,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,Z6694,Z2885,Z2885⟩⟩,⟨⟨(R Z587 u16 16),Z4680,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5360 u84 84),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u109 Z2325 109),Z5986,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3137 109),Z6856,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z991,(R Z4854 u72 72),Z991,Z991⟩,⟨Z1775,(R (R Z5493 u63 63) u127 127),Z1775,Z1775⟩,⟨(R u49 Z2578 49),Z6302,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3434,(R Z7402 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7619,(R u1 Z44 1)⟩,⟨Z1205,(R (R Z5011 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2044,Z5729,Z2044,Z2044⟩,⟨Z2784,Z6524,Z2784,Z2784⟩⟩,⟨⟨Z320,(R Z4298 u84 84),Z7803,Z320⟩,⟨Z1397,Z5269,Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R (R Z5827 u63 63) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z6780,Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4732 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(R Z5380 u84 84),Z1575,Z1575⟩,⟨(R Z2457 u16 16),Z6022,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7074,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z1007,(R Z4874 u72 72),Z1007,Z1007⟩,⟨Z1849,(R Z5537 u87 87),Z1849,Z1849⟩,⟨Z2645,Z6356,Z2645,Z2645⟩,⟨Z3501,Z7429,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R Z7658 u94 94),(R u65 Z118 65)⟩,⟨Z1222,Z5042,Z1222,Z1222⟩,⟨Z2061,Z5757,Z2061,Z2061⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6570 u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4534,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1421,Z5295,Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R (R Z5851 u63 63) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2990 90),(R Z6809 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (R Z5402 u63 63) u84 84) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2513 113),Z6144,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,Z7113,Z3318,Z3318⟩⟩,⟨⟨Z1093,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1093,Z1093⟩,⟨Z1879,(R Z5555 u87 87),Z1879,Z1879⟩,⟨(R Z2676 u84 84),Z6394,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3555,Z7465,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z166,Z3892,(R Z7733 u94 94),Z166⟩,⟨(R Z1278 u26 26),(R Z5198 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2081,Z5777,Z2081,Z2081⟩,⟨(R u64 Z2854 64),Z6612,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z512,Z4592,Z512,Z512⟩,⟨Z1449,(R Z5316 u84 84),Z1449,Z1449⟩,⟨(R u107 Z2272 107),Z5869,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3070 64),Z6833,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4810 u72 72),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u80 Z1668 80),(R Z5420 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2530 49),(R Z6188 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,Z7152,Z3382,Z3382⟩⟩,⟨⟨(R u70 Z1127 70),(R (R Z4938 u84 84) u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1931 109),(R Z5578 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6432,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3632,(R Z7531 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,Z7593,(R u65 Z26 65)⟩,⟨Z1161,(R Z4970 u87 87),Z1161,Z1161⟩,⟨Z2012,Z5700,Z2012,Z2012⟩,⟨Z2771,Z6482,Z2771,Z2771⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4212,(R Z7782 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1365,(R (R (R Z5234 u63 63) u87 87) u127 127),Z1365,Z1365⟩,⟨Z2175,Z5807,Z2175,Z2175⟩,⟨(R Z2890 u128 128),Z6735,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 Z596 80),Z4696,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1521,(R Z5364 u84 84),Z1521,Z1521⟩,⟨(R u45 Z2332 45),(R Z5994 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3151 109),Z6860,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z995,(R Z4859 u72 72),Z995,Z995⟩,⟨Z1781,(R (R Z5498 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z6314 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z7407,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R Z7634 u94 94),(R u65 Z65 65)⟩,⟨Z1210,Z5016,Z1210,Z1210⟩,⟨Z2049,Z5739,Z2049,Z2049⟩,⟨Z2797,(R Z6535 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z325,Z4350,Z7812,Z325⟩,⟨Z1401,Z5275,Z1401,Z1401⟩,⟨(R u107 Z2227 107),Z5832,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2972 u26 26),Z6785,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4745 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1583,(R Z5384 u84 84),Z1583,Z1583⟩,⟨(R u49 Z2491 49),Z6118,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3275 64),Z7085,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z1014,(R Z4879 u72 72),Z1014,Z1014⟩,⟨Z1859,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1859,Z1859⟩,⟨Z2651,Z6364,Z2651,Z2651⟩,⟨Z3517,Z7445,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,Z7669,(R u65 Z128 65)⟩,⟨Z1226,Z5047,Z1226,Z1226⟩,⟨Z2065,Z5761,Z2065,Z2065⟩,⟨(R u64 Z2842 64),(R Z6578 u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z406,(R (R Z4552 u63 63) u127 127),Z406,Z406⟩,⟨Z1431,Z5301,Z1431,Z1431⟩,⟨(R u43 Z2244 43),(R (R Z5856 u63 63) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3009 43),Z6815,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4790 u72 72) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1629 64),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2517 113),Z6152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R Z7128 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1097,(R Z4901 u72 72),Z1097,Z1097⟩,⟨Z1883,(R Z5561 u87 87),Z1883,Z1883⟩,⟨(R Z2680 u84 84),Z6406,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3582,(R Z7492 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4012 u72 72),(R Z7737 u94 94),(R Z189 u72 72)⟩,⟨(R u90 Z1284 90),(R Z5204 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2089,Z5783,Z2089,Z2089⟩,⟨(R u64 Z2858 64),Z6624,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4616,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1458,(R (R Z5331 u84 84) u87 87),Z1458,Z1458⟩,⟨(R u107 Z2276 107),Z5903,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3092,Z6842,Z3092,Z3092⟩⟩,⟨⟨Z957,(R (R Z4817 u72 72) u87 87),Z957,Z957⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5449,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6204 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3392,(R (R Z7193 u74 74) u94 94),Z3392,Z3392⟩⟩,⟨⟨Z1134,(R Z4943 u84 84),Z1134,Z1134⟩,⟨(R Z1965 u6 6),(R Z5582 u87 87),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2734,Z6440,Z2734,Z2734⟩,⟨Z3639,(R Z7535 u94 94),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,Z7568,(R u1 Z8 1)⟩,⟨Z1150,(R Z4949 u84 84),Z1150,Z1150⟩,⟨(R u70 Z1973 70),Z5653,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2755,Z6454,Z2755,Z2755⟩⟩,⟨⟨Z194,(R Z4036 u72 72),Z7764,Z194⟩,⟨(R u90 Z1335 90),Z5210,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2099 u72 72),(R (R Z5788 u63 63) u127 127),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2870,Z6664,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z554 107),Z4632,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,(R (R Z5336 u84 84) u87 87),Z1471,Z1471⟩,⟨(R u45 Z2301 45),Z5972,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3100 u128 128),(R Z6848 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z982,(R (R Z4824 u72 72) u87 87),Z982,Z982⟩,⟨Z1755,(R (R Z5472 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z6216 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3412,(R (R Z7257 u74 74) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R Z7600 u94 94),(R u65 Z32 65)⟩,⟨Z1166,Z4992,Z1166,Z1166⟩,⟨Z2025,Z5709,Z2025,Z2025⟩,⟨Z2776,Z6496,Z2776,Z2776⟩⟩,⟨⟨Z300,Z4244,(R Z7788 u94 94),Z300⟩,⟨Z1387,(R (R Z5257 u63 63) u127 127),Z1387,Z1387⟩,⟨(R (R Z2203 u74 74) u110 110),Z5814,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u113 Z2921 113),Z6742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,Z4716,Z611,Z611⟩,⟨(R Z1541 u26 26),(R Z5373 u84 84),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6006,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u64 Z3171 64),Z6871,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1000,(R Z4866 u72 72),Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R (R Z5505 u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z6328,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,Z7417,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,Z7649,(R u1 Z89 1)⟩,⟨Z1215,Z5024,Z1215,Z1215⟩,⟨Z2054,(R (R Z5746 u63 63) u127 127),Z2054,Z2054⟩,⟨(R Z2812 u63 63),Z6548,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z4418 u63 63) u87 87) u127 127),Z7844,(R (R Z351 u72 72) u87 87)⟩,⟨Z1410,Z5283,Z1410,Z1410⟩,⟨(R u107 Z2233 107),(R (R Z5837 u63 63) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2982 90),Z6796,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4768 u72 72) u84 84),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1601,(R Z5390 u84 84),Z1601,Z1601⟩,⟨(R u113 Z2506 113),Z6128,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3280 64),(R Z7098 u94 94),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z1065,(R Z4886 u72 72),Z1065,Z1065⟩,⟨Z1869,(R Z5548 u87 87),Z1869,Z1869⟩,⟨Z2660,Z6376,Z2660,Z2660⟩,⟨Z3525,(R Z7455 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7679,Z159⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z5052,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2072,Z5768,Z2072,Z2072⟩,⟨Z2847,(R Z6588 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4572,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R Z1437 u26 26),Z5307,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2249 43),(R (R Z5862 u63 63) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3041 107),Z6823,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z883,(R (R Z4795 u72 72) u84 84),Z883,Z883⟩,⟨(R u64 Z1638 64),(R Z5412 u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2523 49),Z6162,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3339,(R Z7139 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z1106,Z4926,Z1106,Z1106⟩,⟨Z1888,(R Z5569 u87 87),Z1888,Z1888⟩,⟨(R u49 Z2700 49),Z6418,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3601,Z7506,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7573,(R u65 Z19 65)⟩,⟨Z1154,Z4957,Z1154,Z1154⟩,⟨(R u70 Z1982 70),Z5669,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2759,Z6464,Z2759,Z2759⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z7772 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z5224 u87 87),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5793,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,Z6680,Z2878,Z2878⟩⟩,⟨⟨Z559,(R (R Z4648 u63 63) u127 127),Z559,Z559⟩,⟨Z1505,(R Z5353 u84 84),Z1505,Z1505⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3104 u128 128),(R Z6852 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4849 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1770,(R (R Z5480 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2575,Z6296,Z2575,Z2575⟩,⟨Z3420,Z7398,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z7605,(R u1 Z38 1)⟩,⟨Z1201,Z5003,Z1201,Z1201⟩,⟨Z2038,Z5714,Z2038,Z2038⟩,⟨Z2781,Z6510,Z2781,Z2781⟩⟩,⟨⟨Z308,(R (R Z4252 u63 63) u127 127),Z7797,Z308⟩,⟨Z1393,Z5266,Z1393,Z1393⟩,⟨(R u43 Z2214 43),Z5819,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),(R (R Z6755 u74 74) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,(R (R Z4726 u63 63) u127 127),Z724,Z724⟩,⟨Z1572,(R Z5377 u84 84),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6014,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3176,(R (R Z7044 u74 74) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z1004,(R Z4870 u72 72),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z6340,Z2626,Z2626⟩,⟨Z3496,(R Z7425 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3814,(R Z7655 u94 94),(R u65 Z115 65)⟩,⟨Z1219,Z5034,Z1219,Z1219⟩,⟨Z2058,(R (R Z5752 u63 63) u127 127),Z2058,Z2058⟩,⟨(R (R Z2835 u87 87) u127 127),Z6556,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z363,Z4520,Z363,Z363⟩,⟨Z1418,Z5290,Z1418,Z1418⟩,⟨(R u107 Z2237 107),(R (R Z5846 u63 63) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2986,Z6802,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4779 u72 72),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R Z1621 u127 127),(R (R (R Z5396 u63 63) u84 84) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2510 113),(R Z6136 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3284 64),(R Z7109 u94 94),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4894 u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1876,(R Z5552 u87 87),Z1876,Z1876⟩,⟨Z2668,Z6386,Z2668,Z2668⟩,⟨Z3547,(R Z7459 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z163,Z3875,(R Z7701 u94 94),Z163⟩,⟨Z1254,(R (R Z5056 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2077,(R (R Z5773 u63 63) u127 127),Z2077,Z2077⟩,⟨(R u64 Z2851 64),(R Z6596 u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4587 u63 63) u127 127),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1443 90),(R (R Z5311 u63 63) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2269 107),Z5866,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3063 64),(R Z6830 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4799 u72 72) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1656,(R (R (R Z5416 u63 63) u84 84) u127 127),Z1656,Z1656⟩,⟨(R u49 Z2527 49),(R Z6182 u74 74),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,(R Z7143 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z1122,Z4932,Z1122,Z1122⟩,⟨(R u109 Z1918 109),(R Z5575 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z6426,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3614,Z7523,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R Z7588 u94 94),(R u65 Z23 65)⟩,⟨Z1158,Z4963,Z1158,Z1158⟩,⟨Z1996,Z5685,Z1996,Z1996⟩,⟨Z2764,Z6476,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4118 u63 63) u127 127),(R Z7777 u94 94),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R Z5231 u87 87),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5798,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2887 u128 128),Z6696,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4684,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5361 u84 84),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5988,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u109 Z3139 109),Z6857,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z992,(R Z4856 u72 72),Z992,Z992⟩,⟨Z1778,Z5494,Z1778,Z1778⟩,⟨(R u49 Z2579 49),Z6304,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3436,Z7403,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7623,(R u1 Z45 1)⟩,⟨Z1206,Z5013,Z1206,Z1206⟩,⟨Z2046,(R (R Z5731 u63 63) u127 127),Z2046,Z2046⟩,⟨Z2785,Z6526,Z2785,Z2785⟩⟩,⟨⟨Z321,(R Z4300 u84 84),Z7805,Z321⟩,⟨Z1398,Z5270,Z1398,Z1398⟩,⟨(R u43 Z2224 43),Z5828,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2968 u26 26),Z6781,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4737 u72 72) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1577,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1577,Z1577⟩,⟨(R u80 Z2479 80),(R Z6102 u74 74),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z7076,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z1008,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1008,Z1008⟩,⟨Z1850,(R Z5538 u87 87),Z1850,Z1850⟩,⟨Z2648,Z6358,Z2648,Z2648⟩,⟨Z3505,Z7430,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,Z7661,(R u65 Z125 65)⟩,⟨Z1223,Z5044,Z1223,Z1223⟩,⟨Z2062,Z5758,Z2062,Z2062⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6572 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4549 u63 63) u127 127),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1422,Z5296,Z1422,Z1422⟩,⟨(R u107 Z2241 107),(R (R Z5852 u63 63) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2991 90),Z6810,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4785 u72 72) u84 84) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R Z5404 u84 84),Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z6146,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,Z7114,Z3320,Z3320⟩⟩,⟨⟨(R Z1094 u87 87),(R Z4898 u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1880,(R Z5557 u87 87),Z1880,Z1880⟩,⟨(R Z2677 u84 84),Z6396,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3557,Z7474,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z167,(R Z3990 u72 72),(R Z7734 u94 94),Z167⟩,⟨(R Z1279 u26 26),(R Z5199 u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2083,(R (R Z5778 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u64 Z2855 64),Z6614,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4596,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1451 90),(R Z5323 u84 84),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2273 107),(R (R Z5870 u63 63) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3080,Z6834,Z3080,Z3080⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z5424 u87 87),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2531 49),(R Z6190 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,Z7163,Z3385,Z3385⟩⟩,⟨⟨Z1128,(R Z4940 u84 84),Z1128,Z1128⟩,⟨Z1939,(R Z5579 u87 87),Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z6434,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3633,(R Z7532 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,Z7595,(R u65 Z27 65)⟩,⟨Z1162,(R Z4972 u87 87),Z1162,Z1162⟩,⟨Z2018,(R (R Z5701 u63 63) u127 127),Z2018,Z2018⟩,⟨Z2772,Z6484,Z2772,Z2772⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4216,(R Z7783 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨Z2176,Z5809,Z2176,Z2176⟩,⟨(R Z2891 u128 128),Z6736,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z599,Z4700,Z599,Z599⟩,⟨Z1523,(R Z5366 u84 84),Z1523,Z1523⟩,⟨(R u45 Z2334 45),(R Z5996 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3153 u127 127),Z6863,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z996,(R Z4860 u72 72),Z996,Z996⟩,⟨Z1782,Z5499,Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R Z6316 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,Z7411,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3794,(R Z7643 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1211,Z5018,Z1211,Z1211⟩,⟨Z2050,(R (R Z5742 u63 63) u127 127),Z2050,Z2050⟩,⟨(R Z2808 u63 63),(R Z6536 u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4352,Z7833,(R (R Z347 u72 72) u87 87)⟩,⟨Z1404,(R (R Z5276 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u107 Z2228 107),Z5833,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2973,Z6787,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z758 80),(R Z4746 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1584,(R Z5385 u84 84),Z1584,Z1584⟩,⟨(R u49 Z2495 49),Z6120,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3276 64),(R Z7086 u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z1044,(R Z4881 u72 72),Z1044,Z1044⟩,⟨Z1862,(R Z5544 u87 87),Z1862,Z1862⟩,⟨Z2652,(R Z6366 u94 94),Z2652,Z2652⟩,⟨Z3519,Z7448,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,Z7673,(R u65 Z130 65)⟩,⟨Z1227,Z5048,Z1227,Z1227⟩,⟨Z2066,Z5763,Z2066,Z2066⟩,⟨Z2843,(R Z6580 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z408 1),Z4556,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1432,(R (R Z5302 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u43 Z2245 43),Z5858,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3015 43),Z6819,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4791 u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1630,(R Z5408 u84 84),Z1630,Z1630⟩,⟨(R u113 Z2518 113),Z6154,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,Z7129,Z3325,Z3325⟩⟩,⟨⟨Z1099,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1099,Z1099⟩,⟨Z1884,(R Z5562 u87 87),Z1884,Z1884⟩,⟨Z2681,Z6410,Z2681,Z2681⟩,⟨Z3583,Z7497,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4016 u72 72),(R Z7738 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1286 90),(R Z5205 u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2092,Z5784,Z2092,Z2092⟩,⟨Z2859,Z6632,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4618 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1464 u84 84),(R (R Z5332 u84 84) u87 87),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2277 107),Z5960,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3093,Z6843,Z3093,Z3093⟩⟩,⟨⟨Z958,(R (R Z4818 u72 72) u87 87),Z958,Z958⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5451,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6208 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3393,(R (R Z7206 u74 74) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u70 Z1137 70),(R Z4944 u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1966 u6 6),(R (R (R Z5583 u63 63) u87 87) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2743,Z6442,Z2743,Z2743⟩,⟨Z3641,(R Z7536 u94 94),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3660,(R Z7569 u94 94),(R u1 Z9 1)⟩,⟨Z1151,(R Z4950 u84 84),Z1151,Z1151⟩,⟨(R u70 Z1976 70),Z5658,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2756,Z6456,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z206 1),(R Z4040 u72 72),(R Z7769 u94 94),(R u1 Z206 1)⟩,⟨(R u90 Z1337 90),Z5217,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2100 u72 72),Z5789,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2872,Z6666,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),Z4636,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1474,(R (R Z5337 u84 84) u87 87),Z1474,Z1474⟩,⟨(R u45 Z2310 45),Z5974,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3101 u128 128),(R Z6849 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (R (R Z4825 u63 63) u72 72) u87 87) u127 127),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1756,Z5473,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6218 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3415,(R (R Z7258 u74 74) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7601 u94 94),(R u65 Z34 65)⟩,⟨Z1167,Z4999,Z1167,Z1167⟩,⟨Z2026,Z5710,Z2026,Z2026⟩,⟨Z2777,(R Z6498 u94 94),Z2777,Z2777⟩⟩,⟨⟨Z302,Z4246,(R Z7789 u94 94),Z302⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5815 u63 63) u127 127),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u113 Z2924 113),Z6744,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z615 u74 74),(R (R Z4718 u63 63) u127 127),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5374 u84 84),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6007,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u64 Z3172 64),Z6872,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z1001,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R (R Z5507 u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z6332,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,Z7418,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R Z7652 u94 94),(R u1 Z91 1)⟩,⟨Z1216,(R (R Z5028 u63 63) u127 127),Z1216,Z1216⟩,⟨Z2055,Z5747,Z2055,Z2055⟩,⟨Z2816,Z6550,Z2816,Z2816⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1411,(R (R Z5284 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u107 Z2234 107),(R (R Z5842 u63 63) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2983,(R Z6797 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4770 u72 72) u87 87),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1610,(R Z5392 u84 84),Z1610,Z1610⟩,⟨(R u113 Z2507 113),Z6130,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3281 64),Z7102,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1067,(R Z4887 u72 72),Z1067,Z1067⟩,⟨Z1870,(R Z5549 u87 87),Z1870,Z1870⟩,⟨Z2662,Z6380,Z2662,Z2662⟩,⟨Z3540,(R Z7456 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z160,Z3861,Z7682,Z160⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5053 u63 63) u127 127),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2074,Z5769,Z2074,Z2074⟩,⟨(R u64 Z2848 64),(R Z6590 u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z463,Z4580,Z463,Z463⟩,⟨(R Z1439 u26 26),Z5308,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2250 43),Z5863,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),Z6824,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4796 u72 72) u84 84),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u64 Z1640 64),(R Z5413 u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2524 49),(R Z6174 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,(R Z7140 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z1108,Z4927,Z1108,Z1108⟩,⟨Z1889,(R Z5570 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z6420,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3602,Z7507,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,Z7574,(R u65 Z20 65)⟩,⟨Z1155,Z4960,Z1155,Z1155⟩,⟨(R u70 Z1985 70),(R (R Z5671 u63 63) u127 127),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2760,Z6466,Z2760,Z2760⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4084,(R Z7773 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5225 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5794,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,Z6682,Z2879,Z2879⟩⟩,⟨⟨Z565,(R (R Z4670 u63 63) u127 127),Z565,Z565⟩,⟨Z1507,(R Z5355 u84 84),Z1507,Z1507⟩,⟨(R u109 Z2322 109),Z5982,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R Z6853 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z988 u87 87),(R Z4850 u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,(R (R Z5487 u63 63) u127 127),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z6298,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3432,Z7399,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7607,(R u1 Z39 1)⟩,⟨Z1203,Z5007,Z1203,Z1203⟩,⟨Z2041,(R (R Z5716 u63 63) u127 127),Z2041,Z2041⟩,⟨Z2782,Z6514,Z2782,Z2782⟩⟩,⟨⟨Z309,(R Z4280 u84 84),Z7798,Z309⟩,⟨Z1394,(R (R Z5267 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u43 Z2216 43),Z5821,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2937 113),(R Z6758 u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z736,(R (R Z4728 u63 63) u127 127),Z736,Z736⟩,⟨Z1573,(R Z5378 u84 84),Z1573,Z1573⟩,⟨Z2435,Z6016,Z2435,Z2435⟩,⟨Z3189,Z7069,Z3189,Z3189⟩⟩,⟨⟨Z1005,(R Z4871 u72 72),Z1005,Z1005⟩,⟨Z1833,(R Z5532 u87 87),Z1833,Z1833⟩,⟨Z2628,Z6350,Z2628,Z2628⟩,⟨Z3498,Z7426,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R Z7656 u94 94),(R u65 Z116 65)⟩,⟨Z1220,(R (R Z5035 u63 63) u127 127),Z1220,Z1220⟩,⟨Z2059,Z5753,Z2059,Z2059⟩,⟨(R Z2836 u87 87),Z6560,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z372,Z4524,Z372,Z372⟩,⟨Z1419,(R (R Z5291 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u107 Z2238 107),(R (R Z5849 u63 63) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2987 90),Z6806,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4781 u72 72),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5398 u84 84),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3290 64),Z7110,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4895 u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1877,(R Z5553 u87 87),Z1877,Z1877⟩,⟨Z2671,Z6388,Z2671,Z2671⟩,⟨Z3551,Z7463,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z164,Z3881,Z7705,Z164⟩,⟨(R Z1275 u26 26),(R (R Z5194 u84 84) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2078,Z5774,Z2078,Z2078⟩,⟨Z2852,Z6604,Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4588 u63 63) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1445,(R (R Z5312 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u107 Z2270 107),(R (R Z5867 u63 63) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3065 64),Z6831,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4808 u72 72),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u80 Z1657 80),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2528 49),(R Z6184 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,Z7147,Z3357,Z3357⟩⟩,⟨⟨(R u70 Z1124 70),Z4935,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1924 109),(R (R (R Z5576 u63 63) u87 87) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z6428,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3616,Z7526,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7589,(R u65 Z24 65)⟩,⟨Z1159,(R (R Z4965 u63 63) u127 127),Z1159,Z1159⟩,⟨Z2000,(R (R Z5686 u63 63) u127 127),Z2000,Z2000⟩,⟨Z2768,Z6478,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4120 u63 63) u127 127),(R Z7778 u94 94),(R u65 Z239 65)⟩,⟨Z1360,(R Z5232 u87 87),Z1360,Z1360⟩,⟨Z2155,(R (R Z5801 u63 63) u127 127),Z2155,Z2155⟩,⟨(R Z2888 u128 128),(R Z6731 u74 74),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z589,(R (R Z4690 u63 63) u127 127),Z589,Z589⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R (R Z5362 u63 63) u84 84) u127 127),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2330 45),Z5990,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3141 109),Z6858,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z993,(R Z4857 u72 72),Z993,Z993⟩,⟨Z1779,Z5496,Z1779,Z1779⟩,⟨(R u49 Z2587 49),Z6310,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3439,Z7405,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3761,Z7625,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1207,Z5014,Z1207,Z1207⟩,⟨Z2047,Z5736,Z2047,Z2047⟩,⟨Z2786,(R Z6533 u94 94),Z2786,Z2786⟩⟩,⟨⟨Z323,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7808,Z323⟩,⟨Z1399,Z5271,Z1399,Z1399⟩,⟨(R u43 Z2225 43),Z5830,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2970 u26 26),Z6783,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4740 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,(R Z5382 u84 84),Z1578,Z1578⟩,⟨(R (R Z2482 u110 110) u128 128),Z6112,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7078,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z1009,(R Z4876 u72 72),Z1009,Z1009⟩,⟨Z1853,(R Z5539 u87 87),Z1853,Z1853⟩,⟨Z2649,Z6360,Z2649,Z2649⟩,⟨Z3506,Z7431,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,Z7663,(R u65 Z126 65)⟩,⟨Z1224,Z5045,Z1224,Z1224⟩,⟨Z2063,Z5759,Z2063,Z2063⟩,⟨Z2840,(R Z6574 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4550 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1423,(R (R Z5297 u63 63) u127 127),Z1423,Z1423⟩,⟨Z2242,Z5854,Z2242,Z2242⟩,⟨Z2993,Z6812,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4788 u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1626,(R Z5405 u84 84),Z1626,Z1626⟩,⟨(R u113 Z2515 113),Z6148,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z7116,Z3321,Z3321⟩⟩,⟨⟨Z1095,(R Z4899 u72 72),Z1095,Z1095⟩,⟨Z1881,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1881,Z1881⟩,⟨(R Z2678 u84 84),Z6402,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3572,Z7479,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z176,(R Z3992 u72 72),(R Z7735 u94 94),Z176⟩,⟨(R u90 Z1281 90),(R Z5201 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2086,Z5779,Z2086,Z2086⟩,⟨Z2856,Z6616,Z2856,Z2856⟩⟩,⟨⟨(R u43 Z521 43),Z4608,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1452 90),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2274 107),(R (R Z5871 u63 63) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3082,(R Z6839 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z936,(R (R Z4815 u72 72) u87 87),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5426 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6194 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3388,Z7164,Z3388,Z3388⟩⟩,⟨⟨(R u70 Z1131 70),(R Z4941 u84 84),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1943,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z6436,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3635,(R Z7533 u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7597 u94 94),(R u65 Z28 65)⟩,⟨Z1163,(R Z4975 u87 87),Z1163,Z1163⟩,⟨Z2020,(R (R Z5704 u63 63) u127 127),Z2020,Z2020⟩,⟨Z2773,Z6486,Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4220,(R Z7784 u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1382,Z5253,Z1382,Z1382⟩,⟨Z2177,(R (R Z5810 u63 63) u127 127),Z2177,Z2177⟩,⟨(R Z2892 u128 128),Z6738,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4706 u63 63) u127 127),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1528,(R Z5368 u84 84),Z1528,Z1528⟩,⟨(R u45 Z2337 45),Z6000,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z6864,Z3158,Z3158⟩⟩,⟨⟨Z997,(R Z4861 u72 72),Z997,Z997⟩,⟨Z1784,Z5500,Z1784,Z1784⟩,⟨(R u113 Z2604 113),Z6318,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,Z7413,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3795,Z7644,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1212,Z5019,Z1212,Z1212⟩,⟨Z2051,Z5743,Z2051,Z2051⟩,⟨(R Z2809 u63 63),Z6540,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4366 u63 63) u127 127),Z7834,(R Z348 u72 72)⟩,⟨Z1407,Z5277,Z1407,Z1407⟩,⟨(R u107 Z2229 107),(R (R Z5834 u63 63) u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,Z6788,Z2975,Z2975⟩⟩,⟨⟨Z767,(R Z4747 u72 72),Z767,Z767⟩,⟨Z1586,(R Z5386 u84 84),Z1586,Z1586⟩,⟨(R u49 Z2496 49),Z6122,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3277 64),Z7087,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z1056,(R (R (R Z4882 u63 63) u72 72) u127 127),Z1056,Z1056⟩,⟨Z1863,(R Z5545 u87 87),Z1863,Z1863⟩,⟨Z2653,(R Z6368 u94 94),Z2653,Z2653⟩,⟨Z3521,Z7449,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3845,Z7674,Z139⟩,⟨Z1242,Z5049,Z1242,Z1242⟩,⟨Z2067,Z5764,Z2067,Z2067⟩,⟨Z2844,(R Z6582 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u1 Z411 1),Z4560,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1433,Z5304,Z1433,Z1433⟩,⟨(R u43 Z2246 43),(R (R Z5859 u63 63) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3028 107),(R Z6820 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4792 u72 72) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1632 64),(R Z5409 u84 84),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2520 113),Z6156,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3326,Z7131,Z3326,Z3326⟩⟩,⟨⟨Z1100,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1100,Z1100⟩,⟨Z1885,(R Z5564 u87 87),Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z6412,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3585,Z7502,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4018 u72 72),(R Z7739 u94 94),(R Z191 u84 84)⟩,⟨(R u90 Z1287 90),(R Z5206 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2096,(R (R Z5785 u63 63) u127 127),Z2096,Z2096⟩,⟨(R u64 Z2860 64),Z6638,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4620 u63 63) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,(R (R Z5333 u84 84) u87 87),Z1466,Z1466⟩,⟨(R u107 Z2278 107),(R Z5962 u74 74),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3094,Z6844,Z3094,Z3094⟩⟩,⟨⟨Z959,(R (R Z4819 u72 72) u87 87),Z959,Z959⟩,⟨Z1731,(R (R Z5453 u63 63) u127 127),Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R Z6210 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3394,(R (R Z7229 u74 74) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u70 Z1140 70),(R Z4946 u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1967 u6 6),(R Z5584 u87 87),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2748,Z6444,Z2748,Z2748⟩,⟨Z3652,(R Z7537 u94 94),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39605 ok39605)
