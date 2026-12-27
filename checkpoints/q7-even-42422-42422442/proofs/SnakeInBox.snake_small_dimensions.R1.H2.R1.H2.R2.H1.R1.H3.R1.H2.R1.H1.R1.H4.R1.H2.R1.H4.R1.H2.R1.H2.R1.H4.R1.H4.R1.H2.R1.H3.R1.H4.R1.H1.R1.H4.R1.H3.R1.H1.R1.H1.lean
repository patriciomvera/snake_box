import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s40380 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577896681) (lf 8560226103384309628990) (lf 57349)) (node (lf 22542605918217) (lf 13087244340) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216607263) (lf 8265069198701746569292) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832804045) (lf 801722101290909716) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218155) (lf 113259898847256) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147913) (lf 950362887279837232) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 7231970443788607258660) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3178809) (lf 12013707411) (lf 12013707411)) (node (lf 7583703081) (lf 113260972589096) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 7010501413119470108680) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 9445534699940041080874) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1810581) (lf 3342697) (lf 1810581) (lf 1810581)) (node (lf 135801968418983) (lf 1015860) (lf 135801968418983) (lf 135801968418983)) (node (lf 974919) (lf 9445669789237164769288) (lf 974919) (lf 974919)) (node (lf 62129454063665) (lf 936846584397103154) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597575) (lf 17114816755) (lf 8707908152260916215888) (lf 1597575)) (node (lf 57727649128457) (lf 13826023502) (lf 57727649128457) (lf 57727649128457)) (node (lf 1144019321196298398) (lf 1004407179635572744) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9445746397716005191888) (lf 8707709960891962720276) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1400971) (lf 3178773) (lf 1400971) (lf 1400971)) (node (lf 34637904994343) (lf 6715371534432717832222) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 116012436029496) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 8781695104366632828964) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954846693886673028) (lf 3227973) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 92487031319405306755432466) (lf 1008898683830009896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192781) (lf 6494019600652427411464) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 9445777894319919530026) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 794649) (lf 3506545) (lf 794649) (lf 794649)) (node (lf 1405154423445192728) (lf 123157516910646) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1630359) (lf 6936741461720796839950) (lf 1630359) (lf 1630359)) (node (lf 141303419363505) (lf 9445669812326908952626) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 11074084997) (lf 114852675792889672121417788) (lf 9445831973799331790956) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 1144026468625399884) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117111478853765) (lf 122606552809508) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 8560036937906308562980) (lf 1876131) (lf 1876131))) (node (node (lf 3154370575) (lf 3326245) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122169870) (lf 113260301500446) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285802504260) (lf 1044951124778221630) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132506789388457) (lf 8560081975002093977638) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13745439023113) (lf 3490127) (lf 13745439023113) (lf 13745439023113)) (node (lf 64325524299827) (lf 16107536496) (lf 64325524299827) (lf 64325524299827)) (node (lf 132506252353737) (lf 9445525674049088651272) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485263) (lf 1153018270220484656) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10773348927598900822020) (lf 3359103) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 105015911276715) (lf 113263120072776) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 8707709957593427836942) (lf 15101272217) (lf 15101272217)) (node (lf 9445818464106941382832) (lf 1153049056546455608) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 13355786375) (lf 140204310388927) (lf 13355786375) (lf 13355786375)) (node (lf 129204227498123) (lf 9371702677753190219800) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503777927) (lf 950367284655325222) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 6936777502612443775012) (lf 7047258149) (lf 7047258149))) (node (node (lf 927837191354310790) (lf 3440943) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131404458746027) (lf 7527055300772736909352) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 7674485120582419595272) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 9002857875967457067046) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080595979) (lf 3318163) (lf 2080595979) (lf 2080595979)) (node (lf 34638441930803) (lf 11677958190) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632900) (lf 7231970428395444469768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 9002893910262034235440) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96218610196615) (lf 1409187) (lf 96218610196615) (lf 96218610196615)) (node (lf 1423205656064114740) (lf 139651802185806) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1728715) (lf 738671706507608084) (lf 1728715) (lf 1728715)) (node (lf 13724936101521842143284) (lf 8560226102284798001212) (lf 13724936101521842143284) (lf 13724936101521842143284))))) (node (node (node (node (lf 90119) (lf 16443580633) (lf 9445669818923978719294) (lf 90119)) (node (lf 57727649128487) (lf 13087719478) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911309487) (lf 8855446078252865290324) (lf 105015911309487) (lf 105015911309487)) (node (lf 778319) (lf 8707664924895688933396) (lf 778319) (lf 778319))) (node (node (lf 756688309476966532) (lf 3350935) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12685025453) (lf 10201563160) (lf 12685025453) (lf 12685025453)) (node (lf 128107668906181) (lf 950373882396278832) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 8781496945983028166692) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 11275305000) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412365) (lf 9002749773083725561864) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152652) (lf 7674692304856976687146) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 4228112399) (lf 3309933) (lf 4228112399) (lf 4228112399)) (node (lf 1107989974220161190) (lf 112158508154932) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777875) (lf 9445777875628221857800) (lf 1777875) (lf 1777875)) (node (lf 111225344864161882050265136) (lf 1153019369732112434) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1335443) (lf 16846250171) (lf 9003074071839315427408) (lf 1335443)) (node (lf 97318121824421) (lf 15033720928) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 950356287928270862) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909264) (lf 9445615752638705991700) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13624270987) (lf 3490073) (lf 13624270987) (lf 13624270987)) (node (lf 61027123601455) (lf 8264898036627138740254) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772262603) (lf 950367286131720252) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040680) (lf 9003074047650059616292) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3691175943) (lf 3375433) (lf 3691175943) (lf 3691175943)) (node (lf 133603213598867) (lf 1144006672785571880) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223433) (lf 8560054936911655288840) (lf 6510223433) (lf 6510223433)) (node (lf 110621361578709332567834702) (lf 6936777509209513541680) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 352291) (lf 3277173) (lf 352291) (lf 352291)) (node (lf 34638710399019) (lf 954863184882860086) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 6936768483318561112078) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856689) (lf 882808885621522488) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1613957) (lf 70927023726655) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 86871619387416) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 1004407181514620964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 8560054952304818077732) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723245044522893318) (lf 3260711) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524510351) (lf 10604216350) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980293) (lf 1099000917376532542) (lf 13758980293) (lf 13758980293)) (node (lf 16175145129) (lf 846767993437749286) (lf 16175145129) (lf 16175145129))) (node (node (lf 31337759285257) (lf 3424597) (lf 31337759285257) (lf 31337759285257)) (node (lf 33538930286629) (lf 819750793317351470) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080987069898670280) (lf 8560090965708674318344) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773452463) (lf 8560136023695180660784) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1026915284316102818) (lf 3473791) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 138001528610987) (lf 13422788680) (lf 138001528610987) (lf 138001528610987)) (node (lf 761939) (lf 7231979438893234110478) (lf 761939) (lf 761939)) (node (lf 111830139851395719213236274) (lf 7231979464182001549372) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11208417415) (lf 9445881518900173848766) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 95667712540696) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 44535120437257) (lf 950362886877184042) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 8781451909986754379812) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435940873) (lf 3211569) (lf 5435940873) (lf 5435940873)) (node (lf 131403384938639) (lf 783718702461075496) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 6493920521460625080328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 8707800042780114944038) (lf 16846250155) (lf 16846250155))) (node (node (lf 1269907) (lf 3473761) (lf 1269907) (lf 1269907)) (node (lf 65424767508519) (lf 8855446057362144362542) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 8781496930589865377800) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913457) (lf 9445669811227397324848) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100617059360903) (lf 13087653934) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685107373) (lf 139652204838996) (lf 12685107373) (lf 12685107373)) (node (lf 1663131) (lf 8560027921910960783380) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 9445669817824467091516) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1106053) (lf 140753999134936) (lf 8781713133058793504830) (lf 1106053)) (node (lf 31339370061861) (lf 13087752250) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551866543) (lf 950352988990685192) (lf 140200551866543) (lf 140200551866543)) (node (lf 1827023) (lf 855765297222058004) (lf 1827023) (lf 1827023))) (node (node (lf 900812294652502150) (lf 3293449) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15906218149) (lf 8855355973274968883224) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 1062965522348212272) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 9002866882067200196644) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981059645083369476) (lf 3244349) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1080961229026328744) (lf 9371846801737359360040) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62127843434569) (lf 747672308692598792) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994217999302828) (lf 9002857878166480322602) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 999886538786652302) (lf 3244399) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653868811560468630) (lf 131949717749812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 9445804897225986129928) (lf 1777815) (lf 1777815)) (node (lf 132507192107241) (lf 8707709977384637136946) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1409359877) (lf 70926889558125) (lf 8781713156148537688168) (lf 1409359877)) (node (lf 128104984289447) (lf 16107724912) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 950352989795991572) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 9445777882225291624468) (lf 876647) (lf 876647))) (node (node (lf 1679499) (lf 3473695) (lf 1679499) (lf 1679499)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 1062965523153518652) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 6936741474914936373286) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12282175639) (lf 3391821) (lf 12282175639) (lf 12282175639)) (node (lf 1089973376418857106) (lf 11543740468) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573325) (lf 792708304966385672) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 8707664940288851722288) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1400995) (lf 3219847) (lf 1400995) (lf 1400995)) (node (lf 67624059232299) (lf 113262180548666) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510288921) (lf 9002803819577788989454) (lf 6510288921) (lf 6510288921)) (node (lf 141303419314385) (lf 1071960072789655608) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1105927) (lf 115457138711701987074490430) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 6420223625954293252120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1630279) (lf 1098994318561935396) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 6936768495413189017636) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911367) (lf 3162411) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 954849990743326750) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432133) (lf 1062977069569114216) (lf 14027432133) (lf 14027432133)) (node (lf 1925227) (lf 1062940778772758566) (lf 1925227) (lf 1925227))) (node (node (lf 84122707067016) (lf 3359063) (lf 84122707067016) (lf 84122707067016)) (node (lf 64325255864357) (lf 8264961095818015064110) (lf 64325255864357) (lf 64325255864357)) (node (lf 942163) (lf 855758700152291336) (lf 942163) (lf 942163)) (node (lf 9372026984762366017710) (lf 9445579739234849751088) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1368103) (lf 13087473688) (lf 1368103) (lf 1368103)) (node (lf 9224227824150620029098) (lf 123158993305676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608356753915930) (lf 8781587005880947834894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846348531) (lf 9002866895261339729980) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 2751668233) (lf 70927023841377) (lf 2751668233) (lf 2751668233)) (node (lf 97318390292645) (lf 900803493190074392) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 1044951123436044330) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 855774093315080228) (lf 16443580645) (lf 16443580645))) (node (node (lf 401417) (lf 3195187) (lf 401417) (lf 401417)) (node (lf 8781442908838841073806) (lf 1008898681950601256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 8707529810309797806088) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 9445777892120896274470) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671579275) (lf 3162467) (lf 10671579275) (lf 10671579275)) (node (lf 93694038668630720082395158) (lf 12482723892) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 8560145008904202862600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084186217) (lf 9445777897618454413360) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6715398561535624495238) (lf 1335348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 34638576148511) (lf 16107143280) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 6494001592850987663380) (lf 6510321741) (lf 6510321741)) (node (lf 2023655) (lf 9445777904215524180028) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1597573) (lf 2056315) (lf 8707800059272789360708) (lf 1597573)) (node (lf 57728185999397) (lf 13691543628) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200551833759) (lf 116007603994632) (lf 140200551833759) (lf 140200551833759)) (node (lf 8657838161) (lf 1153002877057695764) (lf 8657838161) (lf 8657838161))) (node (node (lf 2885902347) (lf 3408145) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 9371900836136794882072) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 1004407182454145074) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 8707800041680603316260) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268876933) (lf 3350935) (lf 10268876933) (lf 10268876933)) (node (lf 32439284441139) (lf 8265069178910537269288) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 8560036922513145774088) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 8560226092389193351210) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 8191210140077751713934) (lf 3408241) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 31339638497305) (lf 109963377180726) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827015) (lf 6936714440123032567822) (lf 1827015) (lf 1827015)) (node (lf 141303419363561) (lf 7674701316454277955634) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4630683653) (lf 68727329366077) (lf 9445804950002544263272) (lf 4630683653)) (node (lf 128104447385737) (lf 17047249022) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115943859833552900) (lf 1004393987374891044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 747687701855387684) (lf 1892581) (lf 1892581))) (node (node (lf 112161729888388) (lf 3195173) (lf 112161729888388) (lf 112161729888388)) (node (lf 34637770711055) (lf 100066161770526) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 1153037515701092412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 792724797640802342) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282224791) (lf 3359055) (lf 12282224791) (lf 12282224791)) (node (lf 31339638579221) (lf 13691617356) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353743) (lf 7674638242969750470664) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058031) (lf 936845484885475376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10773132748219717271556) (lf 3441021) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 138001528627387) (lf 12483264570) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777877) (lf 7010609502809062080526) (lf 1777877) (lf 1777877)) (node (lf 9445818464107210014928) (lf 1044949469739221048) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4765048839) (lf 141304358953199) (lf 4765048839) (lf 4765048839)) (node (lf 96218878664843) (lf 7600815246673852039192) (lf 96218878664843) (lf 96218878664843)) (node (lf 15503794375) (lf 950362886608748582) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 8707655926492527198244) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3309867) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015105904807) (lf 783718697629237288) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832738501) (lf 6493893499862860808200) (lf 14832738501) (lf 14832738501)) (node (lf 7181262891) (lf 7674692302657953431590) (lf 7181262891) (lf 7181262891))) (node (node (lf 118757524684936) (lf 3391835) (lf 118757524684936) (lf 118757524684936)) (node (lf 64325524299797) (lf 113261375242286) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728659) (lf 1062924286098341896) (lf 1728659) (lf 1728659)) (node (lf 9372022478413690945710) (lf 8781505959779352690736) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88859811084653856798556166) (lf 13087604776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224227823600260169882) (lf 116562057658446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810587) (lf 9003074035555431710734) (lf 1810587) (lf 1810587)) (node (lf 2007157) (lf 8707746011679214305340) (lf 2007157) (lf 2007157)))) (node (node (node (lf 79791760605869319544422404) (lf 17249067233) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234469) (lf 100065759117336) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147973) (lf 1153037514493132842) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1071946878650089508) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023082331226120) (lf 3408183) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1450033) (lf 102265856147496) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 6493992579054663139336) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845590604) (lf 7674638261661448142890) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1269909) (lf 3211625) (lf 1269909) (lf 1269909)) (node (lf 105015642841255) (lf 13825065012) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 8560226073697495678984) (lf 729159) (lf 729159)) (node (lf 70926084186161) (lf 9445804919216218685488) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8486322024707295297670) (lf 113260637044788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705567) (lf 8265060189303468556360) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 792714902036152340) (lf 8389369933) (lf 8389369933)) (node (lf 17114783975) (lf 9003083068043453907004) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90117) (lf 17249001705) (lf 8707800055974254477374) (lf 90117)) (node (lf 57727112241189) (lf 139648916504628) (lf 57727112241189) (lf 57727112241189)) (node (lf 11732412989545260630046) (lf 8855365009061525962828) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810645) (lf 6936777493816350752788) (lf 1810645) (lf 1810645))) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511141) (lf 116558433779736) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013061) (lf 1004406082808283184) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 7674692301558441803812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3211577) (lf 12013723795) (lf 12013723795)) (node (lf 1369155862660497448) (lf 116559507521576) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8781650092016033906830) (lf 7674584199774221926408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 846770192461004842) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1810621) (lf 3178861) (lf 1810621) (lf 1810621)) (node (lf 105015642742935) (lf 17046683700) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 8707908112678497615880) (lf 581655) (lf 581655)) (node (lf 70926083956785) (lf 1062947375842525234) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 1204363) (lf 17114816747) (lf 8781695128555888640080) (lf 1204363)) (node (lf 57728185999369) (lf 14228414548) (lf 57728185999369) (lf 57728185999369)) (node (lf 1144019321196232862) (lf 950373879711924232) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1013431976714764496) (lf 9002857866071852417044) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1663115) (lf 3195157) (lf 1663115) (lf 1663115)) (node (lf 26941189316623) (lf 92369580261406) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 122609505796152) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 9003056033251550101540) (lf 1908841) (lf 1908841))) (node (node (lf 2080579607) (lf 3260741) (lf 2080579607) (lf 2080579607)) (node (lf 102816619585683) (lf 9371954888128416448552) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223437) (lf 765686707202113544) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291535) (lf 9445804915917683802154) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 158336117096472) (lf 3424627) (lf 158336117096472) (lf 158336117096472)) (node (lf 1405154423310975000) (lf 131953610063926) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2023575) (lf 7674611224670521081870) (lf 2023575) (lf 2023575)) (node (lf 132507191877809) (lf 9445795913116475555890) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221568645) (lf 114852565098911132447113276) (lf 9445831974898843418734) (lf 13221568645)) (node (lf 1044928033423917192) (lf 1144030864524427348) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125907571875973) (lf 950362886474530852) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 8781397866791225835556) (lf 1925351) (lf 1925351))) (node (node (lf 5301854223) (lf 3162407) (lf 5301854223) (lf 5301854223)) (node (lf 91277957943850287122137102) (lf 116558836432926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082885) (lf 1044957721847988286) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 8707655927592038826022) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677893641) (lf 3539279) (lf 1677893641) (lf 1677893641)) (node (lf 29140480991253) (lf 1409148) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 801715504221143048) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773485231) (lf 7010609521500759752752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95119098552453) (lf 3383707) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015911276699) (lf 116561655005256) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777865) (lf 8781496933888400261134) (lf 1777865) (lf 1777865)) (node (lf 9445818463007429755056) (lf 1099008059235991608) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 10134610055) (lf 9445881521099734106334) (lf 10134610055) (lf 10134610055)) (node (lf 102816082649227) (lf 94568200962072) (lf 102816082649227) (lf 102816082649227)) (node (lf 8486430125394151096454) (lf 950356289807319082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 7010564478907416199204) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600842271574514024582) (lf 3457327) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384971407) (lf 7600842277067709333544) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806735) (lf 8707502788712033533960) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 9445579733737291612198) (lf 16846282987) (lf 16846282987))) (node (node (lf 3959676955) (lf 3375457) (lf 3959676955) (lf 3959676955)) (node (lf 31339772796967) (lf 139649654702126) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 7674692286165279014920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 8560226095687728234544) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 127005338443943) (lf 1597612) (lf 127005338443943) (lf 127005338443943)) (node (lf 173731159187514) (lf 123159530176596) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056403) (lf 6936714443421567451156) (lf 2056403) (lf 2056403)) (node (lf 16443662549) (lf 8707800054874742849596) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 155655) (lf 17248887001) (lf 8707908142365311565886) (lf 155655)) (node (lf 31338833174537) (lf 1008906383028650038) (lf 31338833174537) (lf 31338833174537)) (node (lf 105015911309471) (lf 1144030862041382996) (lf 105015911309471) (lf 105015911309471)) (node (lf 1040479) (lf 9002812830075578630164) (lf 1040479) (lf 1040479))) (node (node (lf 900803497552822404) (lf 3514795) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812916909) (lf 139648178307096) (lf 130304812916909) (lf 130304812916909)) (node (lf 119310502109321) (lf 1004417077924724784) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 9002857874867945439268) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434573) (lf 9445471630853560107016) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152620) (lf 8560136020396645777450) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86441664369572064459407374) (lf 3342701) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1107989974220161174) (lf 1144026463994478644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827033) (lf 8781713103371979554824) (lf 1827033) (lf 1827033)) (node (lf 111225898279995991998988336) (lf 7010609522600271380530) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 1597587) (lf 1144052310303654074) (lf 9445795929609149972560) (lf 1597587)) (node (lf 92919941079177) (lf 15033172035) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 950362884998135822) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 9002947938064399990804) (lf 843877) (lf 843877))) (node (node (lf 11476885643) (lf 3522841) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060943) (lf 8855193846986918133790) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772278987) (lf 936852082156765244) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 9445795905419894161444) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893331) (lf 3408201) (lf 10268893331) (lf 10268893331)) (node (lf 837769598262853778) (lf 11678351406) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583965257) (lf 8707628889501600137224) (lf 7583965257) (lf 7583965257)) (node (lf 110621361578709332567834670) (lf 7231925414389403238448) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 417827) (lf 3252619) (lf 417827) (lf 417827)) (node (lf 67624193466427) (lf 9371954895824997842998) (lf 67624193466427) (lf 67624193466427)) (node (lf 5973385289) (lf 7010555459613533536270) (lf 5973385289) (lf 5973385289)) (node (lf 141303419347153) (lf 936852081955274808) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 11074183301) (lf 115457138711704186634747998) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861259) (lf 7379409281792660979736) (lf 58827831861259) (lf 58827831861259)) (node (lf 8412634141899923931268) (lf 1004417077119418404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 9445498667844487168036) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3309863) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221931) (lf 139648580960286) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906480331) (lf 1153044112905076798) (lf 15906480331) (lf 15906480331)) (node (lf 132506789159081) (lf 855775192826708006) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3825410057) (lf 3473749) (lf 3825410057) (lf 3825410057)) (node (lf 33538930286613) (lf 11677368366) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080987069898653896) (lf 8707664918298619166728) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131407143362735) (lf 8707709976285125509168) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 8412490009117514285188) (lf 3506559) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102816351084699) (lf 139651399532616) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 8781505941087655018510) (lf 761931) (lf 761931)) (node (lf 16577896691) (lf 7674701321951836094524) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13356032135) (lf 9408965512754617893054) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 7379481339386699038744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 950363986388828202) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 9002812838871671652388) (lf 7852564517) (lf 7852564517))) (node (node (lf 401423) (lf 3244337) (lf 401423) (lf 401423)) (node (lf 131404458745999) (lf 9371729708147047514152) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 666607515399782408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 8781587019075087368230) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 3490145) (lf 1269899) (lf 1269899)) (node (lf 34638307680295) (lf 9371954891426951331886) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 9002857859474782650376) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084202577) (lf 8707908134668730171440) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 127005875364007) (lf 918829992434565166) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685099180) (lf 131956428636256) (lf 12685099180) (lf 12685099180)) (node (lf 2056347) (lf 8707601874500905631764) (lf 2056347) (lf 2056347)) (node (lf 8523800631) (lf 8707908141265799938108) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138821) (lf 135256306680024) (lf 9445795919713545322558) (lf 1138821)) (node (lf 26940786647049) (lf 102265521143866) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866527) (lf 950356287525617672) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 936830091722686484) (lf 2089183) (lf 2089183))) (node (node (lf 900812294652502148) (lf 3162383) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906349229) (lf 7822347312344609701912) (lf 15906349229) (lf 15906349229)) (node (lf 128107668906121) (lf 1071972721602969648) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 9445588739837034741796) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981059645284720644) (lf 3277117) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131953275027628) (lf 7600977385056530694184) (lf 131953275027628) (lf 131953275027628)) (node (lf 5436465225) (lf 6936723444023752441864) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 9445579735936314867754) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459926) (lf 3285391) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 31339772813353) (lf 139646433460276) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 9445831918823750402056) (lf 1728711) (lf 1728711)) (node (lf 141303419363565) (lf 8781496953679609561138) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 2483101701) (lf 70926889558077) (lf 9003074085033454960744) (lf 2483101701)) (node (lf 128104447402121) (lf 1335420) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412128261) (lf 122605479067668) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 9445831925420820168724) (lf 942183) (lf 942183))) (node (node (lf 1417349) (lf 3522847) (lf 1417349) (lf 1417349)) (node (lf 34637770743823) (lf 10603626526) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551710789) (lf 1062972120223285308) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145191) (lf 8560054953404329705510) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671546515) (lf 3440973) (lf 10671546515) (lf 10671546515)) (node (lf 8929061901273685835922) (lf 12215222326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595533) (lf 6936768480020026228744) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090799) (lf 9002812845468741419056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1466531) (lf 3375485) (lf 1466531) (lf 1466531)) (node (lf 34638576115755) (lf 116560715481146) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 9445525677347623534606) (lf 5973286937) (lf 5973286937)) (node (lf 141303419314353) (lf 1098981670956531768) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1006706695) (lf 115457101795695841518534718) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380117200906) (lf 756688303771942936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198343) (lf 950352991003951142) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 7010555471708161441828) (lf 1990819) (lf 1990819))) (node (node (lf 113810124955783) (lf 3195179) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015240155279) (lf 8855446048566051340318) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832771277) (lf 1071984268823871592) (lf 14832771277) (lf 14832771277)) (node (lf 7449976939) (lf 1071947978161717286) (lf 7449976939) (lf 7449976939))) (node (node (lf 972861642219094152) (lf 3424599) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64325255864341) (lf 102266258800686) (lf 64325255864341) (lf 64325255864341)) (node (lf 1745107) (lf 882780298319167496) (lf 1745107) (lf 1745107)) (node (lf 8855513644349823500462) (lf 7674701315354766327856) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30239724216359) (lf 10940039198) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224227824150620029082) (lf 131955086458956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810643) (lf 8707908115977032499214) (lf 1810643) (lf 1810643)) (node (lf 16577880243) (lf 9445588753031174275132) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4899151881) (lf 70927023743073) (lf 4899151881) (lf 4899151881)) (node (lf 11879686315) (lf 954846689523826712) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485877768) (lf 1062965521945559082) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 936838887815708708) (lf 15638241477) (lf 15638241477))) (node (node (lf 663561) (lf 3227955) (lf 663561) (lf 663561)) (node (lf 8781505959783715651726) (lf 100066832859176) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967695) (lf 9445399573259522048008) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792429645) (lf 9445795906519405789222) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12550660251) (lf 3195235) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407855654) (lf 102262903357492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 9445588724443871952904) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 8781713125362212110384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8486322024707362447522) (lf 1597492) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 6936723450620822208532) (lf 8389402717) (lf 8389402717)) (node (lf 2023607) (lf 8781713131959281877052) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1138823) (lf 8523849851) (lf 9445669822222513602628) (lf 1138823)) (node (lf 57727112224777) (lf 13691805772) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551768223) (lf 74773166489608) (lf 140200551768223) (lf 140200551768223)) (node (lf 106390194929471084095537232) (lf 7231970434992514236436) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 5033517067) (lf 3440913) (lf 5033517067) (lf 5033517067)) (node (lf 34637904994347) (lf 8855446045267516456984) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262138234951729288) (lf 116011227922488) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 8781587017975575740452) (lf 16040911015) (lf 16040911015))) (node (node (lf 14295441557) (lf 3547567) (lf 14295441557) (lf 14295441557)) (node (lf 63225878470707) (lf 8855364989270316662824) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750395977) (lf 8781397851398063046664) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 8707800044979138199594) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 253977) (lf 3441009) (lf 253977) (lf 253977)) (node (lf 11511025036863824265240) (lf 112162400469046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2023647) (lf 7674584203072756809742) (lf 2023647) (lf 2023647)) (node (lf 132507192074449) (lf 8707718984583891894322) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 4630814725) (lf 114852675792889672658419804) (lf 9445831971600308535400) (lf 4630814725)) (node (lf 128104984289417) (lf 918844286085726280) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111747322053) (lf 950352990869733412) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 6936723459416915230756) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3227941) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 102265185058846) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249052440094493458500) (lf 1153024867290570812) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15638257833) (lf 6936768496512700645414) (lf 15638257833) (lf 15638257833))) (node (node (lf 12282159239) (lf 3408207) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864371) (lf 13825835086) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085556937) (lf 8560081958509419560968) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 1044931877552980016) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10773348927599102173218) (lf 3473789) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 103916399648939) (lf 139650460008506) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368537) (lf 7231970431693979353102) (lf 14564368537) (lf 14564368537)) (node (lf 9445818464107210014896) (lf 1062963868517138488) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 9597689991) (lf 141304358953151) (lf 9597689991) (lf 9597689991)) (node (lf 129204361732267) (lf 7822176175558769311768) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512007) (lf 1004406082137194534) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 9002803831672416895012) (lf 7315726437) (lf 7315726437))) (node (node (lf 927828394254614662) (lf 3326251) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 96218744414351) (lf 6715398561528040243240) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480325) (lf 6567680476157833232392) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 8560136018197622521894) (lf 16040960235) (lf 16040960235))) (node (node (lf 118757524668552) (lf 3440987) (lf 118757524668552) (lf 118757524668552)) (node (lf 64324987297813) (lf 116559910174766) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1071931485487300616) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 9445588746434104508464) (lf 1974385) (lf 1974385))) (node (node (lf 88859811120682653817520134) (lf 900812295390167080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548349) (lf 123159127523406) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 9445795893325266255886) (lf 1827019) (lf 1827019)) (node (lf 68727329415221) (lf 8781532987974186729532) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 92919001325703) (lf 17248952545) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125925) (lf 102264782405656) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 950357389721616432) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1098968476816965668) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 8264979106917989695528) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 6567779555349635563528) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873101) (lf 8707655929791062081578) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12684845205) (lf 3228009) (lf 12684845205) (lf 12684845205)) (node (lf 105015642841239) (lf 14227767348) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 8707800026287440527368) (lf 974937) (lf 974937)) (node (lf 62129722499121) (lf 9445831940813982957616) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1384489) (lf 116559171977268) (lf 1384489) (lf 1384489)) (node (lf 34638307647519) (lf 8855355999663247949896) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305045) (lf 6936768486617095995412) (lf 15101305045) (lf 15101305045)) (node (lf 17114783927) (lf 9445804925813288452156) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 155653) (lf 17248985321) (lf 8781587032269226901566) (lf 155653)) (node (lf 31339370061863) (lf 139651063988276) (lf 31339370061863) (lf 31339370061863)) (node (lf 11732696719070832541742) (lf 8855446073854818779212) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1810637) (lf 7010564470111323176980) (lf 1810637) (lf 1810637))) (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879686309) (lf 123155503644696) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035269) (lf 950363986791481392) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 8560136017098110894116) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013756563) (lf 3277113) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526761) (lf 123156577386536) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 7010609518202224869418) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 120958896783508) (lf 3195245) (lf 120958896783508) (lf 120958896783508)) (node (lf 135802505322663) (lf 109959484866612) (lf 135802505322663) (lf 135802505322663)) (node (lf 974871) (lf 8781695088973470040072) (lf 974871) (lf 974871)) (node (lf 111225898279995991999184976) (lf 1071954575231483954) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1335435) (lf 17114816699) (lf 9445777915210640457808) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 14228676692) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1144019320927797406) (lf 1004417075240370184) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1153045214564942040) (lf 9445579723841686962196) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10403045515) (lf 3277077) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060967) (lf 7379454321087469649950) (lf 61026184060967) (lf 61026184060967)) (node (lf 5167996939) (lf 127558314950712) (lf 5167996939) (lf 5167996939)) (node (lf 62129453998121) (lf 9445777891021384646692) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691192343) (lf 3293509) (lf 3691192343) (lf 3691192343)) (node (lf 133603213631667) (lf 1080956277868068904) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965261) (lf 6936741458422261956616) (lf 7583965261) (lf 7583965261)) (node (lf 61029808201775) (lf 9445831937515448074282) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 303139) (lf 3178869) (lf 303139) (lf 303139)) (node (lf 1531963) (lf 12214829110) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 9445498655749859262478) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419347177) (lf 9445831941913494585394) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 1220741) (lf 114852675792886373586534460) (lf 1220741) (lf 1220741)) (node (lf 1044931881915957384) (lf 1144030866671910996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 125908377247941) (lf 1004406082002976804) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 9445480653445977653284) (lf 1990887) (lf 1990887))) (node (node (lf 5301985295) (lf 3211559) (lf 5301985295) (lf 5301985295)) (node (lf 97318524510375) (lf 123155906297886) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432139) (lf 1062965523287736382) (lf 14027432139) (lf 14027432139)) (node (lf 15638241449) (lf 9002803832771928522790) (lf 15638241449) (lf 15638241449))) (node (node (lf 3825410069) (lf 3375445) (lf 3825410069) (lf 3825410069)) (node (lf 64324987412517) (lf 17047060606) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080978823360118984) (lf 6936777487219280986120) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 131407411798191) (lf 7231970450385677025328) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 125905692598437) (lf 3408255) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001528610995) (lf 123158724870216) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564270233) (lf 9002857862773317533710) (lf 14564270233) (lf 14564270233)) (node (lf 1990771) (lf 1153051255569743928) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208351879) (lf 9445881521099733975230) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 11543969816) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646665) (lf 950357389318963242) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 7674647265562168016932) (lf 7315693637) (lf 7315693637))) (node (node (lf 122889) (lf 3522863) (lf 122889) (lf 122889)) (node (lf 105015105872015) (lf 8264925063722461151272) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 9002650693891923230728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 8560145025396877279270) (lf 16040943819) (lf 16040943819))) (node (node (lf 3959644171) (lf 3408225) (lf 3959644171) (lf 3959644171)) (node (lf 34638441930791) (lf 8855355985369596788782) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 8560136001704948105224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084202601) (lf 8707800048277673082928) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 100616656707719) (lf 11678277678) (lf 100616656707719) (lf 100616656707719)) (node (lf 1423205656064114740) (lf 131955623329876) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1728667) (lf 7010501419716539875348) (lf 1728667) (lf 1728667)) (node (lf 16443547861) (lf 8781587031169715273788) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 155659) (lf 1153056760913527000) (lf 8781695118660283990078) (lf 155659)) (node (lf 57728185999399) (lf 100066497888310) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551866551) (lf 1004392885984198664) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 9445534687845413175316) (lf 778271) (lf 778271))) (node (node (lf 900812293645844612) (lf 3547567) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906250925) (lf 8265042148516679974936) (lf 15906250925) (lf 15906250925)) (node (lf 128106595131529) (lf 1044951123838697520) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 9445579732637779984420) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182836929063844724740) (lf 3178813) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318457409704) (lf 7527172394363048755240) (lf 97318457409704) (lf 97318457409704)) (node (lf 5436465229) (lf 6272640657369000624136) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218401956012) (lf 8707709972986590625834) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 105014032031887) (lf 3162479) (lf 105014032031887) (lf 105014032031887)) (node (lf 1107986125593821334) (lf 113258019799092) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777863) (lf 9003074032256896827400) (lf 1777863) (lf 1777863)) (node (lf 111225898279995991730552880) (lf 7231970451485188653106) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 7158066364012550996100) (lf 70926889607229) (lf 9445804936808404729936) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 15033983072) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 1004406080526581774) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 9445669795834234535956) (lf 876645) (lf 876645))) (node (node (lf 13624500363) (lf 3359007) (lf 13624500363) (lf 13624500363)) (node (lf 34637770743847) (lf 9371702681051725103134) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 950373883201585212) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 9445831934216913190948) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671562903) (lf 3424585) (lf 10671562903) (lf 10671562903)) (node (lf 1089973376620322978) (lf 1409076) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7584096337) (lf 9445498652451324379144) (lf 7584096337) (lf 7584096337)) (node (lf 110620845065368920025317422) (lf 7674647272159237783600) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1351843) (lf 3449251) (lf 1351843) (lf 1351843)) (node (lf 33539064487979) (lf 109963645616186) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 7674638246268285353998) (lf 5973385241) (lf 5973385241)) (node (lf 141303419347121) (lf 1044938474622779448) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 13221666949) (lf 115457138711704186634616894) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 7822131139562495524888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8412670170696942895236) (lf 1044957720103157796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 6567833613938326896676) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955787) (lf 3326247) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155303) (lf 8265060166213724373022) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 1062965524495695952) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638012073) (lf 936839987327336486) (lf 15638012073) (lf 15638012073))) (node (node (lf 84628054252196339615170568) (lf 3490133) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 64325524332597) (lf 95665833541678) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728595) (lf 9002812823478508863496) (lf 1728595) (lf 1728595)) (node (lf 140203773255855) (lf 8781496952580097933360) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1026913085091496068) (lf 3539327) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 138001260109995) (lf 113263388508236) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 8560226076996030562318) (lf 1007709) (lf 1007709)) (node (lf 16846332147) (lf 8707718990081450033212) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 7305658333200028598407) (lf 2105473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 7600842268271616311320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 950367284923760682) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 9445534696641506197540) (lf 6778560549) (lf 6778560549))) (node (node (lf 663567) (lf 3326257) (lf 663567) (lf 663567)) (node (lf 7010555477762724118670) (lf 819747494782468136) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967755) (lf 6936642379230459625480) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 9445669805729839185958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1532059) (lf 3514795) (lf 1532059) (lf 1532059)) (node (lf 30239992635415) (lf 12214255668) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 9445579717244617195528) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202545) (lf 8781695110963702595632) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 127005338427527) (lf 100066497314868) (lf 127005338427527) (lf 127005338427527)) (node (lf 1564735) (lf 15033401440) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 9002749779680795328532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023667) (lf 8781695117560772362300) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1204357) (lf 140753999036632) (lf 9003083069142965534782) (lf 1204357)) (node (lf 57727649128485) (lf 13423108168) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015642808479) (lf 1004399483054063624) (lf 105015642808479) (lf 105015642808479)) (node (lf 1826975) (lf 1062930883168108564) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3293455) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 8265096191712208519192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 1153037514895786032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 7674728330355460833316) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876947) (lf 3162431) (lf 10268876947) (lf 10268876947)) (node (lf 131953275027624) (lf 8265060171711282511912) (lf 131953275027624) (lf 131953275027624)) (node (lf 62128917192783) (lf 7010510420318724866056) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929871) (lf 8707718980185845383210) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 999903581552459918) (lf 3342703) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 31339772813337) (lf 102266795671606) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023635) (lf 6936642382528994508814) (lf 2023635) (lf 2023635)) (node (lf 132507192107217) (lf 9002857882564526833714) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630585349) (lf 70926889492541) (lf 9445795942803289505896) (lf 4630585349)) (node (lf 97318121808009) (lf 1597564) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681079912863791333380) (lf 1004406080929234964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 6272640672762163413028) (lf 942187) (lf 942187))) (node (node (lf 1679493) (lf 3178785) (lf 1679493) (lf 1679493)) (node (lf 61027123585067) (lf 1008893184392462366) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162629) (lf 1071972722408276028) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 9445498668943998795814) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12282159251) (lf 3457357) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286643) (lf 12483657786) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709085573321) (lf 7010555456314998652936) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 846773490995888176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (node (lf 94905178124558541550665754) (lf 123157785346106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272277) (lf 846754799298215950) (lf 15101272277) (lf 15101272277)) (node (lf 132506789224625) (lf 1153024867290284088) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2617319431) (lf 141304358985975) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 92369177608216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302181895) (lf 950356289538883622) (lf 5302181895) (lf 5302181895)) (node (lf 1597603) (lf 7674638258362913259556) (lf 1597603) (lf 1597603))) (node (node (lf 113811198697607) (lf 3244331) (lf 113811198697607) (lf 113811198697607)) (node (lf 131404458762415) (lf 1008893186271871006) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906513101) (lf 1071986467847127148) (lf 15906513101) (lf 15906513101)) (node (lf 7315742763) (lf 7010609516003201613862) (lf 7315742763) (lf 7315742763))) (node (node (lf 118757524684948) (lf 3490135) (lf 118757524684948) (lf 118757524684948)) (node (lf 33538661720085) (lf 109962840309806) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 936823494652919816) (lf 1728707) (lf 1728707)) (node (lf 9372026984762365821102) (lf 8560145030894435418160) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88858040197222780681601030) (lf 13087522846) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9224227824150619963546) (lf 13691224140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810635) (lf 9445777878926756741134) (lf 1810635) (lf 1810635)) (node (lf 16846315699) (lf 7674728343549600366652) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4899282953) (lf 70926889525345) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577771) (lf 1008889885857579032) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 1071972721200316458) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1044925280483213348) (lf 15638241445) (lf 15638241445))) (node (node (lf 5436219401) (lf 3277107) (lf 5436219401) (lf 5436219401)) (node (lf 8781505959783715618958) (lf 8264961092519480180776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 6125057697579801018376) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 6936768498711723900970) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12550627475) (lf 3309923) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 13422362676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 7674728314962298044424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 9003074054247129382960) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8486285992611741450374) (lf 109962102112308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576082975) (lf 17046683772) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241820749) (lf 9445498659048394145812) (lf 6241820749) (lf 6241820749)) (node (lf 17114783987) (lf 9003074060844199149628) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1204359) (lf 8389615675) (lf 9003074065242245660740) (lf 1204359)) (node (lf 31339370061833) (lf 13825761358) (lf 31339370061833) (lf 31339370061833)) (node (lf 860289795624386718) (lf 122604673761288) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345474257) (lf 7674692292762348781588) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1171595) (lf 3457297) (lf 1171595) (lf 1171595)) (node (lf 26941189349391) (lf 1008889887736987672) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769480) (lf 122608297689144) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 9002947946860493013028) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 3178821) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031319406406334308386) (lf 9371873823335123632168) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418185) (lf 9002758780282980319240) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 8781587021274110623786) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6509813785) (lf 3457393) (lf 6509813785) (lf 6509813785)) (node (lf 1405154423445291048) (lf 113261912113206) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1826967) (lf 6936723447322287325198) (lf 1826967) (lf 1826967)) (node (lf 132507192074417) (lf 9002866889763781591090) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1122437) (lf 114852675792889672658419772) (lf 9003083094431732973676) (lf 1122437)) (node (lf 792726454291169416) (lf 1144024269602144328) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 125907840344261) (lf 950356289404665892) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 7010510435711887654948) (lf 1990885) (lf 1990885))) (node (node (lf 3154239499) (lf 3260709) (lf 3154239499) (lf 3154239499)) (node (lf 61026049777679) (lf 109961766567966) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531386436) (lf 1153044112770859068) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175145189) (lf 7010555472807673069606) (lf 16175145189) (lf 16175145189))) (node (node (lf 6715326495144419672198) (lf 3440975) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661834789) (lf 14228488276) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178579145) (lf 8707655911099364409352) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 1062946276330897456) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10773348921001831055364) (lf 3506557) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 103916399648923) (lf 9371954898024021098554) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272265) (lf 7674692289463813898254) (lf 15101272265) (lf 15101272265)) (node (lf 8892402629997261095088) (lf 1098992666072973368) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 10134560903) (lf 141304358887615) (lf 10134560903) (lf 10134560903)) (node (lf 102815948431499) (lf 8264898033328603856920) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 950363986120392742) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 9445525689442251440164) (lf 7852597349) (lf 7852597349))) (node (node (lf 927837190347636870) (lf 3359023) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131403384971431) (lf 95668786282536) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906611405) (lf 639585917635510280) (lf 15906611405) (lf 15906611405)) (node (lf 16846266603) (lf 8707709970787567370278) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269787) (lf 3473755) (lf 1269787) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 123156980039726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1098953083654176776) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946281) (lf 7674728336952530599984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88859811120685952352403462) (lf 1008898686447255592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570860085) (lf 131955220676686) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056415) (lf 6493992585651732906004) (lf 2056415) (lf 2056415)) (node (lf 68727329169461) (lf 9002893916859104002108) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 110511187370119) (lf 141304291786976) (lf 110511187370119) (lf 110511187370119)) (node (lf 12684992683) (lf 109961363914776) (lf 12684992683) (lf 12684992683)) (node (lf 128107132035271) (lf 116010288349232) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 1153011673150717988) (lf 16443547845) (lf 16443547845))) (node (node (lf 3422724115) (lf 3473719) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688745) (lf 109962437656616) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191291231262545068174) (lf 738665109437841416) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 9445525692740786323498) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1548443) (lf 3260777) (lf 1548443) (lf 1548443)) (node (lf 135802505322675) (lf 15033172020) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 8781587002582412951560) (lf 729111) (lf 729111)) (node (lf 70926084153425) (lf 846774590507515954) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 26940786663461) (lf 131952334995508) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216672815) (lf 8855365006862502707272) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 7674638249566820237332) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 9445831947411052724284) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 548869) (lf 17248985305) (lf 9002947961154144174142) (lf 548869)) (node (lf 26940786663433) (lf 12215148598) (lf 26940786663433) (lf 26940786663433)) (node (lf 96114251522628260181950494) (lf 8855446074954330406990) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794719) (lf 7674647256766074994708) (lf 794719) (lf 794719))) (node (node (lf 110512261243017) (lf 3293443) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577765) (lf 131951596797976) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1004407182319927344) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 8707709969688055742500) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3359035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 131952670539816) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535523156041) (lf 8781388844198808289288) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 7231970447087142141994) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1302559) (lf 3244397) (lf 1302559) (lf 1302559)) (node (lf 855784546461073558) (lf 954875276826345524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038938879508502) (lf 9003056017858387312648) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111225898279995991999184944) (lf 1098976173398360114) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 1597579) (lf 16846315707) (lf 8781713142954398154832) (lf 1597579)) (node (lf 89464347826477860678582280) (lf 15033172003) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 565315) (lf 950352989393338382) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 9445588731040941719572) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3424537) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 7600815249972386922526) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893214411) (lf 1004407183125233724) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 8781713118765142343716) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3691241495) (lf 3342661) (lf 3691241495) (lf 3691241495)) (node (lf 133602945163411) (lf 9372026945722454507560) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192777) (lf 7674611221371986198536) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438094895) (lf 801737494453698608) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 319523) (lf 3195253) (lf 319523) (lf 319523)) (node (lf 34638710399027) (lf 139650191573046) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 6567833601843698991118) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 855787287454646328) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1351813) (lf 2089087) (lf 1351813) (lf 1351813)) (node (lf 1044931881915941000) (lf 6198817661073102192664) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8412670172896167502018) (lf 950363985986175012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 6936741473815424745508) (lf 1892547) (lf 1892547))) (node (node (lf 43433863667727) (lf 3227943) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155307) (lf 131951999451166) (lf 105015240155307) (lf 105015240155307)) (node (lf 130305886871749) (lf 1071972722542493758) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 9445525690541763067942) (lf 16175145161) (lf 16175145161))) (node (node (lf 5972893717) (lf 3391829) (lf 5972893717) (lf 5972893717)) (node (lf 64324987412501) (lf 918844286689706056) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080987069898670284) (lf 7674647250169005228040) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773452495) (lf 7674692308155511570480) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 774711505958748292) (lf 3441023) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015911211163) (lf 131954818023496) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777817) (lf 9445579720543152078862) (lf 1777817) (lf 1777817)) (node (lf 7852679219) (lf 1153055653616320568) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355835527) (lf 9445881521099197104318) (lf 13355835527) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 900814493675225112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874309) (lf 116009885696042) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 8707664933691781955620) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288457225) (lf 3178801) (lf 3288457225) (lf 3288457225)) (node (lf 131404458746023) (lf 8855220874082240544808) (lf 131404458746023) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 9445372551661757775880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 8560226090190170095654) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302683) (lf 3440993) (lf 1302683) (lf 1302683)) (node (lf 31339772698647) (lf 8265069182209072152622) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 8707709954294892953608) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913489) (lf 8781587024572645507120) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 127005875314855) (lf 11677491246) (lf 127005875314855) (lf 127005875314855)) (node (lf 173731159187508) (lf 14228095060) (lf 173731159187508) (lf 173731159187508)) (node (lf 2056395) (lf 7674584206371291693076) (lf 2056395) (lf 2056395)) (node (lf 134706416615636) (lf 9002947960054632546364) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140753999134952) (lf 9445777905315035807806) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 12483584058) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911243935) (lf 1004393985495842824) (lf 105015911243935) (lf 105015911243935)) (node (lf 1843423) (lf 846758097833099284) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793297612932) (lf 3178761) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992677) (lf 8265060162915189489688) (lf 12684992677) (lf 12684992677)) (node (lf 128107668971721) (lf 1044957720908464176) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 8560145024297365651492) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840614172431630340) (lf 3195197) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080961229026328744) (lf 8265042157312772997160) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750412361) (lf 6494001586253917896712) (lf 53331750412361) (lf 53331750412361)) (node (lf 1067481769849749676) (lf 8781496949281563050026) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 105014031999119) (lf 3211631) (lf 105014031999119) (lf 105014031999119)) (node (lf 1107989974220062870) (lf 116556554731572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023641) (lf 9445795890026731372552) (lf 2023641) (lf 2023641)) (node (lf 111225898279994892218925104) (lf 7674692309255023198258) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1089541) (lf 68727732019261) (lf 9445831958406169002064) (lf 1089541)) (node (lf 97318121824393) (lf 16107462768) (lf 97318121824393) (lf 97318121824393)) (node (lf 1613893) (lf 1004392886789505044) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 9003056024455457079316) (lf 942181) (lf 942181))) (node (node (lf 1417355) (lf 3408159) (lf 1417355) (lf 1417355)) (node (lf 25841409253391) (lf 11544018974) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 1044951124644003900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960348811304) (lf 6494019617145101828134) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10268893319) (lf 3375437) (lf 10268893319) (lf 10268893319)) (node (lf 1089971177395601554) (lf 116559775957044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858317001) (lf 6567833598545164107784) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 8560090987698906873904) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1368227) (lf 3187075) (lf 1368227) (lf 1368227)) (node (lf 33539064422427) (lf 112162668904506) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288969) (lf 8707655914397899292686) (lf 6510288969) (lf 6510288969)) (node (lf 132507057660081) (lf 1062952873400696888) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221798021) (lf 115457138711704186097745982) (lf 13221798021) (lf 13221798021)) (node (lf 10994736881380318601250) (lf 711652312329994264) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8412670172895966150788) (lf 1062965521542905892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 792723698129174564) (lf 1925283) (lf 1925283))) (node (node (lf 113811198697611) (lf 3457321) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524477583) (lf 8265096195010743402526) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 1153044114113036368) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 1044926379994841126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84122774184073) (lf 3539285) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 696403) (lf 846751500763332616) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 9002857881465015205936) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1026915284114751620) (lf 10939990040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7010609527555859234970) (lf 116561923440716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007691) (lf 8707800029585975410702) (lf 1007691) (lf 1007691)) (node (lf 16443662515) (lf 8781505966376422457404) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1122313) (lf 70927023841393) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 10200973336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877828) (lf 950373881993625642) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 846766893926121508) (lf 15906709733) (lf 15906709733))) (node (node (lf 5436219407) (lf 3162419) (lf 5436219407) (lf 5436219407)) (node (lf 8781505959783715651750) (lf 11274715176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 7674512142180183867400) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 8781695105466144456742) (lf 1941613) (lf 1941613))) (node (node (lf 10671579283) (lf 3539297) (lf 10671579283) (lf 10671579283)) (node (lf 34638307581975) (lf 100063880069172) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 7674701293364533772296) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 9003056039848619868208) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 127005875298439) (lf 107214597963828) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576148527) (lf 139653010145376) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 9445471637450629873684) (lf 6510321749) (lf 6510321749)) (node (lf 2089207) (lf 9003056046445689634876) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1335429) (lf 140753864818904) (lf 9445804926912800079934) (lf 1335429)) (node (lf 31338833158153) (lf 13423370312) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551833775) (lf 74772361183240) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 1098959680723943444) (lf 1843297) (lf 1843297))) (node (node (lf 2885804043) (lf 3375377) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 8855392002071987912728) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 950363986925699122) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 8560226089090658467876) (lf 16577847527) (lf 16577847527))) (node (node (lf 14295408787) (lf 3211583) (lf 14295408787) (lf 14295408787)) (node (lf 131953275011240) (lf 8855355982071061905448) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510223439) (lf 7674593206973476683784) (lf 6510223439) (lf 6510223439)) (node (lf 62129856929839) (lf 9445588743135569625130) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 999903581552427150) (lf 3375473) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 31339772715033) (lf 8264979114614571089974) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 6493992582353198022670) (lf 1728663) (lf 1728663)) (node (lf 132507192107185) (lf 9445579740334361378866) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2483200005) (lf 70926889361469) (lf 9003083092232709718120) (lf 2483200005)) (node (lf 128104984289445) (lf 17046986878) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115941660810297348) (lf 1004417076045676564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 6494001601647080685604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 61026049810447) (lf 86869740519454) (lf 61026049810447) (lf 61026049810447)) (node (lf 59929625468997) (lf 1153024867290472508) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789404841) (lf 6567833615037838524454) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671546503) (lf 3490125) (lf 10671546503) (lf 10671546503)) (node (lf 31339638579237) (lf 13423181896) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595529) (lf 7231916385199915925512) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 855780690384846896) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 55528894308389) (lf 3416479) (lf 55528894308389) (lf 55528894308389)) (node (lf 105016045559987) (lf 131953878499386) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368585) (lf 855761998687174670) (lf 14564368585) (lf 14564368585)) (node (lf 141303419117745) (lf 1153025966801928248) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2617368583) (lf 141304358985919) (lf 2617368583) (lf 2617368583)) (node (lf 102816082665643) (lf 7527028270378879615000) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893181639) (lf 1004399485067329574) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 8560081973902582349860) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113811198828687) (lf 3260715) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 11544100904) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 6051171642093026263048) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 7231970444888118886438) (lf 7449960491) (lf 7449960491))) (node (node (lf 972861642219094152) (lf 3359067) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 64325524299813) (lf 112161863598126) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990867) (lf 1044909887320424456) (lf 1990867) (lf 1990867)) (node (lf 9372026984762097385646) (lf 8707718983484380266544) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88859811120685952419553314) (lf 11275624488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9224218816401005428890) (lf 139651667968076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056413) (lf 8781713106670514438158) (lf 2056413) (lf 2056413)) (node (lf 9224480056519836713138) (lf 8560172059089269456956) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 40134926082057) (lf 17249067249) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059301) (lf 83571205636120) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614661) (lf 1098994318964588586) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 1062939679261130788) (lf 16443613413) (lf 16443613413))) (node (node (lf 663601) (lf 3506485) (lf 663601) (lf 663601)) (node (lf 8781505959233624260750) (lf 9371765736944066543656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 6272631650169745866760) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144652) (lf 7010555475006696325162) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12550627467) (lf 3178857) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407757334) (lf 13690830900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 9445615746041636225032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084186193) (lf 9445795912016963928112) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 8486322021408760414342) (lf 112161125400628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705583) (lf 7600977402648716738632) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369941) (lf 6567833605142233874452) (lf 8389369941) (lf 8389369941)) (node (lf 16577880247) (lf 9445795918614033694780) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335431) (lf 8523833403) (lf 9003083072441500418116) (lf 1335431)) (node (lf 57728186064937) (lf 13825065027) (lf 57728186064937) (lf 57728186064937)) (node (lf 1144019321196298414) (lf 950362884595482632) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 141302345441489) (lf 8560136008302017871892) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1269899) (lf 3522833) (lf 1269899) (lf 1269899)) (node (lf 61026184060971) (lf 6420223629252828135454) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443753096) (lf 116011630624824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 9445669804630327558180) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295408773) (lf 3195205) (lf 14295408773) (lf 14295408773)) (node (lf 92487031301390908245950482) (lf 8855446054063609479208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448841) (lf 9445480638052814864392) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324303) (lf 9445669807928862441514) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 794655) (lf 3482023) (lf 794655) (lf 794655)) (node (lf 11511025036863824265240) (lf 116560447045686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2023623) (lf 7674593210272011567118) (lf 2023623) (lf 2023623)) (node (lf 141303419363537) (lf 9445588747533616136242) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 10000343173) (lf 114852675792889672658288700) (lf 9445804952201567518828) (lf 10000343173)) (node (lf 1044931881915957412) (lf 1008918477656555596) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 125908377215173) (lf 1004399484933111844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 7674593222366639472676) (lf 1876163) (lf 1876163))) (node (node (lf 5301723143) (lf 3309861) (lf 5301723143) (lf 5301723143)) (node (lf 91276186993368266130636814) (lf 112160789856286) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285802504266) (lf 950367286265937982) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789388489) (lf 7674638259462424887334) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1253401) (lf 3457359) (lf 1253401) (lf 1253401)) (node (lf 33538661834773) (lf 15033794656) (lf 33538661834773) (lf 33538661834773)) (node (lf 132506252353741) (lf 9002803816279254106120) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191861423) (lf 1098975073886732336) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 88255274414891845003001860) (lf 3539325) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138001394393267) (lf 112163608428616) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843417) (lf 8560136005003482988558) (lf 1843417) (lf 1843417)) (node (lf 9445818464107209818288) (lf 1153035862406725688) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 11208302727) (lf 140204578824383) (lf 11208302727) (lf 11208302727)) (node (lf 129205167038635) (lf 756688308603781144) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 1004407181648838694) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 801730897383931940) (lf 7047258181) (lf 7047258181))) (node (node (lf 927837191354310794) (lf 3408175) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015105904783) (lf 7379481348182792060968) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132676) (lf 6936615357632695353352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 8781496947082539794470) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080595987) (lf 3490139) (lf 2080595987) (lf 2080595987)) (node (lf 1499191) (lf 131953073193006) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1152996279987929096) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202605) (lf 8560172052492199690288) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 100617059377319) (lf 1008913530189774888) (lf 100617059377319) (lf 100617059377319)) (node (lf 173726931304500) (lf 13825441870) (lf 173726931304500) (lf 173726931304500)) (node (lf 1826971) (lf 6567779561946705330196) (lf 1826971) (lf 1826971)) (node (lf 13724904574675183108148) (lf 9445615774628938547260) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884139) (lf 112160387203096) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912455614601) (lf 122607358115888) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 7010609514903689986084) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 3522871) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 112161460944936) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 6936714436824497684488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307900154029) (lf 8707664936990316838954) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1548437) (lf 3309929) (lf 1548437) (lf 1548437)) (node (lf 100617327796375) (lf 16107044916) (lf 100617327796375) (lf 100617327796375)) (node (lf 680007) (lf 9002947931467330224136) (lf 680007) (lf 680007)) (node (lf 70926084153393) (lf 855781789896474674) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 31338833174565) (lf 10939760692) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216672799) (lf 8855446071655795523656) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843421) (lf 9445525680646158417940) (lf 1843421) (lf 1843421)) (node (lf 17249001717) (lf 7674728344649111994430) (lf 17249001717) (lf 17249001717)))))))
set_option maxRecDepth 524288 in
private def p40380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x355419a897d07c5436e86d88c2a1c7358c825c17f19dd220e44188c687c706b419c833b19de35fc025867f039d09a6215806709f21a64231410f81fa34e40d6810f19de012c08090e32096073c31e86750cf619fc82383311af235ec6bf877507c60a5c873826b04d2029c6b782a719c10f8e0fd830311ce23a443f888111a2243c8748d270776358c41c83e2a1d31b5412750e39aaa43a40878cef035a438c82387cf1afe0d3487650e38522438a877c70921d71b7436f85eca1c7438c69380fd21ce4364468887f11ce43a487590ed87d2358a875cd7b03f603f469c834d1afe0c0c3ba87791af220146c050e79a4e439c69c50e9821e33bc08081ad218635fc6aa834d12f9439e853829b06f235ba871c10f19de04040d682771ac6438c2b6d0c30ad9438e13b8d63038a0f041e683cb04ba097c87187cf0ad9439646189af11cd438e6b181ef0adb35fc1a68d5483df06b482381010096308c61281ef085a17b42b687e683df195c01681ef0cae00b43fe813b071d43861a58d54a1bf220c4bd86a8a16b06b485a50dd835a19fc3e781cf002a0cba86dc87f166325dc354410f821e2cc46aa50d9849e435636a90d3852235ea598c34b12fb0a3c6b1410f9aaa0d4c4be40fd835a0a146aa8b3119de03f41a9810ea19b2314842c9b111a503f607e8229165d40f611481ad058a40f40e586390c76433281ec011002607d4321826a965f0a144d4c1ad008e071a087cd7f0cfe043a4d2c1ad0026073a4becd7f124719fc18748858fbe24323f0c1ad039d0e7e827810c81fb03f46bf867f050a0c3e0d6810f808e073a07ecd17050a06b408780fd1af208dc86a40fd850a03f46a3835f1aaa0d946b7839f1ac6069c343820d061e20e44198d7b1b0219ec3d6870b0da21b6c3708d7d1a4e0ac43f08ce1012e22b4462888111a609423f0c2d306250e7e0d6903c861f0a146aa865d166233bc1068687073e1ab4232897d0fc226a444289230fb2308c4d2830f134f10a40278681089526965988cef096226946ba8427007210e24d2cb31184610a40278681089a18042dc857492fb156c2af8d75114710a4027868108990e7e142865d166233bc0d689791102269c3f0855f1349043e68b8b3119de043c0fd82371af2197434388a30ab6157c6ba8429009e1a0422684650d5a25f44428905073d228e14281ad114626966ba804f2109228e21788a2873f0e7c6aa48a3850a1f645988c23061f434c597410f966233bc1428d55217a35d421386690072157c86c8d790d0e08344d287e1021e230c43f891d12ee10e435484b10eb61bc43868d7a821f35541068687034e33bc0eb849f052e002c187875b0d5225e444088a3209e043a4d2c20d0d0e069c4d289a710fe2204461897903ae1aa414b875b061d436614290d7835a435633a81c8a1a7180c2bb47df935e234207ec1a7166233bc1428d5501fa1f1c1b1831f11de21fc4d290d3217a35d4334855f0fbd434e6aa8363034e1f1c5988cef01fa0c7c477887f120207ec1cfd04f073d2cc614281ad00962cc46bd867b039d433e46289b111e12cc602582851aaa06b40e7867f1afe2cc41a690cea1a316ec0ac4b319afe05fc6b188391661433e0bf8d62a19b07d400d826aa197007422d81210b8a1272864c5b7218f180c2ba50c593562482861c7cf066143061638266a17f06b40e350bd835a013c34081caa177261c85cc9ab117542de3338037038142d66aa834b06720d4c6b18d471afe0eec859c67f0f9e0cc400a81cea163040419850af8dee42b646889af130540f61db832b065a005431e81cea06f1a143544bfd8bf616d4311471185261c36386863b0e2122b60d48057055e0762070c9c31159037e06f801b01c12fde81e8bf717f614345fe4bf78a4a14645fb5033a06640da821c1b302d205b4198503d8a56147c2898c02a06740f4819875f207540de81e90369bd3410c6f483591d09410e1ab835b1c3d410602a868703b140f681e87710eba410a81ed03d0eca4102855c0a90bd942a605386e104dd429e68b8d390532349a852c7b70629428e17f8b40a143183c2a985b50b49427e10481fd1a09427630785bf10f6189284dc60f0a62129c27e509982ce0642837c61120dd425e24484790b494256373875284d306cc1e083310c9609a2849d0830e9d42461eb908f9052209c32b508da0be0664845c1710059127e34381da8933127c2c68498a11310a42b7867d089d421e0d690858d02073a841c6e50dc617b2840c4ab0bda1b8c281507f8b8a055a83ec16902d600b283dc5c502b141e64b286b1936e251a357c6b10c561aba83bc9b712c941d625184baa0e712b42815071835a06bc12149418c26169442a85ec9117222c4a04b51881e102c5a8506f88ae1402836c4570c1e14d427e506b904a219a834c4a709bd419e41287d5066141966878d31041a34ea3abc6e704dd1d563ab86430ea90f462e3815882b7099c135816d0dd21bac2f6415182b616440a843cf87a217ac1e750638daa1bd2830c6850dae1cb282fc13302de066282ec7410e86037282dc2e903f141660b98192a0af0494085814ca0ab167c2c780870935414e3b387611fd541460b38192a09f33bc0a28d54a09b35f46bd87631a71027e04f80a30bd9412e327863b0096073a824c1a9056a0ea4127504782020cba822c1a50379) (q (ReplayFast.packedGroup 6 0x45c61398d26a2bf029c8af516f918623448a7516d81fa340c0d29049049a35f404b82d719c145ae31881dca2d3028405c51678fbe22da8b2c1b30f9e0cba8b1c1b30faa0cba8b0c9611249457e164826aa28f1c2431c86770ea235fc42e9146a2bb19bc384515b84ee22da8acc0fd1a06069414b82d5224e093a8abc4cb09ba17b28aac2031a2d45161ab9144a2a713242f6515180ae07728a7c2ad0752093c1268631001207728a6c6d50df1452e139826ca23f1d7488f514988b600b28a3c8331b0145166b1835b2095450e3a9818709c203228a0c847083d44fe0d986430c9607e489ec01d066544ee6be8d6f20931b5c82451399172262c18150d383660a5c86991378036008c0fc86450665434e14b81b3226e07e400e806506663384325829d21a544de14b86430d3609bc6be829f1a4d44d608081b301fa340c0d2904706620d7c1d283bb03aa349c899c8c5210a0932227c0fd1a0600dc825402f8cee03f4681802f007600dc6ba8cef085215bc2275121834a19ac1ab81baa23f1b4c37a50fd91a2230c127824d0c6200240ec50d9917626ac48883dea1a709bc69350b3850209b284bc75b0e1124060ff8d54910316dc2d2487f9a7208446aa456d8ce21b3a1bfc695035e03f468181a5184630940e081b90cb2199c335866d03f635ec6bf8d750f9e10a432b86fd0d9e200484b837f00d207da125c06b03ed073e34f85a483870134844410f8f9e411a07ec0fd1a7243f40fd91211a4e06a40e7822d1af2447c08781c31ac6092c6b783a921b2234443f88e706061dd4869424b81fa34e487e81cf0386358c087911f045a35e48908d27035207ec0d682911af61b543ba865b21660c0c41c88e71afe21fc468890121b2351c1d283790f9e0cb20e1c28f223d043e88f91211a4e03f412590e71a8e15b408781c316e1205e04e80d8838743f40e7824b03ca079c07e912121ce349c69c829d19c2447c0e181c5021e06b44f9828f013a2204848480f901e163c40b513191d625ee4d5897a8497073c8908d2701fa34e40d6824aa25f05dc440c1750059092e14f829d1afa338434d806520b5073e89080fd214e345c69381a921fa07ec6aa82450cea073c1258d4706c6075c462888111a60c3c480d1211a4e06a42b690d8849743f40fd8d551a2e092c6b78365021e03f48908d270352429c0e781d71202230a125c24b223d43560d488c311a207645a6c00904a1092e0e7912101fa429c68b8d27035243f40fd824b1afa1b5c86a81d900120944468887f11ce448487e80fd214e07ec5a68d38a1ab43f40fd80fd1a72230c43f88e7169b0a448268302849743f40e780fd2242429c68b8d27035207ec125835f03ae231444088d32262338404b90d4849703f489090a71a4e06a489790d92266092c5a65133a24203f48538d27035244bc86ad0d504a144be87e80fd039e44848538d171a4e07ec08788d311022314456912f19c12d368908d270352043c0d690d904a20e9404b832d19c21f3c147829105d635fc6b18d7b10722d320e7cd551a2e073c1b28d6f0d1235f489080fd214e043c69c912f2205073e87e81cf1a2e1a246be80fd2242429c69381a903f644cc004809703aa3384462828f1102358c46990d9075244c46b75133a1fa18c46aa912101fa429c69381a903f6043c128890111a144c689080fd214e043c897c2eb1695073e02381ce920321fc480839ca25b066c1cd41cf81fa43f40d682450cea073a895cd7d05d63382894c8d5110622b2893c6d71af944961548302a2471b84385512184f2447e0878b2ca1c31a3c3cc90e0a23b069c1b1831ca21f0a5c88680571ade443c0ec511b8f9e35fa88cc67b0e15445e37381ad014e0b8c13c826aa22b26ac4885113831e0362888c1a7052e075c0ec836b00ae35bc16f8ce0a21f1a241708d7ca21b0a5c0d3836503ae075434480571afa0b8c670510b8d0a44263b486a8a20f1ba42f651059356261a881c0eb19c14406214844f89b6113a334c4270cd2157c21c44d789ae131c2f650fd808e43f2477c9af11dd22ae1d483de911b223445550ff90ba107a0e6c1ad0cea073287ec1c71ac643c46bf810f035a073433d8d7b10722e0287dc67b21f306b40e650f791a221fc48683dea1eb10a422750ed80d61692870c85d0ea142d634786cea1671bd4181898b1309071e0d68047051e071a4d4c06503e9262e4d888e892fb35f467080a70ead22260f881f30036190c13743e38d2a35e21e5c67f039306b40e441ef835a43b2087c1ef021e0e940d683cb1aaa0f8c6a3897d1afe0d4c444497d835a42ca444ccef009604040e7863d0661198e08090c28797198c6a383cb12f9198e13c8d2703de043c2b6c3ad12f90f36444898a87970f2c08090e119dd0f2e0f7810f074a06b42b64277935e230a0f7c1ad035206ac6938d470cc635544d481c504ee358c1a5834d19de35fc08090c30f9e097412f83c1079a0f2c0f749a99aaa06ac6a381a91a4e06b485a8cef009604040e7863d0cfe0cc46bf83bb069a358a331c1a91a4e09e44d4410f821e06b4331867b05220722331c10f035a43b408790f11afe26a413c8d271af6198c07e8d39035a18f433a8d790eea0a3c6b1834106b220e46a38cef20c6411c4c190e710fe234486c50f3835a013c34081cca1e306b433f90ed808e0732087c10f1a8e) (ReplayFast.packedGroup 6 0x455c8a350f79aaa03f468181051a7208443ad87910d5235e2873c10501fa340c69381b3034a094c1278097214e439c87b51678eca1aa2055c0ab0bd9450e3348d74a18302848605137836644da89dc297058a45b46935115a22a22ea844c5c30b49135e33686671aea35ec02684d72111438e07e8d03034a43840dc844f1ac5041607e8d03020a3554596834f0692438a88dc1b302020cc4325870aa1ef1a6c67090d580ca07e2486c13107a1198e2e387ef10250f8e6aa80fd07c6340a082c28902090f8e1a7835119de0cac6bf4105820a45c2195c1b30cc5043e36b90d4820b358c6aa80fd1a060d240878d1703fe438445c89b11206041409f83a2821f355407e8d031ac60d240d981a50656043c10c8d790d2a0dfc8c18ce11ade025c15983a9049a23444d7890d07c20a346bd8835107236041cfc8051afd043e6aa80fd1a060d24082813f21c222dc45c89af13622344481810f073e0b34168913a873f06cc07e8d03034a0f8c0f9801d00ca191434d833319c235f41d280970dae0adc12a432b9aaa03f46818d63069206940fd830521c222dc4d788d106561a6c1cf88ab9afa3384449c6d7056e025c128432b820a04fc6b181fb1aaa03f4681834921c222e44d88903021e22dc4d7889311a20c2c18281b3034a30940fc801d00a201940358ce1012e0cac6b788ab056e35f48c483a504a61b4436a87531af613f4253911a9157025c07e8d03034a093412883a50da21b5c20e91431af90cae04b83ed056643da087cd5501fa340c1a4835f073504160d9810f1a2e041403282cf065609cc6938d5501fa340c1448d630692438445d89ab12220e7c0fc8379115635ba1cfc06507c60cac6aa80fd1a060d2487088bd1326229445b89af11a2191432381e70d3635f436b9185036603f468181a506660e941298095001a00b4022839e87c70cac6aa80fd1a060d2487088b7135e23440d981f503e21a6c1bc913a86ff0b3c34a823113510cae6aa81b301fa340c0fd821907c607d2082c10f1a2e04141398d2703663094670837f052e0acc15b8d6f1afa0de434d918303f207ec1858231003a01ac3a887531af213f442e84a722ce358c1db832aa2cf360488d8d7b106a44d63b88bf0a237355407e8d030692438445d89ab1222451c1f3437f84e6349c04b810f1a2e04146aa81b301fa340c0d282891ac60d241bf90f7059a0de487088b7135e23444498251049a1b5436b83a51af635f43cb869b0ea607e427080510192061c20e50e181fa340c0d290e0a1ef03f468181a51ade0ea412688d5135622ec0dd8667051a35ea1bfcd5501fa340c1448d630692043c68b810504e6349c0d981a503f608646bc8695230635bc1d4824d11aa23444d589af117624341bf83e100760a346ba8d7b085219cc41c911b0cad043e1398d271aaa03f468181ff21ee043c6708097055e015c89e834f06a20d246778d7f1ac61f3c89a513d80ae0abc0d2913d03b218ac31881bb22ce453a89ec1a5118623144d789b1116e234c0dd862d229d43de07e8d0303fe06946b783650512358c1a4916f135e22dc870c1bb224206e43338d7f005e35ea087cd5501fa340c0ff810f0512355407e8d03034a358c1a4828d1af6199c0dd88b91362240c87b410f85a6074408280fd021e44f46be90e10486460289ec2731a4e0ac45348d55072a2d2a827c0630b49043e6c082d306be44f46aa80fd1a0607fc08282731a4e06cc8c38395209e462c1d283b71ac646340878d7ea31b448441988bd07c2244e4c98912a31704048c4c1b30655461e6aa82d301fa340c0ff81d1184630945348a5505620c2c1218d7d150e1a3c3a8875310c2217c27b84f90bda4564524818f0b4a16fc5428875151145660cf85ff150944f61e1818d083943de1ce8d54a1630e7445c89b1120504166aa80fd1a060a341448d7b1ac643dc68b81ff020a0d7c07e8d03034a199c6aa8349037622ec4d5891121620e9489e50b18c9642c28a7c097055e0942858c0fd1a0606943338d55069206ec45c89b1120606cc1cd90b1209d04161398d270da243dc68b8d5501fa340c0ff81a5051a35ec33382891ac60d240dd88b7135e43546be88c311a2453c6b788bb1356244432581b3184a4564182913d074a0ccc20e841f00460414081905d032144f66aa80fd1a060d241ef505d8c9606cc209913d20b9435615890d4a2b303f468181a51aaa358c333834903fe06ec45e8993114a1b4432581b322b20e94199918581f604041cf50d58d1243521cfc0fd1a0633bc01b8d5506920e7a8acc0fd1a0606946aa8d630cce0d240ff81bb116e26bc46188d1229e35bc45d89ab1222093c8ac82b11afa46046c0883507c146063d08314a29f0d948a750f79aaa03f468182891ac60d241468d7b0cce1b4432182731a4e06948c081c10376000c0fd91831ade0ea487b8252a30706cc166837903e546061448d630da203f468181a5116e26bc468918304a60e948c05183917226c44818d5501fa340c1448d630692190c0d9809719c2019416781f503f207ec1af839ca3031b4407e8d03034a094c12883a9052e35bc1bc913e86ff355407e8d03034a07040dc866103fe35e41bf8d16a2ff17ec2ba517d8fe645ee2e186cd102545e64028d78a2ef0e042d25175834a07fc15d81d6a2e703f468182c5058e345c6b781ff2219))) (q (ReplayFast.packedGroup 6 0xa5c0828d4701fa340c0d28631080a345c1b5827f1afa0b2c16b8d2719c20ecc02b80972266077213fc1051a8e043c6b786d70da6349c6bd828b074a0e9c13f8d6285170a5c07e8d03034a101468b8631020a351c0878d6f06d61b5c69382c919c2015c0ee88c5136223c431a828a880b0b1416891271a4d00be0878d6f020a351c0178405093f0d846aa4405821e35bc14b81051a8e03f468181a5080a35f416582d105ae349c68b8ce10766015c04b825511aa26ac463890103a91016319810f1ade0a5c0828d4701fa340c0d286891a2e0b141678d2719c20ecc04b825511aa26ac479828b873e0c72017c02f1af610141458d7c880b043c6b78297020a351c07e8d03034a0b2c16882d71a4e345c670840506d6015c46a888303b90a2e0178d7b021e35bc14b81051a8e03f4681828b136222e446984051a4e0b1468b8d55020a351c07e8d03066e07fc8714405834a0ecc87443e3821e35bc14b81051a8e0d848b98d2707661012145c02f1af6043c6b78297131e0a2c6c088490ebe1caa145d17912f200bc6bd875d01fa340c46886a8805f043c6b78297020a351c07e8d03034a00bc33b87111af2135c6b1828b093e349c1d9887f1a2e0b3c670809704aa23544d588bb07c6234610c8d54915721243b2872a87c704146a380fd1a0606941f1487f821e35bc0828d470e2235e401784d71ac60a5c07e8d03034a0dac10181d7118626bc45b83e387c606fa24fc10f1ade0a5c0828d4701fa340c0d282c9058a0b2c3708ce11a2e35f4385805706d6080c3ad87ad093e36044638849135626443954711805e101c6b184d7820a351c07e8d03067a043c6b783a7052e06940e088b7135e230c468824f2276349c68b82c906d64544670440785161ea433b870b0dba1c346118c2502fa455a1ddc1dd00120952087c10f01fa340c1dd82cd1202345a1ddc10f01fa21fc681410f820a351c07e8d03034a043c68b82d905ce0b946938d7d19c2224c46a89ab11760eea087c10f080e358a087c1051a8e03f4681833d021d101e0828d4701fa340c08783e38686412a087c3e31a4e03f468190e3227a22dc67089af05d6043c6be43e3820a351c1708d7d0d12444446189af116e04146a380fd1a060eee871839f866e355213fc27f07d5041607e8d03034a35540828d3904220e7c1f18911116e26bc46184071a2e0eec26b8d6f0e22349c16f910f19c11c4626b8d6f0776101c68b839f07c6244445b89af1aaa03f468181051a720844087913d2255135e1dd8297080e345c1cf83e3122222dc4d788d11186355407e8d03020a34e410881a506ca44340eb81d51a4e18c45a643bb9aaa03f468181051a720844203823d0776429c1cf83e315b10eee26b8ce1080e345c1cf83e3122222dc4d7898d1186355407e8d03020a34e410881b3034a0eec05390a91ade09bc3ab904d0da235f4152868903ae1cac1af914089af101c68b839f07c6244445b89af1186355407e8d03020a34e410881b3034a0a8c89e80571a4e07643448d7d01421d5a203c39f07c6244445c89b112f222dc4d788d1020a34e40d980fd1a06069461284071ade0de48698711227e44dc26b826f19c2349c04b889304a235f431686310daa1a6c6bd81f903e643dc03582470ea619bc27e84a70e111c462038d6f073e0f8c48888b7135e234407e8d03034a0b6417382e51156349a26bc065077e091c0f844079aaa03f468181051a7208441cf840706be434c1f181b309ae2b6412383bf2205135e0828d39073e101c1af90d31aaa0f8c07e8d030422069448888b7117222fc4d789b112c22344474892506061d6c26b8d2712fa33841748d7d209a1b5c82487690eda09446b18d791b02000c149866f100a35fc388911b0962136c8a18cee92fb04140758d3889af0e7c08281b305ba4134227c6e1014242ca203cd55020a34e41cf83e301fa340c10890b112210eee1dd80a1073e0f8c6aa80fd1a06041469c821103661d5c13786e1209a44e448843c5931622e21ddc39f020a34e40d982a9054e25f21cfcd5501fa340c1d2839f1a4e0eec6b1834921b20f121e1c3650d1245d21dfc69521a90e7e6aa81051a720f0c6b783a501fa340c10881b3034a0a6c1cf83bf1ac60f1445b88b9135e26c4468891521fa23a4126824f1a2e0c0c04a80970da21a6c3ad8ce105d201943a8905b01b2211c1af8187080d0efe1e18d6f020a34e414d80fd1a0635541d28211034a308c61283bf077a113c48888b7117226bc4d888d111d243a41818d7b0eb6455c388444f820a34e407e8d031aaa08440d28c23184a0d3c1a88cef1afe113c26b81bd116e26bc46890e9049e35ec3689157052619dc38744d781fa340c6118c2509ad0e7e1e18d6f020a34e414d80fd1a0635541d28211034a35f436b824f11aa234c4d589b1117623a418187690eda35e46c0891106a20e7a488cd5501fa340c0828d390422438a1e2cd5501fa340c0828d3904220d2487043c3874a355407e8d03020a34e410881a507820edc1e283c31a4e358c1a490e1116e26bc46889111afa0a7c36b824e9223355407e8d03020a34e41088d630692349c87088b7135e0694488829705ce43f468b49119aaa03f46818d630692041469c8d270422438445d89ab12220f8445c89b112f222dc4d788d11846309487386d10c5a18c436a8d7b21ee) (q (ReplayFast.packedGroup 6 0x184c43248698c2621a28c7c5bd231d0e262058388a0971fd4825444f8362113a1bfc1af06fd40f6138903ca0bf185482f5151805a24440958152920324048d946258bfe183c2de862492032404533c86d11e924062ff909d0b7e17fc3078a6515ae278c5a0831700e20c0453388790336188c5578901166e02448a886a518260e5c69d8b33100604e484c85a500ce13c43498462920317fc307862316862d145a0918f232214d459c870d0de23cf47b983970eaa2ccc20a890094cf299456b80710b7e183c53386211a823d042488397236e20528ddc167237304e420a81998c2a06628dbc7f31665414630a9050a36b11642d251b3967e068453251b1894612e2047c03f011e46be00e8120a35b1b1c40651ab82e6103c0cac6150329469e30991a6a35300f404451a78272106482851a58b4605528d1c61108ae16928d0c35306b639ba8cfc4810b49467620581390715463e307918ea323183c38987191676115c29a84fb0baa188a882c60f0b8621ec8c84921a20a24824cdc879168924b64cd892c926f25b449b519b929a26f2464c45320ea11c44648930a33319d436751978262055a8cac1d31dc5464e3ee8b2c88df234423751918a8218a28c7c5fd0a76188a4e0c9ad125926ae4e1860b13822132479c9ab11e5463640f860b07e61fac42651878fe620528c2c5590b490c7630a84190639460e49c89288ac7153c2b151818c1e18928bfc45308e5266e4d6899aa2f3205434985a4a2eb1fbc40848878fde2d12007c00f12c2221a8b9c66f0cad0dae309836aa2e3088c685516f8b42054a4a6c96d1299227e48d889e94cf2b5c0488a671a8145b66c28d070406346a49cc9c3127145ae347874ea2a32b5c0488d3114cf01c403a8a66931706c44c5512d87fa44b28a3c949132d450e406904b0e210dde2be857b06ed26764cf899ca28316442d18810a2771fc4359880ca267169440686c708c5101e2098613080d34d669a8ebd0402394a82cc61520b14196760822320c9239648d88e4a25b074c1bb512b8a6e41ba471c9c9133e238a1c4c615027205cc0cc4387870e168c1c4512787ba20fa891c11b026216ec0aa48bb8c2a22ea1b5c40d06d5446e27980dea193154c8644909936e2422888c54f08621582887c81b1249443601e80b8928f180c4a351038e8643da87ec45312a3270c4a88586a1ef1fd43fc8656a18f154c86350e7939224fe4cf893ea1c718542099058a1c301840464917a11e245a611c60b0802308a86ac5af0a4e186a869c5570bd9245e20483d307aa0c9448b50cf813e00b2859c0cb005923d630785bf11e942c62c08472a153154c8bf48b3923622ca853c3571cd941de1ba88fb935a23ea453c9ad114d41b63f887ed0cad413641188210cad412e2ab88210fad35f633786ce9adf0adc7a645758aa615d268bc66f0e1515c62a9857092d725b44b54cef8c26106c39e88688127116c2d240918122004404947118d7a1c42670c7430e92195a612c72f0e6a195a611c71b109d2ff61ca83748d3f171c34f4b4d8b8e055256cc5ff030923fe48d88fe936b170c363881493171b84135497d92c625264e189c0928f046c0c249258c161fac1ff884c922f099432b49158d8e1f02488c119022a00b2480c13920a123d62ff862491e326dc4da48d7929220fc4d689b886bb0c641ae48d388ea23464a388c9936e24aa463c5c710fd230e4d689489177102c09c9058915326d44db89c490ff04b40aa47c7a0ee26d2388c7ef0c261acc32b88230e5e218a34fc13102a9135e2a987e52106195a24fc81b107d101e0969058880b183c5fe44038b7220420dec03b03790f8e2db86030ae50eee256906c873f1b9c3a8436b904a0c763fd886485171974354424b835e1a7c12541cf8fe2073a087c64f0c86017c0fa402f92da22a2002c27f005e001469c810f1ade0a5c0828d4701fa340c6aa83610422438c45b88b9135e26c448a8903225a100a13fc1051a8e03f41cf8d0284fb23bc45b41b78c5618b4395402f821e35bc0828d470766349c1d38d63074a09f41f54005821e35bc14b81051a8e03f468181a5005e35fc1a2866b0f8e06dc1d98d2705920b141658ce11a2e35f402b836b0d12077446188c5135e26c445b88f1063e001448081be836f04146a3802f1afe1f1c07e8d03068a043c6b78297034a06dc693827f1a2e0b3c2028ce1012e095446a89ab11e6127c18e427f836e349c0828d47005e35fc3e380fd1a060d140878d6f052e06941b5831d11ea264c46488d704fe338416b8d7d0dae1a241dd427f812e015c8b58254836f04146a3802f1afe1f1c07e8d03068a043c6b78297034a0b2416282cb19c2345c6be836b00ae1a2418e90cf03b900be07e8d0304fe00bc32c86670cc235ec6bc87a9036e09d489141b784fe00bc0878d6f052e04146a380fd1a06349c1d9828b19c20b3c68b83e306d623544d581b687c7043c6b781051a8e0ecc07e8d0304fe00bc3308d790cce35ec14b916d080e358a0dbc62f0c56069446388f303ae06dc18e428b821e35bc0828d471a4e0ecc1458d7d01fa340c13f802f0cc235e414b81a5012e095446a88d3100a26ac4d88d551b02231c48b884907c50a2e13f802f0c56043c6b78297020a351c07e8d03034a0b2c16882d71a4e345c67083b306d6015c04b81dd219a095213fc10f1ade) (ReplayFast.packedGroup 6 0x213a017ca6503422cfc2ff922d167a16d48c089010ffe1f943ec8b4310f22d1440d8b2d13762cdc039886d080a2d040cd8aaf12aa2ce42a286f1107626f4017917d021246445998139214213c484c5191824a0e540a6517d8ae62cd6024844a92ab206c2ff85b5230221b420281670a622cec8c8842f0ae6047c08b8955107e45f44d94955880a154c0b385ff0c1e27844f183dd166a02c4262802d0bda04dc8478461214124065a18a6503422cfc2ff922d167a16d48c08879168a206c4dd8b3700e621b42028b4103362abc0b389010aea15c408f842f23222cec2988b39242a1bc491385f912a9489e49589c508e21604913884ca323114c238892922fb24e44a4922e937729940d08b3f1682463c3868a6503422cfc8c78b39080a14d459d84a316861bc42fc85ff0b6a460443685530c1e240443c8b45165a206c8c889bb107621043ec834106ae15d42b8917d023e268c05c8e67013e48ce3ea9046a45b29940d08b3f0b7e48b459b8b430bee2d04532819b155e059c0d08b3f0bfe188c8c0886d165a1f7490d8945118624e44a489b91336206c917883b16761bc42988b38a463466c41d522f88a61c64275884f01760fb40ca495592621302305c60b024a1fac4aa89cb109548b65a08a6503422cfc8c78b390bfe16f431185351676128c8c0886d16861bc42fb8879168a206c8c889bb232620ea4ddc9b3137624e44ce84e901d61e2a911c5050a5a14ac59f9223166d48ae0699098a453027405c522790260fb42d18192a44b0fb40c952238bfe16f431152218272426290fc4bf243b173c41d521b8bee042c3ee8564a433010c04552178ff6106443552158d9a1b14225521380b6022a908c413241f2094432409380c6024a906c4d50171482e38d884ea413126c903c59f102948162e7884a84c7098c1ea5203813e02e282ec5b520b9480632b91ff89561cc427d51fd8da6196c35591fb8dee47e64b98978a3ef05cc0cc51f588ea23442b051f3807a02e400d808a89ef420c27b84aea3e302c401651c188a2115c8e051ef88a6139a8e0d1c1167547b60218448a3d7106c20a840f168a2ccc8c68b34a3d319dc40951e78cee1c2a8f2c4a90bd9478e2df887b0c5104d609d8134a3c341e42b051df8862158c25c91dd926a252a8edc4eb21ce213a8ecc5630d622594303446f8bea10c423785629117222c4d051d7826600b28eac81b1099474e0c88173083d4746378878aa39f164484c51cd8d46204a8e5c67d0895472625384faa38f1c7427551c58b7e470e2ff8622a383128c27351bf8cc241128d0c133020d257e8c98564801f003c4af51598ce6112a8a7c4a309c9452e0e7912d8fe607e288fc71b07fa2142874c1df070d432e3668498a1831fcc40950b788ae125284fc03f008615ca846c13b210f01842d24445888a15c2840c6770cf220342cf8494a0bb17ec3104135826a00b282dc4b909ca415e49c892e89af1f8c26b5041883241724e1c011219526de30a908c82b706c40ad49b18fd644b2388c8770e2122ae34288aa935f066c8ac49ad8c2242024d1c047210d267e2d69056932b0d648d041bd8cda06f2444c1b11111264e32d911e931b09cc86049858362452a4c0c1a7229d25d6103909e92db083c820491b835243a230dc1a5216d07560d381d4863f06bc82d41ab83560c7a190c1ab064107660d381d883bb069c0ee41d7834e075a128c1a904a109360d4824c84a706a4129424f8352093a12ac1a904a910d62138434886f109c21b4439884e10e20ddc1a5037507060d281c089cf182427345658a9e15922b0c54f0ac1159e2a785668c0f181c30d484d8c1621320c5c60d0315213e305884e9097182c42548538c16214a275c60909d5139630484e489d3182427441bf834a06fa0dcc1a50371242e48d890a92b325b44ac495592da25524aec9b112b9247e4d8891e921f26c448748b9936222e24b9c9b1130924d64cf8934913b267c44e48cf933e233a3e4c9ad0f91161e4d6858692a726dc4a94931936e24c24abc9c312ad241e4e1890691bb270c46e4919923226524b0c9191301249e48c8926912b258444a489192c22242482c993120922964c988a48c6f26bc31b4971935e26323e4c9a30f9118de4b8863692bf25d431b495d92e618da2e8c95d0ba1256e4ad85d092b3257c2e8495792ae17424a9c9590ba1161e4a9858692ab25542c351bd8d0e076e0d381daa1ab181c86a51b782ce46ce096819290a3182c428515f8b8e461a1f1c55307c519a601c8668877f06bc1df48938352224a861c1b122bd26a60d789a8a133185484c50738366430a835c61320d5419e30890729a8f06cc833475783621d5a223c429088d1136214844c8faf155c3eb41078ab2041a0e5c1ad039507de0d781f683f306bc0fc42678362099a313c60f0c4d188e30786228c43183c31041f5835e07d20f9c1af03e507c60d781f08aef154c2bb45738aa615ca257c42d095d11262148448889710a422544fd8c2213f2314c60f0c51118e215846284df06c4137426d836209b2135c1b104d513fe30884fe89f7184427d45018c221402281c6110a0521ae309886a90c7184c43148678c26219a681c0fd1a0504160828d46866306cc198433383660cca197c1b3065d0cb60d9832ca08f06cc82341978c2a065a0c8c6150321064e30a819290cb)))) (q (q (ReplayFast.packedGroup 6 0x1f9a932c01301151e3617f871b0f19498e053802ca4c31b342a551198dc2446292fc0a104d5491e29984fea453017c8d44b478a4614a45a3520b808643d28f7c42d0bd947ae39e906aa3271cec27d517d8fba2cea893c4311fa9428e347904ca0af168c0cc4f418d1e19c432b4b4587ee482a5a1d04d10c52d060f0823c967b19dc36d8656967720748934b39904a0f4a59bc6cd1029099613283d4965b084c7a049278382221e49388c08b9321b44af402f910e1724436802f165717044af4aaf8e8e1d0432b49bf8cf2112a2e4c02f0b92046c4df417182e203340c849bf805e221c2e489bf0bf617042b985750cfa2996202917d090e05424dfc02f110e17242fd85c1080a13442b945c9805e221c2e085c912bf17fc8c045c9805e26fc557812d16862cf44af8b390bea221c2e085ff2132188c05d850520ae042459687dd0b92159c2188b37220a14d443c8b4116762d143788a648b932cf45a1802f110e17044af89bf155e17fc3118b2d0fba14148db8b390bea25144a588c3129224d44ce89b923d62cac8518b370862464c2e450a3805e221c2e085ff0c46141488285351682428c59d86f10e3a1e2a82bc153007a48a24dfcb4312be2ce459e89bf021217d401788870b8217fc59686230fba141482b8b3b0a6a14e459b8b410b561bc42b291df1186173c4dc883aa0af00bc44385c10bfe188c3ee85f523de159c2b284310af2415c59b4a65903629944d9883aa3df128c01788870b8217fc3118505128a24e492386f11682150459b80c323dd491e4a58935005e221c2e085ff0c46141425f49bf96862cf44af8b390bea00bc44385c10bfe188c4df85790b562cdc29a9057167526fe01788870b8217fc311850516862cf459687dd12be2ce42fa89bf167614d429c8b37168210c437891c78ac2477426049bf910e17fc5a18b3d12be2ce42fa84a3137d415e2518505110e15045a080c30de2139c599d057097d26fe01788870b82188c282909d0d3e21e45a08b33168a1bc488784bf126e272a4cdc81d12ad257e443918f166e2cf42d58b430bee26fc084895f155e2cb43ee8565128a24e44a4802f025a221c8c78b370b8217f431185311676114c29f8b410a0a46dc84c91eb0176471c595495f937e2cf45a18887005e17042fe86230a622cec06185f7231e2cdc29f8b410b5614144af894514ca266a4dfcb3d1686221c8c78b37005e17042fe86230a622cec22986090b56153c05889bf155e04b48db81672132054c0c2805b07d6103c06e49bf910e00bc34f887916662d14093910f0fd6161c4e3490b876a242c4df523990f245d259fc12f0119221e443802f0b76046c91c8b3ea48b2094435522d88ae13ea90ec07b025e054a8c9c6f1243a12e24f1c2e32129278603d812f2475221e5a1922d0212491c4369245110e2cdc59f8b3d0bde16a44388b450fde464c2b2894512722784431873b24be143c59d49e1805e278c4f085c710421c44926525f8e261cec39e8b3b1656114c06284eaa4bb0124224525b8b8e469492c522da48e21b49228887166e2cfc59e85ef0b5200bc5a18871168a1fbc8c99259245a2ce428d84310ac2251449c925b10c6175c2f5882507d6061292dc7130e762cec91bc453229d48b601785c713c2278c91680b5011a04bc02d9099246d49662e392578d9220528ecc5ef0b52146c21891d8a4ab1b2440752538332494606580d100590c7e032831ea48f221c59b8b3f0a52491c59f524f8c0a41f40c25247967a16a42f7860712ca1ac40cf9246a0d314cc834524d90ee492e3f78814a4931fbc431524596822cfc59e85ef110e2cdc5a1887521aa259435885a9248a491e557802f025a171c5a1895f02a949160cf8b3ea4870c943eb52418fd6475291fc6c50cad48f62189018a477171c0ab52238d0243d24e1c12d2131221e4f089e3005e2cfc91189c300fa2cf42f785a9168648ec4af89110d62259459f85ef0b5202c459c85230c0e21b44388887136948ee59f802f0b8a48e60cf887f155d47c62d18158a38324fc4b45133825a05624e1c02f0b8a2cf42f785a9168647c459c923912be2514358893912ca1b1c4e185050c0e21b4438819f168a2abc3f7812d2132203405d81c32382126a4e1cb39005e171459e85ef0b52278c363849d0932270c2d0859f0b26166422b845903862cec899850910da181a91cc02f0b8a054c0969236a3e300bc4f089e30a7a171491686c7022a04644e191f0a447488c59e5237833e2aba917c0cd01a62442911cb3f168214b42f785a9168621d4303896512de24c435888f1113e257c9178b390de2488c90f52358b9e12fa917c52d005e17144f089e3245a01bc041808700fa41f456b8301016203e4016819f017604ac0c88aaea45b054c05a80b1244f04bc8a8522588ae151a911d193168529964a4893910361c64425858109d5257e084895e9377017c11f49558b3e140a480c4190325234e2a985ed0ae6012426492028c1710c42fa88d30ac500be53281a1167e17fc01785052446189c2e4c87b168100be53281a1167e17fc01785a70b5a16cc3118b3d166e15044dd402f94ca068459f85ff213a48b459e89bb166e29940d08b3f0bfe16d48c0886d080a2d040cd8aaf02ce2d0c43c8b45103600bc2e485cb0bf22ce42988b3b08a61c64272860b127e2ccc4e48139244a) (q (ReplayFast.packedGroup 6 0x1040e5536384664e4299ec97112ed31fe44888be8bbf177c2ee927898834cf4309860f17da2fd44398bf0987f096c12c93a126c607da60ac69b03ed30366208c0d187e085c60a4c0d843a08446064c4198fe31041098c1ca747124404653a18c8e07b4016539f8d2a07da9cec05f00b60bc29cdc0af00594e66561843115794e563098615272a4d749cbd35715954e56309861515722e9c9c9c3f917294e4634a938f80be07da9c6c6d504a14e2e30a938b08020fdc55d538b8c26185456583f517754e2646083cd0de94e1e5b08bf50e4e2f7a9c2cbed2707067c5645381a15a224a442c88507c94dce34d81f298af01940f84c3988022eea607cc0f18ae30541008c3e981f303c0fe82071819303e607821318714cf69c0933d0c26183c9b9538190de4cf29bfc0c316b14df636986f6a6f70ffc5a7537989c641829bbcb5d10e22d8a622cc45190607f462d5375807e02329b9c87517dd4dc602f81f4a6df017c0f8536d8d2a07d257bc71b0e322b8a556cae70e4e2c6a550caa1155a0fec57b4aa188020ff4550536b818a03045535369a2b64d0a9b3c5af17854d962ef85dd0c261854210842504ae0f5a9b1c0210cad4d8657c86130c2a2a8c9afc3f916154d761ff83f315754d6e309861516a62ac41fc8b6281c70b6c071535980aa4cea9abc3f117754d5634d81f4a6a70d940eb53518566025c128534f80aa076a9a5c6110c2a4d2a9a6c4d5253d4d2e04e9326a6931b5c12852b58cc21da434292b503754d1e3b493458d0a1aaa9a1c057057a4cea99fc6d3267d4d0602f802ca67f1d7c41a86f4a67b184c3078bf317e221c45f5533b8d12076299cc75b26291bfe37f8656a66f2a8c0cf8b04a66b027406d53338c22184c373868f0eb14cc63cf8754a65f029c3ab532d960a2c042848afea6570764355932992c22332993c05b01b52aa69938aa90342291a993c19f03362972652c69b1351038e3088615014e019407145858b0a329463f82151881323e2e38814989b0d2c1a78e8a8b0b16146478219187d1616108821f18990dce1b98219042e35c21b9ce8f044634021b8c3730b0a0dc20a7c215043634c209ec14f02794c960199044a1871b8413a90c2a64742ec37b5321934e112c0218246a63f121c4d3531d8c5618c437b4e01a63a38041aa8e5ea63b0cfc19e8de0a6371c9c427531988a6143c2734f81833a2a0a1c1c5a310c6219434d82e7070607e2703ce071c2639cc1a18f809ccb0d3c19c8e4c9c0f4c64703834f1cc94c6619b83391bcd4c5e98b834f0672399a98bce7706863e0a98ac6db0e114c4e39b845d09f54c462468673008611328e3c5ab238d4c3e10a91bea61b19bc33b880ca61716bc2878606a61316bc5a2c5f30c0d145640f8b4489cb145438c9307109615ec2c0860723821392983c9c9139624fc4b584e50af2181a982c0a104dd4c0e0218673091a112a980c27b03914bfe08d8572a5fb4bf473a8e410416341297ed2fd03fe085c68c52fd9aae080476752ef933a25a2687cd0f042a08241108cf49a1f4bbc10d82031a1d4bbe9778cf8a5f71b9c92f52f98e76150c3e152f782020cca97ac20303754bce10182091ca14bc626a85469ca7080c1048e52a5df083c71b52ed846a42fa975d2eb25da39ac1a98ddea5db0d441a78e0aa5d73e1c700835b1cbd072633d81c8863f1a6c18f52e98bf616d48c04a918a4614b454852e790ce21a43fc904ca5cb17c430352e38be2148430352e181a6033401652df8a864b763e184f30f754b6e025804f0ae54b6631d8752a5af180c2b852d58b6e49c2969c5cf09c94b4619687d50fa62192859d2a9257e41440b38195023e04dc85952cf8bae17641ea52cd83c61a82965c4ad00594b2636f84aea58f16dc24e52c5808a01242b9523387aa48cc1e752c38cde0902845d2a9032e065409b908aa58343dc43452bf8c06414495481670b2204dc0ca8573013a01240164ad1808e2b4295ec81d107d4aee04e80dca5734134881c8652206219a95bc63d06594ad635592b392c22302958c1670c0a061226fc5e709bd4abe0b98194a55b16442d0849aa5571984822915b03b14aa60b7813303254a9e1a08374a54b221c21a51a182de4682951c16703094a86448897ea53f13cc2a3529d894613a294dc257079d4a662f3886682eb05d419751d7826e475a94bc03d242543f630490fca52b1cf43dd5293903a1bc4420529182d246228e3c5f50862471a947c959137923de411886a86bb23dc1ae413d81fe04f28d7c011235d4a36025928b8cfe1f82944c01300460482943c0bb0315477e02690f488df17d4251846f0ee2477a4bec85112fa181a942c5f50ac949ee247847d0b491a4634986910b4944562f78564a14f147430541a9835206f21f3c1bb222a0f9a605cc0b24f6429c7cb527b86820d147464c0b9d5a49ec7fe4ba98fd626ae4d5860695a319ec14887e0956b2ad40cd8a74956f2ea456883ff181529de53b819b156d158e2188562a507466c24f52818fa6411a93fc7cf208d49f6140898aa4f70cf47d2527984ae0f5293bc25f0cad49d6022812091ff23fc4e648f7929a23da939c07302990d761ee835ca0ef1fac83b89c6a4e3115c29b849ca4df021c098907a967305b459c43e38882047c1f1526d879a1bda935c73d10d126ae4d58962a4d31a540fc5267864a) (ReplayFast.packedGroup 6 0x19e422354cf88123e6a536c0c1018629b2a66c1df0481532e37584aea993143427354c79e6a09cc78151eb882247aa854c5b5215153162de84570a6a125a8a4c42b2291530e478883c9117149417f888aa98350240248496a97f16d4962947ea97b1fec20b886aa9771fec20b926aa97302bc09a54b78ff6218aa5ac42f0fb245b2a59c10b11ad52c640d881d1775500e2519402a95f0784120416b8eae172c0b585eca95b24fc2e854ab976a52a61fc8beea94f0fd45ae54a59f660d5473d4e019c0239bc7be83431c1d242e4858b3aa9475204a50c5e10a05527e0e781f6a8df18e4a3753dd8ca2193421693dc895b10b42568910a93b08f41df82469d43191c215864d085a3a82a4dc01101715266281879f09f9525e04e948e8977173c25d54958b8a0232a49c131071d524614292eca91f016c06c5223809e488aa46c6e104dd522e2248447134e010c339824692b7161c4ad5489809643e2a43c63b0c7a20aaa42c1010661520e22f85a4a90307c40f98069039d51fe2da90a923964f0aa3ec487213e112aa3dc1790bd9172e056826e8983116c44044bd897a172c2605479a8e219e42f688290e1145662429158a8ef05b441283d4a8eb13bc2f6547388b6126aa38c6790dbe1c22a37c6430e1151b640e88d6a8d720e481a54698b1e16441c554678f9a20aaa32c45b00fe126aa31c0c309cd518602d808899e305140a58cf0a8bf0514710545d83d20e3a98bc27322d1385633e8e09809243d26f5d3171c2a37ac19b8e08a8b70df41bd85a4a8b30a34386458b8b1617b2a2bc63d0c961c224cdc60d1335515625185090e4e4c1c42854538e4e031494e545184ba0f52a27c67f21f115de8648576a89b117c281544b8c0617b2a24c61108ae2202a23c0d50059510ea218246a88b1bf432b54439376022a97cd2f90f7529360d08a4ca717059c8288195013a4e2a912c49b244a1262a20c81b135550fe117943d80be02328f0c51b08624784303543b89fe140c22b854aa87319dca1bd31511ee1c222bbc9a70aed4fe62dd93f891171c74a19888b0f1550d6292871d2866222c8e854338e3a4a72a18c01100260362a17c949124948d64cb8999129224c442685cd8b9a48d2a16c117023e00b2a15c937134150a693a818499ab10444128f9a99a33244668876919a9509e564819b15113e6e0b683e924f13c560cd89d49dff3bfc78a8f9b075a3f3277fd4271e1a0e9c77f542787660ea47c854259502508e0cd8ac0a84310ac2aa85a4a83f0b44166886aa83b4bfc2dd91cb27f1489e2c89226a8370b1c162838ea83304ac08354178b12165c0aa51a58b1e4692a0ac1b3035e0e32a09c5950aae5046198838ca81f3d147a7855f1bf550367e68fc9096a3f2a8b7c58d22dd502e22d806ca813127424b867321e94fee30185bb27f5501e02d9405807a0232484c9c512120ed2a01c54f0bea254aa00c71927ff2144873929c9337058c4cd53fd825e01f40a953fba5fe4fe433e92c508954fe608d90c6a7ef103c82c53f58b7a14d431153f38272105482845638bea158a9c5c13701fe00b295ac2152569139643984e4a52717e494950a78b56429a27bc5d509ed182e2d5860aa10319bc840537b88024dea9add38b26b5053e10c814ea23f1fac88f52f582660642626c66125e91f261a98c4c8aa315443e4499f872a267a9f5c61327d54f162f793c4a77f19f49df5229845e48a21c1c069070504f602e813ca5db010497652398b7e48e2480c1391201486e2d6921a837b06940de498d836226329e1c5b527854b4e38c92d3109d4b2e28084ff08be4b2a293d0d50a4e25a44ce878ea7e31fe43fa904d184a219a440c55311014fbe2f684f7815213da82dc4a320b54fb60b98190a7d7155421585c727d31fbc2d253e7903e13929f2d3e527ce0d341ab8e76a7cf3ebc7fa83511d0d4f967e18ea906923fd246bc7dd11ae159290fc5f9243d4f8e2dc92d6a5ff180c97f53e1938a4f7e478849ea2db16d42fd85709a1f343c8b6820f0436390a9eec82b0bd94f5604393daa04740847b1876320453bbe9758e17066e37b2750c7510a05361611a81ca9a1f361477782011d4125d668793d512ea39041098d18a7b710a421585c509350f1e1e385eca7b3147c8e353d7a60a0a5261ac7fb18694bfe2dd92fea32710b42159192a7ab343c69d8e5704023b0286bc23721ad3e4e7c98875146a195a9e9c5b927a3180c2b953cf8b7215ca9e6c5c70aaa10ac3f98c3582621692619c139071d30be6178c35069230ca9e5c5c3166d3e4e51686569f0b1fcc4344e698e3639a47c28e79067a3ec27c2c337066a3a22734ce691f0a0d247c9517f943610c4512498581422612496c51122fe24b43c753c990ee49229e3d3150e121b7443153c58b52181a918c5f7246215928e8c52523a142de29b90b6a78717ec2b953c183be10241c753bf8ade11329dec411241d48fe35d923e908b1a3c3718656907b20f42e68844a777004400d80b8a7732c2c55183ff15e54406024867922014ede5e8851f17894ed639c87330cad4ece21181df07194bc6308860f25e14ec634a82290cea072c00881f4a75f067452a527d814249f29d6c1b303620f5a3ebc7d70cad4eae376865692db069c4b6427d84fa0c829d4c05f01114e9e95986a8a74b1a540f953a18d9221f29c8c6750472))) (q (ReplayFast.packedGroup 6 0x1c0432b55f58cde203aaf9c81b10de212a894c1390325216616b929f09e6187c95d87550a8a21640494635a2522602316c7ef10d10936126824f0006003413ec62d0c6a09f40e055f190ba0bac3aa55ef85b61a544d453ab8aaa155c2f085e3275554e6a9c8beb17de21bc5f653518daa4d42af6c4b508d210d2479c5c10c510c8646a90b911e60c82704c6731c114cfe333933eabd71b5412955e98d2a579e12581f700d2169299fd33f26d342ec0e051d3a6d206fa7cad1d3084939ae5e2851317b5382e00d801301190d1e1a38f952bce0d5c19e8e0a868f57a47358e8b068e3982735c33f06b239aaaf4cddf1bc60d046f655e79f2a380c1a28e229f2b0d6c1aa83431f29579600d80130111578e33381c1116e1f7c36a89809c5300ec01b8e28abc31d8c9be55df8ec24df201cc039006e00ec70d40399bc600e474055dda8c2016c8db80daabb719ac1ad8037037d576633081beabaf07fc0df48cd919a236caeac1d900120942ae9c5eb0331574639d90f71685439e873931aa8db17dca364ba990e22ea2ae7c05b2575573602d9374ab97035c8dd4b3f82aa2cfc0a84a65a7f24bfc33e811b0c0616ec53254018a165002706ce0d069e0d0c7c44e0d9c320cdc70655c98402084c76355c79566067c5be5225ab7248942a555c59492067c54255c39ada11ac7ef55c188b2126aadfc027003202e2adec025002e02e2addc67d166956e62e185bf0a9556de2558502ab6b0c045af55b3803a008c06e55b18ed21dd481f554d87ba5532ad7d0f321f219d424d55ad814e09baad5c247047e017c0fc55a9937a25ac9e254c3835a530c87c55a780820732133c0a704cd56963e7832cab47058c09383f10315568632d868708da1dcc355559f8cbe25b4acec4352b37247c462559980b6022c00980dca7df4fbc82b416f813a0224016948f02de50629a9c20526a53ece374826c9f0f3ecc7358f9506923e1a7d9d5991d160cdc7d95599866a0cf473d55978c2a059c8f7520592722524902559583a60b0aac9c5bf0c51564627d84ff08be0362ac7c5c7102156369e787e6ab17015c15181d8ab13393c73a82091c7137866f083471cf506560b38194970f157c1ad8b86ab0f03542a15585860e4ed43dd55839c663f1c1a78eacab03154c2ab87e6aaff1fec435520589d613a42c09204aafb0dac3fd826f0dd2218aabdc82510c537c61aa8357067a37c4762927f1d6d55e62358434aaef025c126557587821d5aab9d189065a007432281f8aae354945e2852b17d5385e7078e1706ae3782ab7c5bf10f24602375c7ef10ee4962135c6eb04d555b62df887912bd55ae5b0887516bd55a65d188751749559e50395658262558e3f99414a9cb4134a7255618d861ae4826551b97761c645db547197ce21c45f45433979221c45e544458fca16e422253fd8a1650ca27bc5e909ed42062e19080a22b16a488a52f58b52546a921c7f72485131e26394708ac716ac2b1513f8b8a4ff289bc16f25e9172e37585ca987f0de416c83c1226e44fc13748d3835e30fa288c60311a511be288846ea3eb16ac8fa48c98a0e23229f3c87327cd25564aa8868aabf16044295207907234fa802c7cf0fcd400e2c69206a0034014801875d200155761188314aab71af44095559a622010c226867d1025555e3a58502aaab0e545d2524588224912aa9c73d2791554633f87e6aa9f1a94293554d8be616a446b53dfa7be2592aa5d23f048d552635c8814aa8f19dc3f3554590760d34420554390362102aa0c5590aae0cba969c8510b024b4aa9fc87722e954f643b836aaa771acc32b5539aa722fd443a8bf2aa7321cc4388bf0aa6f21c45445535872e26c2063cadd018e2c02a99c6c7093154c6200931aaa2b0084013842b01b213f235fc4092a2a245a2e6c5210b991ad635f86b4aa5f011ca6a552d87ea2e5235ac6b50cad47be2aa91eeaa5717cc42055298bca4232a93c51717815496294852d178d548e33f8e82aa4304c49d9551f8be6127aa8ec7c71081546e2f78560a48f129c923551983c608faa8bc4d5099613eaa23c0cf288d54560f582f4aa27247c4bc5511894e14bc916443d8a66129c989861108ae47fc8698701087a41a2869c657211e434a6bccd791d2e080477350cf8b2e04bc867550f88ba1692a2ac5f128a9543608d8150a097412c61251f18b1e47c2131d12f04c600b2a85c40116b94fc69f88864aa1319e487a53ad82da4eb29abd39326ae2e9aa83c0330cce06fa9dfc04d277d01b60f2806c8aeb246446645738ae6472c2ba5505809642faa5ec2d72979540e1039358aa0350b486454ff836606c41e754fd8096513aa7dc4530a0e11c2a7cc06503ed53de33c86770ae153d643288630e7a1072a79c3f516c553c60ce8a7ea9df17dc46b54b38bee52ca827c067209d53b602d802ca9d7134492e53b3a7660e2aa61c63f0059487ea6189648c5f24c4478921e8a7f17f429f862286430c8431781c0a9d319b40e054e7813e12baa5ac06501b112e625c94b5107548de2839236a9cb3384a5e54e388764bfaa70c5310c45537e05b83eaa9bb246446054db8e7e1eeaa6cc31519aa0c5a9c9c3ff2725532625194c8a9af0fa40c24b67a83200b249ac9350e761cf45b34935980e1d345b444bb928a252c4a4893509762132a6ac27922d1534e84f8156a9a3) (q (ReplayFast.packedGroup 6 0xf404549ffac6e4dd24fcd1d70b4915b63f985c722be15b440849ed93da0b0c5be49f788a6144c275494b927624f435888fb06ee15924a1c8a9109d143e39391da8587143c5ba89432c7a2d2c4a589432c7a27e40969099004a0b0a4a5c9430b9f04b49f542c3918e046c5bd89432c7a0b0c17d964515de1bac5bf42c39286469c09691b707da426405d894b0b9e145c9e28b6d118e04244b286b1222a1f643f782c322f62bba161c96311ba074cb2a82c316fd250e4a18b829297231c08d8b7b12961c4c4a1886d0a1e27e409690990c2a2e0c5ba963d0b8a1fbc92485e313df024c95d494b9286252c5c1963d1695252e43689430a1e231c084812d213202ec8db83ed17062dd48d38b6d0b8a1fbcb0d8aef2b2a237c35891150fb220424a1c5cf118e046c08a8119025a426405d851713e227cc5bd925116961c9c5b792052789173e4fc8b788a1f27e45bc850f0b5e231c08d8109025a426405d89430b9e21b44f78407234e58f48c585c727d62e0443a89f116f62d2c5bf86eb15de01d417d89ff0fb215944fb894a93ff1fbc8a142c392c6259446e86b10586445438987d913fd27be5c088711705173e09690990176231c08d89432616258c49c84530a1e13ac4b286b1129216bc8db83ed0c2a2dcc2e78a05140249049e689ee8b9f16bc463811b12864c2c4b286b1025a426405d89631272114c28784eb16e6119408a811902122e342e78b890fb22e122e7c12d2132231c08c81150b5e143c08d894301764c2c4b189392632173c4b286b108a613ac5b98b8d12922e0445d91b707da2e0c920931b16912e364f892509713231c08c89ed025a42648db841f0b8e1fcc48688111026016c9d0808c96e7231c08d8943021227e409690992c7a2e143ec8025025a4facb1e8b72970b15945bd4b7396961c4c38e8b7f13ff171c3f788772bfa20324a1c5ef13fd08960e9822491cb23944a14b6f90e22e02501d4df256127fe2f98b8e93f7046c2dd887e93f327cc4f889fa93db57ec4f68b9313da57e42828b2b10da17fc0969099017646dc1f6887b13fe28045c889f9170a27ec5c6871908a613ac49f89c9109e214440f87eb16e622ec5b749fb825a426491580cd12222d324fcd18f27ea2e245c684a30e32500427487eb127e2dbc4e488bb109e207c5b949ed8bfe4274afd89f9140627b4b4489fa98f731f463d836318a927f60b386150aaa565c1dc93dc93f304b484c85c102b2016c43f809d13e624424fbc89d01f127d63b1877519a505be02d803d02dd27b6595886d2bf204b484c80bb236e0fb44fe956313da27d40848b4c93eb14143f59241138a2724358893f2d1627e4a00871913ee13ac8c7845313e95a2e298853513ee158c4fa5689a5fe57e42688a64a41f1fbc9075687a5661aba94cc7ef2421255694c8954ad0b1b34b3748538e4e214ab41c7ef10f24842b40c529135559fe34886ceacfb10c47ae48d78bee16ac46b567b8dca12bab3cc5c3102959de31c868f0fce2032b3ac5c323452d9e4888b66ace704ac5a65671a44e0562b37c5c3093959b67388ecb03fa3cdab35c4f30ea959a62d2848102b1599e0d981af070d2c86439886f164155e632f9578abab05cc412841307a9260634486d705625752318c2770fbe22b43188980accb16642c685a10b261a4411d84810d9d598e7858edb055e36fab30d6611c7e083c6bc5661836a086c6bc50dba1b60762b2fd5fd0f7159767fd8f1305623b8ab2dc41b01ae21ac2f385eb0a0616840cc565988064e8440956578fe6171c8af88110ce2401283dc08720f5565617d9594acab0bf438e82c2aca7494416f92a8aca3019416d81f0ac9f4fac51c522b825e48aab26d1a523e20424037860a804b007c01280dc9217155c19843f187e2242ab25c131071e05640aa964980be4dd2b23c12d0321591617f8b4aac870bfc5b054ef821253bab20c1630fba242ab1fc30117a558f620d91b6a9af05b4a6b563b81ca34f2054c0a901b958e67aa8f590eba3d5a61ac6131869394e7298ebcac6f04bc84354e7a9ce17b2b1ac53501b558ce0d781b105e158c65a98ab107e22d3ab17d62d21321072b16c131025a1072867c12b219d58ae84184ed095d58a63db8312a8eb0634a3a444d8b721132844c6cf0fe64222829d62920a63f843ae8fe2ac533f947f687731fe5589e1cb8071029958967da8e8d03fe3b8ab11c5ab246158863ce95fca8d751ac81d54a5842e082c71d4e179db207fc74149278076249c21a49959c2e2654a524e5f86ae397ab0fc3411f0d3df67be833b06a239827bece6f068a3df2a28c02d225e51428fac51f086247d2b0ec7312459586e2e38b36ac331e6cafe561780621974235855f086e544c356501980664d3c8ad90449d2b406474c86651d294066336866720315856152872ca7db04b49f656138e32146440d91d1132e584649c8949229e1604425538b808a4e2aa70c131071552262fe94e09f6f3edc7e9834906963a4ca448e26ac1f18e434a960d8fce204ab05c23126d958263e392e4ac0f07d402f890cac0b56cca144909863224248c656038bfe4272b00c06b03e957fe119808cabfb1c4441093c89217207418c83dd121557ee43c8b2aabf317048e15205a40a258aafbc40b236d4c4e09c9050a0d304bc03e907aa0af415c43545338a6641a48ff93130e03) (ReplayFast.packedGroup 6 0x5872a8ac2e12ae9532e21695149d433a842bf44f78bc213da300c28521ad072614881c8815b02b4a65426b815a09aa222c6010889464e8c9857e8d7f58cc35f416b8dce05aaa1ac0c5286911be2d5846e9117031444554138b2e504aa8ad5150afd547e438951ea2fb17dc8be54bf8bf652fab7dc03b08715be63f88695191d5bde31c86450fe21aecb51d6a30fcd5bd60f5838ea487209c92156f3829201e2b63c6050c0643d2952c66d254a06f2b5dc05f26a95a8628f852b0ded4b1e024910109b64b1c4df4ca585d23292ac4c6672089419614e809727193b3e4c189870fbe42e49c68003038138e673a820f1c713b067608ecf1caa082474b4ecf840607f47b14ec19dce3afc10a8e3e9a333b047679065043e087468c4ecf9d82344475c82211d9d3b067609589040e08246ab55899d8234c41078f3a9d830814106820b1a75390672096bb2b1208141068e569c833904b50821104323b02720ce391c6e087c72056bb83fa080cb63565b9abe35643af8d5a953718542f6859703252a46325863b0fcd2a3e5488a9b0a4a2a3aae9c66726494f760a18dfca65f0b8c99751c186860d6c1a78f272b4a3cfa82bc14507353bbe18190e503ad2cce14f86d7075a093a4aac74d2cb5215620d874d01ae2554b2d885520ad28862aa93dc8aff15fc8e04a1190de5aea2bfd6030b7e15fc5108a11146228d4777895f104a21b451c8719005e02dc5998a1aa383574c516514f8a1217c42bd85810c0e47048a756ef843e086467c55d3aba65bbab78c7ef10ee55eab77c19f13a95bb62f884a3260e584442589630af6181aae9c57f004e008450881a12ba62742b75c5c3093513962f884a310361392b74c7190fd6212a9dec7ef27795b9651a88711471593e3f788772421574e9f696bd01b9568e2e28c34a51f207430484a3251d557e1f691b6a3c3068451644e9818a13a2459c419063a04e4ae9457f916647842bf53db90ee52ea975c2e901b947860d089d09cf716a48f0457f8afe28b26f0ce7b25d60cec1a28de09cbf3e1c9ed8e5f1ef94f6e7c3834d1ef92ea63f3880e916715fc5108429145a145c5d489d525fe28942d488b314692ea60cf8a2c939b021c36693da916717cc40e85c7284204b4504964f07e62ea22bfca21139a0e94aaf8a350c1e4f3450480c32b4622c449f88af02c620744598a1b094614342fc857e9167207430793cd1412030cad185fd0a7e28c428c88b32ade28e24e6c9cd074a557eb7289d4939b066c4e848b391662734458893f0e320fe4aaf84eaadcf1fbca7a56e58b7e18542aa85ff02ce257c43c93dc8aff18244a9857f28c514fe2df853eadc7207c38c884ea3df1fbc43b8cee9ddf183c2ff816d23dd39ee9758eef06720d0c73d55a78472569aa10c7f30c2a04e4a1056e18bc617742d250bb8da6199c37a90bb26495b7e5f0871d16c55b762fe8620a88b1c0ca22542b859e26a27e2c91911b52cce37885f90946142c7e28b3309d13f1637885f901d64744a1584be9f473f1419a8fa2adb719fc80256d984e22e4ab6bc4d116dd5b562f995a922f95ae614390d6a9f7182425189572d71526ea27880ca30734cc56fc0eb19bd29ae04e949b2575139e2298431094653ec8c184e694a329ac528807315bd29ae038807514d55b4e3ee9114ada305fc46356cfa56e43e2b66ccff040e38ea707d6cd1c1e052c67656cd828a050c6a75269847a49a412356cb8e32584247fc3f30fd623fc8c6545587fa5152b64c9c9127e48dab63c1ff1e75098e9d68262ad8b1fccb624bfd8fe6495a47fc8ff024a0c645fe56c58b7e21ec92b52d3929224e438c851925a55b0e2dc90c6ad830b5c18956bfac2226ca2c1c58303155aee40d85f90de21494b5d528fa51e4a4ab5ec12d27ed5aee25187192c225ae649784bead6f035c8d556b585ae0b540ca56b3a2b64c92b58c86d23015abe20c8f84a4171254b37867d24155ab62cf87ed24015aae3f985a4ad5312442a5569f8bee5a7ab53c12f02b141fe3f886b310292cf63f887ed16793ce683f8f391d9a07f4739507fa0fe39541028e3ea0ff07fc1088ebea0ab168c82a8087038641fa59ec7c3167a1f02a9ac1252a695a9685d81bcaaf300d4abc435d8fba042c90d839506b95a8e2dc8814aac31fbc2e1956110295a8676782151d715a7e2d58564ad3b529468950a38fde18b48518864ad371fbcafe8c8ead333aec6d482af1de9232621888c8ad2f178c9245695842a38f2b49ceaf1d760eb475b56918ab2154c2f29428ad1f0b9c9b9568d825a4264a038152ad17462c75b56898a6e48b2b2ac045030947d62fa91f4ab2319bc3c8870aa3cf1b6c3cb91e6814b0634052959101bd59162689158aac719cc59a540192c21aba9aac2d126a94fae0a4803100f14ca63439328a7831a14355897704ee0ac44b653298d564ca445651538092454c90153a192e21cb2995c3a506654c668d28c8ea61700f404e940705ae4824a8880b8a56325fc35652a18cea0c3a904c2d32bb9476e101868700ae4caa8bdc48716de022a8a1c6732193012422590c921e93616595854a99a71a1c86d4b93808236125c8c043137d2e3e2cf880c971b1fb41974b898d5a4a8403c4b8588ca022a5b9c13127812dbea0e844896930b3ca5a4b378b864822502c5c30fe62cda21bc66d086e221e44381bc9403))))) (q (q (q (ReplayFast.packedGroup 6 0x55e4636862189a2385218dcc7318d231e441a8b0904620c2c89a8c70818f298c2f085930e260c6c0c386210e2a031c85284fb01bd031e38a831b0e26298c0058c530bc2164c61385030e4231c434a93711822085c06347218b2617843898503184e1c5418d8a630432031a38ac62114c6002c62981fb045e08c4638868520ae1d9c3ae8c6f0e2a31ca310cc7918d6188238bc595102918862ca8589102a1c4c0058c530bc2164c118837f0a06188218dc7130016314c2f085930b2a162418d850306fe20540058c530b261784389831b0a060dfc6388685043213ec53190a5045e415c3ae8c7314c6164c2f084fb0e2b0a34b14431b8e42298c38a86210e2e304410b831b163a2bac392871d164e415c3d98c7086371c5c60882170e421c54310871314c6002c62985e3063631c43d993a5242e2a7c553871d15550c6e38b8c11042e00cc39087150c42298c0a281ab034a198434290572bb222dc460896106351c5e39087150c421c4c531800b18a6178c02f937126de1a5463882190e2e485c5514717963a2bac38e8b270f6e31bc27192bb184d1886531800b18a616542c4862126e21a5440a4621828a31a463c87130bc616544318a630356164c2e98589182200cc10b933f163a2bac639871d164e1ebc3d48c6f0c4212742898517161d1c560d5800b18a607ec1178231182231c401986610d0a576446089610e2a459c63c47158016314c1188c7103f606ac1178c11006657644608961116e1a14330872114c605140d2905706371a1438985e30aae15642ca8aad10d61c5c5ac89e715621c5431b84192baa2d3c199831b16a51c5e38985950bc621ac2ab85590e2e1c7450f8ac10c6e1064aea8b9d06662ec418dc31b18c92ab63428b6317c21c745f986ab0f6e11b463747218e26298c0058c530bc2164c2cb858918d631e439084fb0f6e42941178c1102b2052c534871b150d1c866358c7914c6002c6298aad18e20864342872115ee1c6488e822f15b9447610c90578cc206ac82b4af794c62d62390caad18e21a1410c86610356002c62987270e421c6c57b822f20af304401993a72bb12bde10c866103562c6c3db87ad18de31cc0dd88c1079a2584b5086aa955b298c0058c530d2a08c43d993711822085c57b8aac98d7298c0058c5318d6415c34a823126e2304410b8add0e4e2c0282bc86d0b2a162440a4c6b90da1c4c0058c530bc2164c2ca85890a060dfc40a4a7389225012531c14518d2002c62982cd18d617942f183d50b2e0b3c0cc8c270b261784168850318ea1654a0f85570ab20d8419981df03122a8c5608acb0432212438c8c7118f21ecc563436198d616542cb8c6507160e9c1b08b9494a71194235846d18da53ac63746338356002c62992b501ce31d46528c268c574c74354414582fe30c40a2817f282e06ac0058c530c56304402f81af0aaa156401e939b14c518ae0bf8c310356002c62985530b2e162403782170292055c5298a730c6631dc2af8c6d153608c463180492c8a18aa54dc5950b12204a319c1ab0b1205fc2cb806f02ae30c40a4821714a600dc0058c53036a5c5c6399507117e458431980e5184d18ce639806f035e178c2f085550ab2164c2c48065013a00b40248c6d2bda31bc97586ed0c660dfc638849b08d629c2319c5570aaa552a1cdc67d2b0106ae1a4834f0c6631a2005c1d100160e6c1a483370356504c63483b718c90e6e1cd836318ca155c1af972091df03c4608462b81ea31ba1cdc62b117a24140ff85530ab2415c1cd8c31027e49d2319c17f186118ae0ff81bb0cb219acac08c768017154c005866d0cce31b48808c728017002c46288b90b2a165c0e8838f035607fc0dd400b8b2a165c0e8838f035631ac1b281ff0aa6002c47788b70c6646f40ed8c710c56575c01d803318da4c44608463383fe154c00080552bae5764608866d18e24c4463641d780ae0ae40ea41ab866e5504632400b98d60d940ff85e50bc617842e9800b03ae4d3c14b82b91822309c54d9496801731ac1b285950b2e07441c781ff0c665c8c63281ab223a002c0ea83f50bca165c0c98ab8ae4716542cb81d1071e5502b90c559065d53b601e85550ab20274a76458b8b12162ab8fc68926865c762ba872cae37269ca7e8570ae3316b491857178cee5602b8ac6390c761d425fdc5290a5a2feaa25c55328954446010802701b13e1e2d591109c4714942968bf89bdb167c43084fa89eb18442c984f50bd935d67df8fe9069a40ba4cac51f1ae91f264ca8ded0f92378c1a88e229efb2f242188be69cbf397c7be8f86ac3f007401180d89cbf587c72f4ded932a1f241a4834d1bd95c4e01981b918fe01e2b88c689203126fe23289beae1f1b5c158824eae1b06f4ac48fd8ae131b5c1589708ae171fcc3f78424ae134d648668250878f0f241e356bb845e5aeab83c37905ca55cab82cdbd1e123b6489e8e82ae075c0c7b687711ee55c0e3af87651ed5478e29c91e2ae0328c417f89e8adff1ea4a2c56fd873a0f841af932aa5d70274279806525d547e632d8685132647e435556fb8f464a7ab09c86f2c25567e01a959ea86b0bfca1a446f88a611ba952c03b254910de01d8436abdb1994af6514d8cce4532ad8c77f2b6139ee2f88e7aa8271564a09561d8cda5bea88cc27b2231564636d95908c370d5430d55758956) (q (ReplayFast.packedGroup 6 0x6b41a353b59ada3a3410d8ff0a7633c0c1578db49f4b2bcc1ca8a549f132a2ca9b8a849ce351c45f14e1196122c2c4388b048687384473883431efd39b6364823e86770cec7c48e6d06a23e9219dc33b1cfa0d147e353ab9e1e0aac6d053a3a6d20bba596cb2d1cfa397410e8d0a965b2cb46af82111a812cb610b8b2ca73710ac21684fb0afd2e3e2c68b8e9f0f17d47c3537d8f7e1a3c3e153698e7e15fc9da4f278c12500a732c2a31d613836928908a9c0b147421884bc98df38346378dee9bef1fcc1c74ddd9bba37dc6fc83431e4d37de1a783371bed37767278e651bb93796ac18de506a20d4c6f74de59c320d6c73e4b1d9bca2c747024de5866e0ce46f253538d2a581a9a7c7ef2cf12a960398aa4a69314b43c7533f839e4dc299ec8752da94c769748b2b02414c560669066a2c7397c32086530fcd43361e7916307a9075e1569577219a075a594c52d0a462c5a432c7ef10c92b6e8a391d0954321d45944a539542294c56d52c38c72190c9604e758bce217c2814e579cea085c10e8e569ceb3cec1098e74a5730314287528d8b7e188a945c32d2b4a1f4cac75275825a054a578c9210df10cee19b833b1d592ab65568af0a4a7571479fc1a11e67066c56243fbac623ccc1f783fb15753ccea968ab89cb716549f74e4d9e7e393479983371cb539361a8833b1c993cfe79f8e4f068a3c9a8d6c5c30fde21dc8d652178272105492951fd8b2a420c83651ed85c6016c2799172a3d31d749be51bd8eba47f28b9c0a701b9459e2798544a26b198410d9044a23b1b5c158825098132ffc2188c08a227560440650ddaad62d723ebc1b12a2a1f5a86dc5b90b49415e03191129e831b6c8ae474f8afe1d4c95c874e98db21d46364eef852a00ba670c821104633849604c798d0e18d263bc7c9290a397a63acd6b1ada20c46b34c719fa631c47cb4c73835e06c41774c259042208c61292c098e30ecc7894c6f9cfa0ce47364c6d8a4258249494c6b8d0e198486d4a9ba9fa2a6a538ca711a2531a63788bea98cf53dc3844c6586322e82608c5b91821318e215857f22221cec2814c1198221f944064c53aa3a181a61dc7c7107530c62c88af52281309e00e801502aa52540a84c118ce619c42b84b898bd6175c2dc8403102a1a3c26b4b1d869e398a57dc01501192bde354933d0e552bd63388814955b2bd418c8afa954f19fc8264a938c2655949e68a9294e329c476d4a9f9026569c3e4431f863e3b8a54dd0f30cfe563254cc2af056e3b7a54bc67b25852a4e41088230bc6184c09885c722be5584b4d923f0d2215b2538c21b1c75242e2ac890a94c7199c9b486f694b756640c84a5395d60ffc54f49e7890e47b2477c1b10aae15543709172914708244f342a185424d4a447c5570aaa3d023f0c4f30f3e57c21f0c79526290c8633581c084fb08ac9b8425391b62464395404b84fa0c841294031853e4d22005c00b1876012cad3800b1876012c0208031051e4a2c54d404b8096319a1e5d161131225fc98e86aa828b544c355404b982200c40058c3b0b2e16240258c3102ae05241e58c71008e0a3c1f08145251629c41a98c768797002c61d86750062011c14787e0806331a42f285e30aae15641e583d507ae0cbc1af837918a600c46318c67040a002c61d81ad15a231cc44795a729da31c461387750d0e0a8c777488f801630ec0238c670aa61564608865d024230c40a4834b14dd19762cb858902b10f2e2ab8559066231940188c63079623ba1f0c5530b26162424d849d09a2488a1e5c03118c6002c61d8ad118e6011c0d695a729da31c4613877518ce087c1e5822b18a61a1c15183631ddd0f2e0058c3b289e2a6a025c5530ab2165c2c4804b02b20482018c00b18760a140058c3b07c20f2c5298c11001630ec1f0928d186200c40fd8229046e314c6338c7100aa1a1c32e8c6d08d65bcc447827703b60d7c1b190dd18c9197600589a318750f860058c3b0b2a162463b83e10cba08dc409465d8016541461d43e198ce294c6088c310062002c61d85530b2e16240a4815707c207ec114823718a631c402a86870cba585c63688a308ca2e221f0ca53182205240058c3b035a178c2f085530b26165485e8c6d0abe296c105822318a631c433a93b106fe1a54168941f07c231d42818a99152e1c645494a53801630ec976800b050a30ea005c00b18cd287e3d5870893cf1a1cac5472586aa0432390c0432a111c5633082030d0e1aaa319c46501210f863d4879d27550d863cd929e86370a94a8141458aa6294a063c46b2b3d002e0058c53018e051463181af0636309c07894ed18210c6e07380ef182231bc0d5c03d00be08cc9d14145818e318c10881450016314c0d781b503560a5456b831b048d06ae0638c630016314c0d781ab18220c6ea7680eb184d06ae63880c718c606d42a9806f048e18cc235910118d9031e0058c53018e31d434d81af0aae15542ca858903561b6c32b866f23d106ae0058c53018e31d4b5d8c11042e00cc531814518d206ac0dc802f117a2414489831b0e2a0f841d285570ab20e74b7e835f21fe0d8238aca630b260514634802f0016314c0638c752d76304410b831b0f4255746388033035606e446083cd117e458463985530b1220e463b871520ae4c742588e1518da126c2358bc68e2b154c3b986f118de) (ReplayFast.packedGroup 6 0x3fec38d8bee954b107c7e98aa5172e2d7242acbeb10aa2eae5d58bd090ab1fbc2a58cb92b72468c0b3885516ba2ef40ca929f0c592ef60c7854b08ae059c6e381911cea0e0c77182a3055e3d444c68f12975714947f44b6b8a8e3fa45b58c050a1a301a5b5c5471fd21494bbe4aa5977a2eac1f78b6a8adb31942b64a4b94fa01d452a4a47954a292c03a8a46954b01c4552537faaa603049bf5553958203145585357812245146b64c65ac0631949ab9521997232f44ff9252a6af4d5c56249ff8b8e1fcc8af869f121a2ff436389fe98cb5484a5d95530bae17ac410818525ee3e5cae38c651769548665c8cbd2a42494c3f786eb0b8e2914098869f06565c6abacc20903fa081c7f897591d195dc60398b0e951b01d4546535788424d5c7e95285821616b4942431f85320a7414f831e81571b842e580ab04dd54861fd841d1fa515b62b6977116562b122b6c56d2ee22caca90560f8fba3ff2a90d4ab1fee31a45f654ab8b8e567a2b6d771165652ac7e98421026232e465e85c70fe61a7c522915f22f20cacb0795210ad95dfe0b1928eab331fbcadc9598aefb151c60085191fd12fe62a58bf90a563fa2bbdc19b14fd5de62fc9542ac7f58fc57f5777957e1bc45645775958e2fcc1fc8bb6aee70fe45dc577191ea494abb7c29527ae441e2e5910695a73ed47469625042e5aec6b64acd95a61bc45664c6998d22f42bb6c6e910554e669cc8abea82f207c79389c5282d5dae01e9442aed3206ca5956f5840e3912454c8a924811ff63fe96f4aecf0ff49204f919d0e0cdc7c8576594fe12e45405763978e10c45e9576185fe0bec58f514580e601c457e4d7f9a0645146bf575faebe2d6638d871916b15d7e5ee872716bd546ea8d8bb0aebb0ff45a95277a11e49da5cbc3f707fa2e5a25cc50b097146763fb83252339480629b920128914ffe393850d018a4ffabadcb6d07e62dc2bacd5a71ad94ff65bf87dd17c9439e87393fcaeaf1bc453f53e1a7c24902baac1e504811b060e286c0863f3fec18f8dc6aea70304061893498ff00cc03c8c7f22695d460ec85750e555d3e1008c3cae9b497480d574b83c64e8a93bd27707a95bb6039807514c15b5e28496eca3f31d748fc569180925b5ab2fc8772cbd58563449614a033080480c4909903e2422b15c5e12c554b2e9cd92caa8371fcca0d51e98cb647a29bcc76726f1174e2e99690ab43083cad043d9904a0f6289ac033226930c62d18c30abdb00d4af6574980925912abac5372ae913de2ed84f6ae8f1cd4397873b0afe195ab79c2d7223559a6057870cac1f1714b3448598c8a583a299c7a310b1129e2538532aa975bccaa553c1841e4f02b56c7f12d595a6e43b969aacbf4e6cb2f50cf8b3a433aa3ac61128e924261f98908ac571754b1551db8cc2476a9bcc2b726f102962f480a4acc301bcb3056538362594aa59c5ad296546f634291bca293452424e5745839e4e8a900c59f0fee4802ba1c4e3057a5c7a3fac7f529e927de39389f6ae831cc412f84aaaa1f18443fe950eaa0f13c42d25103885610b4a834ce199c2440ab9fc47b0119556e2dc87e52ab505d61e7817507a95cf616e8758ab2b1c9caca573b8f463fa2b64c73b279147963f8906d211e4792b2cc7f30b72596298dc7272d924c6ab9cc55329ee43bab9bd3051ddd5cd627e857eabe31bc4af85733a1d61c2ab98c5910321139e2d5850709cd5cbeab287f30b8e291492188130d7a1acc3d987a50cae097cb50572da88a5612b95c38d2b025802b94c7f10fda5112a89d601071d41562cf86c92a264152b93c5e503315c9636390b6ae473f8474182031db15c862e190b698fb074c63e94811d7153863f994e0ae3758041c64b738fe62dcab00c5a5039e58028e6d1cd0f1d49e60b9840f24f15c5e98d8f2713895bf633986cea253105489456f3835e06b411e5283a5061592383c3ed23a90e2e3f981312cae0e2a37fc7070dfd1b0631c86c12b5530ce3fd84191865383620d8955255215fc70649558836255406b85a3032d35be6d48d6f1de95b8e209906aa3ef484420985a323ed0f66209817307b12bb61b18aecab2b0314aca56a1a8060a52b18d0f10529318e2168c62ac0f1914b034a9395264922b0bd04d24910d9679a8f4306ca3aeab04c5e503213b2ea408ecaac0f192c3a955f18a421e2a3c3c6f10f0d57663a69244abaf05c4069802c93ef03144fb46ed83fa3a0a255c4ab0dd948d691a91d08c5314d4314559f8fde566698693c6a8ab1faca2a5583a876151aaa0c5e70bd20f4aa9bc80f27e31fb43f34c25984a4fc2629c5f3103a0f746294a458fe6563a521ca45148600b2a96c419184a0c72a8ec06f12191c06439911e8df71bec38055138a7a021cb4255078a0615faa81c7ef10d553ae5f3887517c952561fc8163103e52526bacd751fd23efc1a4834b1d3e53f47164e5b904a396aa4ac3dd1211396e0b986150826484472d906aa83704c4a0d547185ca26a2a0fc2031a214a9e05683c6924b206c3f5812707fe24944e289c711e223ec41d88412a8a4a9a25cc719103617e437884a32c2224bc4d984b8a82f0fe4b7152dba5b65c6ca27857689eb170493a40a980ce164c2f684f50151221e443961ca1f7005c00f85c713bb170c04549db93b614a44ee4d199c82346402090faa807011c0e653ef8366))) (q (ReplayFast.packedGroup 6 0x45e47a88d6d23d6185c6b69037091e11f423297491fbe00d402383611ff601e4771822d2b5d01e602a831b1196224403c5037a3d619d4023854b0a860d843ad84e11ff61b4c2ba8ee3045a43e22bac31b0aea585218fcd6d019240dc18f51ef8a96150c96e91eb81ce371a8bcc0f51fd140de81b8ff6a257012498b50379d1a199c6b6861722563fa48f795d322f22304ba489611fe240dc23291eaa06f3fa430b854b0eb61e8c81b8ffaa3df3a3488f8d6ca3d746647fd96fb23d546663ae9344a2f33f7c7f486171ada199c0de88c112c245e42a584650a8e115c8cc8ff1093617147f4861701ca371cb7d81a11ff61d745435199837a22fc448803323323b8c1bf91eb81ca371a8ccc05500f3068403c51798eb61ed43d18ff11ff611ac9a2512b9d1a35b48958fdf223e01243338d6d2ba623041e68acd8a4614b498b8acd0ded44ae7468d6d08d212d4952911f842e3ed26fbc29d0532371c771822b19492e4e33d8287172531963ca929e98135becb5d8dc71dc62ef61018bab8c6222dc0de4b9788ce10d25b9c04100b64b7411c808c96d71a3c11c9198959b1b5478949e39fd23fdc3e184b513c527fe33c8b3493c7558c7ef48d988ca08ec11784871fe23b8c7f487730e291a3604e8dc684ab3b8c369971e819323d40644237846a08dc5d5416597422d740e98b04819303240b288bb0192059412a840f236e1a32451c4650a85095612a80c902ca2e845ae88a318ca2c146e389c303a603148f78ee317b64dcc89548a396ba2e845168a2917a2593c5f783fd0fd64ffc5ed868d138648bc92d468d97422a147da839516f90956064816511760594064802f16d609540b6840f01ae095c82f90cc84ab2fac5e88ba116ba2e5c17f8fe904aa2fbc38d911f139226748e88bec84ab5b8c94f91f68193059412a80c880b31a3402c81d88adb228c771425582da32f42b6925304aa1024a7f85c722be4f3483f86bd122d0956929825511b2495492c905527f6522c0ee8fde91b309547a8856d158a47ac5fc8fd3160a5d6477182e50a1d15b665c8cbd24a627fc2b6842502625c2c2e39259136a5c6c9fd96568adb2b1446c8dc713c6037a12ac16d197232f42b691eb24a62b1412a8fd329fe2fe4098941b0fe6171c8af93cd1599095614b875b074a0b4c16a82c7059a371c7fd8f131dc6025c36b868904aa236c48c80c30e592b361ea91790d7a423a4f1c73b2de123663ad97532de122d63588f868adb548492989ff084a1bac4ff842516ba0c34b78873b2d1e037c7718dc7055e15b244ac4f313c521565828beb05fa2d720eecbd117c610c45e240c982ca00bc45a8cd501923d4492981d7158a07747e98b7317f107767a881d703f6059401782571e260a5c5b584e1074a07746e382eb05ca3fec77186d72e1e1a2446688d51232220cb0a831b0ede21520eecf5103ae03bc073885483af2fac1808b04819300bc45a8cd524a62ef47e980c9059e075c5fc81311bed075e56a8acd051a3fda064c02f177a3e6c2f382571fa60c147898cd5052e2dac27083a51b8e50ec04b957705a21d2c46a88d91dc6220c44a805701922fe41af81d703ba1a1c7f88c0927f60e2a604c131197232f422b90890cea58925fccbef07fe2e825decb6b02da0b4c16a8dc72876179c9d685d516d6251c0c280e5023212b46b6807d177922d645a8f5117d60bfc5ae49ff9fa62b144ff836b2a162fba4ffd37b241e2fba45ac31524a62dac017816d128e2d7445a8dc72862587c5de84570b8a49bc04389ff281243347e9929f04ba3fec5a482bb1dc52ef62a58b6f1fd23f7c5fc8c09180927fe45a8dc724a60c5421288252e16492464796f304763fa40798d6c916b0c5492980ed01ca21567f48d6d010e152a2b6c2731e25143e0758dc682cb21542b6816702ca257cac985ff165644142c885b50a7206148289099008a484c6b6960505a60c7e0788f5082cb15b428793f3063e05945de41a381d63d420b2c56d236e143c4e182df1e260bac7fd80d702ce251c09f8855063e27fc7a88187196e32ec5f78bd1176a2e845ed81a317c617d440f918d094622d44e289530fbe059401849ff86120c1c8f982d3236e27fa8f9c3070612270c4ff51efab9602446b68aa580e25dc24ffcb05150a01c46b695e52219143e18f88550ada143c7a891ef154a27fc07b80f11fd235b402d803d257614dc909450f90aa0c7cbc18b5d154a2fbc5e88bb507ee207c4ff8a850a1e5e1c5e2935700e60c2c8f98d6c8a1f02ec5ed978127fe160428757878a6e3fa4079802f1ada0c2cbc2c03d28c127fe65c8cbd13fd5e0e2b6831f23df4884552431f90aa15b418f94bb083222ccb578fd30e764cbc7898b5d17a22f6c14d850d2e763d4218fc56d10aa47bc2b6831f10a95e0607995cf1ad95df64bd86a6ab97024452e8a8d1ad9263639d8e7510c50c7e5ae898d1ea20c7c07880eb1e2635b46e395ad265e016c3218ffb03f20a94771498d96ba2ed45d083ef1fa626346329195861600ba632cba116ba315c8ca8b04931b371c4e180c501ca2f6c6b6873b131a48a4b2e4babab863fc2314c5bd0c51215647a8b6b0ada2fac42a8baa97f331945fc555381da371a632c51d1c452e5e2928bd090ab21545cb80d71386572c5decbb517422a145f788ff16f92e5e42a8167154a04e40c88b5d253e) (q (ReplayFast.packedGroup 6 0x11fcad182e70afe424c7e989b7225e5dd221bcff71fe23d447fd84371dc60824342865b0eea0a8c8f4443780823fdc7a8805f079708ac04684650a1e46f21b7c0092b4e068a1b6c05b0119032624880c8863f1b5414c926d119900267a8800923dd0a8e86f898684a307f433395df054a260c4c3827721724cec000958883ab1b54857906480b347dc7f440099fee3d447468667034601e425884d11fbe00ec0048ff10eea0854ac488c1079a258431540099d1a00ec7fb8f510cce32dc65d86a303563b8c0fe9589254a221c45b88c10b5609dc3ef83cd2bc23fec0ea8f1305324e3402c8009063e3ed20eac50500de32dc65d80a123da371c15180572b1601640ea868b08e624a44a8836f06da3f4ca8a8f968347068c568825086d30b9c3a7436789aa01e20d1cd6d1ea245e47fb82511ada3d4403c84b109a23f7c33281a325423fc43ba82212b860f2cabc431f8daa199445b88bf118209dc3ef9161079a07549c6891b08721be41b483670132026c2fb881d12b509466b6807904a23d4426a917884a33d446b6917900f212c47a88ff71d1a199c6b680330426562446083cd2bc23fec0d191eb1d1a3d446b6821315ae4bac11e41a3816e01e2064c79b16d501e6064807904a20a340d1803d0172027418f95531fd10c7e12881a3007a0c7a128cad1034609447f48f51007a10dc05c809d23ed10de0d182511fd23a347a8803d050202bc78984371fe21e0410a856d08ca12947ef8429220219e4b6388d911963b8a46cc21505321c32465c1af00be41f4a1681848e1b1984343871512ee25e413b88b903b21b6600090448adb08543c08b911fbe119cb4381a8897f00c40019044886f0a0478993031fbe10dc7fd879118f22fec2329303094a3f7a21bc43708ca31e4252c523254910de01e843703f607f4046805f1dc510de0d488b704ee1f7c4c088931dc6371c119940684a33a347a8803d0c2e09448b48f13094a3fec3ca870c84a3185c23e8ff1042a141437782811e2612947fd8795253e152c6e38465090e0a7404b8fdf035210dc95288b70bde4f143ef896504a224c436c84be894b11f47f88661042a12942328487268e3f7c4bc88b90351129614f847d1fe21da410a8543172213847ef906129ba06a223ec7a72d51068e56881a2863f0a343d796690171068e746847d1fe219849da831f1fd235b40d1828d197232f42528499009219e4b6392030dba1c3a252c46d0c2e2fec4ff8e230f2e3f7c7fd86850d5625e448f85232af111f6b7f81a2863f068c3d7945884fb4bbc97141a395a235b47a891791ada3d44746861703463fc413e8465226a198410988c112c2039c9a38dc718ca3fea13ece8d0cc235b47a882130a961e547fd89ff1fbe570c12ad34703b725e445c81bc83473a347a897491fbe19b430b87a70a96119428282130dde4c9421b92a5116e17bc9e282770fbe259407389311b8e12fc63284a51ff600c418d8f131dc60b6c93e4079819201e40d194911fee3a340ed827d0c2e3a3412a8fe903f600f433393031fbe00ec25a831f08ca10d48b0898915990c7e9818fdf096a00f498b8f130daa2feca03875b0f3a371c37b93811ff5095612a827d9fe208647da41db9fee00f433386170ada3fa418f8ff10ee611f423281db16521ee4b5d8ee30e2a25e44b98acc83b715b47f4803d262e3c4c23290371fbe199c36a822f11b2021c7da8ee312ee25e43438277117209f4ac481bb151e00041ca81da88fb3fc47f48ff7007a4c5c78986d5168e2fec18587b9280e5aec23e8dc68adb00f498b8f130cce1b5412a8ff10ada11942438fdf181206f47fd868d918225848cc456d84aa3fc401e93171e26152c3d18ffb0d0a09f4a03808d1b8e017c31a8ee284fb00f498b8f13045e0c2c77180b90c6a1a3212ac7b52d51068e03c8ff70192185c7a881a304aa47bc0fd803d29aa3c4c13e8ff10a1f087c7da427d8daa1244539854b0a86501c02f875b0f3613846e38ee31ff641947e2961484ab3fdc7a8861704aa3fa43bd803d29aa3c4c36a827d08ca143c7f887c30cb6123c594822b1dc5143e7f48f511fee4c0c11c8fdf165212d43df8df70a2e2b8439f8b1284fb185c12a8fe917f61f0c4f182390a522c3212acf5104aa119424888cb0a1d095601e94d51e263d447fb854b0a8613845b98dc704aa41947f887bb11aa1cdc39f888304fa15b212ac75b04724e44539879b04f2017c7fd965d04a9068e7a88e8d034631e61088fb483473fdc7a88e8d00f203240d18c7923e547de0778dc6a3e73d448f7c0f71fd140de25a92a498f3119424384911fbe3fc40de87752d0d068e7fb8e8d03463fa418f87c317f7148c5fd431fa6063f7c25a85292549068e30b854b0a863fdc01e8f511d1a138418f83610346371a18fc75b26061e6c7ef8ffb037a1b4c45b89712c2a3b8c02f95fe80f30c7c0238079050a31e40fd90be98f33fdc3008ff1050a011c98b80b91e26027436a8c791b8d268e4d18fde98f32b5c114847d98f23b8a03cc31f008e35b40648f5100f207ec11081cd1fe101e67a88d6d0c2e01e48bc8f511ada11f423291eb11973fdc7f8865b1ea21dd4023809d017209e478986d5091e3b8c9758ffb0f764d1c342829f0a8e25dc27093a0891f0a6434386ab12c2233223ecf5123de35b21b0d2df0a9501e67a88d6d1fee) (ReplayFast.packedGroup 6 0x1e6004807901e23d343448f4b0ebe1b4cba48f45084e3944333803303a2069c777970d21765c4479a88b7117a20c41af836306ca18dc4528f4f1e521f1493f83c11bf60ccc1a78149021b03ec08643118d125c749ac42a384ee239c181407980f203c40e5c0e51b51056eadc895e80f301e40e58eef01420b6c1df957d02b507663bc876d1fe5056e004809591ea54e203cc6c903b201e475d80e71b3901e63ad974900123bbc0d8809505b201e40ad4287837a3f6203cc26b00f219b40de88c1079a039c11b86711e9a3d0c42489d919c22c2a135cdbb1b52370c6dc8267837a0f14892409582b61d6c04a8008846f3d2c7a68f4f0da620c437a4095ae9201e40de88b911d23bbc072869503ea01a49d28c2d185636a46e18dc1012a44944188db91b8a30fc1c288092e35076677795ef039703c475d415b9ca2043e0738d98812b370c85d8dc080f33d140738dba8013002404a810f02b62e4c143867b1ada435c7f8807903f6083c0e58ee300224d5203cc009021e056c03c8b931ada12c426d860103923f7c7f88229046e197cabc8ee322c21a1c958415b812a0024569810f012a002403c815b1ada099c78996bb1dc63a34146826b1b8e56447f8868703b2566c456426b851a1e5cb60415b82b603cc7f44267821e025400482cb24f9056e1b3810f812a002403c8ff7021e3fc40ad8e8d050a099c9768d6c84cf056c74682850962099c771826b05463fa2135c1451e2612c42688fdf018e0abc1358dc6854756844bc891f2af2268a135c2d70f460c4a133c2d1045232946e380e92e760c420adc1451e261b54258815b1ada5aec77182032d763b8c34381451e261b5432d86351b8e0b5c02d92bb09e63fa43b982a30ded056e32d84b1226a22fc4609161079a55e437b8fdf0ee613447f4410f812a002403c810f1dc63fdc3008ad30c023a340a28f130d1e1e740ad8dc70c6222dcae981bd1ada3f7c11d848d2df9056e3ce82d702b63fa40798d6d046b08ec18a415b85ae1a3c3ce8cb9197a59ac26984f32de615fc01287530c76420c0c690a2828b0b2c37381d4821f0254004879d00f20b4411880b70621025600480791ff602540878b931ada056c7f882351dc6083c3428d6d0962135426d8fe91fbe570c3b3865f028a55e211ac009012a043c11481c882b7002404a96b9021f02547fd80791d1a043c7f8815b1dc6135426d81d91fd23f7c8b0876708ce25fc38a41d98cc212c426a84db1fd23f7c01d8b9682b73fec0878ff10d0a3a343308095001201e4258815b1e26135426d8fe91fbe1d9c01d8467086a24748b0897112fe4de43558dc703b24ed20adc2350129043e746810f012a3fec004807909621ea4337826b1dc6056cb2e84d509b613747f48fdf06de35b4b32823b23920c44b12930b1b8e138c313826686df19b401d820100aa11a4ace933a84d719bc3d48cb9197a0dfc11886951b8e13547f480e91ada59949b1922902624222133cb1b0a5a2c6211ac009058a49f20adc009012a1ea408786e11a2d043e04a828d001102567fd8ff70da6002403c84b102b63fc4342875d23d2260c4c387df12e2431408782671ada08d4020826b1dc60dbc789965d112644743968dc7012a138402d920925750dbe11a96d904e219fc3408ffd1fbe19a4a828e2484d7010411a8cb9197a40f402f8f131126371ca1582cf28c202349b781310b8a073a133c10f1ff601e425891e9130e43144bd898304ee002465c8cbd2af23f7c1358ee3041e56844b693431fd20a5cb2e82bb1b8e130c26682711fa60f1c133426b801208a414290bc821f3fec03c84b123d2261c85c89830fbe09dc0048e8d226a35b40878f131126371c0ec8ee3040626020ecc2cf045e016c95d9511280d043e03c84b123d2261c85c8e8d226a35b44bd898304ee1d740d8810f1dc6080c38a9589268606f423280371b8e3f7c0508e2500b610a44889218821f3a3489a8d6d001208bc162810f03ab09cc92f415b82b61804004415b9fee3fec004807903aa35b411d8e8d0cce1b4c258815b1e260764771868904d6371cb12863484d7199c02d940714e611942468fe91fbe577c01d8921086907661bf81ab1b8e3fa444990ad2bbd056e11d8cb9197a09cc0508ad70c0a056c162962483ab3a343338ffb00120754789826b1dc6597402a82010d125acc0ec426b86fe371c44988d52172447cae941d58cce002403c84b1197232f413981d51dc6080499288b7118209dc1e68fb526b24d0caef83c3052e371c7f48fd304d6099c26983c683ab00241398231223e2b5a004c00923e5068e26e84cb089e0f1c37081b124fa028401e84db0cde068c17a805b225e455c86988270d26345c25386b72bb9068e33781b124fa017c9b18059007a113c89786be80130d9c0044059846657ba004c4371fd23fdc1b78ff10cb63d443ba8009034601e4258805903aa3b8c104868701de0c7c6e391171e2507567fb8f510456329434d8dc726e20b740ea8f1280b33fdc7fd86d3086e0dbc7f48f511fe21dd40d1800900f212c402c91e9130625c41e58ee30412585428991bc8797016c7fd804109620f2a21bc36f0012068c03c8ff71fe212c421b84d30cb63d443ba84b108e63b8c1048687063e3c4c252c279005d11ce02081ad197232f402f822b182a329434d808d011204c49b8853d0a5e)))) (q (q (ReplayFast.packedGroup 6 0x25e47a788b90386562401b8dfa800f002403c80011a6600f47a58f4d0ebe1b4c7288039000e36a40a487bb1e9209ac02f8ebb057a5c7c38684e1054711942a2426b8cce45ec2538f4508ca1a340de4149ae9206ac7a284371d7500e633384b109a21bdcb528f44800f01e40008d3300b600f47a58f4d1ca2199c8bd8f45037a23044b080070986119424891991e91001e0008079054634ca000c3670072000407b8e828003002401c8007000205247f280ef1b8505260048039000e00040ec8149036e03dc33384cd1db236f402b9139037a3f5498182a8829300043df81d91dde05240dbcfe301de37020a4c149260603dc3338fe11b7a0aac1e54149807a05240db826b055636fc0d28dba84d744e40de80ef1b7506de7ea81b71b79052602f82330d2a0234044937120de270c16c8b1b1556030c13540018f7e0764000814884a300f421341db896a40dc232852924262cac60241499fca038eac981da800300f4777939b0f7e07640a480e3260609440008feb1dba1c34232842684a30a9407b8ed88003199c36993030996016c05081b12272562400080370552094416f831b01b61384396899112e2220c473933b224a3b5218dc0d727162fdc6f98e1f08ca1c32128c25116c90aa67f08cd31db1038e071826781ee3f8a071c0e305523b5c7ea82a504ce0b7c128d59304a10aa60de84b5086a3b620a4c7bf2736076477780592b260efc15483c5063619b40de814911823f8c7f5896108ce4d1a1e2ceef0142069cac981b1007a016402d802d078a18645f543c59f9630fc8d081c3101d0efe16d8b5e86373f540edcbd30a462faa0a4c667037a23041e68961063612d48858fe0800f00e403c8d63000e03bc66f400780f200240ec80391ac6359c6b480071a261efc777814905b6358cac9824703b509462918b6883b72ca4bb08ae6834b119c81b41498f7e0522003c6670da6069434482a504a244e425a9589037635840008007006e4cec67688c5038625cc4ae8d6b0fb61bd201cc3670071038e18d8983130e09dc85c81bd2b123b5c00082a5267500e601c80e301d6370a071c00900f200e46b48eef007a00bc65a8e8903b2038c76f83bf0986119424884871fda3f6c0ed8714877f01e401c8d690547016c3dd86c914e5038e1df80e2807300bc01c82a301d63662151c0391d0e1b4c621800903b23bbc15180e31c761a241528b5f05be39fc424912504aa1caa151c079007233fc74386d3001202cc0ec8eef0f760efc2488e3b24261a241528b2b0a861384181872d04ab246447640398012076403c803904aa1eec15184cd22720f12266c2a5055636721e2c1bd15be0f14243925d25d2152a265c6850d123b6a151ceef04aa0a8c239c0eb1b810f2e342910922620c0a151c0b3014206c41518297227206f41e28adf00be45ea151c66701660a8c0de9589006e0f2c1558cdf1b76365402f8487085250b492e43cb95ce0f1456f848716de510a151c8c112c244e4155910b1b7d0956ba4825507960a8a21bd34322b606f21e5c2a52e9244e40de83c581d636ea151ced7036e367212ad7490356358466f81b7837a0aac89c40398012076403c8eef036210dc01c8d6704aa0a8c76e82a516be0b7c7e68849224a23ac47390b9110625c499d81b70db10a8e02d8cb31dde028416d81a7035603747f584ef0cc211cc2ff81810a9638842328487006e4d1c959970c84ab00240ec8eef0f760efcba48edd1fb20a9489c81bc8073002477781b100f210dc05981d9078a038c01c829705be099c21784cb2272562400082a3267500e677781d9036210dc071866701660f2c2ff81810a96119401c8255054a2d7a12acedb04aa132a01cd749092200e4689970d086b0a9489c43cb9dde07640d8843701c602cc05084350796132c1528ae70482523c9a5805b01ba13bc23944cb9dae344c243842796de484a1e5ceef036210dc05081bd117223a41e58c5b1a26523c0b384272edd10d60599749086a06f445c88e90796344c24884c380b6129e6c2808a81c7028407182db034e019406e84ef08e6175c2ff95392afa218c34e81f888e7059c0d8976f030a0f1cb80938a886f53b460f44279cb602521e2c00903b201e477787bb2e920efc1e28427052e0b7c133c267227206f4ac48fc900024494872933a84cf3b5c1338ed4878b5d240c08039078a5c32213d74901663bbc05081b1084e10d66b08ed7291e124402d82a5242627a448892a2884f06f41e2c8b911d20f141e5c2a506050f1668984910d92501a1dfc7bb0d9257ba1b7c36f1e8d0d9e05b802e80f3002403c80f1096239447a58f4d0da61d7c33393232ba50c6e33395e083a3119422541a785b652d203cc00900f203c47288f4b1e9a3d24b8186672176574c41888c11e9e25848cc846508d656ec7a24079801201e40d3802f00aa3bbc12481d11e8e39447a58f4d0ec2574c85d88bf106245844488f4f2bda3d14ab181c308ca37ec9f594c683a3074418d88c5117203d474195d31fc5069e00480791dde069c7288f4b06ce3aea1cec4b51e890d9e7a68f470ec2574c85d88bd117e20c448291611e9e57b47a281c31bf60d9c1b7c0e91b510d9e16d83bf06be3cd41a7839c834f01e40d3836581ea039c6de41d181ea3f920d3c00900f21efc777814901ea3b620a4c0a105b60efcabe95932a71) (q (ReplayFast.packedGroup 6 0x202459f92528db31fbc4da879b2c064be21c7d0f1101d0c3e0008009071e0c3c3e186c90d8e0024ac982ab0cea2cd40ec862b9ce2109c28f9126861f0004187879b00120e3c315815b071e54bc3cd86d90d6f1cfc2bf8733035a071431bd06d136918ae00086b7061f0004004838f0c6e14dc18785c30a6e011c31587170f8b1d6431d90f88c5714dc057967b0a821a4c2e184650c4e1e6c02381ad140a0714315864b0dc61f1488d86150e6d1f1638a842502ea4dfc1fd8db88e6f446c95d816728ca512c911462b83f61a4c3ad875920da1a6c34c91130e62037c9bf862a8e6318544fc430f8e621d6431d830e8e6318e41874637ac0618da38bd44f227518de00480010f360d842a1861109da1cdc398802f0d260e3c3138047035a02bc38a86370db358c440746378d2606b40e2906d0c6e496421186d88e2b475c84c46d9832a494a31bc1ad0cae41b40b690d3021e180c96796db064a20342c88f948c4f09e497d438f9dde06c4373838f0e7e0b842bf86372b261f0c15586c90d7a1b1c9b48b3520da155ca068eef05c60b7405086270166095c0778091011a171cb1b8c4526c118de1c78eef05c60b743cd86d90a8208fc31b8e108c4f3bbc373862704d91c369ca8ca68df31f5419646d9871e1ade39f96030a850e3e77786e703624c1497d816d01660e3cac987c326fa0aac99986c90d7a1b1c3ac86b70baa1b6407790e109f91b664d49407000e03c457e8b050a36358a35bc6b701de024404685c7004247f432b85572c6d1ade27b89a9280e434c00386b68333475c0cc46bf898243d235bd6e513bd0e3e77786e7071e26d429b86970eb10e3e3cd880f1dde4bec37395bb0d1a1afc29c838f03024c647c480911c1d0e3e77786e70d7e13b4308879b260a05b41c783c9078e162c38b438f9dde1b9c35f853905561cdc276879b25ba1844407930502da06c434984d721a639c461894d7255e1adc3f9915f071e46bc0fa46bf8eb2150c2df907e8d6f4dcc7208a5315fa10c47e44693adca28b2346c03922be143a345c73b0afe1cd439790f70fae30920b5c73b0afe1cd439e86132e8e41346128557254e05aa334c0df24224cba31bc0eb1b7e08246ce429d853a368414c8d9c8c5736fc6d08dc11b3a1b5432d848e853b0a7473246279dde0d9612b802e81df0d94077450f847e1a6cad544378dce1a6cb9e4039aed6091a000c009000200e428788f5086e3d2a2b6c041275110de7a6875f2a7249242eb8821146210dc54d8f4f10622fc221bc821104606b491f84368a2704d41c6450f80021eec26ec6c92805133634497508987011c05b90be807300e400084c30999079e4128823209a4b040f381e30839133605b815a898719d405b830e840b2c941028b1e894f492421bc7ef1042205440785b92aa1105e20b8f84886b16342c786a11685069e05381a6884f50cc5e242ab97aa2f5c4388bd083b316e430192da80730aac01c800100121eec0ec8427008e535421a8b2b2a721fbc6474435811251849ce82372b6a2b9a213c7bb005e071440783cb2a7216fc97493f110290f2e40792490fde2084b5142ab8072569c0004207811a02442e3963682b7248c40740398072000400482ab02b6081c6b282091a25081e11082071db5056e00480010072056c155421d843a2fc2155c04729aa076407882aa878b196c02a8cd2877f0c6c552807310e22c4218dca5d10e22982155cd251ad2344c14c830311d6239c44182a98fbe260210ed3e317ca4ff4bb18fdc807300e410e800082b7011c0ad428b9ace20c46b5426ba6ee2d8210ec04702b607360e68d65043a3eb20e6c221043e353a0adc1fb039900e6000800903b200e40ad87bb160d09460788ade840b21c4593415b8072500a087c16d212100e602394d5045a00e43dd81d92b262fac5e985231fc207647f18fe51e12196c14f83ca807308b43dd8047007202e404e80a302b6560a01cc22d0f76011ca6a81d9035a02bc0878205046e094401c8303030223ac4bd86af2b7211948c0854a84a3353c0738db4846f4eac14f829d1b8508166b280e71b7d043e3dd8065021e0b9406e80d92e02415caeb85590c2256e48a58814821f1eec0ec810f146224449c581db950e066c563410f8f76076401c8fad1f623ebc7d38f030da60a6c8928255115500e65bf95b9102a1fcc5d185a3072a48ec543400180723944000810f1d7607fc79a410f8072076c7288001021e3d2410c8f3483b700e469980391dde394400082011d76086c7a481fb2bde072a0a4c911249d00e600080390292076c71d82051cdd076e01c81490002043c742821f1cdd0526000821103fa3b240008211042a3eb4087c05f001200040fd8eef03564d8c34a87bf26e20b647c2803d01122caca9c40ef99be03bc6b1407980f233fc1108e8480f308541098d64807300e403c810f19fd01e601c800104262b7a01cc001000e07ec77780a105b6069cb28806503ea04e4321826f08164162003d6cd042607f468940018002002403c8d33005e001c3df8f47016e3d2c7a6875f0da6394401c8da92e863aec0a48f49260608cc7a284b5162d05267a58f4d0ebe199c34281a51e8a05244bc828b23323d3c23295ba82933d2c7a6875f0cce22e44b99589046e00dc0e18dfa807300f43af866703b63d1498182511e9211948fc91991062) (ReplayFast.packedGroup 6 0x1fe44c644f7ad2e184c7c288690b1e5202266cb350a861124b4886410c06494caeb8167022e0612225d4070a6e573a15dcedb1c76086476442b598ae5abc5a4426d85760ad475842638da61bd44c986671d09076621b809482d7140cb75854281d305ac7f98e8703b23c3436b87b51fc61d6c131830706124eec0748edd04da37041c7974284db0a5c98582d31ace3f34100805510921332074c3090f6a3f8c1bf8dc10d8e03a4a028d6684c709b43da8fe30616098c76e82b115ba0e3e0ff8fae84c70dfc34a93711b8203a46b341d982d64c5c01e8d670f6a3f8c1c782c901d237020b5c39d04da10dc0b5830b24921ed415586b30d8e558c225942b26e20764131826a89bb3b6468980e91b3910de139802e871f09cc136c6c9061905ae363816a834f0e3c76f8eb1056e36720b5c7b52ac6069c00f81b3035e005c0d895bd060e0c2c046816b13d628fc51d852904c505ae0b5826d096a3a047ed8fa91ac23e34333868906c640620d3c7b5273658840d342639fca3c2415b82b11b7a0dfc76c41a7aac61ed49cd81a70d920e741318809100210da1c7c38f15320ac46e14437a7360c3415580b3015e10dc225c26d02d612d47408fdb1e0e3ea415881ff15b909b67f28f091f563b6470b826c886f17742f193a5026a58021cec307005d0e3e78782bd1b4109b61588adc84c71ed4ab193e30c560aaa0ecc4b51b7603a46b041a78dd2261441386bd2a75025647a800080a32a1c4378a88800307640288009000202540d395390e9a1fbcb3c85492ae23d1a0d3c1d900a200240008095034e1f5c34786752a721d343a1874f05d636a4a0186cd047234cc2a480e91e8d07660288009000202540d38263071e1cfc3e181a704da150c35b815a80a301440048001012a069ca9c87ef03b20e747a580472936170c2618668873b07640048001012a500c0d343898e822abc7c98a3083b3002404a80512a7207647a5436197a62f5443a8bd083b307643f783671e921dc4b3c854b01c63d1a0ecc3670d5101461318009000202540ec81a7008e014438b84c325f101460d381d90e7615fc02841d9834e1f0c1b08367008e076436c85370f89076615590f303b21a2c7a243618d26069c028c7d700a209b605b87da80a307ec3138f4b1e92196c3e1875b1902320c1b085c30a6e0144136911b257613dc39b8a6b02ce024c2eb81c523f901463ad81fb1e921194357897f1122281434d822b03f234cc79a9255166e01440e193eb1bf50d860fd8f4b1e92196c3e1875b06c236a4136822b086d09b66d48ebb2d3222b2131c0950002002426e81a784c654e41318eef034e0b7475d82e31b52015c17082971e96394433380a10dce1f5c90787490e9a09b43a780b70a8e3d1c3bb8bf706d61b0c7a442639dde069c16e8ebb05c636a402b82971e96394433387d70eb60dac1318f4886d74bcc66942638e7e15fc39e873905c60b8405086e70d7a1e6c363865720da3d1c1b58605016a098c05b826c84c736a47a180a11902320c0b68257122e423c1e987cf06523d3c41891530332098c7a293e3156e157c6fd812101ca171cb1b8d3286d70aacab1839c834f3bbc7a586970712112c94c836b0d1a3d243b88b5f158e03046d481a7292e3aec12088ca8d1b4bec05b868f0d524dcc75d88cb0eee3d1c2a5889509221a32465cb0716be074c5d146a98d9a19a62a58f470eee038a225c3891dde3d2c465839f0d1e1a6c7a48ebb0ee24bcc10243899dde1a5c1c4873b0fde4a64334937f1b510e2677792fb016e02cc34b8f4b1ca2199c155844b0f86143c1c4468d9b5210de0728d3287133d243ad8f35101e086456e83891d761a1c3548979117206f489a8f451a66121cadd43898d3632949b99371086e36a48af83891a6614dc0608a468a1f1a34502850e88971af43cd86c71e8e112c1ce491b840234ca46cc0f31a6522b602b8cd28faf06b40d88eee8d2f3bbc373973688071f8c2014383870607f41048e84870738ec10a8eda812b0d9c04a42ed8c8a1a5cb3b40fd833e2b1a04ac0952ada03f20dbc2fb2b6905ae76c84b51dad03f6004800102d6025407e81b71dde0bb43a6854721e223645f880e31fc620c47f341b7801200040b5809501fa06c437382ed05ba0b84171874d0e921d3c2a388d9160e06dc5f880e310623b647f381fd2a450bb607e81d72ad60bfc17d8b0681fb55b41c187d70fde28c4456891b01fa1d342a3891d01de08ac1768c8f0836494a48ec047035a027417580b9038a338207ecb5f17d62f4c291891d045603f248ec29d253e0a6678482991db103f648d87ef102a56e407e491b8d9a08e42a580fc915b54bc1c1c3830faf1de43c188ad24c23f8a1c1ceef0dce06c41c182dd05c21d343a4874f0d8a08fa1c1ceef01421b9c97d973701664a64907836b104a05b41e0850f14621b9c0d887ef0d1e1b1491f87d70aae20241c1925300f62d9a1c1c613047a49a41c190ec91d3066c54340fd81e203dc07e4095801205ac04a48d98ef21e0c7f148cb9dde0e7c347869b047d22b63bc877f1fd505ae1b3816a91575bdc40747db9246495238bd44f23591b662e18717009e170cae080410e2d1a2e21384311ce10c3e5f0887117bd05ae000830f0db2564c3e186c928061b1c35e86c90e5e1cf477793050362028497d816b2532209405981810d16))) (q (ReplayFast.packedGroup 6 0x2401286a704a654e4a6c871705aa1d342bf86c3214606cc5178a190a4a3f8c7848fcb1f1e1bc41d98a128e2f0094004953927361adc36186b90e1b28bcb0b46b78d6e3f943af8fe28d6f1dac3bb8ff28d4f051413980a1058e54e4433906b1f65094e01280090d4e54e4129874d17ee3f8c7f097230ee22c1a129c0250012094c00046a7804a002400095632a72536412982d7216a1d3431e867117ee3f9c7418ed91fc63c247ea8dbd0076578c1ad83451c3a52147c74253908e0a5c924862d0bce0b4c27f8bf71db23f947f18f091b7a1d7c34486d704a6224a346c06522e518663168e1089bb400cb42402586ce0092260cd250d1a35a215dc61524a508a615d82291f5a07fc74242ad80ca4aea04ac0951fae11b46b0409588ce11a46b24025804a025414287db05590ae69d88ec8855b0094597809481d3147c2918b0e804b002404a802501d1098e6df82031b3100968ca879d04c61cf40128ca526e622cc156915f15510ab601296bb0f3a13da012c2630f3a009415687ef101a171c33a42ad8f3a05d43f791ad101a171c04840258f46098c8c9873b0e7a1e743ad80252b9e0ab43f78c8f0ce90ab630981450fde0ab2145cc8f05150ab61568e8301da3662156c30d015e00f4156828b0b8e58dc04684650572598c1018ed901da367215ccb5d0c323f8476c91db1b790ab662c8203195d0a2e0449253003e1c52012c2630f3a05d43f7873d0f46464c39d8613028a0c3405980af0516009495d80df2b66018c03395d520e61cdc70a82ad236e19d2156c1750fde10641568e831cc2186455642ad8cea171c3988cb1195a32bc0d28ca8851705d456e82ad0d4e217c33a915f0b8e58bc0b693ad07ae489c3e7904702a5098e3ce8e1104c65aec27b4263828a1e743d1839d101e38440ba803d0eb6098ca4b94610d6e059c1454263861a02cc13582ab2cc6163c33082b904c608a415984c11b7a148c58244c1855a1a9c0608aa31386102c0488fa508ca3b249948f02856719840dd97051182147ca0042638b1e598c26e868704c60aca15cc26b055a1a9c20f842306be457c09c87f30c2a0ae4044809100c213042e1920a8573598c2c7866109ba1a1c80c82b399be0abc69242ad856636741568da085670ae41598eb08db31afc73083391bc51afe19b834f1c051adea0397212b9d1a9e6dc8ed5055e3c122c7ce471c760abc6cc422984520aea0b5c1a7013a05aa27bc4f71d0a33fc1118e6e89ef13dc10b82191ac913de7d6821b1a9d0efe7f68f0b056e36fa18dc0e501da0012145c9471c2908a610682031cdd03a60748047012a0a1405c809d2b7e4c5c004828b165e08a418482b5834e09aa145c0950c020a140d6828b061a08a43f79249101e400c3508aa6851702541428047061242fa0bac17514e103a604a839d01d1076620b82cd258607da0bac6d90406083c67f416bacaa02e2074c02f03b2002404a80e90f721d6c18581751fe63fac7438f0d0d0a098c6b3844b1b8205ac15b8edd04062b72131c66104364e9c89a41758166025418581d9001203a43dc875b056a05ac0d38add04d6211c924862d0fde05d44da8543011a018473a4175834e343c36c86d30996196c3958991131e25ec4b990850d4e098c232828b23961c5c2358d251126337a0b5c0af01660c2c0b5936f22be48a20b5d10302d618b4b7884f70a86163c2e19187083905ae18d84cd077e05ac2e186b722be270c12581f303e2109424d86450fe244ec0348e152dc222040ba870c8d6f06bc881871524a505ae2a186110d6e457c2e38b6f049652042f0816a8d6f01d4038943315190efe18d81af22062c241df85370b861c549b58c2d185652048af86748b1f170c0d7861523ae461c12581f303e2126c31c87f10d7d0efe2a18611077e457c2e3824b294513366928d69056e337a18dd10304d6184cb4b84f70a86170c2c79480856b02bc059830b01d21ee43ad844b0636211c3099697249218b43f782b520ae133435b85370b8627ba35bc54309c213c439b96e10892171c33a8d0f0db21c5c36984cb0cb61ca44c8897b0d4e11ac692868d8562344a33ac6690cea2972334c1a114a913364f48add1a1e1b6436984cb0cb61cac4c8898f12f625cc35386f708ca150c26684f10e2e1cdc313c43116b50c6e07487b90616112c05780b30eb61a4c313866920ae1a3423285370b864aec06f80670c2a059c24d831b1a1e132c35b841f0db2196c353897912e6098c14581c31c2a180ca6b46d99d0a35941008eda851720c41458e8b04363fba35bc5c322be1fcc2e985a486370aac584867510621bcc18d89471c2a0a2c7f78ee11e224f047fc468d84d6415c34982ab0a86184427884cd0d1a1c5c3a1842501a61adc97f868a8d6f1c5c34982ab0d6e1a2c9e9942d0576074c50646b78d261adc36c93d3285a0aec0e98a0a8e870aac3f9868b0e6f154c86d47179fae35841078ed68db31adc0ee842700ea358235bc8710d530684545468da0ae1a4c58486750636457c2e38153084a045406989d7005919d60d08b048cd309ac136c66904da3b7c1568f0e8cd33c147e782b11da9189e0d789a918ae2d2403286390c8a04e430a802d0ab2073c2dc8ba88b1f06bcb4b86132d5e1fec09a96010b8a494a27bc4f7035e5a5c309858f296e1fec09a8e750b1a58022c7c24b03e6) (q (ReplayFast.packedGroup 6 0x21261a78faa85330a647a347f98cf61c223edc10323111f1626a847c8f73065c929478395a209023becfe11ac611ac7ea47658eca1e0c3be8f488ecb3d1c3bf8fe08347068ca9c474f8f2208fa370c0912352170c03084948347000456881a2889f21c4519436b8b721f8c40642058cc20daa0d1c00100ae1e5c3c8823f0345069e215842d2e69068e02b80010f221e5c3a740578346000402b87ef2af6113a0d1c00100ae068c0d3911883471b840d1823f03461b8418681a704091b8602b800104ea069c3708749860e1c2a0d3c1a30e921f0402b8001034e09ec33d86e109aa1c3a3a4c00100ae069c13d867b0e920c244d2898a8e93000402b9301034f068c0008749034e13543e041d5803649920d3c00100ae1b840ea81a3034d1d2602b800105021d223a9c01523111d2602b874903461d943a982408ecb068c3a4874f861a38420eac30903a91d2600080570dc209d4183870e834f069c70846ed89de02b20d3c0570002430c3a481a68347015c0d1953900021b2498041a3aa721bb400080570e9e0a0400087a9188a1b84337870f0d6623bc3d487a72736068a3a9c0a122191bb6376823d0ea61bb400382048ea71bb4003874f8d923842376c0010cde015c37087a904ea1c2a148c291013a48321c1c6c90d8e023215acad1000105ae27d8ded08ba2d0a02bc00115a2015a052cbc50a0e2f6a02bc2b52492208400086dd02d6029402b838304d21bb426a939b247e08fa376c7ef2b3e52ac9e385c3252e2a5a260c17921dd112e07b88d8886b03c400242b5aa7205ae0528e6d00ad02960b580a500020a3492483070dba1c2a136c017005204820b5d539014b00043d7939b0f52015c21a82b5013a00043d787a900ae0c24185826b04da02940b582432006545cae7416b87460aac05c816b009200f430190cb0982109c345846d1fad0ad600087af27361ea402b8309056a10d63f78243060e205487d843486271354acc43078cee57d20a4c0b10291015e18382b300ae0c1c1c1809d00023114003830d0cde00f41898a732736501ca30849304d254e4a76802d02561a44b0b4383853a0bc486e431380b64e7414e90dc860f015c183838315ba384414e86ed06260e8c22580f109810e0e0008057061a1e9c9cd830707060bec376cebb1dea0ac47a6438384d62794afe430780ae0c1c1778e11062f106c99b4313a792208428287c127361b1c4ed8710860f015c000830d0f4e0c1c7a386ed1db10c361c18ebb25e63d22183c057000e0bc4a0385051229001e18980071d75015e000805704c70a34186405784c6015c169825284c7015c1698619060e00043d4930b02e9069e1318d9c80af015c000828d062d015e0d380010f52015c6ce8da11b8636646df86890dae1984101874f108e38423a7c75b15ed015e00087af0f521d243ad81a7160a1d3c76c8e831fc2015c635474f8a46145c57f924716011d2600087a90f5e03b4b9144bf853e0c0c47588e721721f7c25f439f8d360b741cf4237846e35ba1b7c6950d3a5be49e58038839b07347a48f35044634ca03cc0791ca234cc10d8f4881df03bc1b78d328e8708b424880412879137626e8a448e5759bc2134729a2be5be40fc47178f8647b43dd42518cb6568436a91fa8397460c12881ca8e1b11942a546c581e63f8a35bc68f09e642522c7c05d210d0a7614e969889f30104a2744dd900220248cf8206876701d45e44313800e246c728420586260812134c269145d0ace1598b0686c72b94574887115d50c4e5908aa116450ae6ab48ba085672c1443a8b08834b09cc18a415b902a170c04840259fd61d7c7f6400186ce009400082850c02056a087c7650ee23fca071d3d30fcd009608780250012000407195b904e655740d240e3821e0acc0008025062a08c4004880f045e1374add83b32a721fbc40a85b917ca038cbb18fd485670024012810f000209ce16882cd04a718b4a9c410f804a00240008253062a043c2a586cd2b7206969259538821f0024012810f2a721fbcb3c80010012009408783b304a60c4c139953917a62d7c3f780b3062a07ec4078c8f102a090c1b195bb0b72022cb31858f05720acc1a791af1c3638840d28e1c87473b6478482b11fc90d8e64792130485043e00484f9021e09a651488751465043e000802504a60c5435d86c50d6e0024a9c823b062602bc059827304d21d0427c87ef0d9a3e4c2ab86512146043cac786a71d06358c7d58fe706a2052c53742698fde184c36695630d8a1aec0fd857f0ea62fdc3278e831db23c246b18fab1d2a428c99288b7117a052c31889051b7a0e841d1826901be415cad98363069e410439b83d10242380a27cc001004a094c18a86c5001254e41898273015e1b3411d8a31145e1c34851410f90121f3c289810f083a059c8eb873109f20642386cb5f2ae23b647848d631f560abc0a58dbd150e415c1e846b7804a0024a9c939b0d6e1c32353c52b1c45094e12980250002152c2a38457001254e43a6862d24920b4c73a4305860a5a747644305860a0804a528e6e860b33fc0ff8d4e84a70004129828b860a00ba129c0010012009414b82532a720ecc5e98b0702ea5c8c01e8317015e1434291893505150ece1d98fe30ee23f821d9c7770efa3faa145c025001254e43f7800127361adc3168b0705a60a2c0ba42538002) (ReplayFast.packedGroup 6 0x143e5518b0915e62be45779495161513765599769158513362fc8924861729241ff8a7885d300bc1f4802f05260ba426685ff13fa4a3401785bf2266143c20f80b7027242643f0817f0512137430c858901e20c2a30cd7571511143e43d93f302fe02dc14480af01660a3c26e850f0e2a167e50c86f11465143e3f082e501ae1514232850f0b1334c43b18d5a8a1f03c46fc8eb91c9e050c02a91c104025c4a266c36305d21084486942705d210841f5890d016e0a4c14484dd0de2133226ecd5901e23cf2266d77b2eed0c4e551819b14a90ba61b1831320a24c4c0b391b30bfe21b430783db14420ba451b8bbb174e1f6c1c18b8321660c645b183ef1efd0ba60b385ff0c1e288498991b307b60fac225828905d1112e20b975b094e0dbc22584cd141e2e54859975c899b0fdc47f8b4f140e42ca253cbb911fe2e92225cbb311fe2e7a20bca7b07e629e21dfca8117b22de4bb48bde856b0ad49cb8ba686270d8c189438387062e0a189c31305120faa189c31306c70fa401743138626543443681a505d20faca86830d03362b24a86830d0bfe066c05b8abf09722b049fa821c86270c4c43683db063a0e0c1b182e887132a2453d8a49150629fc54085f72efd0e0e5fa8be906de2a2a1b1c30d06c60dbcbb98ac886df52c4a59436395860fe45d9431d82fe054215ad39305690c4e5598b7117060fe4174c2e91e6d0c3653d83f914910c2e0a18df885d303c46a842b5a6ba2ae214ec139282a575c0c842998de25de2148c7dd238d09ce2df913284c71f7437891c684a70a24147823d06f23772119c43f240108b62fa88c8843b05fca5f41e78bf22f3a0ecc5f72505069654581a383362b2a0adc5ff239e188a02bcac115961c9c55840098012000602b81a302b6069400082cf04c506960d181a50616015c000815b06fe0c1c80187af0f2e0b3c156951723fe1c3a0d2d5390fde184c02b815b03460dfc0008815060e16249e381a52492175c2f580b72e65069600080570346056c1bf880f051a479a0d1c1a500ae056c0d19785035e53b401e934b03b204c426e915e83b35e14b7c94f8834b015c0ad81a300ca06bc0d289a918ae4db431c864703b201e470882b32a5a205a0ecc05702b6068c6528065034a4db4253805702b6068c03281a526da073470841a5805e00040ad805705ca068c0e481a5194a105c30c953900f21b1c3d387f30d2607ac0d78705288a0aac4ff84030c55069600081a30392015c0ad82e500ca06bca7c939f0c72191c03c8ce11c21068e0d1805702b601940d286c903b208ac0f342058d160aaa0ecc1a50d920ad41234095812a1df20d2c1a300ae056c03281a5046608ac3949539269e00e20d2c1a300ae056c0328001060e0694a4e95392576205cb57831d10420e220d2c05702b6068c032822d101e54e445587ef03f220542dc96db28d2106440b41a382b6015c0d7800105d20b940f181a3046608ac01e809d0c5a54e422587c10fda135434994450171068e00081a3048e1b3436482992ae2358c0788f468347056c02b82e9000208b40d187c1008e0a420d1c05702b60ba4172825282b7069402b81a303b208bc0ad41d980ae06940d181d902b74dc434e805f26da1ca40ad41d980ae068c0d281d9045608cc02f81e786de44b422541d98002015c0d181a503b208cc02f87292a7243743f79249269e08dcabd86dd03aa09ba0ecc22b0466143a0d2c1d90346000413181a5220607640d18057035e000418681e72bfa0e0c93e823715b9079e077927d0f4e08dc1c18362834b076402b800103ce1e5c0d241e780020c4c18641d984e6440c02b81cb046206bc000830703b20814924924d0bd65cc40f342058396076400087af00ae08c48018273034609ac395927d258e13341df846b0439076602b81cb00020c1c1399103035e54e4102864303b109ce00086db03961e5c3a441d9851a1c2a0d1c057035e0a740d182d1220609cc02f822f03b254e43a7922884e70a7400081a304e60c240e48057059a0b4427b861884e709cc0d1c29d00ae068c0e5805f0b3e46a43a7c05f22be171c83f81f68c6f0c1c31b459f80ae0a740d181cb2a72017c3f78c8f23510e0e0e4807883470a7402b81af0002072c11583072006068c1c191030f82135422585a320da56dc2a1909920f6494a225d259136a00e21c1c80f03c206bc3ca81a7167a49644da8a008347015c00081e3035e068c88182052a71068e18381a286271e54077430d800254e418980ee853b0a7402b830d00be0da601e8382861b0a7400087a70f5203ba14ec00100ae1a5433781af053a440cb0b9538853b19bc0d1c6db03450a6626a854a84e709cc02b40a5814a2f420d1c1a32a7108767ed8dbb056e3c1a052c0a50a3614245e04205860e585a0d1c69b035e1d341b440bf8b1a167c98640578346015c10e873b0e7a02fcae780010f2a1e443b28797056a0c3493e8add08960a6205fc057000208743c88797056a0c340d1873d24fa1cec3ca875b053a1d3c5728ae30a2e36f47f08e831db202fc102474f8002087402b8797056a1d3a3c1c50d0a462f6a3b2c7910f2e1e0a10ec00100ae1b6c10e8749851a1d2210ec00100ae1b6c10e80b70e91087600081a30626219c3b280570db61c2433c867721020872433c00100ae1b6c8ae80b72b210e2613487470711)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f32266c2d305d61ef225cc5a926cd12b620c91b689532fb4225c1a115110efe2a785f712a50eee2948523177d0e2602b925286df4fe45f1430d8bf24a3a174c0c105fe36ba0f3c4310bea079a14ec2ff16b50a662188a7c84e721bc14c422d8b5608b202bc05711e9098e1018d1e84a7210c8cd921a83cf114c82d41a38fe604c41c6414b979621bc5e4405180a22a2a02bc8790346015c53280572bf214142e081a30bfe052c436860f07b60d8c43d829d0a8a0ba425682b506de0c341c481e704c60e0c378829904e6094c4d98949238e443c3ee8b6c84c72acc55e8ac304c62b1a1c4cbb917022e944488ac885d315140b3922b14421a4a14ec87b06c6015c2e081a30bfe052c43683db010e020c9fa829d09ea143c15a82e906df2fd45f48b83174e2b2c5dd81e72c810ba618682b505d252c41b783830de20a64266894287072edc5bf949517450dbe5608ac70602584a174cbb917e22f9c5ef82e915910c365ea8bd716ee2afc4648bae853b15fc4e1844b0e16494451b8a2f146628745088a1880af068c02b85ff029621b41ed8a7f151616fc1868a89053226cc4a4829d2eca427c01783e907d61fcc19c93f501150a761ed886d00ae2a2c0d18a7f15120c3414c89bd129a26cc4a485ff1506153c53787dd1f0e29f401783e914f60fac28a8a6927e64fd41c441d5912e03e20d1c36329bd033e08488c680af066c43c85ff034616d40a5909f0aa6015c1dd813f10da0f6c14e81d513aa2acc4e98abf2eee2b2cbbc84b913662b044a48363157623fc28a8ab915621fcc19c808b2346033c09a41d58bfe16d40a5813f03aa4a34243862a853b0eec43d81a300ae04fc2ff814b10da183c1ed8bf3158e2f4c40d81d50bf24a349fa8505090e11fc8b687d90ffe127c39b802f136604e41f48949043a46345d141a390f20eec02b81e710f604fc2ff814b10da0f6c26e829d03aa4a349fa850509521bc40d1802f07d20dbca58838316f221041df96be89532fcc3958be483cf17dc0f34057827e17fc0a5860f0e9221e42df869d0aa6427c222918f0116484c00f802100be018419c906d21361ffc3f987ed095242a40bd944b23fa4794bb682b508420bdc9bf8dcb0336015a34ec879029604fc3a483bb10da0f6c0cd84dd89ba2b2a1ddc13f10f61d9443c8bd517e214445fa85ff029621b40ea93f517be00bc1f48bb90d3a207c09c93f3262642645b083ed0176439a067c0cf07751d960a5813f0a221d268c781d48a2750549a085128d27270c8db85450d26035cab2841e8e17573c4e14693825a15144638171122118ae0bf93d0895b1fcc09895650d3e1a4c256817b26ea4ecc485862a8d27017ca0996368c5717b43ea948489eb05fc34f444b822a21fa19cc05d00c242820eac1d5004228020eaca0103aa004400f805b0e290c3643d8a8685d3058ca0b41a397d2206c0d1429d97ae2ddcbb48bce84e72fa44568b7a84a72dd44598bca843b2eec5d7951b2c222ec20d1cbe9179e22545ec414b90f2068c13985ff10f621b401783e9251a052c5438bf317e21df45db414b87b621b41b381a305d209cc01783e9061a21ec2ff928d0c3e059c3078a21043a4c4c9f987f302720fb4a0a909901761f840a58bf517022ee45ea8b610732207c17f851521ce2c244e28bdf04a61ac49fa817101a604245e4942d0ac62f9a0a5c21d0272426498983ed0fe64fcc1ed827307d20c342ff928d0a0a52c40a586f117ae2d5c38590a108a213c495c8bcc82970fa410e813921321fcc9f983db04e60c342ff928d02ce183c510814b09e216942ac80b30539052e3158293029508761ed827307d20c342ff81670c1e288434e8749089652c41da8299136625249208b6d06de2e7c10e86f127ea0ce21dacb77072a2e6a19cc8670e324b4c34989b30532550c2fb8bce861b29ec5458a8914fe4a4c4d989490a2a0fac9f98a68834721ec43683db03462fc456388790eca2fca0d1c879005e0d9c2ff886d03464fd418e9427063a069443682e9063a0fa4a58830d0672066cbbb433985d20a4c27a430d87d20f6c53d8a7d149229bc1868a7f02c64a4c4d98907076a0ce446b821d150522460b1890883470c74a1388cb03460fa446583db1122066ca1284b9157d232e5458a81142229fa464d495173522ce4928b98915b2f3c5cf85f9124a2b0a44ac7192d7e0a62225c3ed08952246448836f03362b0a448c19b15652206a4a8a328ecb1d94a8688e890d32e04aaa8a888e931d24545486796f20e545ce474997060e545d3451183362b2227ac17f19e1052e0a58d8a87d729ec1dcd18d14f10ba643c874902ce21ec1748bf3145e28c4436860f07b60fac1f48bf116fe16fc0bf84f5150e5da45f292bf077214421f5c87b05d21d240bf84f5150e2edc5f985ff10da2fc494683eb0efb16fc0bf8a2f1462183c1ed80b7015e02cc5bf91d711fe5da45d18be50fe64f4439b847704391d261b187488ecb2dfc5f293fd0bee5da424f8a87136624344a4910f17451d2643d82e9176e2b1c5f88bf310da2dfca4a8ba3121a23a2395d76916fd1ca68eb90508e1f58ec6d743bf8e320efa385cb7706de2f3a34ecb81094f2fd42538a888d275d9442789c511e20a645bb8baf11fe2e6a345c3f907ee2ac2315d75f2dbd133638c8b79179a2b045ce84cd17bd1626551935f15f1) (q (ReplayFast.packedGroup 6 0x8472f8285298627341f4909d24722cac4368a2125360fb42e788130d461944015832f085212ec07886471e563d141a08f608c8f45fc50b44bb942e4e6c28284bb1136225c4e0857b2161173e3f491f1112e01bc25dd10301764e6c282842901f228c45128a17143628d4305917f0fba1da480f43e9804e00ac01080190ca215fc30893cd065e397ca6189cd08524bfc2e3854b0dd64954364886d102628843f4929b07da1c8a14ac5c702a2469454f4257803200ac32a869d1385069e2e781a70a0a19442bf8611279a00ac197842b0e9a1cfc0138019017210a497f864d0c7e008432383e902da095c94d870907da0b5414a94c3139a152c595885910da042451c8a09144a285c50d8a350fd617dc8bf84ba8c8f10ac2bf874d08524bfc2e386110ca218fc48d86470bfe28843f3817902a2469454f89f28c8f10ac2bf874d123618449e685cf034e1944015832f0e7e10a497f854b13e62734323491b8afe18440be81831441191e013802b00420064a6186510c7e1f9c72f45cf8ca215fc30893cd00560cbc215874d0e7e009c00c80b908524bfc31f84f305d657e44f9887d0fce54e419d828f04f20ad4328857f0c224f34015832f0032009c0108e5f2986273435390071f960d047cc427984f20a3c1e7442b86ce10a497f842b2bf6173c63194cb2e02152c4e68315004e00ac0108019139a530c2e786510afe18449e6832f0c7e1f9c72695c68857191c215898b123510ae323886d0852006401392ff017219442bf8611279a00ac19785c70aaa10ac01089c3025a46dc4f680bb0b4a0fb420f87e910061ffc1f491f110fe397c03781090302530cacb93d510321c8c311909d0a0a5c0407c8897803200ac0138021112e22644a486b1109a290451e856314851c8e5168a39146a0eec25c8a988c8f009c00c80b90b8e15fc30884290aaa10ac01087232e4a27640468647154e532a4ecc5c70852009c00c80b90e464bfc31f86c9136d191e2bf85c70852009c00c80b90e465c9432380210c224f340fc8555005610aca61808d13b22a9e09691f10b4927660108019011a15fc216842b004e036428187a30f3625d44ec4723965610a497f86510afe18449e6802b065e0064013863f00421c8c48d854b236e27b44e6841f29860fa4a9c87e718152a965a98c391575135e30184d7218d277e2d485ef13bd2a86954869d03292a7695194ef13d90fc60b183f095371f6441c91cc953317cca204a97880a13449e1478185f21e0452e4a8f88f6122c2d24a71a94e2b12535c11b254529966c482011de129863ae87612049161e2c38f631ed61d847b645878b0e1dcc3b38f728b0f161c7b24a5da0461dbc3bd90308f031da43c090268edb1db43bc9030915759846bc91551a05029647480a4823b16ec08e94d28f0b142c4558719132e1e1252ac7e3248512ee25d85628d7f380435f834b066a377a529cd43067a33f2527d6f903e51a9e5fd86a6948f17044d18910947f02446aa4a3b82da0f52353c6a717fe147c6024a1d816652e2509c5150e360bfc56d4a0d903a5532456c64d1159282e378852507fa0bfc38d87eb246928061fe93fe93ff0bfc38d869293fb1f74085971893f30494b1348eb8a5a23aa4adc95b128d27ae698936f1d71278e0e986f11d85277e3788c3b25c51aee32286bb0fe258324edd10704dd275672f918b0f9126dea9b8814934b0d2c71940238046423c897802d07a60ca493b49a380f65a9a4c8c7dd2d3d263620187e52e59262e215842d0afe4444a4c49898a524c224c2c9850b42117c4db4985a0ce140c2f4819884bb170c12e497f8fe2170caa4497d9d4a3f0410b8d8892f75c5428149718e3e59fa4b6c5f10bde2f3a464c63b038a23224aecd4101d6339a4adc11b07c6256a48ec31907ba3e5a48ac9150342247248ac9151539254e40e895292b744fc83e495387ba52ca3a9c7532d9d25463158ff092873e7c1d68f16926b0f74b074929906a36320bbcebd11124dcc62b8ef71eb20adc6d5412982ee04a4ae496f4924707cc9d294810c721fc488949219b2635dc2af8cf282ef04a468581fd1a3d04a66a095c91cb9008e0bb80230251247e6f88e36923b066c56a4915833e293a093c12707fe41dc8874013804e006c00980231229246e8888ea0922f0cbc72f4915a9fe5142456c63b0c8622b20abc32b20e6055c484c01d15f5241e17d8c7c920b5b8443547498e9207d2477c30105fe2b72391c6470c9a1d449cd400f8e46003a475c71b12f9238eb0d905524a9214e39588e310a523a6294952691b340241d48f1e91af145c5ee471f9006467a2c3c75d1ecd115630a8c572c12520212ec7f1236904a612e90cc801f1c7c007812908aa161a429c7eb07fa214a465c871174d113e2278a3691931c0c9eb48b383a60ff475e48ada09a55fc37386db052922ae28596ca9153010c8bd48958d7622aa448d47d13cd079e28381e68d6f0b8c35b46bf86921afa43cc65b233101b609d806c905320a4ba048678cce3b3a2edc5db2c551a3616d868c855b0b3c156436b8fda0daa2b6c22b0ad9100e3f6840290b3015c56c48438bba2e223bed35327491d962cd91fc8e931fc442c472b87fa5652054c59901511c2e0fd8d188d3b035c2bf925084cb20a4132469390ea57c2000c0011ea118ae43680008a1f0ff445444dd8a2e) (ReplayFast.packedGroup 6 0x2b5c0174b01ad4200ba556d631005d28b6556802e93cf535c017492f945a00ba469d365005d1c16469802e8bbf177c0174283850600ba149c293005d0a3e147802e850b0a140174289851200ba146c28d005d0a06140802e816702cc017427b84f600ba138c271005d09d613a802e84b7096c017425f84be00ba12cc259005d0986130802e8dfb1bf401747038e0a00ba0e2c1c5005d141e381802e815f02bc59541418a0e10c42fa854f045a41d4497893321fa230c0a085628c171024a2e43ff815e0e0e5f580b7833e0522057cb7f0052052443680570bfe57e4afd8a970a0a2fcc5f88be50fba17dc0578ba307060ffc920892502da27144e481850d6224fc08485670aca5a7c2bc8bc7231e14d45e98bdd0966518a057ca9717ca57e4282860f0b8e1fcc486869f00de042401780af016e24445238bd313ce4234834805f160e2f1cbb1860b193e08346304af7a2ca0cbc31e86450fda1b3c32a4149958e04b45a6814917d62b1c4f68029138621b40848119022a046c5718be517ba145c9e289650d625b4c5f84149958e00a44e195fb15ed02d605a814895ef12ec08c81150d3a2bda57dc02912212a5e02b93f925fe046c4ad8a972b752bde4e1802910fa12ec2e08119022a2b8cae7913295eb14349ff858125712bb6096861500b64fb40c88f9507f254a2575cacd10252ba6af28714855309dc1544ae78c563fda26bc18128f5006600c84d6948f0064523495b8032256a50ec0191439008e00c8022931b00644c64ae58032511a4c2c01913092b8e00c92e095c30064a7245138032144a119c019046518de00c863682d700640b541498032052256fc01925cd1cc600c87308e2b006438a41998032066256dc01924ed2b6600c97288dff006437f4ad780325cba56ac01920951bee00c86fa95a70064a964acd803241b255bc019242d1d9600c8764955f006461248438032210a556c01928892aae00c9560954f0064b564a9f80325a6a535c0192ce1290e00c91d694830064b294a3d8032540251cc0192c4128d600c95fc94630064b0c416f803205ba516c0192b09289600c95d08d6b006435a443d803210f2511c0192a95288600c938a943700649134a17803250b209ac0190269211600c8844941300648974a018032422a4f9c019216527c600c8aae93d300648a8491180322442388c0190e21276600c90f693a3006482649cd803241f24dcc019211d262e00c90908caf006432b402d803200b24bec9311c09246e4be891b0432086c6af491ba2e239f244dc85d2e291d4602b887c89931f2402289d50f92397c0809047104e1d44090859d02da512c325863d0991225e5d18881974a1bc45cd48419f4a0e4c1cc8a7889931f2472f81010242164496b84c9166a00643e48e5f0202048430180290146475c25793f524a51d4601489d50f92397c823882703021c8a394c4650d9d1c8e00c90ce8db300642ce859700c644bc855802c8d171a2ca798aca8d7f4ebc55146938cee401232ac5c710250f6695488bb065e0f62329c0190e51194619b8aec81c7192c07145cd8b9a2102326c5b927a615cc23d87368b2b328c1a78c368b1717b42c5859515ea5602323c64d0c8e143428b8c048c9b1464292852d1801191e6038523180515fe8d0869c87f31fbc3f9841e805300a41fc81a1139d0fe632385c7146627c40148617145e09a42bf89d30a5a21fc08483f88c8f171c51989f10052194c0d686410366191c43f81090236288c3f387dd2da6397c46183db1372547ca9f8a368c8f274c2bfc19f00510fe608d8a2307ef4f1483c96d287231f7473d42738ff606bc0d9841902720e42136c825275900a6514956d145200a44368b2b13e2015c974826c805315fc51483f7146e00a44e989f104e605b432383f884db194c32087e704da4fba323c9f100ae06b40d9894722c509ce4e98273141d0fe60cd89ce84e7066c4e788812acd00a64f880570052005c25d931d04e6283c1fc93f30c8e1edcafc840504d90fe601484bb002e4c7443685ff13e2015c50383f911fe29ac4e74647945e193c0d68649036627943a88e6884e7191c01484bb002e4c7443689f100ae53fc45d840f140e0fe45199241080a27143db962911e228bc05b82731431191e01484bb002e4c7443689f100ae28cc1ee8a0f005e53fc45d840f016e281c1fc89e51432101450587b7145d0fe602b81ad0366458a1fbca37036206cc514805707da0f3c50783f307ee0fe450389e527e6274a2bfc1b1035a28a402b8eef005e193c320857e8b9f193c32086230b9e460231fc6bf0db1173e26a8a1e8aff02dcb0187088aab02bc0174531825e1ffcb1b815889bf3e6c01744bb8bfe015c951442d8fd62802215c63925b110a666a802e87d3175c26f4295803206c4931427d9c8213e440942579a363b4c10b8e42817318ac7e9402b84fa1a4a013c51b2479008629895f880330064516802123c615fa00cc1a100310086010801980322742010d1e10bfe55bc51891e10bfe16fc2bf86111e2a059c4af94211442522443696b713d228e451a8a091416286a00cc36713e610a497f86510c7e1f9c328857f0c224f34015832f004e006405c8021051e069e0bf8de080430a540c0857f0c22155421681790bda20640848651279a00ac197842b04ae069c9cd8027003202e421492ff0b8e))) (q (ReplayFast.packedGroup 6 0x1ec4778b2b2bf2429402f807d00c22bb4a4b8a9710da1704307858f0bc230a49bf94890a06144cb8a90b504fa143a42cc02915d615544e6891110b1197601485c10c1e47c40a8865d15e715545c44aed8b8257ec0b384bb236644ccb238aed162d143e5858aef16122c0c579881b1b6a143c56e4db58fba17dc41d8a478de225c61b38afe8a27243435a94970aaa17fc014890d0d3e04543f981311b2e2a5c84e8b2b2bf217043078911148e2e242898c9f00c2592c2f085450a06226c85a900521811ad634f81150fe624340988d97005217fc84e80570c1e155435a8a4712e2144a6d7cbb5033e2aea6d5c6030022047c6ca4da195ca51340164d9da7f24bfc4ad95ba9b33155438a4d9782321a7a36cc6d901fe438a36cc8250826438c36c81949b2b061496289cc9b2721dc3164d8d95ca4b2a55bc167156d362e2089476961f18fc54c4b0d961e148c5864d858fe616fc40a49179952245c54c4d79841e38d26b8c4d1225534366868eb3040234a2686c21b04063432621cc431dca08046b84c438436310a680ce8f1c7a083c6804d6f8c563a0c3db8e8c9adb024452580049a3f0eec9db4d1b97de34660cf8aca9a173a94722820f1a15345e4748e6a9a2b2b2c45a8ac29a1f46dc16989c299eb2fbc0d0819f151646dc5654223841a088c67a40c79fd6031c7ec463f8c7e380258dcd3316363cd2373cbc907ba2eb236dc6e70db63bba45ac7dd1169340e8d3925299e70274575815119e3016c0164ced826208cca0e4ce1827248ac34f817112210a7614e8be499ab196c343831e99a7590c5f84ccb8aa632f61b39222997715540164cb98bca178c2ab855907aa0f5c205832e996f069c3974ca99952040465ace5f153132be3158ffc868f0d1c54c4cad84465bba654c7c91531328e4de896b1689327e8348910993b1414323906f0d4d32665948beb0a4a2c52641c58f011131f62e38a6a98f3288425d4c759b2e039467c45fd8bfa4a3261bc5c720fd2bae01e804502a12a66375960316f9297609a91850059142628491b08fef24440c24309861226e239dc7e527f11bae30b86eb2b8d158e05692c91ddd05ae2b191dd1c0902feb6485e710ee1cecb2f84fb017e05aa35ac36514b908ceaba85530b6e5124a8787f704661ad485b4a61904630da0a0c5b30281055ea9e8156942700a4575465183fe19424efc87513bd00ae43a802a81c718ec07143d988260f62438c871153123264378a128d8346544644649a32a1b02184c6490611182e09d860a8ebf1d7c5304ad38f2a4d32139c27315a5316e01d94e8905306bc62d46b78dfa20a21e9c79b0d6d0c9620494ff13720f4c13283250cad2b7e0d987cf0cad123e104848e82d705ac56f4adba9fe2b6a116c0f1045931ae1ce81df06124e8c51681c51ddd3196212923298a300a40b3964725121c52627c02914412f065e080731501310e1018d148613191431c83092e95297620496670c1629741e74a4ba28a292a4cacc51189e20e4621492998ea26544948d92932b20cc41c8d8e87672f245ea8f7d16120ecc4ca4c6198c213ea631ca1728fd0c9e63b89d5064e397a630c58d2385316e04e80650059176e3e185db0f75316609887f30b8e544a625c7f30ca92c76276967a834f069c72f43379892326419b8c9c86872c741a14c4584b60bba61dd16524fe59ca61cc7650f7530de3099083249130c6a9c93bd21b930b609c87da98570824b4a4c2586f255ca60ac72f00ae0e647c44b3185522cc2605c2111a7530262e38120980f301c465cba511962e82603c3ef07fa2eea602cac510e22b2a091c123250d300e73a854297ff4d6c6654bfb9d4a38c41ad903a9753392c6fa835b1e492e5e72e8dff06b63dea5c9d35b0846332a5c8ccfd19d60d6c6ae42219cae088410d8e4e97130464488963714d5094e39783db0fba17dc1294b4990ea2ed24ecc2a9116d0ef61de929090c71f3cac645958b2a312a1a8c3511bce3a741a98e7286a3218c71583511c25218e1a7835b1f791be6014873d13b22d24a5d86f910c52dce10d8e1096db5b5454442218442395a5b5ce9f205e0d6c7164b6780ae2d9c5f64b698a0e5d145164b678e5e015c5da8a8517420d745f14b658d3a1c5246bcb5311ae55c25a9c5230a4a2faa46bcb5311ae54445a3c52d17a5235e5a388d696a72fac5e89511168d2d264ec9244968f14b428c8bda9687015c5e84b3d9586067c5f14b3797d62c9e0d08a86964b53c45e847518f4a1d424b8c90b0b8e41cc19889712b1d2a3e39783db28d925c632a863d12e11cbe02b872f16f924ee33e95592b022a3a35dc6390d7522d62fb849e906348dc0f3893b106222d2274c5170e4e13a2591c10700592a7e08f8553142e1c54033873093db168c84c869d111f168c1fc90508e5f2c8c375c9ed034229ba0abc7fb0c2604c401486eb0b8e2a7c43b93db249a1cbc52289b5111e055cb8d4b2380ae571a52ec32300591e0652181908b0f161c3c0877514b92c865668736963f16e4b9c4b1b84163aea58cc4bb0272426408b811f013a4284033802c962f0274488402fa99e00ba13cc279005d287650e802e8047008c01748c9919200ba360c6c1005d26364c6802e96274a6c01748ad915a00ba009c013005d20a6414802e95b72b6c0174ad995b200ba37fc6ff005d2c4693c802e95af) (q (ReplayFast.packedGroup 6 0x12b4b1e8ba116ba0c541c98906819f1cbc02b89fb17c61f740968bc50b56033c8718bb522fa2a3c4de8109129a280c7c38bd0819f015c4fd8be3178a16ac39787dd07b62fbc06781d881072c5c01483510e5e015c1ed886d0be6020c0a991b713f60fb425c829d10ee10f41ff88bb19c252c468b8ca3107d0ffe8db83ed13f617cc1ff84cd17964f845cc44cd8a524c244b286b1019e44521ffc4b90be60ffa21ec4b90be61f643ee8c4b07ff2fa45cf8bc310361facb40429d8106054c4fd84b9025a061c58b805707b621b443e83ff2a4a438c41e8bb318da0dd20a9c15310ee21b458b808307fe54940cf85f307b62af441e90d5158625949fc88f10fb24af4592415381062c5c2f983db10da054c9fc87d9033e2af4565852927be4c220a9c19f0e5e0f6c55e8d150a521f1c9844083962e171c01483510e5e015c1ed886d033e054c14e8ab90262312c3f9890d00fa020c043944f087a21f44f1811b0c064bfca7182330c9a22a455f87830b2910f60418b1710da184c43b81490a5a20f4561811b0c06538c326429d82a6067c58b872f00ae46dc4fd829d10ee12b4203885d02922e7c5ca88d726790a764fd8153162e0d44397805707b621b443e829d087a57dc5cf8ba72b5222d221ec12d20f627ec8db83b727e62e7cb6a8b94876f171c20f8c4b0d3e0cac834874903450a764e191b7005214142918517053a0a4c26684f5083d0a760b395f717362e74302843c82a7067c58b85c706a21cbc02b83db10da0a7443e8b2b236e04b44fd83ed20f6054c291816f2482271447888b506eb0d9c5e7416f86ce2f5a0a9d1b707da270c09680290e5e0dd44b1896512921ac49208be90fba5b5488a8bbb02125af41db816f02a50dd62f993c50c0e2fa4581857d0af649041c989c711f626c41ba8b5b06325af45d94b2b8be61cbc1ed8acb13c64fe43ec849f136625248c68b2586c62aea4f1cac31a2a1f744de896b129a4f1497a8517085e42dc560429d86c61cbc0cf887710da2c5c0a4835f0a5a20f45928293053a2b0cbbb93f9023656941478dea853b0d7c09689c313f658f483d8c57179e0a7418a8b5b13c62c0a592c35f29c62b0c09689c32c7a101c83d8c57053a0c545ad8bb314062c0c0e983192d1520f639783db0fba4cf49e289650d6223c488a883d02120d8c3788abb14062eba58bc0572da24e120a7cd57029e33f257bcbb711fe2fca512ca1b02a51f6e3b490108fa71f4c3b987671d4d1f4e74c875d1d351be63ce8234866f184c30a939508420cda1dec36306a200a419691890fb60ef431e86450c961f5400e8a250df21f4c95d81908fa70cb43e994f486a320141a8490b8052015c0be80b302fe15541b385ed095e494c8d0875195c61c521a8c351051e32da1bdc2011ab50d461a8875106f5118e033927b09e2118a1bdc35106c6202c8c58af307110d461b1890b1016200c1a8861315ee0dec2d2816720a2064420d8857030602a257ec72f00ae2ed45f6895317c50dee08187db06f6351cabf4af786a221741b1880b005205fc57980b30aaa194c1c44af382aa04c43ed4aed8e5e015c53d8a8316da2a123a8c4f507110d460bf835100ae202c43e86c70d9202cc59f838886a30d4402b87b310f90d46402875100521cbc02b828f016605fc2aa83670e2a5b0c463887d22861ec436483512f0a03dc0798d3d1a6e34fc6748cf9096a2e1a54bc0f701e235fa523c41518892646353835086f70dec3ed43b5876a29fa496ca9916fd1e1640d86f10f09225e014802d22ca1fcc3054859948244da385cb25157d1c1e36e882a8d6b0fb4abf83fa8cbb404441c90148ca301ac03496ab29011706014802c8a27144c74883411cc5144e1ab833d1f39143e2878cff1a120d0467d450f8a1e35341ab8d448a1f0cf41a28d6a84fb2764ae942799982331c3ae8cc4815f310c6804021abf617fc84e8029015e2a5c595886d0b822bac13e81090a1e0564037885900f601f42898651060209e45e48be70d4a16ac853892d17aa00845ef4279abf62cac4368029152e2bac13e81090b82143c0ac885900f601f42898651022a09e400d8b6500de19745ba8abd17862f2c3ee85f7103648c441d89250af626cc5cc89490fe61c1cb25465d8bfe42740578301165621b4afc85050d4a1e3c4cb89990d6219742d590a7132224b45bb802116f119764a495fb00522a5c13c8b2b10da2b0c5f4910f0d6a2e7a328cb0b15de2c245818afd10361f74b1145138b82143c0ac885900f617fc84e80af0a2614c65238b088a2700a428985c10a1e056442c805f00fa01ec575827d022a17fc84e80af152e09e4afc85051656183c18083670d6a2bdc44b8c7b0b1e200c29886f1177e2ddc35283931e7514c65ea8bc917ce1a94b264513abf200a442c801b0b82143c0ac807d2d222bac13e811504f22d9402d805f00c201ec0bc85ff213a2cacafd80570c1e0a3421b828506ce1ad42a28af70a26163c29889ad10061a0c56645138bc2178c28183d705aa0ad464b8c5d188e194464d450f95d609f401485c10c1e165c2d18af284fb00a42ff8057030a2d3409789cc84f317fc84e8b2b10da57e4afd8029152e02bc576865d10b2004400e807b00fa017c85288ef04fa1fcc401970b0a1e2bdc3858e4121f25c54b1c827907f509f6afd85ff213a00a4057865d10b2) (ReplayFast.packedGroup 6 0x5c0c3bf876c888b1b8c81c90350ec63dc2153c6150c26108a0c4c2a703122ac220bc6bd200a5caa1f9c4c516390a0e5c79369159a4b3432b40cf80d60dac1b180cf0fee0cb420f842102fe180c2dc92c5005246840bdc55516c9033e2dc806b230e01ac06782930506404c807817b0eea0a247ad417b86c60204067872f02f62a1c57b8ba282f70a240bd428386c60a0c0408057099a29e2141c08100ae0a0c20b83f3071306845da428380ae33d20e3c081071105ee1b1806b06d6033c149802902f61f9449781c70c2a2e4a0e3c29300d60dac3dd83630c06154c0be83670aaa420c2ed882b289505ee149806b0f761f0c1b186030b720dac2a98029101a5b0c2cd817b038d033e03580cf101d071e841876510561114a25809f1639033e02b83630b7201ac1b580812a720a4c2a980290fca24bc13587f7083e301c46581c7232a0a0c708829d019e074c76541c780ae1f94149953900d61eec30185b90102154c014805702fe05f42aa80b3038e1d9439892528fef01ac2dc9186819f015c70883630c0616e4040861526b6108c6618c49019e080c84f93a918bd1b8ead88f770eba1dd47bc46e18c82193c38487d68d071f3c587462d8d9226dc33f92548c13155450b8d948b330f8c06e44638b7e26da1d9cfc706b238621b4c63d0c8a1b3a14ec057182a38420e3c599053902061d9808081fb1824a6484a32959033e035805717fe330c6248b73184102060bf806b010205445a6931900ba0da2058c40929c1020618e8293038e020427c85c700d61cbc02b80b102fe31bc067887f06c24e1463486f101f902c6014817f02fa00f40588b4d2832017401641c786c601ac522928b196e02040e343e988c61692040c17f02a205fc4f08029010227341d9941919750ece1b1817f0b8e2bca1a8d02b204a1dd47b44233804e54e20abc3511d1d009e4368865241e55b42f588210dc608cc01380290e220ecc0ab92d106ce0a240bf80b30aaa4be4a0c913f00590ece014956d016615543299252804f00a4436862d046621943718683155e19f43f7926b241e22ac34b879d0f4646542f585e30bae184c0598555004e54cc2e1858f0fee1b82013c23310da18b43f7926b241e1b8c45586970f46219455786830cfa0fa454c85d718224654ab6862b0bc6184c373820707660f7441a8bb5175e009c5d9468390ca175c3f78aaf182218b4935920f11561a5c3ce91ad0d060d9c92e48ab90ca2084ab681ad155e1c4433f91ad06ce0a1497c484581fa2faa119d56d04662fac07e8beb236e2c9a119c23310ea211456491b7089521160cf8232908719c44224253830e4e12119c8ab04a621b4ab6826910ca20643f7862d1086323c1b3823284a721b4ab6826910ca208440c85d70c5a1fbc422867118220d9cac7823384662fb45f18c6904a522aeab6886d241e18ac5be883d17d920fe5c0887516f920f61ee8b488e6b2edc5f883dd12591b8e39a886d10ca18b43718367060e1c22159c8ab04820aca39ac86d10ca208431680290e6a28b23edccd113ea32343ae8c928f8f2bac53547839e963fac3b48ff28eaf1d5c5268ace8eaf067c0cd8a948b5707842d5469980ca205a2d5d39d048916560388a8c89eb410c0c281012851127e3f196c2810758e404187750ec64032041c7db201501ae041806b071110f65e1810b14f90f8e308950687b709bc3ab88f686a33b940fe8f548467015c542418f8aaa194a0a9c6d5091d02a60148b6480d721b41a88083031e015c0a983db015201ac542844b15061cbc53d8aed141a148c0848a0314fd01ae3f981390c2a16e439b93f321821f8c035823325764262119c7f32ab604e40148367046605fc59a93d28153054c09c843d0fe60f6c30a83e30e6e0d442dc90c10fc6063c14993f30c06059c84c80a928ce1b8c24f84f105121ef224fc06b25750fae3c18bd080d70074035941087c70f6c436849e87b722ec0a9c43d02a6015c5f7886d06a2020c0d083da82a721b41a88083087a0f6c0d0886d010610f41a8805707b61cbc5d088ff02a50f6e397805707b629e45428a8915160f8c54187dd116a26cc4de894912d6253492083eb2ece4f1497a83ed14d2141421790512d6e16442d0849511d10f8e5458a8900ae2a1453c802907b616e427a9241138a272c478896b2a3e26243ec8a7d2d86204c1f18363022e27b227ac3ed07fa27cc53444cd83422e82111d2fd0432088a24fc1a115f910f643b818f831e4264014836f81661554521418f86de063c014809d07ff02cc32943f186ce191a1b7c17f06dd0ede1db8a8686df0dbc02b887d21c6020c397886d20a2106442e8b67140625b446b8aed0b620edc30389650d6223c41f8844b0e5e0f6c90d929317650fc65e7921b17a90ede5db8bf112a62f921b7c05710fa059c3f786150c061cdc8288857083602a214ec5b90d3200620ecc1091419033e397869f187637aa041c36300ae020c0678ac5162e0764436829d17c6448c5d0872f176a0fc42fc836716850a7627a886d162e020c06781d90bee015c562872f17420fc40a941d98e5e015c3ec87dd06dd054e1b18bb4819f020c58b83510e5e015c1ed886d02ce46dc09689fb07da2f8c3ee85f7019e41ec0a98bef093e26cc4a49241174222ec89483b682a7015c041812d10da2c5c067907b160a1cbc30a85c710ee)))) (q (q (ReplayFast.packedGroup 6 0x2ef47ec41ab80ae3a1c0fd8631227a3ebc45b93e5069e06f47108fd9090e4efa086c05b05ae13cc95d405980ae00c47f98cb1196603cc0728fe31b821e8c1b3929f22ce14cc312404180ae00c47f996bb1ace010497581be8083015c0188ff32d761b146b340318356015c7a5826700ae00c46b381ab01e23d2a018c05700b201040d5810d0e260844786803104263b74344823b04723fac3c1822b24265a447ec865f166108ae02b81ab0e26016411d82390f063fac1098edd1e96084478686d708ca121c115423b80ae084c76e803100b606ac7a582111e1a1b5c02c80410e260db45398465090e3fac3c1822b9fb2197c247421380ae01640d6821100621db402d8041021a32c4659822b0ada50f42e2812b08fe527c99f85a505ca0e041e78eff15f100c602b81ab04223c3402c80411e9604346e0809704263b74115943d0e8611942438feb1fb2197c9a389770fbe00c2109c0571b823c3436b810d0d1218d2108c4a500b106fe0728dc083570a1402c410d80ae01640fd82851e9606ac0868fea8357015c10f8fae821b500c02cc0571d0e06ac02c81bf021a359c02d805703f629cc7f582191f5d043602b821b0426080408641bf80ae06fc7778059035632c4659821104763b7411e80b3105108f634684ef0d324aa461f80a70302468211dc057037e08440d587d71e9608ec7e680571e960a940d58eef00b214146588cb301e2359c02d94972b9e13bc05384d311522d5c2ff860303023f643158b5d16c22d6c710855f0aba487c972423b80ae0fb40788d670eda4aa4a4b421180ae06fc7778f4b00b206ac7438713052e0b6c16f8edd1f9a084446282771172239c0de83031fb25d243c1421180ae3d2c34482a11f5d06360788d66814f029c0c683c713b506fe02b823b037e359c02c81ab1d0e08f421b88b711823c344b082a91dba06bc032837f055a3fac3308685042246543568057013a11942358fd909a201242248c630a95084602b8315214a084211dc0571d0e06fc6b3805903560a5c1678edd26b2231445c823c837f015c0d58faf044206fc49642118a722b9a0dfc0570356016c02c81bf1fd608ec53941bf8eb6015c743866103563ebc11081bb116e06fc18a822f1dba0aa414441bf80ae0b3c1648edd05523c320dccfe301ee3d2a02cc05703563a1c7d78059042208640ff810d9e963fac1bf8edc80b3015c0d582731ace3ebc110805b1d0e01647108029006e06e4143810d2bb606fc7fa866d1fb212349888043243215a414a812b02a9043602b82731ace06ac7438e21006e088445e88a528be1db402b810d1c410a1e02b81ab04e6359c7d782210e260a1a0dcc0571d0e01647108037035609cc6b38faf04421c4c0dc8287a0a624b20dcc293116e06e202cc0571f5e06ac1398d6700b63a1c01f828f1fd6016445b82991dde08ec046848d050d0a6602b82731ace06ac1108fe305323d2c3b7892c85330b2454c823480b3015c1478feb04e6359c0d58faf04423f8c74382770526016476e83c31f9a0b7c4968a990ede08d47a5429380ae1f7c13b81ab1e1a3bbc1bf89811db90a3e02b81ab04e6359c7d782211fc61d9c496422180ae3a1c7c8834f00523884080876c8373015c7d78e87037a46fc0dc8fd91fd64f941a7848d04410a2621b8f0c84e7015c362423d80ae44d40de8feb2e923f6205ac057016906ae02b81ab08e63d2a0d5c0571b823a1c11e8d67007a10dc786889311aa42e444182731fc60a2476e81ab287e3fac2438faf0cc23f6410c803b20890a2602b828884e7015c6e084371e1a224c46d8919056e1b5c11e8d6709c64de47f582730eb60e7439684cd0d123b72139c057047a359c21b8f0d1b82224c46d891926f23fac46a8883007a3a1c6588cb304e61dac7fb828f26c650fc914813109261c7a147c0571b823b74144c38f268509ce02b8dc109c610dc786889311b6246415b86d70e261cb43448edd06ce48a40108c9c847b01bc02b8dc101ca359a111c3a520e508869df8e20838f19c456f40e981d22c342948b14830b53ac5f1418380ae32d20bfc0570309022e9cc81dd033a0a647c04057851e015a040c5bb258a1c8a035c5b90241015e1b38223011608f4035872f00ae08840c18e110102203c14e8f890d8e01c4048817f1721060e0e38221011600a403581830d7a28d413983bd15a90886045823d00d61cbc02b953922ea170c1104223847a060c035808b00ae1b24a9c91750d9a1cbc1b3822182fe56e44c8418380d6022c40740cf8446033a0a7c221029d05f61ce9294819f4bf4067941f19f9033e10d8e3881170a240408057057605f40c1806b011617842f1858a81170a4c1b18081047a01ac02b80cf1522022ca338821004e1f9c42f8671098a1eec59b40cf82fa05fc0c18367047a00a4035805727a6100c3f295bb12fe195c53095390d8e033a045c06b052605f40c1858b0aaa0d9c0598363010208f401480571c2a2a4448584af2b4a41cc8028a1d0fe6007433896750116176c91282330d4e0de4159423d82fe0d8c371802900d61cbc02b8289051e05f418e8b2d1bca31bcad29253143a4c4c0c89707047a19d2371c17f00d60a3c3978de518de1f3c01e8363065a41cc00e808100d61b8c502808a8edb00f404e8cf08ecb4aa499346e38052015c929946115d1133602f960a898b) (q (ReplayFast.packedGroup 6 0x9c01480bf014a18ac11986e70b2221dc3f782350d9206ac97c87c102ce33bc377871303ce296c12941e780e62f040f38a7e84a709fc54c42359082292c51f423397660f745f341ab8d9206acb73841d104605f428395470505061601485c7144905662aa80d701661c5200cc3670031023e647808e8033056400c84a882b318c431581852a720064119841324a50066318862b003205640c2c83d107d056600c95390466061443685c70c621fbc1b08bed177214841298ac90832106c16189c3025a0ae46698319253e05648ba8c8f187608d47964185aa7221b492485eb0bae0b040c280190c620d84176817f2a7209a4315886d021209cc41e8bdf08de2aac5e442edaa7221b492485e715260064119826905da045408c842b083a2b8c4e1442b823204542aa8ae5289a2442176c10f24910b0600c86310c5609cc41e89fb270900662e395390fde3104134886d104a55ec0b682c10aa6512c301811b0dca00643a394e6858354e41198413270a21b4618863106c20bfc5a9816d2a721fbcabd8713277a08cc20988250b8e567c1f6862b106620d443a8ac501820bb4215874111be1e241608249055a071c647478985fe171ca9c87ef10da23744cb87890d46205246fd02909e63762215d6070856151c3f390288c6318ac5f88beb2a7218c45db83dd033e2b1c1618b268c6308cc209884486ef18ac46f88e10d6223ec1bb8371067e44542b2883717d909ce41f892c821f175c2f5817e812b00c4139875d0c610096087802480af015c04a468380ae1a0a370c0570dc1182602b860889eb015c27a4a9580ae36aa012c0570049043e02b810e951f015c657495180ae25423ebc0570fad245e02b891682eb015c0ba4a8d80ae32a2287c0570a1d298602b8b0e8d2f015c34b4a4d80ae32e251dc0571635288602b8d6e868f015c1a346db80ae1b6a501c0571b29280602b8d8a8453015c114492980ae24a24cac05713290c9602b83248ac7015c2b140ef80ae03ba193c057064d27d602b8c6493db015c63549e380ae2c42456c057115909b602b826c89ef015c27b44c980ae13224f0c057153902e602b80b892b7015c4ad49d580ae31da000c05700010c1602b8304926b015c49a49b180ae27524c8c05728ed247602b891c8047015c01146c180ae1b024c5c05716250e8e02b83a28027015c009426580ae0992315c0570c55073602b81cc80f3015c03c423780ae08da0e5c0570395262602b940e8997015c265498180ae2b6a4bfc05715ad251e02b95409217015c580490780ae2ab247bc0571ae923ce02b90cc91d3015c63848e780ae5a4a2e9c0570ba5235e02b95d491a7015c7db48c580ae414a3e4c0570f9122ae02b94fe8c7f015c31f48a980ae3bfa432c0572851217e02b93e49093015c617482b80ae234a2efc0570bbd205e02b97368fef015c96747f580ae2ce23c1c057128d1dae02b8de88ecf015c4c5476580ae32aa3a1c0571c751cbe02b8eda8e47015c7e8471f80ae358237cc0571e891b8e02b8fd68d8b015c76b46ad80ae36f2346c0571fb51a2602b8fe48cdb015c7a6465f80ae35a231ac0571fd918c602b8ffa8c53015c6e1462580ae3f3a2edc0571d19162e02b8e7e8adb015c67f455f80ae3bba2aec0571bf5152602b8c808a73015c7a1453380ae3892277c0571f15138e02b8e1c89a7015c60f43d580ae0f52266c057194d131602b8fe0891f015c6b2447380ae3d22230c0571fdd111602b8fac87af015c7a743cf80ae35aa1e3c0571d750ef602b8e50871f015c7a3436d80ae3b621b1c0571d050d3e02b8d62863b015c76442bb80ae344a15bc0571a650ace02b8dbe855b015c1eb42a180ae0f3a14ec0571e110a6e02b8ef48533015c692429380ae337a147c0571e690a2602b8d4e850f015c6d4427780ae3fa2139c0571fe1099e02b8fb4847b015c7fe423ba3525e1400f871484731314222417380ae05cc20783d48457015c51d400980ae0022110c0290169084e95481af10522802108c4610b4a01a435041fd80ae07f4739834b1d0507f602b8355109106fe00e9137257606e689b82d3255106ae41087f4831b015cab688770011032602b92f31e9207f4742400780ae001a063c0571b390166488941880835b0c2aa8a9e8063015c0208f4b08e6015c0188ff3035606e4573879f008213cc94f8549096211940638e871dde4bac1e991ed09a205d402c40c780ae00c47f9911700ae06ac0188ff303722b9c3cf929f008213449758edd013a3d2c3f08fcd1e1a0a6c27984b10fae03240638d670eca1db2064c057035600c47f980411e9603240c641b980ae01047a5847300ae06ac0208f4b0fae00c47f984f3037212ec51080f105d6573c6b341b980ae06ac0188ff309e601047a5809d264e06320d5c057008206e2086c7a305ae59aa02cd2a51fb1010602b80411dba00c47f980591ace04347f180ed1b82016c16b92bb035646543d094070c522b9a0d5c05700823b740188ff300b2359c0868fe301da37040df8feb0d0e0a14743866105ae06ac02d8817030e00f47d78221189a23044b0821108ca14ac2949213029223cc5f5421180ae1ab47f541bf85ae1be20d5c05700623fcc0fd8203062a1e747f5410d80ae0a1474380311fe60514786810d1b8206ac0df80912d223f641c78baa837f015c24884871fd6) (ReplayFast.packedGroup 6 0x44140a543bb8b8611321d9c56f02fd0e2e3018608870f23d43758b7c86c312640a54359922206121a6c10301fe2982043c08702950c36186850b0ec90cde916814a863315542b143098eb60c1e43e80088583034438a41d9a45602d20a5c2c1004e07645cc8bcb0fd6052c1838bc9178a068453e89fb236e12e41f6887106ce0eea0ecc3071792052c5e291a71176109c5d681a114fa27ec161869f03b22f0a183c14b060e2f12160cbc906122af40a58bc506320b040d08a7c8583059c0bf814b142a0b044e1811517321db4486431986122af45e3814b00322f143018605178612e45df92e312ca23c40d08a7d05820b0c5cc917d06310c260a5819f1789052e0a58abd0042066c53e414b86ce580c5e3956d02962f2c5e491c5142a2efc2a2830902b22d5218cc8bb17590c264648a0b175a22ec5cc42c197920b044a48019178a54940cf8abd13f646dc1618bc307da5b549208bad080e2f2a160cbc512c60b044fd8307833e2af2160c019178a2f0cab893c4852b02cc65d4273871e0adc23486f884bb513c11a825d1072123c10482ba84bb34741048d86846b481c15b421181920f1c10a8742840f1f543e68346832b21645b2406b873a0d942af86fd00522b6401c87930a0e1e943d58555016605b41b3887b153201ac0529519032901ae54c8655151a1f240358a12832b157c0b68029100e560405286452a8e180c0ca8897020604042b9825d2cea1614424932d03f906560b6863f055a285c2ee8210814b2b7c3b3408f8a660d6c5474077846a06aa01cc029032a1bf431b81950a0e00a4139820715b21c0c0478039004e2a6414a864506d61f3ca688c8f05820a040c6960300ee246c05242c1807243c41394295832a141c0148273040e2b64b514273840e203a052cb0516122bfc5818af9014a146cb6a4207840e023c2e380290166155453540779c223e24213820500ee0e646a9426987660d344d24207832a1e9cac986c70e0600e468f8d6c832b00e40ca9403073a00e4014808f040e241c12c819504b61acc35e865704d2100c404868301660604090918110b2494a134c02910121f1a0cac39d0072081c483825906ca06540478029004e2a643dd873f05c60b8416e960304e60b0413489c307160ad4ad28367094a150c1a192ad28162442139c0290cfa1344497836b1c2909a61ce8039011e065410389070f761cfc17182e12c0609a495687b8840f203c1ce8039121600a435e825b159a06541b2820711ea1b1c13480d5280602cc5468294840f23d401c8a992b1e494c0b391b9280626c20cac02900720e743e187bf0d7a1ccc566819512160b8417195932b1e45043dc4195873a1efc01c87c312160b8417183650d7a0b74399937d2b26009c0e38387040e065415a4207870e1f0c54c88d31c22232c1c994032cd9023e0148039073a2a6447a808f04e61f0c3df86c70d7a242cad3873326d20d941708acd0aae00f41b38b35040e024448492ff0716462419b4273807223d40478273060e2914407839d1532242cad3836513610c1e139803911ea023c1ce890706ca00f41b383070d8e1af440085432b0218441034307873a00e427c80a111ea009c54c80290f76457c38b873f05c256944e18543056a01f4488834284e700e447a808f073a00a404886c704e61eea160c36b27c61f94497408f8dfa00a456c803905821e9c40a85b9011d0b0616083070f22457c0148272811f023c40743078dfa00a456c8039073a1f0436386b32b4e28b41838a450262071c341964907190c1e363803901210b0601c839d05821f04363936305db0a04a0382f08583141c37e802915b200e43c89369101e0dac047c69309f22a640148637011e18fa15cc71524a509ce01e855524a61c541758aa084a7059c0cc423f939a2c8a01cc2530e721b241ce802924aa00e44c6823f0cfe118c139423f847e0a0e16e855e84e7094c39c802924aa1b2401c898d073a1f0c39f862d0b8609a61b38542807300a412987330d920e7431b8269073a2b4401c42538d920e743dd825304d3225418386c90052171c4719259136e1fb497f86fb2641094e1ce86c90f764954364802915a2091c11f803d00be510c4e689b50c6e166c3f686dd0dbe512caa3423586ae0d5471941ab9d5a176c1ac8dee817f103c1b2830913c5009e3f78877004e495c0d58029004e21dc3f78613153249344088711146228d43c885570c961f343e780bf0e7a43c431f869702da06041b394e683cf0f04b6d86930abd06ae43b80270fde00a451c8814831b05b43b3417d87d6148c26e40278b8e55b4013964f24a5029621e8bc3175a2f245068bc4804f0d9c014817d017e170cab680a5004d05f60148a310b86171c2c688772ada06ac0f3818d0f4646546c993c9012220841b3817d1805079e2838795079506ae0148a3110ee203a0c6c5c310ee55b41b392f882fb55b42e385b910ee2a64aa387e72aa21eec0be86390d820634a1580cf09520f7457c40278b7221dc54c81ab0a0e079c404869307961e5c01382771f7e08ce19a8fa083cf21dc0d585c30b72534454c81e7004e09dc80d902f0dce08cc21887dd17a906ae2e185b910ee55b454c81ab03ce009c97c86c911ed079e43b80291472203a0d5c5c30b8e21dcab6880925f24654525809104fd009eab685c71a06170c54c956d0b8e))) (q (ReplayFast.packedGroup 6 0x8403c80db266e04bc0a1949701be1a640de80070f6214dc911814b00ea18b415b8209091d04be095812f0529050e01a80ed0fae06dc0a18c2719e5050e04e8021022a244464f876d2b0e06f206dc09d006a03b43eb81b7236e04b40b380db27e64fdc06882df052a157c3a9805881b706dc04e803501da1f5c010807901b606f43d8814309a606fc2a180b324560d620a1c07901da06dc01a87d701b606f43d880c701e2152423981bf029649740a141bf8c2a171493891f113dd03b60db802100f21edc1ce87a10f660a14059855501da07344fd8167037e501c02d95cf0b8a5a2485b85d521ea190414341bf93f6015c5b790f50b8a49c432081bf2291073699b94970d3205d2076c079050a1ecc3db81b70042270c99b81d7039a0d3c0768292839b155405981b7039a017409585c0839b06dc01089c3266e01e414287b3039a017c11441cd836e15540148911169906de03c80b30aaa06dc048823b220a494a0dbc079039a06dc3d9828509ed075e0798363043613120e6d6030ce906de0db81bd8d06115a0dbc7b12c06073433a40c9856e1be4079838f0a7a1ec40a5846b08e502de30c8a8680f300a403c8035006206f40eb80b7033601c41b38031016615540648c790e2a083c15b8301036e2fc452082e50abe500c12e420f862a06e45b240c9aeee2b1a05bc035006202dc0de81d700f22a1c18080c9042a1a541b3820f14925dec3788a88841f15540598c7928e21c520ebc531160d06f605b8675016e494c03c80350062075c0d08a87060206f20ebc0b724a601e401a803117d6075c0dec0c9042a1a540de939f03e6004400d82c0837b494c23789a9041d02de03c8035006200841c185c7121a44cc99b95c701920f444029403099101e613981bd0042084403c83151a1e4cdc01482290aaa00f402f802d122204ac613407984e606f4010821105664cdc05b8078856706f401482b284e706f401081ad04e64cdc159c9c301b704b404e876d00b6036a139c1bd004202dc59781ad037a00f4139808d12b606b405a952f21e627340108555052a244402c869f289e1d4c4c4832910fa0f6459e4273804201f426182850a961a9c1c741bd84225e148d481bd00be08a4142828f043f087c139428f88e603ac159421f843e08341e34273888a0a3c104831c842309cc108809084e700f4014880b100a09cc03e89cd2806008414381810f9221fcae3428782fe15544884273900620144058029004200f47058369280e2cfc38a95a72b8e21f40d389d5208e1034b254221a31e1014a60421594761804182420f839646ec18a40c98602083c0e584730eba0324652866c841f0c541428175059e0b44107875d0cbe0394314420f891e039415940c98eea0adc10783c6806b00d414680c90395050e23586f881930a340e481432352024402f81bd0192084624884932bca00f411d91c324a506f6af2803d04760c4a064c0c904221cba0a1c021006a270c10a81c9266e02dc143807901da1f141c7407982860ef201ac035051a027410a81c9037a5e1403c800700ca4e7c34a936d08de35f49f99635238906f601a828d042a0724010827300b602dc11081bc816f075c18080b6837b06f41c742218042088421e427380f2001c032890d273d06f61de805b14e6050e3498472806b0854377886d006a5e1402d8021266e061c4fd814913ae2c1458180b512da2ca49e28aff12ca24c447885cd1611036e4888c26806b085401a910109b6012433c96c701b6543418940db8aa618540b390ee806b0a3404e8215039209cc26a80b3050200d4078856d0e3e0a640de88b701e21b84a3780db0ca60c4c089c021266d036ea3887e105760aa432f403584e6135414080b3042a4bc4146809d03920ef415b86f9053606f445b88bd114a1b84a37803501b6290c82894710fc20f1c154866c806b08542a481c9077a457440286dd0dbe135c01a40db8df20adc239846b02964894a62861f28e6036a01ac3d70df200d42ae898902860d6c0894273851a027410a836704e5115e1c780f3056d09ce139814b0d1a125c22b845b01b6471489986688d1b16f42e28669993219a40eb838e84e709cc341c0f701e20d3a10ac6830f5a1e943c981c9042a03dc07983bd08e60adc346869384320a3a346d40708ca016cbc284730cc219b4342809d0eb61aac4bc88b900522444346855c842b1a0c04e87ad0f561e943c981c906c60e3c34484c5042a03c4330834f2f0a016ca038465268e25e445c80291222138c346c037237d1a0e3d687ab0c7f18fc07b80eb0d5918fe1c780ed050d08563d587a50c7e085407b84c48c7f07243d580f706c518de3b1875d08e518c632f868d08d618d2316c2bb0d8a11ac397460990fa402202bc49900ae052a190c3570641176e6db80e51aa1175e0cd8aba8b77008430785d309ad166e0b38563032111760b6898108ba137c2f395568b1b009c00c407f80fe052a2b9c5590e61004e0b3817f0bae104c136801307fd158e0b386030b7205fc04e8a9e8a37180c2dc86088a17103c63c44dd88ae052a130c3db04c256b225cc603023616ec90e8a0288df4fcc9294463acea052a226c5bd0295027e25d85ff0c1e154c2da92e910ae216c04f8a9e887b2d4c5a38bd0884f06bc008801b00ca0662201c07314fd0abe157938c87d73ee40ff8ee68797) (q (ReplayFast.packedGroup 6 0x28e0cf804b0c2a113c045801910da1fcc09c859b03423e242e38a4522be496420b409382ae30ac729408b803221b401c404b980a2b22006c6430c9e192c2af8a2d0db6003404986dd273a0a542ac86df0096022c37f80a30bda17fc2aa817324a60cb402c417382e6190c327864b0abe28b436d800d0dba4e7414a85590dbe012c04586ff014602cc26b832d0afd05ce321864f0c96157c51686db001a024c36e939d052a156436f804b01161bfc05185ed0bfe135c05985550e2a59cc92940a38c2a183c30992f1272a4d2c00c8c9d08421822006c64f0c86192c2af86ff145a18ec0b981790302028c0068559031a1854877400d830a028c32786430c96157c37f80b30aaa28b436f86db1b4220a43238547001906162af86df0dba16ec0b940a38c96022c025817325ee193c321855f0dfe05e40598a2d0dba1b7c36d82f31056135ca2585590146560c64e8435191105ce32786430c96157c37f8a2d0dbe1b6c0b985ff030a560c64e8005037b0c6c0788dac830b05cc059855503be06140de41df8c86193c325855f145a17fc2ec80b30aaa1bfc52180d70326191c2a382e5001906f60b985ff24a5063600e8559266a18448774173816615540bf816902ce05cc0c2925282e702cc045804b0db60634414817305dd0636045804b0db60bcc0b9d56d0841024e01e939d1399022e1b38a010abe1b740b9822b0c76190c327818d074a1b443258297145a02cc04586030bfe0604b63801910fa079c1c38b3d175206ac5cb824f1c5203dc07888d516d6248485c847d261e2fea045c6430c9e192c31d818d0096411c4f3404b8c8618ec025816d0649012e1b386db0c9e15540598a1d01160bc417981e903be0de414a89cd047e0164025408b8c9e157c05986dd0dbe1b6c325808b273a53b43b6934b139a43aca2591290bfe551c19395c68117087c31d855f0166024c32586430c9e2b8436e86df0db64fcc04582951b1a20a4033800d17ee191c2de8220801b06f42af86dd0dbe1b6c00280f1191632247b38ef91caa3afc26b803304025c2415493dd1bfa00344508724811700742ac8169266a1844630922d09f6135ca25801910fa052c353974d22de360404584028127157c37e855f09aa1b6c9788555042a4fcc10782f105de084406a85470a8a16f43f9809284234bc43278a1d0dba1b7c26b80b309aa4cd411f84f12b72516a107c64f0abe02cc2aa92f109aa1b7c36d81df0422083a10ac64f0abe02cc2aa821509aa1b7c36d8559052a2adc6d0854700424e745a08312842b157c26a85050c96190c31d864f15c21b7c36d86ef03f6087c10a92f10aaa02cc180963f041e08445db8bf117e6291c40f85f9158e058c11485590a9a2b94a7d8bdc8453193c2af821f143a4bc40fd8e410c8618ec36787f324f5087e37e855e842b07ec2af84d50dbe1b6c32792f10aaa02cc50e820f04220bbc10a82ed273a46a4a76876d08fe17144e6945b00b108560fd86430c7625d436787f324f63154ba78c128423192c321863b0c9e2b8436e86df03d220a44e68559289617b4aa385ff10fa0c9c1c3420f943a02cc17882f32b0607a41bc8021047e012e044804a829f053c6568e5718163412104c16d0559075e3568689057a0db20a9c1f306f2060a090c68b1549041eb75814a8193032401840f59eba11ac7b140f38b72413c50b40a38042048204ac0a307e50096012809481df126c0a540e98a7a052a064c6370cda1dd431a405780ae1edc079887b019203a407a80f1094a0a62074c0c900ae1edc3d580310f3e1d6ca9780e908ca03c407740c980ae1edc3d580310f3e1d6c15b8473078e19b4064952f05360ac41e240c98f6e134406440f580ae134429e814b0c5a1e7c31882a5099612c43d580310f6e1d6c124831f04120f1433286e281df0adc15d848f0532196c0a940e98296269c2a1862d0c62138436984cb01d20adc14c82a52c2a246446640e9862215d4158829a80af03a402b80ef009202740eb8ad1035a1a043de80f5134e488c96a85b7093a45242d0845b02d2045cad98107147a1f3c9b440f595a200c43ad84b1094a082407a8473078e0e3c128829a81eb03d41b684c519aa0a72104c2b70576123c66a829883af03a4079c241000d03a63d087ad01e614fc88280e881e700c4104846503ae00c4079875b06da1a24262865b10f24f044bc829d117209c4ae98a2084130d9c074c20f232a015c22480e920ba0822074c057041e11248ca8b6f073a1e8421b840501d20d3c1d18a50841f012402b42098c5603a413b41d78576123c32f887912ee0aa421b8298839b24b41808aee809700a42aa8045005a040450b87150396012c0e494fd0626073438781d701ca34bc69f8235068229da0ebc1cd19b2369c6d88071068229ba0e6c0f101d60c046728cdb068224b2025c1cb0abe440407d8313009603c4075830119ae336c19e892c809731d40e680e51a5e34dc69083ad067a00ec04b804a839b33646d38071067a29ba0dfc01b0a364a220dbc9f10a0505563d5887c8287540c43e412b94de2df40ce8ab281db1a1c10192aa81b71fbc43e40358b2204d4af4400786ce06dc0108079006a03b43eb80070396270c31f803d266e1ec414780db0b8a01f44e6812b02aa0604143412b82560a5206dc7b1039650f410f4007836e00d407687d7018e) (ReplayFast.packedGroup 6 0x27c00c892d03b22edc0ed8187028205242568ba317e224d4ad2891c82832cdc04fc92d03b6059c0ec8bb7145e31e40108a8702822fcc480809f17462fc41ae8be48283299c1b38bd303b617fc5178c7907da05045af815903b22edc40f84bb008a155438a8021125a4c6c5ee8ae3022e0eda0acc1d9176e207c22691810c4621b40ee8af517b9050651781db097601141b385550e2a2f4c0108a8718f224b40ec8bb708361a749f9815917e6045c5d18bdd17ca1fac47f814110da11344af41d983b622ec5d181db06ee4a645f987eb11ea2fcc51781db00322fac0d08a87236e27ec1f68be517e217dc2d4881b1356148c28b8bd303b22f721bbca2f03b6061c4368149150e06845f58c790a165a0c1f68b5f17e616fc8e28bf12482271c4e488a7127e0ddc5e99489043e27dc5ee43778fd6076c25d8109145e31e41f693ff17ba077403985b3232224b20edc1db1089029e16f80a686e31b64009405982d201621b6ca5305110dae32e86248437086c63f43698c06280a1b1cfa300610d6e437878486b317c428441e9809207a21a2c7cd1085005600a8858802f005c54a408d88ca0232198c465088d0cb62328448829712740a54329892a052a193c44102950c96297814a863f14dc0a5431d890a052a188c48702950c3e21d814a860b12240a542f188f6052a176c47902950b0623b814a857f1b2c0a542bd8d8e052a042c08502950aee21f814a856f110c0a542b38d72052a155c48102950aa6361814a854b12340a5429d8906052a14dc48b029501f603e814a853316dc0a5429388b6052a147c45902950a1e2e1814a801f1fac007427f90662a6a0bbc29702ed09ce43988ea84e31f5c50e426b90de282a131c02914d5097632788ac83b700840ed425793220824206904684a30d94156423b9a16299410d826284532b8c0c842278b265282105c6cd029507fe12b81ff1a0e082c73c41ff83fe0dea0fac65103e908962a0814a84431434a29421f8a76052a10bc5e902fd08560e1817e842342840348a0283fb07f41088de70692138a108c1fd1c25083e3e982031dd21d7477540f58932052c107821101ea34e2108c46708da34da107c49902963d8c69d84691ebd0816267950883d3134487a41e78b2e5c9a0efc1df1c7e082c73941df842e080476641dd8a6a052a0dac5130e46162c1a284ee8357096c006418d87da048415a90e90b11061635a812082e72f3c5f48be3173e2f64a2a8b5a82af2a0c0d08be2820300645f78bb5150a23fc5d040a58202029440990c12501031663a80f101d6335a047c08f01e203946d8408f99ca03ac69f4077803206ac03b808e814b16e460440a381e203946d940918b8e286ca4189e881170e74a6d404b8b8a052a00cc58d00320244363814b0d92384403a862b00962fb441986a314520294465808b0d7a1acc05180c51ce247d40b940c594aa1adc32b40a3803218ac0258bed176a0f7454c4091803221b405288cb22be012c5f6862b15320f745da88bb24a5022e0258bef014a232c3f9808b04d600644368bdb014601bc4da814b1a2e27dc229893d138202445fe85a70b7211c41b381dc812321b400c80a511961fcc4da808b012224248af8131148a30dc35e93710d3e0e3408d87cf24ce0cc2051c36700962f6c045826b17de21b400c80a511961fcc4da814b08a6345c393862b17da20dc41a82ab0a86028c82d8e71085e16e45fe8a991c2209fc97f8594814b031400c919501490316045826b1c22074c052835f009628a4315801910da2a641c98bed17de20d441683dd10a62ed45ed83670d6e0aac0628f89149e3b443d48ad9191d0316315804b17da20cc5f7801915320e4c045826b03a6029417c835f145221b4038953511f223f435888cf250a08941138e71036a1a8c2dc836b122e41fc3f28656814b0d7c025808b04d618ac00c886d15322fb45f7882d10660294708816505f6214c1c98bdb0c2203147c4807113d503161af85c7124622cc48f8ec5084a13e4a7e9274814b0064364804b0c562a645f683dd176a05b41af8a29011621b43249255112a56ac05285b90c060dac40a8a2d18710296025862b00322a645f683dd176a05b45148a91094a0292051c04b011609ac5f68bef17b61c9c418404b8032028c0a586c70b86022c135886d1532012c308853724e242dc06288cb06ce0aac29181a11f12238c708874f0726074c76640c58086170c3f98a0522be20341cd8c8280970064051814b0d8e21b4187804b1196457c0ab404b809639c40ab80a30296113c4ad404b8032028c0a5808b04d621b40d08f8911c6012c17d8e108097022c135819f009618542f7835f018a006454c80a30296170c227862b10da04b48db88e308aa0fb420f8e1106ce0e4c0e982ab094606145fa883510660ddc15f8249149a0634a6484510b4a2b64768418d927a252c47d833f06e1061639588e509d1055e0d08f88814714a4051819f009616bc232844f003221b40d08f890b8e27ec4e182c31ce202ec0ab92551c2201d4b468119022a2b8c18784e702e70d9c1554157811646dc20f88cb003221b4548815724b2192456641578fb246dc1f689c3017639c4096861508ca022c1358e1105f601d40e9839306ee0afc1248a4d02ae4694ae691f082af39c42e38465209e169405a84510556081423888d11f0d))))) (q (q (q (ReplayFast.packedGroup 6 0xa140534189851a029a07bc249051206246a840a79a62029c0c68d5b01ee35540d48d590ec6027c3d88d5f2c0600620d4cd31014e06346ad80f71aaa1e9c04f830105fe0a24ba484d515a20a046a98cfd1a4606a436b88b70fbe4574127800d091903de07b8d30814f029c69880f71aa905466aa8d571aa6119c1b040a7814e2b440538d571a620a246ac8775013e054417d8255053e20d443d8d5e853f21ec01c8b6084ab34c40fd8d590eea027c32d80191abe1e7c6ad868504aa0a7c4c9977d130d0a7e6ac8289107243c46ae42559ab234c43ba809f0032357c3cf8d5b0da61a1417d81fb0cb60d9c45184e10e5a263c4b986f51ab20a2441c8d5d29fa421487993d32db612946a18b331a4505466ab80a706fe34c46ac8775013e00646af879f1ab6054443c896111da0c0c14f84a51a4505466988d590eea027c00c8d5f0f3e356c25283671a46228c14f84e10606095483040a79aae091c0a782eb0abe0dfc1b38c1d18324cdc33a8167138646cc0a886ed0302029a1bfcd311aae35643ba838c85d733f43308d310502348c1bf809f11de1da44eb8d5b08920bac5698c7907a70084189437f8eb61e5425f8d5a85cf0a241d283a9075a35446a182e7184909c614488c1079a0a346ac8839229908c60a2818c821b043466e8cfd1a4606343ce97491aa60c540fd823117563442086c18d0f3a0a24b79837f05ae13cc1e9810d1866235cb038d23037e4aec1d6801d0666350a0c6cd3104e21e6c1b3818d01d633741e98f410abd063669882710f36027c5688d5906ce0c040c68aff0de22c220c6c2710f36027c69882ff15a235641b3818d08861bc45b0418d9a620a245688d59094a348c138879b013e1de46af818d10ba11546a8418d84e21e6c04f8367008e2b446ac8d3106021de46af81ad0d1e307460c92610c3a03ac66e84f30fc245ac8498d511542192c0b69043031911260758cdc84e334c46aa8271013e1dec6ac8ad119fa112425884db060214ac9528d52889334c46aa8271013e1dec7a08d5884e3355414487910f3235646af8019106a417429f8e091aa612d45ea41ef99ba348c4498d5a81eb07bc33f90f301ea2a5c0e641898456112209ec13d01fe16742cb81b1189e05e402281810142135c4ed8135005a1ba41ce84a500d20bd439e9467056a06d454c413d827a0d9c056413d81fe06c409e89470b960e7439f82f500d20a5209ed1e30032168427e850329321e8c3ca873f189e028c138813d1a82339c0c48d72890b23a41dec4850779123617f8b4b07ba2d82245c7ff0305122615e831f030d121e323854700090fa640588030d220fa2242c94307520e9c780447d88fa06fa241c029142e01fc12240f38052154c3f780f288e715cc016434990720d5c72c433d9ba237343ae8dce866b00c419e8e67066a39da19ec03106920cf47c1434188e63dbc1a08f2e88c31dac2308e2f06aa3a8a240cbe1231a2e7223fc03f170911f6207898a880f101c0df447b86ca06fa23cc7fb082a04e42d296e1297a079a23bc8bb037d11d6105865488df2a0438e8a6888db1fbc33189dd102511ae3868547050e1374398446983ca30ca147c28f029511960df83dd1511116e11c87bb013d11662c885a10651115e28f852917a111561f683a908a726440df444f89b6157a224c3a9037d111e149858f0295111616a889a8087012402181d10c82031a190c66710724e24190444385fe2d5a220c2bf013d10fe1ee8b08887b17fc2268622887700f40988088886b161c3de809e877b0a840df4389942e127a1adc7f3209e01b210ec2bd013d06fe1de8389238a16fc1de821d15f201c40df8b950fe604fc1ad91e303ba027c31983010bae0f168f1922127e604e41f1831518250d6eab68bbb06ce2ebc10e8af917620d6c112809f0602584c5dc435b86ce580c151421d878a06fc1de813f141e2e543f9821d0d461b2404f8bb9087a2ed42ff956d0b7e2eec1ad8bb10336471455d81670272488458c83e30ab2219210ecbb9087617e41de821d037e2e543f98a0f2d8a55b42df8d85013e52c4409886d0de21f6441d89bd129a3e1c5d98b190bad08760df8b950fe612c41438815102621b43ec8bb90bf210f45da96c52ada027ca5885250de220ec4d989bd043a24dc0ee84dd065210bc25e41bf886a0d7c5078abb087a2ed447a8c792ada12ec43683ed083e2eec5dc9241138a1ac40228a0f077a04fc5b8921b1766045c0df8b64842f175410b443d83420ef221dc389077910d60cd83bc884b1fec3098a5c8087010c19643bd94f60ef40108bb4882f017c04643a3821201bc1d143bd877a29ea201c5af0c2e006473d84310fb211d43518c4a87e7163cb9f85a486f7027c15e837a87b3185c00c96d30fba042473d804b24e90ef61de83c586ce2eba1decbb90c2e00646d789fb1766148c9e289650d622dc4b6987dd021239ec025887e876f21ec01c4027804e027a1d1c5c7232d0e6e39f809e871b580c04f4383810e0f421bec36703a10006003800086f70c7c26e832886ef465404f435d89ba14020edc55301e507661058187850e13740a54159a4562bea0a4c50b081e22aa0a0c37d1719027e0ec8bb703b624b404f801917d605045f9881f17e21cd40a48be5076e16a4b6a89e10a4618145e9414182822f940a4c09f17d6076c4fd8b268283) (q (ReplayFast.packedGroup 6 0xb341b381c30a8e140c2f38143101d06b601d831d062206a6027814e8307006401d831d0622013c0c1418d811e0d5c496418392361edc0a7415380760c74188804f019d04ae18a87b71235044621f8aee814b332462483570999022e48a83dd025500ee0278111012a180c01d816d01f619f40bf9749009202940c1403b82a600ec1b388a30222013c024855501f618ec31e86410a0e157c40b819500921cfc0c497490116180c2a981bf0c221d6c0bf856b022e285ca42892d15ca4e141ee81cb0916163a0c4c5e902d236820a9c1110f6e1ed407d867d101d04869fc8674822300ec1b3870c807700ec33c84cf03a20cc42da8016807700ec33e80fb80920df201dc03b012b01241b3832c80770d9c014956d0b6a431c02681d1007603ec1519159013e045c2a980210c1e013c6b8855502f20a549748751014a04440df948728960254090828b0c66026c1894121837e048421181b511522d2ca13836b0de21c6c5c5411188be082415085e7088a140c6d0970b209d03ee3db92e88077580cab6804f09a2012419685b503a219f486387d70aaa285c08b9749004200ec4dd863280771f5c2aa82a30ea2027c31e80fb2e2a032404f9427022200ec07888ef0a1e5d54197403b80760d2403980b71ee904465a582ff007601cc53740fb8aaa1f5c5b28ae5295e023c0e580c506ae07340c440e780b60372051c0a312b9013e0888681009e0d9c0e880fb01ce0f2c0d68555057104468798681009e0d9c0e880e7057e0a149118299035a044498f838b00ca0912088c2bf053206b41c5829300fe052a073c18d01ce21f43f7861302a60d9c9118681009e074414c8ccb035a0444223838a82230634073887d0fde184c0a9828506ce488c340804f03a20a648798ccb035a4c7c16085a5071601a412240eb922a062407580f11072338a073c18d02a6027c1428ad106ce08e4088929f01cd044600c811106a1039e0c6801902a6027c56883670382039c0d48111263e40aa073c7750ef640946ea931f01ce36220e0c18d0032027c142836702223da498f80a31a8106360c688f4835306a40738d8f0efe360a0d4cddb0efe374a0c6c681009e0d9c0e88ccb21e603ecb639223013e054c8e281dd05824c7cab6860f0aaa0a142528ad1053206b41c5801d06b6063406485ab035215dc3ff8211048906a60e181790352023c38a818913ea12340df41a99052120a0c6d56d050a4cc40f0824483131c3c41c942682a7013c1b3921521e50446292852d17a104362328a6e81f743cc0d684b9197903de407866310f902f618f809e814f104c0df409b8d4a01d46a4848f075a34a204bc81305da169201dc2351a7900de20681be8007029c14280a700060a346ac40038076348c0538097232a0e743ad8289006e357467e83570cd620e436a90630642260c4c3886700061f7c85c95eb22420ea46a8809b1a22033c158879d1ab5026e0c1837902a6191448b4097814e025c21b8d22812f027c0c48d59012e356c3b08d550eba355c01b8d5d051220e467e8357014e0be460b8c1b2e92354c62d88b7117a09c43ef8913096e12cc44983e501f20ec41d7889d0ba1025e01b8d5d051206246ac8839013e33f41ab80a7012e354416a831503f6448445e891307ca0e9404d8d2304e20eb42928d431aaa04346ab82430ee20de487f8d5e8137029c04b8d5105aa0c540c48d59013e08c46ab82430ee20e7c42e8d5e812f00dc6ae82890312356441c8cfd06ae19ac0538097062a07ec1f34097806e35741448839014e0b2c16b8d2319ba0ea4442935080cf0e7404f4037806e348c01dc437014d00de0c48d5905121b540c68cfd0cce00ec33e803711aa236c85c83cd0c3633ac2b781c303d212c46aa86f70eee1dcc6af88051aad00de04d81891ab2092403388bd006e02ec04b82af03de57ac1738d1080cf03dc0c48d59031a33f433382890c360704675800306560e94af54037831a337404e80f70f9e06cc01d804919fa0a2460e8c19114a02f41d283a90656354467580370352156c2b4811101f60ccc016806728b506a6024867d02a30d9c87a40bd817a03de01d867d031a33f41448355200a15bc67540bd92260f7c144409b831235640c68cfd0cce0a246a1836d075a57ac00190d9038102661b381c2807706240c68cfd1ab20a2405382f9182e306c6a9809b096a12dc259803b1a860db41d68c5b116e22f43ef8913049a57ac1f28099017a20bc4ab81d4807706246ac8d53013612d46aa818d19fa00ec05380f71aae05446af87b7013e093c3ae81fb0516090c6ad958925d622dc66e87df012e4d44af58d51074a0de487f41518312356400c8771071903de0d981891ab2354c04d84b51aaa063412480a70f6a027c402965b068a043416a80f68137354c0c4818d1ab2026c1b38150813733f401d866705121b5405382f91836350c1b683ad14c6316c49388b7117a22fc29587df1226458412695eb07ca10e404c80bd013620bc1df889901f105463e78d53031235640c68cfd0cce0a2436a81510ce21f9c402855b1abe587441a8af082a3354c0c4818d1ab2029c1448d5702a206a412787b71abe20d45ea424f9aae33f4053809f062a1d746ad82d105ae34440678bab19b906a60c68cfd0312356405381fb0516465444392a5013e156c386875d200a55b4b8a8d5a831b) (ReplayFast.packedGroup 6 0x1964320863b0c720c7c074875b0c2a155425780dd00ca02042af8817074a063c02983c908260d1c26b875908b6015c35789791172243c052850f01e244d461e40a5837626541f2408180760a74188812b004a07a415b8555232a098c33a40638c823662029c55f0782205a012c02506ce151a012c1e902ce00ec32082b7004a165c2ac8228804b009401d82b70cfa19041888167003e008c18e82c1053a013c02980632e2a155439888610331018e027803b053a0c44160831d0046007c012867d056e014c3208167262a1e02029c6410c7a00642798ae3019a116c398831500660e1c03b9047067500ce12183850702313c8d040258076008c160829d03d2190415b80250aaa036c39840258c8215642f08ae303ce226c281401f8076007c18f8611099e19e402481e92d8e154c26080250cf20124b63828d007604ac18e8311009e279c0df82470222001a012d101051a00ec1938553003e0c7c04f8611099e19e4011812b00320c74188804f0502180c01280d5006620a40b490ee806709044778efd1ee2350472e8ec71ef2276489a401f804600ec18882c10cf2133c2a387af0f560124102802501be185437e809d01ba007c0318b20804b00640514023809e0204024803b063a008c012831105b6090416f81b102562a8499b4025809e020401d8311063a091c04084d1003200ec18880a50a8e014c011808109a202942a38025007604ac1b28049040a06fc18e831108b600cc16c81828067008c0958049006502960408025007604ac0118365009208140df831d063e027c0528111019102960958023009209640d882e102050206012803b01020adc0f4408182560a2c01182c9058e00ce12c81b102050096011843700760c7402783110256008c12c8365064e0c3c01281b10102151c05281890c06090401940a580760c3c0408547009e0c4418e812b00460d94012801905820b6c16c85030bce050c051408180760c3c19382bb004604ac18e82c106220a74027831f06ca0094056839d0aa60d9412c825b0362020405c82db05be09040908657159a1cc405240b981020a04056836504b2096c0d8813d0cae02e456686a0817306c405c413d873a116c0df81b1027a0b6412980a5295e0e22052c553159a21ac2c4849f0fc62a6405284d6827b0e740da4081873a0a0422d8365037e04f404082d9036b09040c1c11100ad04f62ee825904b606c416d813d040e1f440ed413d8cae04863f886a081030e741b2825b03620bd40408657017307b41c540818bba081c3e887d5027a1cda012c01905960b741718241004a014e3cf80a2804b06fc2a3874d02220c1a011c04f09a20094011828b00a5008e012804f09a20204011812b0076048415d80b905aa014a040c39d010102e62a980190a8e275c30884ed0e8a1d2c3a6865710fa02e41de87d50f9e135c86441218256013c268802501aa03b416a855500520124081c253266d03b6880855e81ab4a7cb7d80818f2a157a012c12b01aa0a2c1ce8025036a4cda012c0d502560a2c4eb803b0582134406a839d0a8e140c2f485d502560a2c01281e900670854090402581020bdc01d804f01aa0e7404f812b0516006418e83110cb219e433e8b09004a0c5c43e4025804a40cc41c89291d56376c779903f00660d5c8e9408180760b0426880d5073a151c28185e7013e008c00c831d059a020433c8143201e405c3ae9012810300ec16084d101aa0e742a385030bce175411395b70c2204ac145829d03d219d49fc8081039e16943e5865681ab0354027855f0cf206ac268801900760c4450f80a281ab013c2af91010cf2008c268812b00760c7418880d505ca09044eb804f09a200ec14e83110abe19e4880831d004603541728241071604ac068933681ab02742af81ab00320bbc6398065142e287c05c8f5b1c4e403c80b80d51d25008e02784d1004603b40d5855f0cf2287c00440ed8256008c268828b073a151c1838955266d008e02784d10206008c029c1530abd008e0818023009e134414b801900760c74188839d05ae0b442a3874d10fa392c6968f211b4a3ad4019805301d9040e01183ed0032040c01484d1073a151c145812b07da012499b839d036a2612081c04f09a200ec18e81ab0abe0bcc1778c730aaa19e48808065142e287c77e8e4b1e4637d479080d586aa4ad2011c02307da0ea40df88ab0fee177c4c5804f09a200ec14e845502da08ac2f1882701aa157c17982ef28f20124414810316d103561f6822b0bce22ac4c584d1025600ec160828b073a151c28180d701aa0a5419193b880470fb41d481bf1156013c268803b02da08ac41381530abe0e7416b854708ba155415b819902560fb4011933682a719e41f040239156013c01d831d06220a2ca6694af0482157c34d86790092008a095c01900760c74188804f03f604ac4ba823b0f6e0c540a984d10a8e1d3443e415380760c74188804f025625d40fd801904761edc18a817502a6060c16482d3015e07041d481bf0fee279a0e0cd0d19ee35e4724418380760c74188804f0256054c1608975003208ec3db8182836b035c0d6c4d10a8d04ae0d6804f00760c44160831d003204ac16882cf073a054c0c1c3670a8e085c281412b83f604aa0a9c1fb00760c74188804f0306054c18a814e82a7060c0a9803b063a0b040d682cf05a2))) (q (ReplayFast.packedGroup 6 0x527c140844f0e120d3414a403b8016003401281fb0776020402781ab035e2b34041805f0cae07dc2ab85a500d200ec09a40838b42164c1f94081806a06a40124079809e15642a9870501d901a6005800d21ea074414c804f035606bc32b8557006a00940fd859d0b42168c03495e70876052a01ac3670092002c00683bb004a013c0d5930321ea07442a982b300f206bc56686570fc606bc0fd804f181a025c2aa803480f30124005800d03a20af487a855326060eec03c8019004a013c6078129100620140148f39012e5b0c07f8d8d0c8d01e6024800b001a01e42fe81d080f3002c0068079080a43d203cc2ed0b7e013c0d5800b001a00940fd8029159a183c15986570aae16941db809f054a55b4227825906ca1cc401a813503fe3ce421082b50ede34d2026c62309b217ec87a4025804a01e4177800b009a0a0421a404d810201e4639800b001a013c0d583671c1203ec02492150566013424f86568103009403c82ef04b231cc1ff40798016003403c85550106012407d8299010258cc38a408181a2020203cc0790107002c006804902a101e6005800d00f20d9c07d9303053210d4140939d010300a41c54079804a01e40898025062601e6301800b001a013c0d5824100f2157c22780fb05320afc63340798016003416f836701f60d7415f8405090e191c0de402580920092036c695051d013608d8312804b155401281af001600341b390f5009a285c08d81e106250136005800d06ce43d407d8299035e01340f08368809b002c006836721ea00942029336804b06bc005800d009e06ac0b3804d236e009421383670cae1a540f1804901f6022487a8299051d01362aa81af05ca012438a403b84b2113a012c1af0aaa059c6278367009243240cc87cf0afd008e4dc84de801b19e433984348017013c01d829d06220b0418e801f043e08940ee809f00460094006806d0c3a002c2aa8079009a1f5c2af87db063201241b2819506265334a578241139a0a5416c817f010603fc4a082b4809b0094145801f001615540118313097606e402680a880f3002c012802300f20a2cb5a831280f3013c012800d00f2028c00f800b004600ec18e83110fae090463c831280f30b54170855e80170034012803b063a0c44027800b00f206fc051897505aa0202051c2d1050502064ba8175015e0b2c1d481c080f3002c01d800d004a0c74188804f06ca157c16880ce801700ec18e8311009e033c01d831d0622013c0a781fb003e01b400680250076089404f831d059a0b1404085e30bca09e400583d5037e0ea403c4081804a0b3402782cf00760c74188808106e6176a040c01f004a0b3402482130076089404f83010046077410f94270102028c052819b15822afcb098aca814b0c2c54540a3835e00ec00f860f05820a743f98a1d0b490206ab6801e80db00ec00f829d12bd003601d801f043e19e4012804f22020a0414692e9001a287a029c5532201009601d801f0bfe009414e96b0804b009401d829d003e17fc2aa802303ba089410f860f063a0b04188804f00a612ec0b38c4f009a00a43c08a4301ba01942e985a5111e4a9c12183150abd014e012803b003e008c0ee8225043e014cab6875480a7037c04f94270066066c53680b708de375a012c03b053a007c2ff85550046089404f81dd043e183c160804f004a523414680ed0aa65ce42f5816902f2515c0a986e10716018c0b3818500a5018e09d96aa80a710741998343284e00cc0cd8a6e80672ac455f9435158100960b697392201008e010801f8256009400f867513f64cda00fc555004a180c01d830f064e0aec2a9801f00460c741608311053a013c121824720e210dc8ca85470c22014c0318643135a420c0328829095603640fc813300665b82031c0250c0600ec15d831d053a0ecc50940538c22154c00c85e902da05a40bc8167139a06fc41490c9093e0d6c8b281b7083a21f4242402580c6009402983670c42007c011801900760c44282804f085e1c2c3ab94270bea01b401884bd126624c44618965278a02042b085671d52051c1aa8a748103509c3ee8ab480db1bc404f831f0f6e037c0e58839011d014e0f4863d0c42013c02984f5030201dc1c340538c42014a031c1e90c821554024803b062231f2029c02300a6018c18a802500760c74188804f00da155406c8065048501b602981ad0046014c0318315004a007c01d82c106220a741928081037e01240f48555086e1904051841d084601b421240a3813e006424288a910fa1fbc23a80918e161bc4a1340818046014c031816d00760b040f48437055a0a842f38e7512f5018e0298025003e008c01d831d06220a7402784d10abe151c02481e90aaa18ec13780630c22027c27980d90fb608e406d904e80c718443eb80190146072c047887d0fea1fbc44d8227012203aa029c025004604ac01d8311009e0c7c0f480df0cfa014c03180c480a7018c02981ca80c7465499b40538eb60632012c01f004604ac01d831d0622013c01281e90c7618f432086590cfa0adc03180531532006419d850f0f6e03c41a0405380a61184a428c4f0816411a029c01901021d6c0dd88bd1226014c4a8946b206a36241f290bb074a40e43d1881681033a94029c7b70abe014c050865280c7013c01d8311063a04ac011801f004a07a433e82b700c6) (q (ReplayFast.packedGroup 6 0x115c21880951ffe372465f83e281530d9c1c68be3004e2fbc5f6881b1452080405489c5028e2d74a98810f17b602f46cb832c821f0d9c4e2892b071a009c5f78bed10362f4410084012a6247545ed857b0b0207bc22b84312a3a11c2054c367071a2fb449687dd004e2fbc40d8a2917a208043588f87017a051c5ed8b5d08022bd2004c19f15920d9c4e980c715860d9c05489671382258c4a48939157e148c0048ab10402009c56582212ece2b0455c80bd23b20e8c20140bd8b8e02f410140a986ce2afc29189d304024f140638ac28013067c5648367033e002497f8ac304022afc29193c512ca23c405480d5a2fa24b2054c3670402067c55f852300124bfc56193c512c625240688acb01520fb403a8ab924822b22054c19f13a603542f380a9073610ac08740a986ce035440c847b033e03445658abf00ce080456096d70e2606d4177400986ce2afc29185f1071a0804104800915821c4c05484a3229e4c1c565884b10a2206440f83ed01a906d617980652669051e0da814721e201aa106c3670be617c45ea41b580ea11ec01780b5036908261c6839b0011081e1c695c4840b08b4b3e420382621374308821d03de061c3f990c10e6e24ea0b6c07502d908061c6801883ff49fc0ed41f9804e04020fbc367137d07be143837a811318cc04482930651036623980d88087010c52441ed833e068452441eb841603be14980ee80a31d6c028410d874a043207bc75b01ed07a63ad846a83cf1d6c38641e58eb60a8a04fc489013d078e3ad8546837f09440df41e184ae06fa0efc75b090d076e10481be82030e9408041d5874a0982009c013037d05260a481be80af015c04f41cf874a129a035c1bf00d6027a01cc039013d02fe0df80bf013d07363ad87f883970e9415341c3874a0f6a058c0b1037d07063ad86e0830b0e940c241bd86e206fa0ddc3a50e0d06de676809e836b27b404f41ad874a30b20d5c60b037d06a63ad8b1e83330e94447402f805e06fa0cad6b7037d063613681be83130e941fc4183abb206fa0bbc3a513a905d61d2817682db262c0df416984ca06fa0adc75b0629054e3ad885481570e940554151a53206fa0a7d19d037d051e04f897f037d050e1d283fa827b23cc0df413b8eb650e209ac75b21dd04ae1d2875282535af40df4121954e027a089c75b2cd5044646b81be82071d6c8ae40ff874a58b207dd5f7037d03ce45581be81db1d6ca3740eb8eb650da074c75b098d03963ad945681b746ac0df40d589be06fa068c429037d033e1d2935a819b1fdc0df40c9874a2222062c9b9037d02e65a881be816f1d6c3aa40b5904e06fa057c825037d02b63d5809e81531cf404f40a58d92027a051c3d5037d025e0b681be81230e948c440838eb621f2040c3a5084501f61d2841e80f310440df4075881206fa036c40f037d01a620581be80bf0e9420e405d8c264fa202cc269047900fe34f87f3007e163c046404d90da23d400c404ba70a0084a1340498022079487c404387ea29a201dc25f037d00d62f9954f0d7d00b656e83f51545008e2c78b84801b0d9c004804900160034202832c801b008c004c00d073a027c00485250a5a00961b38bd080130024006802505920b4c1ce809f001610a40df802d0cf219cc01a402d8012009401686130aaa03cc1b391de805b003401282d3021e540a004c019001200341ce887c8013003401282c905a60024005804f1d3e09dc776902d20123c7c82488d511060f0c7df4025801200341ce80250076012c01680430032002c027887d009a19cc07d82a4809b3a7c77682032049010e0068025009a0a2c99b402d801a0094026828b266e00b4025800b009a0034012803b051618cc1528009073a027c027828d06ce083c0489020805b00ec0168367008500b601d829b05e201f40148555085201241c580b5005a109487a92b700b10136006828b009200ec84c805d025a022201dc0090016013c01d804b000a01340728d9f1b3637446e78da3040209f2026c4370019012e012800d073a027c005852b0a4a1464296835d06ce300201dc28d00190096005815b001a0a2c1e9802500120124006839d013e0a2c005804f007616fc0ef80050096013402f83eb0432080c766405f9d2e38fc1068e72809b0a94988880306720232025d05d1d3e3bb481696dd2622080c3af8721204100ee4369592804b00341ce802480130034167800b073a027c004852b06ba0fc4012c09f0a56008e005843c8013003416282cd035e01241ce809f0516002c14680092452017c20b804b054a0bc401a81bf0bbe0a8450483d50bc6008c9c7843b22ed008e91481af025e073a004c00d051a0b14166839d013e0a2c0058023037e00d433986950e52002c006839d013e0b34162828d004606fc01a8305035e009400489d12a0500d6462900107523c6c78c875d1e3900260058049001a0e7416682c5004606fc026887d003223640044025850e01b2011c367001a002c0028025059a06bc024803521ea0a640368022806b0034167800b051a0e7404f867306360cf2012c00d059a0b3c1ce809f05160be4005807500e60d9c07d809509be10a433e85e727f213fcb768a5714b2584c52f400d809200d4012804f0b0a013c01a80251c82002c01a8435010200341dd802503f6013c0d581af00be00ec32281eb00f2) (ReplayFast.packedGroup 6 0x1a0afd3e7000d05662938006829f4744003414b800e0d9c99c4147a526001a0a0c78d000d049e28a800682430d9c90a411da1aa001a08dcc23000d02de05b8006822b0c04003410f8e36001a085c719000d03f6378800681cf0d9c84b800681ab0d9c5e640c586ce2dda05fc367157d02e61b38b9a815b0d9c50c40a98a3a001a052c521000d027e2928006811f14b400340838f16001a035c86f000d01a61b38bd480cf0d9c53f405785fa001a024c2ff000d00e60418006804f1e3c003401f86ce2d5a00ac06f00e60762003c00703420e34496801517c600e40544015871a001c7998367002a1f9430180b30aaa009c308801f071a28a45218041279e193400581208083045c3a8403986ce001c1c68bed003e01bc5e880150fb208049428953129e22344cf84771741009e013838d17de0d9c054892d016615541c68bdb003e01bc5148bd1002a1f64003820117da00e45f185ad02164a144a98945129e24e444686530442464405c403986ce0e340548bdb17a2005410086030fca01045d08039085a2d7423e806724fe218a020d31300d20e341f6841508322fbc40f80568073001c496838d027e07e200fc039125a001c1c680411742007c58283990005010601c892d000e0e54001401f814a0ddc00a801f0fca16e41c68a29048e0914024838a8073007c2dc838d1452001c0398071043a2c1403f838a803f0d9c1c6802717de2fb45148bd1002a001c1008be3125a486c4a98945012e24e400f8805100e00e40398071013e2c145ed8377048e1aec110867f2db603140df8b5c807300541c6801f100a2fb40038be3125a486c4a7888d0402254c4cf800317420e645828377048e55440a780a8803f0d9c1c68bed000e2f8c496921b128a24e40138bef17a2080401c8b5d04422f6c04f845700e610c46c0801f1aed00564968007071a00540208be314522fb4100921b0fba254c4a7888d00d62c141bb80ad1742066c4cf8ac500de01cc05f80a5013e023c03f92ba815b08041c6801500822f8c5f6800712a611dc054c38d1e66001a035c38d002a2fb4003804117c6486c4a7888d0402254c08585ad13f22e840cd8477158901061c680151452001c301804100de01cc0388299160a15c4220800b02960a4c1c54067809e01aa020d3e32d8615ac4968117023e0e3400a8a29000e066c5628c4f009e01042aa81410ea21c545b280e70a1d015e1b3838d04022d745e88bef15ea2f6a00ac1a1000d00262aa8472800f015c07e8007235200a400d8011001203f402d8714800f03f402b80a90012270c4fd85c700520b0c05d805b021e0434003810902320454046869d043a03543a480fb1896088c0d14007821a270c02d80290b8e04b430a869f007a1db4ae794ed013a527c046823f002a019c0948039043a04ac003855f087e02b4760410f86ce00241c6817d021b030c46340fd8152002407e89c313f6171c01482c324ea243408a80bb02120464061869d01ab0d9c06a884701520e34100817d02e60fdc9e29387240a2f7a07ec9cf001215540598653148603f453c87f30b36043c49640fd86ce1554004816701522a244e780b30f0202ec32983ed14fe148c06a82010fd6490443889c90af216bc49f809f29922a02061c12d02e2056203fc28700fe043202bc38d014a030c07e80090aaa0a1c84c811b013e015c06e810d852607ac00f814a80af046c05280c301fa002484c816703260e0c01481fb007202fc172810d00ad046e06180fd0012059c0c98383125a00a403f851b021f0d9c1f680d5015200241008a7f15122a0c29185a92daa21c403487eb14f103f6014836f001103c609b82948187002401480c3138604b41e88b4d022a1db2061c367125a02a42d78529071a035442380090402083453f8a890c0e258c4b2894907222a0c06187d92d8659646278a7907da4902061c8f1151202a4106892d005203540048201167602fc5349767018629e206ac0d5004e2a2a06ac0d5004e2fd206ac92d06ce080400489fb004e2fa40548bd70a464f144b7889f12ca1ac44e180bb2daa0f643ee812900de39ec5b180f9010e0bec58540bf817e071403540a9871a02a454240c38fe604e42cd40bd87ae03c41e740a980120e3401385c700522fb45f7881b10fe0d9c1c68bd1236e0fb44e1820102320454571869d17b62bd45ae40098012081a007c3530a6500261b3838d040200245158bd1144e2b14306802717da2fbc2fc881b01522fe45d092410fd627144e389c913961ac4478893f017a2f8c2a780fd125a24943ee88b501aa1bcc7c384b5086612cc0f7895917b605840af80c328c64a742bc8565001e0cfc2a840fd86ce0e34100802717de2fb492089c511e202f45f186b117a217e4217892d01ab1f7445a856706960cfc09340bd86ce0e3451480c681530d9c1c680090b8e28a409880a925fe4fe4301811b0e76434408e892d112206dc0e8817d010e43c40fe40a986ce0e34004802717de2fb440d8bd10bf22b145f1854f0152058ca54810f16ba035405e8bdb01863c9c07e88af0b0503561b3806701520e345f18bed14522f4422b809501aa2f6c451820481ab153c2fc8201028e26cc06a41478736266c250842b0d3d043e1b3838d00122b1401380a92952058c5f187f302622fbc5f6881b0b8e2f44100829701825c5c0408bdb017a)))) (q (q (ReplayFast.packedGroup 6 0x17e4524802f14f22494537402380062a2403480231501019e00381950292019a017c9cf00ea1fcc0d5847b005e05b428d80cd016a13d2020c13100ea02c4522915f02d21ff40e3403d83ce118c0f14009841e20ea003c00f001202a40018847007a00845448a69000e088440d810f0092020c02089970fd6252453c811b08ee292201ec00f001202a404b8003108e006401c803d0056079c1af801704ee07ec7df83a11206243c3c183df2cae08ca004c00900c5019e007800315122a140db8a8080c7003c001884700c600845448a69000e05845404063908e006401c80ac8013211c03480390012141401e802b0262457c52287f305525604231402b807a006401580b917d900ae00785f100562d845d2819f0fd60ff4564820913f616a45f3402b801e17c407e881b00562d3c03189c5139623c44b5883b278a1f649fc8b5a80c71fac88791d52abe2ac2020c00f029e451c0be402b8056003a01ec00f00062a245348a850057043c02482070056265c2bd894902f90026007884700d200e400c84dd050e000c0048187065203a404f902b002e021c1104009801e082c3518847003200e400480a5002f056c10b8f688013003c00c8003150a2d745f68153021e206c0ec89971292046c427955f15890016007809f03f6045431980048007211c00b861502ce018c2ff928d0976011401e814908ee019c4af8009000601a40f780b70aaa002c3c08a432b9e03740f580ef02b6085c64983e88007005c031803d029211dc0048067027e01cc0019099226e03c2004c00f146627941028a06800717fc946847709760134014800f03ca034c23f8045013a13c462783ed02120a5400480410ab21fa4a3a8003103221a442680fd0bf227140b588f12a8a2dea033c063002e00f40a485ff251a059c2c8861f00ce064201ec063002e04fc04780bf00d2035c03990990b22035c84c81370b46165c89b80690bfe185401e8295036606c42e782231a9600c41d68d2a817f005c423808f27e6013409f80bf0046073c5c040bf973a23fc5bc408f802e018c25d8c4f108e17fc946807d2442019c30f81990469019e007884700c617fc94680170016044c25d804d027e257c974844d03ca01cc069847f1b2235dc087862680c7003c00b806300ce11dc9f9820d03422d72033c847002e04fc05f808f0342019a05fc063009a068405cc00f17422d740249767021e08b2056c00f013e211c0f181ef016e40b2047c06d01b603cc06583fe80c706845f64017809a005c28894230047068c0074017827e18440cd8f3f00d216fc8e288f500c6023c5618553002e008c3ff823a811f2b2440d81f9011d018e564881b1e7e01a403985bf03f2018c561808f93fa2aca031c9d30c22154c55980030a360e5422f8063157101a60ee843c80cf04045be400f801e01a2012ca9f0ffe039a00fc029025e2d32007c00f004217fc033802502de01ac04780bf251a1414056847727e6488400f80bb013a0124093800b139222744ce80f9028201bc03986a3089a077407780dc815b003c2ff8025011e02fc94685050976011408480ad18f20fb40b7806b0042019c05c81252482271c4e488a7127e031409081dd01aa042c2aa800b0e2a02ec27584510af227e40a6897100de082c08341218b6649ca062c00f00420862047c00f0042066c0334025aada003e00c8025011e03140078039027a02fc0908244827b067c0124121880e27ecb6a837481f7204c40787ef0071003e0628025011e006407d87d90fba003c4078375023e4f8c090964511ed03ee01280fb015a16a42d88375018e019a07dc0c5004a023c2f98019168a258c4b2894911e22cec04b80fb0172067c05f815102de206c0e29241036a007c1f680d508f6035c82f813c81f70094124806701f60902124c1a1004909160d080668487117c0314241833e02fa11fc7dd01fa02949e2862f12c908f607e93d88477002c9f1403d807a008a044cc830112014c666423998a24a248d780dc846b00842e984bb00524fcc58c813924424a248d7859881cf4b5c8b681e70531038e33b80e70dbe1b74ac084d701c508ae0f3822a846319dc073405981ca551a007c26900b2003c133422da28e053a01fc03f121903a633c80e902960cda002c00502b634e20c1c7ef030508ae0f1800b09ba041a114c12d0705014626e81e2800f01440034035806a001a019c00706ce00ca07bc0f7000d026e04d8006844b123400341e9800e0d9c0f441e786ce079c00341e5800e0d9c0f241e3800e0d9c0f141df800e0d9c0ef422386ce167c003422186ce1864003421f8612001a10ec30d000d07360038367039908661b383b48383001c1b381c0842f23bc003416b82d6001a063c367018d06a60038367035108564ef80068427001c1b38880805700ac003421192fa001a107c27f000d08364648006841309cc003420793fe001a102c26b000d080e9a480068403553c00341fd85d2001a0adc15b000d07e61b39777000d054e0a9800683df2d6400341d98f0e001a0e8ce05000d071638080068277001c1b3813a837f31b400341b789ca001a09ac00706ce04d20dad6e9000d068e50880068227044c003410386ce040c0034193a5c6001a0bed5f3000d03b6003836701d905ce445800681d7001c1b380ea81d303a400340e586ce03940034161a86a) (q (ReplayFast.packedGroup 6 0x2a2c0268bf52f0a01c40b083c517c1005e007801b0022106410b809f02721fcc30b80190072005c64a803c8037000c00d8027004255b40d24027842e003c01d80a50be2006400d801100a600b43518159004e0aa44d0896b032616c40218f5b1ea63d5c02b815480871fcc00380430efa524a016c00100b200ec029801b000e014401640598076014c00d8011190e14e4642805118b22aa2029c00f00360044003800301fa07e45fa8b610c260fd40ce8c8518b20882028c00f007602942f8801900221fcc100828700a2321c6428f5b1ea63d5c0aa80ed00c607d404940518076006c00887f3000e1a2c06780511896316409d8c9080a3003c00383ab014a17c400c80430b624b9448a8969133a259447887f3001100ee00d800714e22fb40a98539003b0f745be401ba6260046007801100b255b400c8165014a001c00e87ef003600ec02b867902764f8c02993c512ca24c4337805103a20a1c40940558166063a01dc55f0142070a00dc00f00220164ab68165014a1fbc00e800700be085c0e080510036157c7b28c91014202cc0f4401b801e0704377800700be085c00880592ada059405280190fde00742aa80b314861c542cd80bb00a606849e2896512de25a4108889f133a03e4101806f00aa086c351822b1ca9004600780070022017c0c4807d2ada027c10b801900363afc62a8ec703ce008c0f1885d050e4c540e080b30e61006e00e8007019207cc076855e802300740038003007606bc06481f303e201942af86390022006c10b805704a62d8c34581748077085c01d87ef000e0f1c75e814307520e9c7578eb703aa06b40cb40638cf603aa02bc7ef01d5007600e805100ad01660018b631616074c5d34057842e072400384a500623bec1d6812b1e61014e5ad8b0303a62e7a028c00f01fa084c5b081d31611007610b8007094a007409588e68077001c0018b63161601f45d3805707de3af200ed0f3000e000c06493a503e607c49b7824b0c8a007408380f5265608ac04d956d161500de0078431001e02a404a804903ce3d72009c00f021205ac0344007802655b40038051158a025c01b817f003e26ba01bc00f002655b40038bed01fa2df43f780af00a600dc02c927f0076076c252833480b3003c00380132ada2df45f680fd00b22e843f793e317c61f740318fc3203a0e4c1ca8431160a11d45424063815e039482381e104f6069a02cc04f0132069c42f80e5208d014e00780132ada001c0288ac517da03f40688b5d015e540c229800f028a0a040fe809f0092037c2798f648027003c0038029012e000c5f78b8317ea00842ff85bf11ea4a3407e8a8b02fe1554282800b0166066c5658149004a08e45f4829103b9001e003801300a60394057828103c100ee0578231027600ec01b81fe80a7001c00982810222011600f81ec8027003c00386ef0c2e006405280030026011402993d317d24f144b4899d00b2018c351820b004e045458540638c7600e49e98287136d01660018617007208c40e680771705014e0078045000e1bbc30b8019014a025c001842f0016014c5f493c512ca03a4498835917c1014e005867900a600643018039199e04d2022c007008a02cc0fb4045801e17c430b8019023a25944988013000e1bbc00193d303a22fa2009c0031a32003c00386ef0c2e00640018c4f00da2d8c0b9805917c1001e30b8007008a004a02cc0c30d5101160ca8183005f000c68d4013801e016430b80190006004c01c8bf516c603f40248f770342346c0ad82291515004e00786170032025c0228013005d01160c68097008a06040de8033801e185c00c802f833e018a003c00f0c2e0064052809703c6067c0d0802f205600e40c6806b008a06040de800700664e12035c00f0c2e029400c81e3033e0684017902b0072025c0098063a70a010411f8ab280b3003c2f88617003204744b280a5012e067c0f381a1005e40ac1088039008201460538c4f002501060f68783158500be007800301fa07e4110840717e900ae3098fbb194203ac2d286790cde1162011c1e700a1001e057847b00f2028a001c00f000e000c026809f005600bc5418023150a067c9e28a4912c6059c4a48127077244a45344023801e00ac001802f15062a24011823d0fba29ba017c0030056273c2a98059005e2a1430785b5080a008c0f282430a3500be02c8041022e047c001802b139e001c0cf802f14922a0409c81710ea10166001802b14de29e402c8007000600ac4238041022e047c4e78c4f02f601f202cc02b009a001c0018a49292a509a020c6030056000c0bf81671492067c542840500164f0a015c02b0052031a015c0410042211c0268007007200ac5f68059174246344e288f122fa2df202cc00f00422fb407e9657148a2df402c83628057003c04f804d000e067c01793c50b52258c4a481270056018c0fc8ac918a62aca031c847009a001c0b389c32252035c240402b801e008404f806300562ac4061869e8083003c010800717c6067c0178ac317b2270c06b8b5b041a2f9a017c00f0be2128c0af4007805e01040038129009501060038097005e00843c1812900822cf2033c19f158501060078007012e01ac0178847004200e4020881b0bf203f40948067107608544d98ba1285e2b12033c7dd070d00be007800700060134544822100ce) (ReplayFast.packedGroup 5 0xc01281e303422fbc58286130fde01c4002819b03be0a1c562841b004e0aac23c802b072e2e82013c00f0016068400b802500062fbc0f1800105162c140388005050e077c3f7861301fa027c0598088804b002c00181a11e7e25545f740178952002e00080032ada28dc2df85ff11ea4a342aa800b002e2b2c0b381b909760094432401780060036ab6819b1515002645788b111e2267400481468003003c01380fd002e0034ab68613009a001c0008b7d07ba00c401a8a8512a62f8c30181a8806b003c006802701fa001cab6800116fa0f7401880e50382031c5f195470fba03dc0bb95a7017900060078027002e003400081c12ada013401a823f033e010420d963d13e6055a01ac00d0002067c0d08ab32c7a29ba013c04b001e0034ab6800117da02945c081c1000e25549f9841b255238340f18091189e011c703401782ce0034ab681791e7e007c0228a84801b00340018034801b000c5fa800d17d20084545804d002d003600785bf0bfe183c0018bf501fa00040038b8307ba00c4a7b814b001a038c9f14001809a000c0008027006b2e0c0018bf5000e0f7410f4027801e000c0008bf501fa2d8c003860f004217fc2df8a8b004e2fa42a98b8307ba051c01889b301ca06eca7b81a901c202ac0a5815d02ce08dc0c281231595009e000800300422a2c5fa8017800e254c5c14001800e55b400b8b5d17da00043f78613004e171c2dc8a85005b2f8c4a98b7c804f009c00780a9000e2fb402481e7003a0e3a013c00f17da070410580fb00fe009c1238295010e05842ac8a8517b6118c0998f3e804f003c5f680fd000e013c5be80e307ba00c200bc0172ada0004013800f005a2b4407686ef002e02cc2f88001006e56ac01a86a302b2082a01bc0e50fde1064234825d0276288c081846c806b003c00080ed000e56ac10585af044a06fa016c00f002e02cc2aa80a50382001c01680fd006208943f7956d1eca32440f4402d802e55b4000802796c2112c05981c10aaa290c4fd8383006e2f9a00dc1e7041608aa00bc001038207b42e385550166098c03d8911008900460cf8ab08003085c01380172706009c003801b002e0204ab6801900221fcc40e802d00720002016c00f01fa0a1c2e3803480030704003802d018e022c0004039801e03f405285f112ca25a4478899d1076083ca95402d801e029400c93c500cd009e00780070036005c040956d158a054c5ae8019039600443f9809f17da05845ed819b150a03fc01385c7191200fc2314027aada001c01181e7050e30d45be83dd0a91005e007801b00221fcc0018419042e2d8c585801717de00842df91c52442))) (q (ReplayFast.packedGroup 4 0x27340198ac514e22f8c5be816301821f740c5857d246100260078007103a17e407e8005004200642e3809f00020be4004400d800a002c010800d00222d72006c005005200843a6800d03ce15540098015002e117c48840178e9a0014010800d03ce004c00a80010516005c03080b30119005e91d8004802b00142e384fb0bc20172006c00d00270014014812e801b13743a687ef000a171c0008463120a0b4c113400b800a00840174005801616fc2e4800f0006002cab6800517ea03f45b18a370b7e001c0b08be1001a2b2c25d81990026155454f8be8801b000c006800a8027004c25d400b800a001c00c800b03da12a40d08199139e005454185b9071604dc2cd4015801e001c40e80fd013e000417c93c512ca00e410882868017003c00c8001000a056c0018bef14522fb45ae87ef02c22f6c00580150046079c00d8287041601fc0428025262a036438a4015801e002c00c800516ba2fb40b08bdb0002056c07e800317de1fbc5428a29000e0054013822f004a005c2b1802c804f003c04f8001000e35ec082834f04ea0eb46934025801e00045f6800701fa006404f82f90e26020c4cc88f1003a051a00bc00f013e001c00e81d680173cfc54240058016000c0028a8b139e2a140f6841b00a90016007801701fa0004005828b013e) (q (ReplayFast.packedGroup 2 0x270c1e8805b021a4aea001c00f000a008400c85c70052027c00082f9000e000c025881d00122b2c56287ef00724f140638ac28013003c0258005004200240f18019000e058c0cf8bdb003a0872004c04b001e0014000800d052e056c00587ef004200642e38029000e03f440e8009018e007c4d181090232) (ReplayFast.packedGroup 0 0x200140018d0f025a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40380 : (runProg 6 (evenMask 217) (s40380,get4 s40380 0) p40380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h32 h70 h78 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40380 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3080 124),Z7803,(R u1 Z3 1)⟩,⟨Z992,(R (R Z4464 u90 90) u126 126),Z992,Z992⟩,⟨Z1592,Z5818,Z1592,Z1592⟩,⟨(R u109 Z2360 109),(R Z7238 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z181,Z3320,Z181,Z181⟩,⟨(R u70 Z1131 70),(R (R Z5014 u32 32) u96 96),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1873,Z6458,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z7454,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3581,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1220 8),(R (R Z5375 u32 32) u96 96),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2047,Z6785,Z2047,Z2047⟩,⟨Z2772,Z7587,Z2772,Z2772⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3800,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1401,(R (R (R (R Z5615 u32 32) u90 90) u96 96) u126 126),Z1401,Z1401⟩,⟨(R u43 Z2222 43),Z6873,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2859,(R Z7691 u92 92),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 Z3143 109),Z7833,(R u65 Z27 65)⟩,⟨Z1008,(R (R Z4564 u32 32) u96 96),Z1008,Z1008⟩,⟨(R Z1621 u96 96),Z6000,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2482,Z7261,Z2482,Z2482⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3412,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1153,Z5196,Z1153,Z1153⟩,⟨Z1890,(R Z6546 u92 92),Z1890,Z1890⟩,⟨Z2626,Z7480,Z2626,Z2626⟩⟩,⟨⟨(R Z509 u90 90),Z3635,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1279,(R Z5410 u126 126),Z1279,Z1279⟩,⟨Z2063,Z6806,Z2063,Z2063⟩,⟨Z2802,Z7626,Z2802,Z2802⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3831,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R (R Z1438 u32 32) u60 60),(R (R Z5667 u32 32) u96 96),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u107 Z2239 107),Z7098,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2875,Z7722,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3182,Z7851,(R u65 Z64 65)⟩,⟨Z1038,Z4648,Z1038,Z1038⟩,⟨Z1772,(R Z6312 u92 92),Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z7406,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3496,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1172,(R (R Z5270 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z1969 u6 6),Z6610,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2667,Z7507,Z2667,Z2667⟩⟩,⟨⟨Z567,Z3686,Z567,Z567⟩,⟨Z1314,(R (R (R Z5469 u22 22) u32 32) u96 96),Z1314,Z1314⟩,⟨Z2092,Z6828,Z2092,Z2092⟩,⟨Z2827,(R Z7651 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R Z908 u22 22),Z3880,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1503,(R (R Z5754 u32 32) u96 96),Z1503,Z1503⟩,⟨(R u107 Z2275 107),Z7141,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2891,(R Z7762 u92 92),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3255,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1078,Z4951,Z1078,Z1078⟩,⟨(R u107 Z1830 107),Z6374,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z7435,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z351 u72 72),Z3539,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1189,Z5332,Z1189,Z1189⟩,⟨Z1996,Z6742,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z7537,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3756,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1361,(R (R (R Z5549 u32 32) u96 96) u126 126),Z1361,Z1361⟩,⟨Z2176,Z6849,Z2176,Z2176⟩,⟨Z2843,Z7671,Z2843,Z2843⟩⟩,⟨⟨Z968,(R (R (R Z4330 u22 22) u32 32) u96 96),Z968,Z968⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R Z5773 u32 32) u96 96),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u109 Z2322 109),(R Z7192 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2972 u60 60),Z7782,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3092 124),Z7807,(R u1 Z8 1)⟩,⟨Z996,(R (R Z4476 u32 32) u96 96),Z996,Z996⟩,⟨Z1609,Z5853,Z1609,Z1609⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7244,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3328,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u70 Z1135 70),(R (R (R Z5019 u32 32) u96 96) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1877,Z6470,Z1877,Z1877⟩,⟨(R u49 Z2588 49),Z7458,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z3591,Z459,Z459⟩,⟨Z1234,(R (R (R Z5380 u32 32) u96 96) u126 126),Z1234,Z1234⟩,⟨Z2051,Z6791,Z2051,Z2051⟩,⟨(R Z2781 u126 126),Z7599,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z732 16),Z3816,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1408 u92 92),(R (R Z5630 u90 90) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2226 107),Z6877,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2863,(R Z7696 u92 92),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3151 109),Z7838,(R u65 Z31 65)⟩,⟨Z1016,(R (R Z4570 u32 32) u96 96),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6122,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2486 u80 80),Z7277,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3437,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1157,Z5203,Z1157,Z1157⟩,⟨(R u109 Z1924 109),Z6574,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2650 u60 60),Z7484,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u43 Z532 43),Z3652,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1299,(R Z5417 u126 126),Z1299,Z1299⟩,⟨(R u8 Z2067 8),Z6813,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2808,Z7634,Z2808,Z2808⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3847,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1468,(R Z5696 u126 126),Z1468,Z1468⟩,⟨(R u43 Z2243 43),Z7109,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2879,(R Z7734 u92 92),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3220,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1042,(R (R Z4927 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1779,Z6320,Z1779,Z1779⟩,⟨(R u113 Z2514 113),Z7418,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z326,Z3503,Z326,Z326⟩,⟨Z1177,(R (R (R Z5275 u32 32) u96 96) u126 126),Z1177,Z1177⟩,⟨(R u70 Z1976 70),Z6624,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 Z2672 124),(R Z7522 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨Z1318,(R Z5509 u90 90),Z1318,Z1318⟩,⟨(R Z2100 u72 72),Z6834,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2831,Z7655,Z2831,Z2831⟩⟩,⟨⟨(R Z931 u90 90),Z3884,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1507,(R (R (R Z5759 u32 32) u96 96) u126 126),Z1507,Z1507⟩,⟨(R u45 Z2298 45),Z7145,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2916,Z7769,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3262,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1090,(R (R Z4969 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1850,Z6414,Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z7441,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3546,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1193,(R Z5338 u126 126),Z1193,Z1193⟩,⟨Z2020,Z6752,Z2020,Z2020⟩,⟨(R u113 Z2725 113),Z7553,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3761,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1369,Z5577,Z1369,Z1369⟩,⟨Z2195,Z6853,Z2195,Z2195⟩,⟨Z2847,Z7677,Z2847,Z2847⟩⟩,⟨⟨Z979,(R (R Z4384 u32 32) u96 96),Z979,Z979⟩,⟨(R u78 Z1553 78),(R (R Z5778 u32 32) u96 96),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2326 109),Z7197,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,Z7786,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R Z3101 u92 92) 124),Z7812,(R u65 Z19 65)⟩,⟨Z1000,(R (R Z4516 u32 32) u96 96),Z1000,Z1000⟩,⟨Z1613,Z5978,Z1613,Z1613⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7249 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3357,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u70 Z1140 70),Z5032,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1882,Z6478,Z1882,Z1882⟩,⟨(R u113 Z2603 113),Z7466,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3601,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1250 u72 72),Z5389,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2055,(R Z6796 u92 92),Z2055,Z2055⟩,⟨(R Z2786 u126 126),Z7603,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z3821,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,(R (R Z5648 u90 90) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2230 107),Z6882,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2867,Z7701,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3169,Z7843,(R u1 Z37 1)⟩,⟨Z1022,(R (R Z4576 u32 32) u96 96),Z1022,Z1022⟩,⟨Z1742,Z6182,Z1742,Z1742⟩,⟨(R u49 Z2495 49),Z7286,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3464,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1161,(R (R Z5225 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1943,Z6586,Z1943,Z1943⟩,⟨(R Z2654 u60 60),Z7492,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),Z3672,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1305 u90 90),(R (R (R Z5441 u22 22) u90 90) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2077,(R Z6819 u92 92),Z2077,Z2077⟩,⟨Z2816,Z7639,Z2816,Z2816⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3868,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1475,(R (R Z5710 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u43 Z2249 43),Z7116,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2883,(R Z7738 u92 92),Z2883,Z2883⟩⟩⟩,⟨⟨⟨Z88,Z3236,Z88,Z88⟩,⟨(R Z1065 u22 22),Z4938,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1784,Z6342,Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z7425,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z343,Z3517,Z343,Z343⟩,⟨Z1181,(R Z5301 u126 126),Z1181,Z1181⟩,⟨(R u70 Z1982 70),Z6674,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2681,(R Z7527 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3716,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1322,Z5527,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6840 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2835,Z7659,Z2835,Z2835⟩⟩,⟨⟨Z936,(R (R Z4084 u32 32) u96 96),Z936,Z936⟩,⟨Z1514,(R (R Z5763 u32 32) u96 96),Z1514,Z1514⟩,⟨(R u45 Z2312 45),Z7160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u113 Z2930 113),Z7774,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3267,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1122,(R Z4982 u90 90),Z1122,Z1122⟩,⟨Z1859,Z6430,Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z7445 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3555,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1197,(R Z5347 u90 90),Z1197,Z1197⟩,⟨Z2029,Z6760,Z2029,Z2029⟩,⟨Z2748,Z7560,Z2748,Z2748⟩⟩,⟨⟨(R u109 Z659 109),Z3765,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1381,(R (R (R Z5598 u32 32) u90 90) u96 96),Z1381,Z1381⟩,⟨Z2202,Z6858,Z2202,Z2202⟩,⟨Z2851,Z7681,Z2851,Z2851⟩⟩,⟨⟨Z983,(R (R (R Z4430 u32 32) u90 90) u96 96),Z983,Z983⟩,⟨Z1584,(R (R (R Z5784 u32 32) u96 96) u126 126),Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z7203,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7790,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3105,Z7819,(R u65 Z23 65)⟩,⟨Z1004,(R (R Z4558 u32 32) u96 96),Z1004,Z1004⟩,⟨Z1617,(R Z5990 u92 92),Z1617,Z1617⟩,⟨(R u16 Z2455 16),(R Z7256 u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u1 Z211 1),Z3393,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1149,Z5046,Z1149,Z1149⟩,⟨Z1886,Z6504,Z1886,Z1886⟩,⟨(R u113 Z2613 113),Z7475,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3613,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1255,Z5398,Z1255,Z1255⟩,⟨(R u8 Z2059 8),Z6801,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2795,Z7618,Z2795,Z2795⟩⟩,⟨⟨Z776,Z3827,Z776,Z776⟩,⟨Z1427,(R (R Z5663 u32 32) u96 96),Z1427,Z1427⟩,⟨(R u107 Z2235 107),Z7073,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2871,Z7706,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3176,Z7847,(R u1 Z44 1)⟩,⟨Z1031,(R (R Z4588 u32 32) u96 96),Z1031,Z1031⟩,⟨Z1756,Z6296,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7401 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3489,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1165,(R (R Z5248 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1964,Z6598,Z1964,Z1964⟩,⟨(R u124 Z2662 124),(R Z7502 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3680,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1310,(R (R (R Z5465 u22 22) u32 32) u96 96),Z1310,Z1310⟩,⟨Z2083,Z6823,Z2083,Z2083⟩,⟨Z2820,(R Z7646 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R Z904 u22 22),Z3876,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1496,(R (R (R Z5715 u32 32) u96 96) u126 126),Z1496,Z1496⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7137,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2887,(R Z7754 u92 92),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3242,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1071,Z4945,Z1071,Z1071⟩,⟨(R u107 Z1818 107),Z6366,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z7430,Z2522,Z2522⟩⟩,⟨⟨(R Z347 u72 72),Z3524,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1185,(R Z5327 u90 90),Z1185,Z1185⟩,⟨(R u70 Z1987 70),Z6736,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u49 Z2700 49),Z7533,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3735,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1326,(R (R Z5544 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6844 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2839,Z7664,Z2839,Z2839⟩⟩,⟨⟨Z959,(R (R Z4276 u32 32) u96 96),Z959,Z959⟩,⟨Z1518,(R (R Z5768 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u109 Z2317 109),Z7168,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2946,Z7778,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z165,(R u124 Z3296 124),Z165,Z165⟩,⟨(R u70 Z1127 70),(R (R Z4992 u32 32) u96 96),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1866,Z6446,Z1866,Z1866⟩,⟨(R u113 Z2554 113),(R Z7450 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3574,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1201,(R (R Z5363 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2041,Z6781,Z2041,Z2041⟩,⟨(R Z2759 u22 22),Z7572,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3794,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1397,(R (R (R Z5610 u32 32) u90 90) u96 96),Z1397,Z1397⟩,⟨(R u43 Z2212 43),Z6869,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2855,Z7686,Z2855,Z2855⟩⟩,⟨⟨Z988,(R Z4442 u90 90),Z988,Z988⟩,⟨Z1588,Z5791,Z1588,Z1588⟩,⟨(R u45 Z2337 45),(R Z7228 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3042 107),Z7794,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3083 124),Z7804,(R u1 Z4 1)⟩,⟨Z993,(R Z4466 u90 90),Z993,Z993⟩,⟨(R Z1593 u32 32),Z5819,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7239,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z182,Z3322,Z182,Z182⟩,⟨Z1132,(R (R Z5015 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1874,Z6460,Z1874,Z1874⟩,⟨Z2574,Z7455,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3582,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1223 u22 22) u32 32),(R (R Z5376 u32 32) u96 96),(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨Z2048,Z6787,Z2048,Z2048⟩,⟨Z2773,(R Z7588 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3810,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1403,(R (R (R Z5616 u32 32) u90 90) u96 96),Z1403,Z1403⟩,⟨(R u43 Z2223 43),Z6874,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2860,(R Z7693 u92 92),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z3145 109),Z7834,(R u65 Z28 65)⟩,⟨Z1009,(R (R Z4566 u32 32) u96 96),Z1009,Z1009⟩,⟨(R Z1622 u96 96),Z6006,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R Z2483 u80 80),Z7263,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3413,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1154,(R (R Z5198 u32 32) u96 96),Z1154,Z1154⟩,⟨(R u45 Z1892 45),(R Z6548 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z7481,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z519 43),Z3637,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1292,Z5411,Z1292,Z1292⟩,⟨(R u8 Z2064 8),(R Z6808 u92 92),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2804,Z7631,Z2804,Z2804⟩⟩,⟨⟨(R (R u16 (R Z800 u14 14) 16) u32 32),Z3837,(R (R u16 (R Z800 u14 14) 16) u32 32),(R (R u16 (R Z800 u14 14) 16) u32 32)⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R Z5668 u32 32) u96 96),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u107 Z2240 107),Z7101,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2876,Z7729,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3183,Z7852,(R u65 Z65 65)⟩,⟨(R Z1039 u92 92),Z4690,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1773,Z6314,Z1773,Z1773⟩,⟨(R u113 Z2511 113),Z7408,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3498,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1173,(R (R Z5271 u32 32) u96 96),Z1173,Z1173⟩,⟨Z1970,Z6612,Z1970,Z1970⟩,⟨(R u124 Z2668 124),Z7508,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z576 16),Z3688,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1315,(R (R (R (R Z5471 u22 22) u32 32) u96 96) u126 126),Z1315,Z1315⟩,⟨(R Z2097 u72 72),(R Z6829 u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2828,Z7652,Z2828,Z2828⟩⟩,⟨⟨Z921,Z3881,Z921,Z921⟩,⟨Z1504,(R (R Z5755 u32 32) u96 96),Z1504,Z1504⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7142,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2892,(R Z7764 u92 92),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3258,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1082,(R (R Z4953 u22 22) u90 90),Z1082,Z1082⟩,⟨Z1833,Z6402,Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z7436,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z352,Z3540,Z352,Z352⟩,⟨Z1190,Z5333,Z1190,Z1190⟩,⟨Z2006,Z6744,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z7538,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3758,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1362,(R (R Z5550 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2177,Z6850,Z2177,Z2177⟩,⟨Z2844,Z7673,Z2844,Z2844⟩⟩,⟨⟨Z969,(R (R (R Z4332 u22 22) u32 32) u96 96),Z969,Z969⟩,⟨(R (R (R Z1543 u14 14) u22 22) u32 32),(R (R Z5774 u32 32) u96 96),(R (R (R Z1543 u14 14) u22 22) u32 32),(R (R (R Z1543 u14 14) u22 22) u32 32)⟩,⟨(R u109 Z2323 109),Z7193,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z2975 124),Z7783,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3095 124),Z7808,(R u1 Z9 1)⟩,⟨Z997,Z4494,Z997,Z997⟩,⟨Z1610,(R Z5862 u126 126),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7246,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3337,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1136,(R (R Z5020 u32 32) u96 96),Z1136,Z1136⟩,⟨Z1878,Z6472,Z1878,Z1878⟩,⟨(R u49 Z2590 49),Z7459,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z475,Z3596,Z475,Z475⟩,⟨Z1240,(R (R Z5381 u32 32) u96 96),Z1240,Z1240⟩,⟨Z2052,Z6792,Z2052,Z2052⟩,⟨(R Z2782 u126 126),Z7600,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z750,Z3817,Z750,Z750⟩,⟨(R Z1409 u92 92),(R Z5631 u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2227 107),Z6878,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2864,Z7697,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3153 u126 126),Z7839,(R u65 Z32 65)⟩,⟨Z1018,(R (R Z4571 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6134,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),Z7281,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3439,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1158,Z5204,Z1158,Z1158⟩,⟨(R u109 Z1930 109),Z6577,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,Z7485,Z2651,Z2651⟩⟩,⟨⟨(R u107 Z542 107),Z3653,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1301 u90 90),(R (R (R Z5421 u22 22) u32 32) u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2068 8),Z6814,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2809,Z7636,Z2809,Z2809⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1470,Z5701,Z1470,Z1470⟩,⟨(R u43 Z2244 43),Z7110,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2880,(R Z7735 u92 92),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1062,Z4928,Z1062,Z1062⟩,⟨Z1780,Z6328,Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z7422,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3505,Z340,Z340⟩,⟨Z1178,(R (R Z5276 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u70 Z1979 70),Z6628,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2673,(R Z7523 u92 92),Z2673,Z2673⟩⟩,⟨⟨(R u16 Z582 16),Z3712,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1319,(R (R (R Z5511 u32 32) u90 90) u96 96),Z1319,Z1319⟩,⟨(R Z2101 u72 72),Z6835,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2832,Z7656,Z2832,Z2832⟩⟩,⟨⟨Z932,Z3885,Z932,Z932⟩,⟨Z1509,(R (R Z5760 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u45 Z2299 45),Z7149,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2921 113),Z7770,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3263,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1091,Z4970,Z1091,Z1091⟩,⟨Z1853,Z6418,Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z7442,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3547,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1194,Z5339,Z1194,Z1194⟩,⟨Z2021,(R Z6754 u92 92),Z2021,Z2021⟩,⟨(R u113 Z2726 113),Z7554,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3762,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1371,Z5580,Z1371,Z1371⟩,⟨Z2196,Z6854,Z2196,Z2196⟩,⟨Z2848,Z7678,Z2848,Z2848⟩⟩,⟨⟨Z980,Z4390,Z980,Z980⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z5779 u32 32) u96 96),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2327 109),Z7198,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3018 43),Z7787,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R Z3102 u92 92) 124),Z7814,(R u65 Z20 65)⟩,⟨Z1001,(R Z4546 u126 126),Z1001,Z1001⟩,⟨Z1614,Z5982,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7251 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3382,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u70 Z1141 70),Z5036,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1883,Z6482,Z1883,Z1883⟩,⟨(R u113 Z2604 113),Z7467,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3602,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5390,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u8 Z2056 8),Z6797,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2787,Z7604,Z2787,Z2787⟩⟩,⟨⟨(R Z773 u80 80),Z3823,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1415,(R (R Z5652 u90 90) u126 126),Z1415,Z1415⟩,⟨(R u107 Z2232 107),Z6883,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2868,Z7702,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3171,Z7844,(R u1 Z38 1)⟩,⟨Z1025,(R (R (R Z4582 u32 32) u96 96) u126 126),Z1025,Z1025⟩,⟨Z1749,(R Z6196 u92 92),Z1749,Z1749⟩,⟨(R u49 Z2496 49),Z7292,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3467,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1162,(R (R (R Z5237 u32 32) u90 90) u96 96),Z1162,Z1162⟩,⟨Z1949,Z6588,Z1949,Z1949⟩,⟨(R u124 Z2659 124),Z7496,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u107 Z551 107),Z3674,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1306,(R (R (R Z5444 u22 22) u32 32) u96 96),Z1306,Z1306⟩,⟨Z2078,Z6820,Z2078,Z2078⟩,⟨Z2817,Z7641,Z2817,Z2817⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3873,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1477,(R (R Z5711 u32 32) u96 96),Z1477,Z1477⟩,⟨(R u43 Z2251 43),Z7117,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2884,(R Z7739 u92 92),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3237,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1067 u22 22),(R Z4939 u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u43 Z1789 43),Z6350,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z7426,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z344,Z3519,Z344,Z344⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨(R u70 Z1984 70),Z6678,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u49 Z2682 49),(R Z7528 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3719,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1323,(R (R Z5532 u32 32) u96 96),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6841 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2836,Z7661,Z2836,Z2836⟩⟩,⟨⟨Z941,(R (R Z4214 u32 32) u96 96),Z941,Z941⟩,⟨Z1515,(R (R Z5764 u32 32) u96 96),Z1515,Z1515⟩,⟨(R u109 Z2314 109),Z7163,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u113 Z2934 113),Z7775,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3272,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u70 Z1124 70),(R Z4985 u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1862,Z6434,Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z7447 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3557,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1198,(R (R Z5353 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2032,Z6763,Z2032,Z2032⟩,⟨Z2751,Z7563,Z2751,Z2751⟩⟩,⟨⟨(R u109 Z660 109),Z3767,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1382,(R (R Z5606 u90 90) u126 126),Z1382,Z1382⟩,⟨Z2203,Z6862,Z2203,Z2203⟩,⟨Z2852,Z7682,Z2852,Z2852⟩⟩,⟨⟨Z984,(R (R (R Z4432 u32 32) u90 90) u96 96),Z984,Z984⟩,⟨Z1585,(R (R Z5785 u32 32) u96 96),Z1585,Z1585⟩,⟨(R u45 Z2332 45),Z7206,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7791,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3108 45),Z7822,(R u65 Z24 65)⟩,⟨Z1005,(R (R Z4560 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1618,(R Z5991 u92 92),Z1618,Z1618⟩,⟨Z2456,Z7258,Z2456,Z2456⟩⟩,⟨⟨(R u1 Z213 1),Z3394,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1150,Z5047,Z1150,Z1150⟩,⟨Z1887,(R Z6538 u92 92),Z1887,Z1887⟩,⟨(R u113 Z2614 113),Z7476,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3620,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1267,Z5399,Z1267,Z1267⟩,⟨Z2060,Z6803,Z2060,Z2060⟩,⟨Z2796,Z7619,Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3828,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1434 u32 32),(R (R Z5664 u32 32) u96 96),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2236 107),Z7076,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2872,Z7708,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3179,Z7848,(R u1 Z45 1)⟩,⟨Z1034,Z4590,Z1034,Z1034⟩,⟨Z1768,Z6298,Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z7402,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3491,Z300,Z300⟩,⟨Z1166,(R (R Z5258 u32 32) u96 96),Z1166,Z1166⟩,⟨(R Z1965 u6 6),Z6599,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u124 Z2663 124),Z7503,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u107 Z558 107),Z3682,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1311,(R (R (R Z5466 u22 22) u32 32) u96 96),Z1311,Z1311⟩,⟨Z2086,Z6824,Z2086,Z2086⟩,⟨Z2821,(R Z7647 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R Z905 u22 22),Z3877,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1497,(R (R Z5716 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u107 Z2272 107),Z7138,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2888,(R Z7755 u92 92),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3244,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1072,Z4946,Z1072,Z1072⟩,⟨(R u107 Z1819 107),Z6368,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z7432,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3525,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1186,Z5328,Z1186,Z1186⟩,⟨(R u70 Z1988 70),Z6737,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2708 113),Z7534,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3737,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1327,(R (R Z5545 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2155,(R Z6845 u92 92),Z2155,Z2155⟩,⟨Z2840,Z7666,Z2840,Z2840⟩⟩,⟨⟨Z960,Z4278,Z960,Z960⟩,⟨Z1519,(R (R Z5769 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u109 Z2319 109),Z7169,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2953,Z7779,Z2953,Z2953⟩⟩⟩,⟨⟨⟨Z175,(R u124 Z3307 124),Z175,Z175⟩,⟨Z1128,(R (R Z5002 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1867,Z6450,Z1867,Z1867⟩,⟨(R u113 Z2555 113),(R Z7451 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3575,Z406,Z406⟩,⟨(R u8 Z1207 8),Z5368,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2043,Z6782,Z2043,Z2043⟩,⟨Z2763,Z7574,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z703 78),Z3795,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1398,(R (R (R Z5611 u32 32) u90 90) u96 96),Z1398,Z1398⟩,⟨(R u43 Z2213 43),Z6870,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2856,Z7687,Z2856,Z2856⟩⟩,⟨⟨Z989,(R Z4446 u90 90),Z989,Z989⟩,⟨Z1589,Z5792,Z1589,Z1589⟩,⟨(R u109 Z2356 109),Z7229,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3044 107),Z7795,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3089 124),Z7805,(R u1 Z5 1)⟩,⟨Z994,(R Z4468 u90 90),Z994,Z994⟩,⟨(R Z1594 u32 32),Z5828,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7240,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z183,Z3324,Z183,Z183⟩,⟨(R u70 Z1133 70),(R (R Z5016 u32 32) u96 96),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1875,Z6462,Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z7456,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3585,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1228,(R (R Z5377 u32 32) u96 96),Z1228,Z1228⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,⟨Z2776,Z7597,Z2776,Z2776⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3811,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1404,(R (R Z5623 u90 90) u126 126),Z1404,Z1404⟩,⟨(R u43 Z2224 43),Z6875,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2861,(R Z7694 u92 92),Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z3147 109),Z7836,(R u65 Z29 65)⟩,⟨Z1010,(R (R Z4568 u32 32) u96 96),Z1010,Z1010⟩,⟨(R Z1623 u96 96),Z6008,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R Z2484 u80 80),Z7264,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z231 65),Z3417,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1155,Z5199,Z1155,Z1155⟩,⟨(R u45 Z1899 45),(R Z6552 u92 92),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2647,Z7482,Z2647,Z2647⟩⟩,⟨⟨(R u43 Z522 43),Z3639,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1293,(R Z5413 u126 126),Z1293,Z1293⟩,⟨(R u8 Z2065 8),Z6809,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2806,Z7632,Z2806,Z2806⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3842,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1466,(R (R (R Z5670 u32 32) u96 96) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2241 107),Z7106,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2877,Z7732,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3184,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1040 u92 92),Z4692,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1774,Z6316,Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z7410,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3500,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1175,(R (R Z5272 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u70 Z1973 70),Z6614,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u124 Z2669 124),Z7510,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u16 Z577 16),Z3707,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1316,(R (R (R Z5472 u22 22) u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2098 u72 72),Z6830,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2829,Z7653,Z2829,Z2829⟩⟩,⟨⟨Z922,Z3882,Z922,Z922⟩,⟨Z1505,(R (R Z5756 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u107 Z2277 107),Z7143,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2893,(R Z7765 u92 92),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3260,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1083,(R (R (R Z4956 u22 22) u32 32) u96 96),Z1083,Z1083⟩,⟨Z1837,Z6406,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z7438,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3543,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1191,Z5335,Z1191,Z1191⟩,⟨Z2017,Z6746,Z2017,Z2017⟩,⟨(R u113 Z2719 113),Z7541,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z638 45),Z3759,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1365,Z5562,Z1365,Z1365⟩,⟨Z2178,Z6851,Z2178,Z2178⟩,⟨Z2845,Z7674,Z2845,Z2845⟩⟩,⟨⟨Z970,(R (R Z4382 u32 32) u96 96),Z970,Z970⟩,⟨(R (R Z1544 u14 14) u22 22),(R (R Z5775 u32 32) u96 96),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u109 Z2324 109),Z7194,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z2986 124),Z7784,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3099 124),Z7809,(R u1 Z12 1)⟩,⟨Z998,(R Z4506 u126 126),Z998,Z998⟩,⟨Z1611,Z5972,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7247,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3339,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u70 Z1137 70),Z5024,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1879,Z6474,Z1879,Z1879⟩,⟨(R u49 Z2591 49),Z7460,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3598,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R Z1248 u72 72) u96 96),Z5382,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u8 Z2053 8),Z6793,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2784 u126 126),Z7601,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z764,Z3818,Z764,Z764⟩,⟨(R Z1410 u92 92),(R (R Z5636 u90 90) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2228 107),Z6879,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2865,Z7698,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3162,Z7841,(R u65 Z34 65)⟩,⟨Z1019,(R (R Z4572 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6136,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),Z7282,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3460,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1159,Z5207,Z1159,Z1159⟩,⟨(R u109 Z1931 109),Z6578,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2652 u60 60),Z7488,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),Z3654,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1302 u90 90),(R (R (R (R Z5433 u22 22) u32 32) u90 90) u96 96),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2069 8),Z6817,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2810,Z7637,Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3861,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1471,(R (R Z5708 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z7112,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2881,(R Z7736 u92 92),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3234,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1063 u22 22),Z4931,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1781,Z6332,Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z7423,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z341,Z3506,Z341,Z341⟩,⟨Z1179,Z5287,Z1179,Z1179⟩,⟨Z1980,Z6658,Z1980,Z1980⟩,⟨(R u124 Z2674 124),(R Z7525 u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z589,Z3713,Z589,Z589⟩,⟨Z1320,(R (R Z5519 u90 90) u126 126),Z1320,Z1320⟩,⟨Z2102,Z6837,Z2102,Z2102⟩,⟨Z2833,Z7657,Z2833,Z2833⟩⟩,⟨⟨(R Z933 u90 90),Z3886,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1510,(R (R Z5761 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u45 Z2300 45),Z7158,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2924 113),Z7772,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z139,Z3264,Z139,Z139⟩,⟨Z1093,Z4972,Z1093,Z1093⟩,⟨Z1856,Z6422,Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z7443,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3551,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1195,(R Z5340 u90 90),Z1195,Z1195⟩,⟨Z2025,Z6755,Z2025,Z2025⟩,⟨Z2731,Z7556,Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3763,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1374,(R (R (R Z5588 u32 32) u90 90) u96 96),Z1374,Z1374⟩,⟨Z2200,Z6855,Z2200,Z2200⟩,⟨Z2849,Z7679,Z2849,Z2849⟩⟩,⟨⟨Z981,(R Z4422 u90 90),Z981,Z981⟩,⟨Z1572,(R (R (R Z5781 u32 32) u96 96) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z7200,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7788,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R Z3103 u92 92) 124),Z7815,(R u65 Z21 65)⟩,⟨Z1002,(R (R Z4554 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1615,Z5984,Z1615,Z1615⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7253 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z194,Z3388,Z194,Z194⟩,⟨Z1143,Z5042,Z1143,Z1143⟩,⟨Z1884,Z6490,Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z7468,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3606,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1252 u72 72) u96 96),Z5392,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2057,Z6798,Z2057,Z2057⟩,⟨Z2790,Z7608,Z2790,Z2790⟩⟩,⟨⟨(R Z774 u80 80),Z3825,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1416,(R (R Z5653 u32 32) u96 96),Z1416,Z1416⟩,⟨(R u107 Z2233 107),Z7044,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2869,Z7703,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3173,Z7845,(R u1 Z39 1)⟩,⟨Z1027,(R (R (R Z4584 u32 32) u96 96) u126 126),Z1027,Z1027⟩,⟨Z1754,Z6200,Z1754,Z1754⟩,⟨(R u49 Z2499 49),Z7398,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3469,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1163,(R Z5242 u90 90),Z1163,Z1163⟩,⟨Z1955,Z6590,Z1955,Z1955⟩,⟨Z2660,Z7500,Z2660,Z2660⟩⟩,⟨⟨(R u107 Z554 107),Z3675,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1308,(R (R (R Z5454 u22 22) u32 32) u96 96),Z1308,Z1308⟩,⟨Z2080,Z6821,Z2080,Z2080⟩,⟨Z2818,(R Z7643 u92 92),Z2818,Z2818⟩⟩,⟨⟨Z883,Z3874,Z883,Z883⟩,⟨Z1489,(R (R Z5712 u32 32) u96 96),Z1489,Z1489⟩,⟨(R u107 Z2269 107),(R Z7128 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2885,(R Z7740 u92 92),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3238,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1068,(R (R Z4942 u32 32) u96 96),Z1068,Z1068⟩,⟨(R u43 Z1802 43),Z6354,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2520 113),Z7428,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z345,Z3521,Z345,Z345⟩,⟨Z1183,(R Z5305 u126 126),Z1183,Z1183⟩,⟨(R u70 Z1985 70),Z6690,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u49 Z2688 49),Z7531,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3722,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1324,(R (R Z5542 u32 32) u96 96),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6842 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2837,Z7662,Z2837,Z2837⟩⟩,⟨⟨Z957,(R (R Z4216 u32 32) u96 96),Z957,Z957⟩,⟨Z1516,(R (R (R Z5766 u32 32) u96 96) u126 126),Z1516,Z1516⟩,⟨(R u109 Z2315 109),Z7166,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u113 Z2937 113),Z7776,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3278,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1125,(R Z4986 u90 90),Z1125,Z1125⟩,⟨Z1863,Z6438,Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z7448 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3559,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1199,Z5358,Z1199,Z1199⟩,⟨Z2035,Z6779,Z2035,Z2035⟩,⟨(R Z2756 u22 22),Z7569,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u109 Z663 109),Z3773,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1383,(R (R (R Z5608 u32 32) u90 90) u96 96),Z1383,Z1383⟩,⟨Z2204,Z6863,Z2204,Z2204⟩,⟨Z2853,Z7683,Z2853,Z2853⟩⟩,⟨⟨Z985,(R Z4434 u90 90),Z985,Z985⟩,⟨Z1586,(R (R (R Z5788 u32 32) u96 96) u126 126),Z1586,Z1586⟩,⟨(R u45 Z2334 45),Z7226,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3037 107),Z7792,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3115 45),Z7828,(R u65 Z25 65)⟩,⟨Z1006,(R (R Z4562 u32 32) u96 96),Z1006,Z1006⟩,⟨(R Z1619 u96 96),(R Z5992 u92 92),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2475,Z7259,Z2475,Z2475⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3395,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1151,(R Z5049 u126 126),Z1151,Z1151⟩,⟨Z1888,(R Z6540 u92 92),Z1888,Z1888⟩,⟨(R u113 Z2616 113),Z7477,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,Z3632,Z500,Z500⟩,⟨Z1276,Z5402,Z1276,Z1276⟩,⟨Z2061,Z6804,Z2061,Z2061⟩,⟨Z2797,Z7620,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z784 16),Z3829,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R Z5665 u32 32) u96 96),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u107 Z2237 107),Z7086,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2873,Z7710,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3180,Z7849,(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1036 u92 92),Z4620,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1769,Z6302,Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z7403,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3493,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1167,(R (R Z5268 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z1966 u6 6),Z6600,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u124 Z2665 124),Z7504,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z559,Z3683,Z559,Z559⟩,⟨Z1312,(R (R (R Z5467 u22 22) u32 32) u96 96),Z1312,Z1312⟩,⟨Z2087,Z6825,Z2087,Z2087⟩,⟨Z2822,(R Z7648 u92 92),Z2822,Z2822⟩⟩,⟨⟨(R Z906 u22 22),Z3878,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1498,Z5746,Z1498,Z1498⟩,⟨(R u107 Z2273 107),Z7139,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2889,(R Z7757 u92 92),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3246,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,Z4947,Z1076,Z1076⟩,⟨(R u107 Z1827 107),Z6370,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z7433,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3536,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1187,(R (R Z5330 u32 32) u96 96),Z1187,Z1187⟩,⟨(R u70 Z1989 70),(R Z6738 u92 92),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2712 113),Z7535,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z618,Z3738,Z618,Z618⟩,⟨Z1330,(R (R Z5546 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2170,(R Z6846 u92 92),Z2170,Z2170⟩,⟨Z2841,Z7667,Z2841,Z2841⟩⟩,⟨⟨Z962,Z4294,Z962,Z962⟩,⟨Z1526,(R (R Z5770 u32 32) u96 96),Z1526,Z1526⟩,⟨(R u109 Z2320 109),Z7190,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2965,Z7780,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z176,(R (R Z3314 u96 96) u126 126),Z176,Z176⟩,⟨(R u70 Z1129 70),(R (R Z5012 u32 32) u96 96),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1869,(R Z6454 u92 92),Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R Z7452 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3577,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1208,(R (R Z5373 u32 32) u96 96),Z1208,Z1208⟩,⟨Z2044,(R Z6783 u92 92),Z2044,Z2044⟩,⟨Z2764,Z7577,Z2764,Z2764⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3797,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1399,(R (R (R Z5612 u32 32) u90 90) u96 96),Z1399,Z1399⟩,⟨(R u43 Z2214 43),Z6871,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2857,(R Z7688 u92 92),Z2857,Z2857⟩⟩,⟨⟨Z990,(R Z4454 u90 90),Z990,Z990⟩,⟨Z1590,Z5798,Z1590,Z1590⟩,⟨(R u109 Z2357 109),Z7232,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3045 107),Z7796,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3090 124),Z7806,(R u1 Z7 1)⟩,⟨Z995,(R (R Z4474 u32 32) u96 96),Z995,Z995⟩,⟨Z1598,Z5843,Z1598,Z1598⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7242,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z187,Z3325,Z187,Z187⟩,⟨Z1134,(R (R Z5017 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1876,Z6464,Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z7457,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3589,Z455,Z455⟩,⟨Z1231,(R (R Z5378 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2050,Z6790,Z2050,Z2050⟩,⟨Z2779,Z7598,Z2779,Z2779⟩⟩,⟨⟨Z724,Z3813,Z724,Z724⟩,⟨(R Z1407 u92 92),(R Z5626 u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2225 43),Z6876,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2862,(R Z7695 u92 92),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3150 109),Z7837,(R u65 Z30 65)⟩,⟨Z1014,(R (R Z4569 u32 32) u96 96),Z1014,Z1014⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6118,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2485 u80 80),Z7271,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3434,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1156,Z5201,Z1156,Z1156⟩,⟨(R u109 Z1918 109),Z6572,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2649 u60 60),Z7483,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),Z3641,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1296,Z5414,Z1296,Z1296⟩,⟨Z2066,Z6812,Z2066,Z2066⟩,⟨Z2807,(R Z7633 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3843,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1467,(R (R Z5671 u32 32) u96 96),Z1467,Z1467⟩,⟨Z2242,Z7107,Z2242,Z2242⟩,⟨Z2878,(R Z7733 u92 92),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3211,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1041 u92 92),Z4921,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1778,Z6318,Z1778,Z1778⟩,⟨(R u113 Z2513 113),Z7414,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z320,Z3501,Z320,Z320⟩,⟨Z1176,(R (R Z5273 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1975,Z6618,Z1975,Z1975⟩,⟨(R u124 Z2671 124),Z7511,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z578 16),Z3708,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1317,(R Z5473 u22 22),Z1317,Z1317⟩,⟨(R Z2099 u72 72),Z6833,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2830,Z7654,Z2830,Z2830⟩⟩,⟨⟨(R Z930 u90 90),Z3883,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1506,(R (R Z5757 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7144,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u49 Z2902 49),(R Z7768 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3261,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1089,(R Z4957 u22 22),Z1089,Z1089⟩,⟨Z1849,(R Z6410 u92 92),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z7440,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3545,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1192,Z5336,Z1192,Z1192⟩,⟨Z2018,Z6747,Z2018,Z2018⟩,⟨(R u113 Z2720 113),Z7552,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3760,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1368,Z5567,Z1368,Z1368⟩,⟨Z2180,Z6852,Z2180,Z2180⟩,⟨Z2846,Z7675,Z2846,Z2846⟩⟩,⟨⟨Z971,(R (R Z4383 u32 32) u96 96),Z971,Z971⟩,⟨(R (R (R Z1545 u14 14) u22 22) u32 32),(R (R (R Z5777 u32 32) u96 96) u126 126),(R (R (R Z1545 u14 14) u22 22) u32 32),(R (R (R Z1545 u14 14) u22 22) u32 32)⟩,⟨(R u109 Z2325 109),Z7196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7785,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R Z3100 u92 92) 124),Z7811,(R u1 Z18 1)⟩,⟨Z999,(R (R Z4514 u32 32) u96 96),Z999,Z999⟩,⟨Z1612,Z5976,Z1612,Z1612⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7248 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z191,Z3351,Z191,Z191⟩,⟨(R u70 Z1138 70),Z5031,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1880,Z6476,Z1880,Z1880⟩,⟨(R u113 Z2602 113),Z7463,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z483,Z3599,Z483,Z483⟩,⟨(R Z1249 u96 96),Z5385,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2054,Z6794,Z2054,Z2054⟩,⟨(R Z2785 u126 126),Z7602,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z767,Z3820,Z767,Z767⟩,⟨(R Z1411 u92 92),(R (R Z5641 u90 90) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2229 107),Z6880,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2866,Z7699,Z2866,Z2866⟩⟩⟩,⟨⟨⟨Z35,Z3167,Z7842,Z35⟩,⟨Z1021,(R (R Z4574 u32 32) u96 96),Z1021,Z1021⟩,⟨Z1731,Z6176,Z1731,Z1731⟩,⟨(R u49 Z2492 49),Z7285,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3462,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1160,(R (R (R Z5212 u22 22) u32 32) u96 96),Z1160,Z1160⟩,⟨Z1939,Z6582,Z1939,Z1939⟩,⟨(R Z2653 u60 60),Z7489,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),Z3671,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1304 u90 90),(R (R Z5437 u22 22) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2076,Z6818,Z2076,Z2076⟩,⟨Z2815,Z7638,Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3866,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1474,(R (R Z5709 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u43 Z2247 43),Z7114,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2882,(R Z7737 u92 92),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3235,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1064 u22 22),(R Z4935 u126 126),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1782,Z6334,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z7424 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z342,Z3512,Z342,Z342⟩,⟨Z1180,Z5298,Z1180,Z1180⟩,⟨Z1981,Z6672,Z1981,Z1981⟩,⟨Z2677,(R Z7526 u92 92),Z2677,Z2677⟩⟩,⟨⟨Z593,Z3715,Z593,Z593⟩,⟨Z1321,(R (R Z5522 u32 32) u96 96),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6839 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,Z7658,Z2834,Z2834⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4082 u32 32) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1513,(R (R Z5762 u32 32) u96 96),Z1513,Z1513⟩,⟨(R u45 Z2309 45),Z7159,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u113 Z2928 113),Z7773,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z141,Z3266,Z141,Z141⟩,⟨Z1094,(R (R (R Z4981 u32 32) u90 90) u96 96),Z1094,Z1094⟩,⟨Z1858,Z6426,Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z7444 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3553,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1196,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1196,Z1196⟩,⟨Z2026,Z6758,Z2026,Z2026⟩,⟨Z2734,Z7558,Z2734,Z2734⟩⟩,⟨⟨(R u109 Z657 109),Z3764,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1377,(R (R Z5596 u90 90) u126 126),Z1377,Z1377⟩,⟨Z2201,Z6857,Z2201,Z2201⟩,⟨Z2850,Z7680,Z2850,Z2850⟩⟩,⟨⟨Z982,(R Z4424 u90 90),Z982,Z982⟩,⟨Z1583,(R (R Z5782 u32 32) u96 96),Z1583,Z1583⟩,⟨(R u45 Z2330 45),Z7201,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7789,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 (R Z3104 u92 92) 124),Z7816,(R u65 Z22 65)⟩,⟨Z1003,(R (R Z4556 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1616,(R Z5989 u92 92),Z1616,Z1616⟩,⟨Z2435,(R Z7255 u92 92),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z206 1),Z3392,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,Z5043,Z1148,Z1148⟩,⟨Z1885,Z6502,Z1885,Z1885⟩,⟨(R u113 Z2612 113),Z7474,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3608,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1253 u72 72) u96 96),Z5393,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u8 Z2058 8),Z6800,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2791,Z7611,Z2791,Z2791⟩⟩,⟨⟨(R Z775 u80 80),Z3826,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1421,Z5658,Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z7070,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2870,Z7704,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3174,Z7846,(R u1 Z43 1)⟩,⟨Z1028,(R (R Z4586 u32 32) u96 96),Z1028,Z1028⟩,⟨Z1755,Z6212,Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z7399,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3488,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1164,(R (R Z5245 u90 90) u126 126),Z1164,Z1164⟩,⟨Z1960,Z6597,Z1960,Z1960⟩,⟨Z2661,Z7501,Z2661,Z2661⟩⟩,⟨⟨(R u107 Z556 107),Z3677,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1309,(R (R (R Z5464 u22 22) u32 32) u96 96),Z1309,Z1309⟩,⟨Z2081,Z6822,Z2081,Z2081⟩,⟨Z2819,(R Z7644 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z898,Z3875,Z898,Z898⟩,⟨Z1493,(R (R Z5713 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u107 Z2270 107),(R Z7129 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2886,(R Z7747 u92 92),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3241,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1070,Z4944,Z1070,Z1070⟩,⟨(R u107 Z1815 107),Z6356,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z7429,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z346,Z3522,Z346,Z346⟩,⟨Z1184,(R (R (R Z5317 u22 22) u32 32) u96 96),Z1184,Z1184⟩,⟨Z1986,Z6733,Z1986,Z1986⟩,⟨(R u49 Z2694 49),Z7532,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z615 u92 92),Z3733,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1325,(R (R Z5543 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6843 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2838,Z7663,Z2838,Z2838⟩⟩,⟨⟨Z958,(R (R Z4274 u32 32) u96 96),Z958,Z958⟩,⟨Z1517,(R (R Z5767 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u109 Z2316 109),Z7167,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2942,Z7777,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z161,(R u124 Z3295 124),Z161,Z161⟩,⟨Z1126,(R (R Z4989 u90 90) u126 126),Z1126,Z1126⟩,⟨Z1864,Z6442,Z1864,Z1864⟩,⟨(R u113 Z2553 113),(R Z7449 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3569,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1200,Z5362,Z1200,Z1200⟩,⟨Z2038,Z6780,Z2038,Z2038⟩,⟨(R Z2757 u22 22),Z7570,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u109 Z664 109),Z3793,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1385,(R (R (R Z5609 u32 32) u90 90) u96 96),Z1385,Z1385⟩,⟨Z2206,Z6868,Z2206,Z2206⟩,⟨Z2854,Z7684,Z2854,Z2854⟩⟩,⟨⟨Z986,(R Z4438 u90 90),Z986,Z986⟩,⟨Z1587,Z5789,Z1587,Z1587⟩,⟨(R u45 Z2335 45),Z7227,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3041 107),Z7793,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3121 45),Z7830,(R u65 Z26 65)⟩,⟨Z1007,(R (R Z4563 u32 32) u96 96),Z1007,Z1007⟩,⟨(R Z1620 u96 96),Z5994,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2478,Z7260,Z2478,Z2478⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3399,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1152,Z5194,Z1152,Z1152⟩,⟨Z1889,(R Z6542 u92 92),Z1889,Z1889⟩,⟨(R u113 Z2617 113),Z7478,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3633,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1278,Z5408,Z1278,Z1278⟩,⟨(R u8 Z2062 8),Z6805,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2801,Z7622,Z2801,Z2801⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3830,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1437 u60 60),(R (R Z5666 u32 32) u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2238 107),Z7089,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2874,Z7711,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3181,Z7850,(R u65 Z63 65)⟩,⟨(R Z1037 u92 92),Z4630,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1771,Z6304,Z1771,Z1771⟩,⟨(R u113 Z2509 113),Z7405,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3495,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1169,(R (R Z5269 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z1967 u6 6),Z6602,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2666,Z7506,Z2666,Z2666⟩⟩,⟨⟨Z565,Z3684,Z565,Z565⟩,⟨Z1313,(R (R (R Z5468 u22 22) u32 32) u96 96),Z1313,Z1313⟩,⟨Z2089,Z6827,Z2089,Z2089⟩,⟨Z2823,(R Z7650 u92 92),Z2823,Z2823⟩⟩,⟨⟨Z907,Z3879,Z907,Z907⟩,⟨Z1499,(R (R Z5753 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7140,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2890,(R Z7758 u92 92),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1077,(R Z4950 u126 126),Z1077,Z1077⟩,⟨(R u107 Z1828 107),Z6372,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z7434 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3538,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1188,Z5331,Z1188,Z1188⟩,⟨Z1990,Z6739,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z7536,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3739,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1360,(R (R Z5547 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2175,(R Z6847 u92 92),Z2175,Z2175⟩,⟨Z2842,Z7668,Z2842,Z2842⟩⟩,⟨⟨Z967,Z4296,Z967,Z967⟩,⟨(R (R (R Z1540 u14 14) u22 22) u32 32),(R (R (R Z5772 u32 32) u96 96) u126 126),(R (R (R Z1540 u14 14) u22 22) u32 32),(R (R (R Z1540 u14 14) u22 22) u32 32)⟩,⟨(R u109 Z2321 109),Z7191,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z2970 u60 60),Z7781,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z177,Z3318,Z177,Z177⟩,⟨Z1130,(R (R Z5013 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1870,(R Z6456 u92 92),Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z7453,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3579,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1211 8),(R (R Z5374 u32 32) u96 96),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2046,Z6784,Z2046,Z2046⟩,⟨Z2770,Z7584,Z2770,Z2770⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3799,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1400,(R (R (R Z5613 u32 32) u90 90) u96 96),Z1400,Z1400⟩,⟨(R u43 Z2216 43),Z6872,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2858,(R Z7689 u92 92),Z2858,Z2858⟩⟩,⟨⟨Z991,(R (R Z4462 u90 90) u126 126),Z991,Z991⟩,⟨Z1591,Z5807,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7237,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3079 124),Z7797,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40380 ok40380)
